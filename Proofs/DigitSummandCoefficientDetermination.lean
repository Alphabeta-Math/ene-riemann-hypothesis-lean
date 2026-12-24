import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic
import Proofs.EneRingOverArbitraryBase
import Proofs.ArtinHasseEneProjector

set_option maxHeartbeats 2000000

/- Original manuscript §2.2 p.8, Proposition 2.3 proof, Sources/paper.tex
lines 600–610. The least differing coefficient of the ordinary quotient
is the difference of the coefficients. The quotient is eñe subtraction,
and its truncated fixedness follows from the actual chosen ring's
distributivity and independently proved truncation compatibility.
The leading coefficient of an eñe product is computed from finite Euler
factors in arbitrary characteristic, not by ghost injectivity in characteristic q.
The actual chosen reduced Artin–Hasse projector has the claimed ghost indicator
by transport through the integral lift and coefficient-map naturality.
If the typical coefficients agree, the least differing degree cannot be a
q-power, contradicting fixedness. This follows the source exactly; no source
error identified.
Actual cited OpenAI source inspiration: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2 Apache-2.0,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean
blob 37b7e42d2e539c90ef4318692a4a08b0902fd55d (valuation-map adapters);
ExtendedRiemannHypothesis/Main.lean blob 647e16bc70d89ee5466093b564b7050b7d869db9
(independent adapters); and Price/Defs.lean blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc
(explicit interfaces), actual source independently inspected by helpers.
These motivate decomposition and naturality only. No OpenAI proof imported
or assumed; actual suppliers pinned Mathlib and verified native project lemmas. -/

namespace DSCDProjector
open PowerSeries
noncomputable section
open Classical
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_derivative (f : R →+* S) (F : PowerSeries R) :
    PowerSeries.map f (derivative F) = derivative (PowerSeries.map f F) := by
  ext n
  simp [coeff_derivative, coeff_map]

theorem map_inv (f : R →+* S) (F : EneDescent.W R) :
    PowerSeries.map f (invOfUnit F.val 1) =
      invOfUnit (EneDescent.mapW f F).val 1 := by
  have he : PowerSeries.map f (invOfUnit F.val 1) * (EneDescent.mapW f F).val = 1 := by
    change PowerSeries.map f (invOfUnit F.val 1) * PowerSeries.map f F.val = 1
    rw [← map_mul, EneDescent.inv_mul, map_one]
  calc
    PowerSeries.map f (invOfUnit F.val 1) =
        (PowerSeries.map f (invOfUnit F.val 1) * (EneDescent.mapW f F).val) *
          invOfUnit (EneDescent.mapW f F).val 1 := by
            rw [mul_assoc, EneDescent.mul_inv, mul_one]
    _ = _ := by rw [he, one_mul]

theorem ghost_map (f : R →+* S) (F : EneDescent.W R) (n : Nat) :
    EneDescent.ghost n (EneDescent.mapW f F) = f (EneDescent.ghost n F) := by
  unfold EneDescent.ghost
  rw [← coeff_map]
  congr 1
  unfold EneDescent.logD
  rw [map_mul, map_mul, map_neg, map_X, map_derivative, map_inv]
  rfl

variable (q : Nat) (hq : Nat.Prime q)
variable [Fact q.Prime]

def chosenP : EneDescent.W Rat :=
  Classical.choose (ArtinHasseEneProjector q hq)
def chosenI : EneDescent.W (PadicInt q) :=
  Classical.choose (Classical.choose_spec (ArtinHasseEneProjector q hq))
def chosenD : EneDescent.W (ZMod q) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))

theorem chosen_ghost (n : Nat) (hn : 0<n) :
    EneDescent.ghost n (chosenP q hq) = if ∃ j : Nat, n = q^j then 1 else 0 := by
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
  exact hs.2.2.2.1 n hn

theorem chosen_map :
    EneDescent.mapW (algebraMap (PadicInt q) (Padic q)) (chosenI q hq) =
    EneDescent.mapW (algebraMap Rat (Padic q)) (chosenP q hq) := by
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
  exact Subtype.ext hs.2.2.2.2.1

theorem chosen_red :
    chosenD q hq = EneDescent.mapW (PadicInt.toZMod (p:=q)) (chosenI q hq) := by
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
  exact Subtype.ext hs.2.2.2.2.2.1

theorem integral_ghost (n : Nat) (hn : 0<n) :
    EneDescent.ghost n (chosenI q hq) = if ∃ j : Nat, n = q^j then 1 else 0 := by
  have he := congrArg (EneDescent.ghost n) (chosen_map q hq)
  rw [ghost_map, ghost_map, chosen_ghost q hq n hn] at he
  apply Subtype.coe_injective
  change algebraMap (PadicInt q) (Padic q) _ = algebraMap (PadicInt q) (Padic q) _
  by_cases h : ∃ j : Nat, n = q^j <;> simp_all

theorem reduced_ghost (n : Nat) (hn : 0<n) :
    EneDescent.ghost n (chosenD q hq) = if ∃ j : Nat, n = q^j then 1 else 0 := by
  rw [chosen_red, ghost_map, integral_ghost q hq n hn]
  split <;> simp_all

theorem projector_ghost {k : Type} [Field k] [Algebra (ZMod q) k] (n : Nat) (hn : 0<n) :
    EneDescent.ghost n (EneDescent.mapW (algebraMap (ZMod q) k) (chosenD q hq)) =
      if ∃ j : Nat, n = q^j then 1 else 0 := by
  rw [ghost_map, reduced_ghost q hq n hn]
  split <;> simp_all

theorem literal_projector_ghost (k : Type) [Field k] [Algebra (ZMod q) k]
    (n : Nat) (hn : 0<n) :
    letI : Fact (Nat.Prime q) := ⟨hq⟩
    let reducedP : EneDescent.W (ZMod q) := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
    let E : EneDescent.W k :=
      ⟨PowerSeries.map (algebraMap (ZMod q) k) reducedP.val, by
        change algebraMap (ZMod q) k (PowerSeries.constantCoeff reducedP.val) = 1
        rw [reducedP.property, map_one]⟩
    EneDescent.ghost n E = if ∃ j : Nat, n = q^j then 1 else 0 := by
  letI : Fact q.Prime := ⟨hq⟩
  exact projector_ghost q hq n hn

end
end DSCDProjector

open PowerSeries
open scoped BigOperators
namespace DSCDLeading
open EnePair
noncomputable section
variable {R : Type*} [CommRing R]

theorem elem_add_pref (n : Nat) (hn : 0 < n) (x y : R) :
    Pref n (elem n x * elem n y) (elem n (x+y)) := by
  have he (a : R) : elem n a = EneEuler.factor (n-1) a := by
    simp [elem, EneEuler.factor, show n-1+1=n by omega]
  intro k hk
  rw [he y, he (x+y)]
  by_cases h : k < n
  · rw [EneEuler.coeff_mul_factor_low _ _ _ _ (by omega)]
    simp only [elem, EneEuler.factor, show n-1+1=n by omega, map_sub, coeff_C_mul_X_pow]
    simp [show k ≠ n by omega]
  · have hkn : k = n := by omega
    subst k
    have hd := EneEuler.coeff_mul_factor_diag (elem n x) y (n-1) (elem_const _ hn _)
    rw [show n-1+1=n by omega] at hd
    rw [hd]
    simp only [elem, EneEuler.factor, show n-1+1=n by omega, map_sub, coeff_C_mul_X_pow]
    simp [hn.ne']
    ring

theorem elem_pow_pref (n : Nat) (hn : 0 < n) (x : R) (g : Nat) :
    Pref n (elem n x ^ g) (elem n ((g:R)*x)) := by
  induction g with
  | zero => simp [Pref,elem]
  | succ g ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact pref_trans (pref_mul ih (pref_refl _ _)) (elem_add_pref n hn _ _)

theorem elems_prod_pref {ι : Type*} (s : Finset ι) (n : Nat) (hn : 0 < n) (a : ι → R) :
    Pref n (∏ i ∈ s, elem n (a i)) (elem n (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pref,elem]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact pref_trans (pref_mul (pref_refl _ _) ih) (elem_add_pref n hn _ _)

theorem single_pair_pref (n : Nat) (hn : 0 < n) (a : Nat → R) (b : R) (ij : Nat × Nat) :
    Pref n (pair a (single (n-1) b) ij)
      (elem n (if ij.2 = n-1 then ghost n (elem (ij.1+1) (a ij.1))*b else 0)) := by
  classical
  have hi : 0 < ij.1+1 := by omega
  have hj : 0 < ij.2+1 := by omega
  have hg : 0 < Nat.gcd (ij.1+1) (ij.2+1) := Nat.gcd_pos_of_pos_left _ hi
  by_cases h : ij.2 = n-1
  · have hjn : ij.2+1 = n := by omega
    simp only [pair, single, if_pos h, hjn]
    rw [degree_eq_lcm _ _ hi hn, ghost_elem_pos _ _ hi hn]
    by_cases hd : ij.1+1 ∣ n
    · rw [Nat.gcd_eq_left_iff_dvd.mpr hd, Nat.lcm_eq_right hd, if_pos hd, Nat.div_self hi, pow_one]
      simpa [mul_assoc] using elem_pow_pref n hn (a ij.1 ^ (n/(ij.1+1))*b) (ij.1+1)
    · rw [if_neg hd, zero_mul]
      have hl : n < Nat.lcm (ij.1+1) n := by
        have hle := Nat.le_of_dvd (Nat.lcm_pos hi hn) (Nat.dvd_lcm_right (ij.1+1) n)
        by_contra! hnot
        have he : Nat.lcm (ij.1+1) n = n := le_antisymm hnot hle
        exact hd (he ▸ Nat.dvd_lcm_left (ij.1+1) n)
      simpa [elem] using pref_pow (elem_pref hl (a ij.1 ^ (n / Nat.gcd (ij.1+1) n) * b ^ ((ij.1+1) / Nat.gcd (ij.1+1) n))) (Nat.gcd (ij.1+1) n)
  · have hp : 0 < (ij.1+1) / Nat.gcd (ij.1+1) (ij.2+1) :=
      Nat.div_pos (Nat.gcd_le_left _ hi) hg
    simp [pair, single, h, zero_pow hp.ne', elem, Pref]

theorem res (E V : EneDescent.W R) (n : Nat) (hn : 0 < n) (a : R)
    (hl : ∀ i, 0 < i → i < n → coeff i V.val = 0)
    (ha : coeff n V.val = a) :
    coeff n (EneMain.P R E V).val = a * EneDescent.ghost n E := by
  classical
  let B : EneDescent.W R := ⟨elem n (-a), elem_const _ hn _⟩
  have hv : Pref n V.val B.val := by
    intro i hi
    by_cases hz : i=0
    · subst i; simp [coeff_zero_eq_constantCoeff,V.property,B,elem_const _ hn]
    · by_cases he : i=n
      · subst i; simp [B,elem,coeff_C_mul_X_pow, hn.ne',ha]
      · rw [hl i (by omega) (by omega)]
        simp [B,elem,coeff_C_mul_X_pow,hz,he,Ne.symm he]
  rw [EneMain.locality n E V E B (pref_refl _ _) hv]
  change coeff n (prod (EneEuler.eCoord E.val) (EneEuler.eCoord (elem n (-a)))) = _
  have hcoord : EneEuler.eCoord (elem n (-a)) = single (n-1) (-a) := by
    funext j
    exact EneEuler.eCoord_elementary n hn (-a) j
  rw [hcoord, prod_prefix _ _ n n le_rfl, partialProd]
  let f := fun ij : Nat × Nat => if ij.2=n-1 then ghost n (elem (ij.1+1) (EneEuler.eCoord E.val ij.1)) * (-a) else 0
  have hp := pref_prod (n:=n) ((Finset.range n).product (Finset.range n))
    (pair (EneEuler.eCoord E.val) (single (n-1) (-a))) (fun ij => elem n (f ij))
    (fun ij _ => single_pair_pref _ hn _ _ _)
  rw [hp n le_rfl, elems_prod_pref _ n hn f n le_rfl]
  simp only [elem, map_sub, coeff_C_mul_X_pow, if_pos rfl, coeff_one, if_neg hn.ne', zero_sub]
  have hs : (∑ ij ∈ (Finset.range n).product (Finset.range n), f ij) =
      (∑ i ∈ Finset.range n, ghost n (elem (i+1) (EneEuler.eCoord E.val i))) * (-a) := by
    change (∑ ij ∈ (Finset.range n) ×ˢ (Finset.range n), f ij) = _
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp [f, Finset.mem_range.mpr (show n-1<n by omega)]
  rw [hs]
  change -(_ * -a) = a * ghost n E.val
  rw [ghost_pref (euler_pref E.val _ (EneEuler.eCoord_euler _ E.property) n) E.property (eulerPartial_const _ _)]
  unfold eulerPartial
  rw [ghost_prod _ _ _ (fun i _ => elem_const _ (Nat.succ_pos _) _)]
  ring
end
end DSCDLeading


noncomputable section
open PowerSeries
namespace DSCDTrunc
universe u
variable {R : Type u} [CommRing R]
abbrev W (R : Type u) [CommRing R] := EneDescent.W R
def eneRing (R : Type u) [CommRing R] : CommRing (W R) :=
  Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)
def trunc (m : Nat) (F : W R) : Polynomial R := PowerSeries.trunc m F.val
theorem chosen_mul (F G : W R) :
    letI := eneRing R
    F * G = EneMain.P R F G := by
  letI := eneRing R
  have hs := Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)
  obtain ⟨_,_,_,_,_,_,_,hProd,_,_,_,_⟩ := hs
  apply Subtype.ext
  ext n
  exact (hProd F G _ _ (EneEuler.eCoord_euler _ F.property) (EneEuler.eCoord_euler _ G.property) n).trans (EnePair.prod_prefix _ _ n n le_rfl).symm
theorem chosen_add (F G : W R) :
    letI := eneRing R
    (F+G).val = F.val*G.val :=
  (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).2.2.1 F G
theorem chosen_neg (F : W R) :
    letI := eneRing R
    (-F).val = invOfUnit F.val 1 :=
  (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).2.2.2.1 F
theorem chosen_zero :
    letI := eneRing R
    (0 : W R).val = 1 :=
  (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).1

theorem trunc_raw_iff (m : Nat) (F G : PowerSeries R) :
    PowerSeries.trunc m F = PowerSeries.trunc m G ↔
      ∀ i < m, coeff i F = coeff i G := by
  constructor
  · intro h i hi
    have hh := congrArg (fun P : Polynomial R => P.coeff i) h
    simpa [PowerSeries.coeff_trunc,hi] using hh
  · intro h
    ext i
    by_cases hi : i<m
    · simpa [PowerSeries.coeff_trunc,hi] using h i hi
    · simp [PowerSeries.coeff_trunc,hi]

theorem trunc_iff (m : Nat) (F G : W R) :
    trunc m F = trunc m G ↔ ∀ i < m, coeff i F.val = coeff i G.val :=
  trunc_raw_iff _ _ _

theorem trunc_mul_raw (m : Nat) (F G A B : PowerSeries R)
    (hF : PowerSeries.trunc m F = PowerSeries.trunc m A)
    (hG : PowerSeries.trunc m G = PowerSeries.trunc m B) :
    PowerSeries.trunc m (F*G) = PowerSeries.trunc m (A*B) := by
  apply (trunc_raw_iff _ _ _).2
  intro i hi
  have hpF : EnePair.Pref i F A := fun k hk => (trunc_raw_iff _ _ _).1 hF k (lt_of_le_of_lt hk hi)
  have hpG : EnePair.Pref i G B := fun k hk => (trunc_raw_iff _ _ _).1 hG k (lt_of_le_of_lt hk hi)
  exact EnePair.pref_mul hpF hpG i le_rfl

theorem trunc_inv_raw (m : Nat) (F G : PowerSeries R)
    (hF : constantCoeff F=1) (hG : constantCoeff G=1)
    (h : PowerSeries.trunc m F = PowerSeries.trunc m G) :
    PowerSeries.trunc m (invOfUnit F 1) = PowerSeries.trunc m (invOfUnit G 1) := by
  apply (trunc_raw_iff _ _ _).2
  intro i hi
  have hp : EnePair.Pref i F G := fun k hk => (trunc_raw_iff _ _ _).1 h k (lt_of_le_of_lt hk hi)
  exact EnePair.pref_inv hp hF hG i le_rfl

theorem mul_congr (m : Nat) (F G A B : W R)
    (hF : trunc m F = trunc m A) (hG : trunc m G = trunc m B) :
    letI := eneRing R
    trunc m (F*G) = trunc m (A*B) := by
  letI := eneRing R
  rw [chosen_mul F G,chosen_mul A B]
  apply (trunc_iff _ _ _).2
  intro i hi
  exact EneMain.locality i F G A B
    (fun k hk => (trunc_iff _ _ _).1 hF k (lt_of_le_of_lt hk hi))
    (fun k hk => (trunc_iff _ _ _).1 hG k (lt_of_le_of_lt hk hi))

theorem add_congr (m : Nat) (F G A B : W R)
    (hF : trunc m F = trunc m A) (hG : trunc m G = trunc m B) :
    letI := eneRing R
    trunc m (F+G) = trunc m (A+B) := by
  letI := eneRing R
  unfold trunc
  rw [chosen_add F G,chosen_add A B]
  exact trunc_mul_raw _ _ _ _ _ hF hG

theorem neg_congr (m : Nat) (F G : W R) (h : trunc m F = trunc m G) :
    letI := eneRing R
    trunc m (-F) = trunc m (-G) := by
  letI := eneRing R
  unfold trunc
  rw [chosen_neg F,chosen_neg G]
  exact trunc_inv_raw _ _ _ F.property G.property h

theorem sub_congr (m : Nat) (F G A B : W R)
    (hF : trunc m F = trunc m A) (hG : trunc m G = trunc m B) :
    letI := eneRing R
    trunc m (F-G) = trunc m (A-B) := by
  letI := eneRing R
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact add_congr m _ _ _ _ hF (neg_congr m _ _ hG)

theorem fixed_sub (m : Nat) (E F G : W R) :
    letI := eneRing R
    trunc m (E*F) = trunc m F → trunc m (E*G) = trunc m G →
    trunc m (E*(F-G)) = trunc m (F-G) := by
  letI := eneRing R
  intro hF hG
  rw [mul_sub]
  exact sub_congr m _ _ _ _ hF hG
theorem chosen_sub (F G : W R) :
    letI := eneRing R
    (F-G).val = F.val * invOfUnit G.val 1 := by
  letI := eneRing R
  rw [sub_eq_add_neg,chosen_add,chosen_neg]

theorem trunc_sub_zero_iff (m : Nat) (F G : W R) :
    letI := eneRing R
    trunc m (F-G) = trunc m (0 : W R) ↔ trunc m F = trunc m G := by
  letI := eneRing R
  constructor
  · intro h
    have hh := add_congr m (F-G) G 0 G h rfl
    simpa using hh
  · intro h
    have hh := sub_congr m F G G G h rfl
    simpa using hh
end DSCDTrunc

namespace DSCDQuotient
open PowerSeries
variable {R : Type*} [CommRing R]

theorem least_difference (F G : PowerSeries R) (hF : constantCoeff F = 1)
    (hG : constantCoeff G = 1) (m : ℕ) (h : trunc m F ≠ trunc m G) :
    ∃ n : ℕ, 0 < n ∧ n < m ∧ (∀ i < n, coeff i F = coeff i G) ∧
      coeff n F ≠ coeff n G := by
  classical
  have hex : ∃ n : ℕ, n < m ∧ coeff n F ≠ coeff n G := by
    by_contra! hh
    apply h
    ext i
    rw [coeff_trunc, coeff_trunc]
    split <;> simp_all
  refine ⟨Nat.find hex, ?_, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
  · by_contra! hz
    have hz' : Nat.find hex = 0 := by omega
    have hh := (Nat.find_spec hex).2
    simp only [hz', coeff_zero_eq_constantCoeff_apply, hF, hG] at hh
    exact hh rfl
  · intro i hi
    by_contra hn
    exact (Nat.find_min hex hi) ⟨hi.trans (Nat.find_spec hex).1, hn⟩

theorem coeff_mul_leading (D H : PowerSeries R) (n : ℕ)
    (hD : ∀ i < n, coeff i D = 0) (hH : constantCoeff H = 1) :
    coeff n (D * H) = coeff n D := by
  rw [coeff_mul, Finset.sum_eq_single (n,0)]
  · rw [coeff_zero_eq_constantCoeff, hH, mul_one]
  · intro p hp hpne
    have he : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      rcases p with ⟨a,b⟩
      simp only at he hpne ⊢
      by_contra! h
      have : a = n ∧ b = 0 := by omega
      exact hpne (by simp [this.1, this.2])
    rw [hD p.1 hlt, zero_mul]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (by simp))).elim

theorem quotient_leading (F G : PowerSeries R) (hG : constantCoeff G = 1)
    (n : ℕ) (hn : 0 < n) (hsmall : ∀ i < n, coeff i F = coeff i G) :
    let V := F * invOfUnit G 1
    (∀ i, 0 < i → i < n → coeff i V = 0) ∧
      coeff n V = coeff n F - coeff n G := by
  dsimp
  have he : F * invOfUnit G 1 = 1 + (F-G) * invOfUnit G 1 := by
    rw [sub_mul, mul_invOfUnit G 1 hG]
    abel
  have hzero : ∀ i < n, coeff i (F-G) = 0 := by
    intro i hi
    rw [map_sub, hsmall i hi, sub_self]
  have hInv : constantCoeff (invOfUnit G 1) = 1 := by simp
  have hh (i : ℕ) (hi : i ≤ n) : coeff i ((F-G) * invOfUnit G 1) = coeff i (F-G) :=
    coeff_mul_leading _ _ _ (fun j hj => hzero j (hj.trans_le hi)) hInv
  rw [he]
  constructor
  · intro i hi hin
    rw [map_add, hh i hin.le, hzero i hin, coeff_one, if_neg (Nat.ne_of_gt hi), add_zero]
  · rw [map_add, hh n le_rfl, coeff_one, if_neg (Nat.ne_of_gt hn), zero_add, map_sub]

theorem not_power (q N n : ℕ) (hq : 2 ≤ q) (hn : n < q^N)
    (F G : PowerSeries R) (hneq : coeff n F ≠ coeff n G)
    (htyp : ∀ j : Fin N, coeff (q^j.val) F = coeff (q^j.val) G) :
    ¬ ∃ j : ℕ, n = q^j := by
  rintro ⟨j,rfl⟩
  have hj : j < N := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega) h)) hn
  exact hneq (htyp ⟨j,hj⟩)
end DSCDQuotient
namespace DSCDMain
open Classical
open PowerSeries
theorem finish {R : Type} [CommRing R] (q N : Nat) (hq : 2 ≤ q)
    (E F G : EneDescent.W R)
    (hg : ∀ n : Nat, 0 < n → EneDescent.ghost n E = if ∃ j : Nat,n=q^j then 1 else 0) :
    letI := DSCDTrunc.eneRing R
    DSCDTrunc.trunc (q^N) (E*F) = DSCDTrunc.trunc (q^N) F →
    DSCDTrunc.trunc (q^N) (E*G) = DSCDTrunc.trunc (q^N) G →
    (∀ j : Fin N, coeff (q^j.val) F.val = coeff (q^j.val) G.val) →
    DSCDTrunc.trunc (q^N) F = DSCDTrunc.trunc (q^N) G := by
  classical
  letI := DSCDTrunc.eneRing R
  intro hF hG htyp
  by_contra! hne
  obtain ⟨n,hn,hnm,hsmall,hneq⟩ := DSCDQuotient.least_difference F.val G.val F.property G.property _ hne
  let V := F-G
  have hfixed : DSCDTrunc.trunc (q^N) (E*V) = DSCDTrunc.trunc (q^N) V :=
    DSCDTrunc.fixed_sub (q^N) E F G hF hG
  have hV := DSCDQuotient.quotient_leading F.val G.val G.property n hn hsmall
  have hv : V.val = F.val * invOfUnit G.val 1 := DSCDTrunc.chosen_sub F G
  have hlow : ∀ i, 0 < i → i < n → coeff i V.val = 0 := by
    rw [hv]
    exact hV.1
  have hnon : coeff n V.val ≠ 0 := by
    rw [hv,hV.2]
    exact sub_ne_zero.mpr hneq
  have hnonpow := DSCDQuotient.not_power q N n hq hnm F.val G.val hneq htyp
  have hlead := DSCDLeading.res E V n hn (coeff n V.val) hlow rfl
  rw [hg n hn, if_neg hnonpow, mul_zero] at hlead
  have hx := (DSCDTrunc.trunc_iff (q^N) (E*V) V).mp hfixed n hnm
  rw [DSCDTrunc.chosen_mul E V, hlead] at hx
  exact hnon hx.symm
end DSCDMain


theorem DigitSummandCoefficientDetermination : (
∀ (q : Nat) (hq : Nat.Prime q),
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  let W (R : Type) [CommRing R] :=
    {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
  let reducedP : W (ZMod q) :=
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec (ArtinHasseEneProjector q hq)))
  ∀ (k : Type) [Field k] [Algebra (ZMod q) k] [FiniteDimensional (ZMod q) k]
    (N : Nat),
    letI : CommRing (W k) :=
      Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{0}) k)
    let E : W k :=
      ⟨PowerSeries.map (algebraMap (ZMod q) k) reducedP.val, by
        change algebraMap (ZMod q) k (PowerSeries.constantCoeff reducedP.val) = 1
        rw [reducedP.property, map_one]⟩
    let trunc (F : W k) : Polynomial k := PowerSeries.trunc (q ^ N) F.val
    ∀ (F G : W k),
      trunc (E * F) = trunc F →
      trunc (E * G) = trunc G →
      (∀ j : Fin N,
        PowerSeries.coeff (q ^ j.val) F.val =
          PowerSeries.coeff (q ^ j.val) G.val) →
      trunc F = trunc G
) :=
(by
  intro q hq W reducedP k _ _ _ N E trunc F G hF hG htyp
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  exact DSCDMain.finish q N hq.two_le E F G
    (fun n hn => DSCDProjector.literal_projector_ghost q hq k n hn)
    hF hG htyp
)
