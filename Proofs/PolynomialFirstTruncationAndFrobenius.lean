import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Proofs.EneRingOverArbitraryBase

set_option maxHeartbeats 2000000

/-
Source §11.1, p.48, eq. (11.1), paper.tex 3541–3559: below q only the
linear exponent of Artin–Hasse contributes, so the exact reduced coefficients
are inverses of factorials with sign. Rather than assuming full idempotence
over the polynomial ring, we prove the stronger-required first-jet statements
by truncated ghost injectivity and explicit finite exponential coefficients.
The actual chosen arbitrary-base ring is the verified EneRingOverArbitraryBase
structure; its ghost and coefficient properties are proved, not assumed.
The map on genuine labels, positive star powers and Frobenius additivity
are verified in the stated polynomial algebra, including the empty-label
zero ring. The nonfixed formal indeterminate witnesses apply exactly with
the stated nonempty hypotheses. No genuine original-paper source error found.
Actual author-cited OpenAI pinned sources retrieved and blob hashes verified
by this proof team: openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
Primes/Zeta.lean blob d31ee98cffec339b3be00da2bafb9472408ba33a,
ExtendedRiemannHypothesis/Main.lean blob 647e16bc70d89ee5466093b564b7050b7d869db9,
Price/Defs.lean blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc,
Apache-2.0 lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64.
Source normalization, checked adapter architecture and explicit degenerate
cases motivate design only. No applicable polynomial/Frobenius proof imported
or assumed from OpenAI. Actual suppliers only pinned Mathlib and verified
project-local EneRingOverArbitraryBase.
-/

namespace PFTRational
open PowerSeries
noncomputable section
open Classical
def logSeries (q : Nat) : PowerSeries Rat := PowerSeries.mk (fun n =>
  if 0<n ∧ ∃ a:Nat,n=q^a then -(1/(n:Rat)) else 0)
def art (q : Nat) : PowerSeries Rat := subst (S:=Rat) (logSeries q) (exp Rat)
def reduced (q : Nat) [Fact q.Prime] : PowerSeries (ZMod q) :=
  mk (fun n => let c := coeff n (art q); (c.num : ZMod q) / (c.den : ZMod q))

theorem log_const (q : Nat) : constantCoeff (logSeries q)=0 := by simp [logSeries]

theorem art_const (q : Nat) : constantCoeff (art q)=1 := by
  change MvPowerSeries.constantCoeff (art q)=1
  unfold art
  rw [constantCoeff_subst_of_constantCoeff_zero (log_const q)]
  simp

theorem log_pref (q : Nat) (hq : q.Prime) (n : Nat) (hn : n < q) :
    EnePair.Pref n (logSeries q) (-X) := by
  intro k hk
  have hkq : k < q := lt_of_le_of_lt hk hn
  rw [logSeries, coeff_mk, map_neg, coeff_X]
  by_cases h1 : k=1
  · subst k
    simp [show ∃ a : Nat, 1 = q^a from ⟨0,by simp⟩]
  · rw [if_neg h1, neg_zero]
    apply if_neg
    rintro ⟨hpos,a,ha⟩
    cases a with
    | zero => simp at ha; exact h1 ha
    | succ a =>
      rw [pow_succ] at ha
      have hpow : 0 < q^a := Nat.pow_pos hq.pos
      have hle : q ≤ q^a*q := by simpa using Nat.mul_le_mul_right q hpow
      omega

theorem exp_pref_subst {F G : PowerSeries Rat} {n : Nat}
    (hF : constantCoeff F=0) (hG : constantCoeff G=0) (h : EnePair.Pref n F G) :
    coeff n (subst F (exp Rat)) = coeff n (subst G (exp Rat)) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hF), coeff_subst' (HasSubst.of_constantCoeff_zero hG)]
  apply finsum_congr
  intro k
  rw [EnePair.pref_pow h k n le_rfl]

theorem coeff_exp_negX (n : Nat) :
    coeff n (subst (S:=Rat) (-X) (exp Rat)) = (-1:Rat)^n / (n.factorial:Rat) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero (by simp : constantCoeff (-X : PowerSeries Rat)=0)),
    finsum_eq_single _ n]
  · rw [show (-X : PowerSeries Rat) = C (-1:Rat) * X by simp, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow_self, mul_one, coeff_exp]
    simp [div_eq_mul_inv, mul_comm]
  · intro k hk
    rw [show (-X : PowerSeries Rat) = C (-1:Rat) * X by simp, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hk), mul_zero, smul_zero]

theorem art_low (q : Nat) (hq : q.Prime) (n : Nat) (hn : n < q) :
    coeff n (art q) = (-1:Rat)^n / (n.factorial:Rat) := by
  unfold art
  rw [exp_pref_subst (log_const q) (by simp) (log_pref q hq n hn), coeff_exp_negX]

theorem fraction_num (n : Nat) :
    (((-1:Rat)^n / (n.factorial:Rat)).num) = (-1:Int)^n := by
  have hcop : Nat.Coprime ((-1:Int)^n).natAbs ((n.factorial:Int).natAbs) := by
    simp [Int.natAbs_pow]
  simpa using Rat.num_div_eq_of_coprime (a:=(-1:Int)^n) (b:=(n.factorial:Int)) (by exact_mod_cast Nat.factorial_pos n) hcop

theorem fraction_den (n : Nat) :
    (((-1:Rat)^n / (n.factorial:Rat)).den) = n.factorial := by
  have hcop : Nat.Coprime ((-1:Int)^n).natAbs ((n.factorial:Int).natAbs) := by
    simp [Int.natAbs_pow]
  have h := Rat.den_div_eq_of_coprime (a:=(-1:Int)^n) (b:=(n.factorial:Int)) (by exact_mod_cast Nat.factorial_pos n) hcop
  exact Int.ofNat_inj.mp (by simpa using h)

theorem reduced_low (q : Nat) [Fact q.Prime] (hq : q.Prime) (n : Nat) (hn : n < q) :
    coeff n (reduced q) = (-1:ZMod q)^n * (n.factorial:ZMod q)⁻¹ := by
  unfold reduced
  rw [coeff_mk]; dsimp only
  rw [art_low q hq n hn, fraction_num, fraction_den]
  simp [div_eq_mul_inv]

theorem reduced_const (q : Nat) [Fact q.Prime] (hq : q.Prime) : constantCoeff (reduced q)=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, reduced_low q hq 0 hq.pos]
  simp

theorem reduced_one (q : Nat) [Fact q.Prime] (hq : q.Prime) : coeff 1 (reduced q) = -1 := by
  rw [reduced_low q hq 1 hq.one_lt]
  simp

theorem factorial_cast_ne_zero (q : Nat) (hq : q.Prime) (n : Nat) (hn : n<q) :
    (n.factorial:ZMod q) ≠ 0 := by
  intro h
  have hd := (CharP.cast_eq_zero_iff (ZMod q) q n.factorial).mp h
  exact (not_le_of_gt hn) (hq.dvd_factorial.mp hd)

end
end PFTRational
open PowerSeries
open scoped BigOperators
namespace PFTJet
noncomputable section
variable {A : Type*} [CommRing A]
variable {q : Nat} [Fact (Nat.Prime q)]
variable (scalar : ZMod q →+* A)
section
include scalar
theorem scalar_cancel {n : Nat} (hn : 0<n) (hnq : n<q) {x y : A}
    (h : x*(n:A)=y*(n:A)) : x=y := by
  have hne : (n:ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (not_le_of_gt hnq) (Nat.le_of_dvd hn hd)
  have he := congrArg (fun z : A => z*scalar ((n:ZMod q)⁻¹)) h
  have hi : (n:A)*scalar ((n:ZMod q)⁻¹) = 1 := by
    rw [← map_natCast scalar n, ← map_mul, mul_inv_cancel₀ hne, map_one]
  simpa [mul_assoc,hi] using he
omit scalar in
theorem coeff_logD_mul_succ (F : EneDescent.W A) (n : Nat) :
    coeff (n+1) (EneDescent.logD F * F.val) = -(coeff (n+1) F.val * ((n+1:Nat):A)) := by
  rw [EneDescent.logD_mul, neg_mul, map_neg, coeff_succ_X_mul, coeff_derivative]
  push_cast
  rfl
theorem jet_inj (F G : EneDescent.W A)
    (h : ∀ n : Nat, 0<n → n<q → EneDescent.ghost n F = EneDescent.ghost n G) :
    trunc q F.val = trunc q G.val := by
  have hh : ∀ n : Nat, n<q → coeff n F.val = coeff n G.val := by
    intro n hnq
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff,F.property,G.property]
      | succ n =>
        have hc : coeff (n+1) (EneDescent.logD F * F.val) =
            coeff (n+1) (EneDescent.logD G * G.val) := by
          simp only [coeff_mul]
          apply Finset.sum_congr rfl
          intro ij hij
          have e := Finset.mem_antidiagonal.mp hij
          by_cases hi : ij.1 = 0
          · simp [hi, coeff_zero_eq_constantCoeff,EneDescent.logD_const]
          · have h₁ := h ij.1 (Nat.pos_of_ne_zero hi) (by omega)
            have h₂ := ih ij.2 (by omega) (by omega)
            exact congrArg₂ (· * ·) h₁ h₂
        rw [coeff_logD_mul_succ,coeff_logD_mul_succ,neg_inj] at hc
        exact scalar_cancel scalar (Nat.succ_pos _) hnq hc
  ext n
  by_cases hn : n < q <;> simp [coeff_trunc,hn,hh n]
end
theorem jet_pref (F G : EneDescent.W A) (h : trunc q F.val = trunc q G.val)
    (n : Nat) (hnq : n<q) : EnePair.Pref n F.val G.val := by
  intro k hk
  have he := congrArg (fun p : Polynomial A => p.coeff k) h
  simpa only [coeff_trunc, if_pos (by omega : k<q)] using he
theorem jet_ghost (F G : EneDescent.W A) (h : trunc q F.val = trunc q G.val)
    (n : Nat) (hnq : n<q) : EneDescent.ghost n F = EneDescent.ghost n G :=
  EnePair.ghost_pref (jet_pref F G h n hnq) F.property G.property
theorem ghost_one_coeff (F : EneDescent.W A) : EneDescent.ghost 1 F = -coeff 1 F.val := by
  have h := coeff_logD_mul_succ F 0
  rw [coeff_mul] at h
  rw [show Finset.antidiagonal 1 = {(0,1),(1,0)} by decide] at h
  simp [coeff_zero_eq_constantCoeff,EneDescent.logD_const,F.property] at h
  exact h
def expJet (x : A) : PowerSeries A :=
  ∑ d ∈ Finset.range q, (-(C x*X))^d * C (scalar ((d.factorial:ZMod q)⁻¹))
theorem coeff_expJet (x : A) (n : Nat) (hnq : n<q) :
    coeff n (expJet scalar x) = (-x)^n * scalar ((n.factorial:ZMod q)⁻¹) := by
  unfold expJet
  rw [map_sum]
  have hterm (d : Nat) : coeff n ((-(C x*X))^d * C (scalar ((d.factorial:ZMod q)⁻¹))) =
      if n=d then ((-x)^d * scalar ((d.factorial:ZMod q)⁻¹)) else 0 := by
    rw [← neg_mul,← map_neg,mul_pow,← map_pow,coeff_mul_C,coeff_C_mul_X_pow]
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_eq_single n]
  · simp
  · intro d hd hdn; simp [Ne.symm hdn]
  · intro h; exact (h (Finset.mem_range.mpr hnq)).elim
theorem expJet_const (x : A) : constantCoeff (expJet scalar x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_expJet scalar x 0 (Fact.out : Nat.Prime q).pos]
  simp
def expW (x : A) : EneDescent.W A := ⟨expJet scalar x, expJet_const scalar x⟩
theorem expJet_rescale (x : A) (E : PowerSeries A)
    (h : ∀ n<q, coeff n E = (-1:A)^n * scalar ((n.factorial:ZMod q)⁻¹)) :
    trunc q (rescale x E) = trunc q (expJet scalar x) := by
  ext n
  by_cases hn : n<q
  · rw [coeff_trunc,coeff_trunc,if_pos hn,if_pos hn,coeff_rescale,h n hn,coeff_expJet scalar x n hn]
    rw [← mul_assoc, ← mul_pow, mul_neg_one]
  · simp [coeff_trunc,hn]
theorem inv_factorial_step (n : Nat) (hn : n+1 < q) :
    (((n+1).factorial:ZMod q)⁻¹) * (n+1:Nat) = ((n.factorial:ZMod q)⁻¹) := by
  have hne : ((n+1:Nat):ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => (not_le_of_gt hn) (Nat.le_of_dvd (Nat.succ_pos _) hd)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hne,mul_one]
theorem expJet_differential (x : A) :
    EnePair.Pref (q-1) (-X * derivative (expJet scalar x))
      ((C x*X)*expJet scalar x) := by
  intro n hn
  cases n with
  | zero => simp [mul_assoc, mul_comm (X:PowerSeries A)]
  | succ n =>
    have hqpos := (Fact.out : Nat.Prime q).pos
    have hq : n+1 < q := by omega
    rw [neg_mul,map_neg,coeff_succ_X_mul,coeff_derivative]
    rw [mul_comm (C x) X, mul_assoc,coeff_succ_X_mul,coeff_C_mul]
    rw [coeff_expJet scalar x (n+1) hq, coeff_expJet scalar x n (by omega)]
    have he := congrArg scalar (inv_factorial_step (q:=q) n hq)
    simp only [map_mul,map_add,map_one,map_natCast,Nat.cast_add,Nat.cast_one] at he
    rw [mul_assoc,he,pow_succ]
    ring
theorem expJet_ghost (x : A) (n : Nat) (hn : 0<n) (hnq : n<q) :
    EneDescent.ghost n (expW scalar x) = if n=1 then x else 0 := by
  have h := EnePair.pref_mul (expJet_differential scalar x)
    (EnePair.pref_refl (q-1) (invOfUnit (expJet scalar x) 1))
  have hi := mul_invOfUnit (expJet scalar x) 1 (by simpa using expJet_const scalar x)
  rw [mul_assoc (C x*X),hi,mul_one] at h
  have he := h n (by omega)
  change EneDescent.ghost n (expW scalar x) = coeff n (C x*X) at he
  rw [he,coeff_C_mul,coeff_X]
  split_ifs <;> simp
end
end PFTJet

noncomputable section
open PowerSeries
namespace PFTAlgebra
universe u v
abbrev W (R : Type u) [CommRing R] := EneDescent.W R
def eneRing (R : Type u) [CommRing R] : CommRing (W R) :=
  Classical.choose ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)
variable {R : Type u} [CommRing R]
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
theorem chosen_one :
    letI := eneRing R
    (1 : W R).val = 1-X :=
  (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).2.1
theorem chosen_zero :
    letI := eneRing R
    (0 : W R).val = 1 :=
  (Classical.choose_spec ((Classical.choose_spec EneRingOverArbitraryBase.{u}) R)).1

abbrev ghost (n : Nat) (F : PowerSeries R) := EnePair.ghost n F
theorem ghost_star (n : Nat) (hn : 0<n) (F G : W R) :
    letI := eneRing R
    ghost n (F*G).val = ghost n F.val * ghost n G.val := by
  letI := eneRing R
  rw [chosen_mul F G]
  exact EneMain.pg R n hn F G

theorem ghost_star_one (n : Nat) (hn : 0<n) :
    letI := eneRing R
    ghost n (1 : W R).val = 1 := by
  letI := eneRing R
  rw [chosen_one]
  exact EneDescent.ghost_one n hn

theorem ghost_star_zero (n : Nat) :
    letI := eneRing R
    ghost n (0 : W R).val = 0 := by
  letI := eneRing R
  rw [chosen_zero]
  exact EnePair.ghost_one n

theorem ghost_star_pow (n : Nat) (hn : 0<n) (F : W R) (k : Nat) :
    letI := eneRing R
    ghost n (F^k).val = (ghost n F.val)^k := by
  letI := eneRing R
  induction k with
  | zero => simpa only [pow_zero] using ghost_star_one (R:=R) n hn
  | succ k ih => rw [pow_succ,ghost_star n hn,ih,pow_succ]

def teich (x : R) : W R := ⟨1-C x * X,by simp⟩
def psi (E : W R) (x : R) : W R :=
  letI := eneRing R
  E * teich x
theorem ghost_teich (n : Nat) (hn : 0<n) (x : R) :
    ghost n (teich x).val = x^n := by
  have h := EnePair.ghost_elem_pos (R:=R) 1 n (by decide) hn x
  simpa [teich,EnePair.elem] using h

theorem ghost_psi (q : Nat) (E : W R)
    (hE : ∀ n : Nat, 0<n → n<q → ghost n E.val = if n=1 then 1 else 0)
    (n : Nat) (hn : 0<n) (hq : n<q) (x : R) :
    ghost n (psi E x).val = if n=1 then x else 0 := by
  unfold psi
  rw [ghost_star n hn,hE n hn hq,ghost_teich n hn]
  split <;> simp_all

theorem ghost_psi_add (q : Nat) (E : W R)
    (hE : ∀ n : Nat, 0<n → n<q → ghost n E.val = if n=1 then 1 else 0)
    (n : Nat) (hn : 0<n) (hq : n<q) (x y : R) :
    ghost n (psi E (x+y)).val = ghost n ((psi E x).val*(psi E y).val) := by
  have h : ghost n ((psi E x).val*(psi E y).val) = ghost n (psi E x).val + ghost n (psi E y).val :=
    EnePair.ghost_mul n _ _ (psi E x).property (psi E y).property
  rw [h]
  simp only [ghost_psi q E hE n hn hq]
  split <;> simp_all

theorem ghost_psi_mul (q : Nat) (E : W R)
    (hE : ∀ n : Nat, 0<n → n<q → ghost n E.val = if n=1 then 1 else 0)
    (n : Nat) (hn : 0<n) (hq : n<q) (x y : R) :
    letI := eneRing R
    ghost n (psi E (x*y)).val = ghost n (psi E x*psi E y).val := by
  letI := eneRing R
  rw [ghost_star n hn]
  simp only [ghost_psi q E hE n hn hq]
  split <;> simp_all

theorem ghost_psi_pow (q : Nat) (E : W R)
    (hE : ∀ n : Nat, 0<n → n<q → ghost n E.val = if n=1 then 1 else 0)
    (n : Nat) (hn : 0<n) (hq : n<q) (x : R) (k : Nat) (hk : 0<k) :
    letI := eneRing R
    ghost n ((psi E x)^k).val = ghost n (psi E (x^k)).val := by
  letI := eneRing R
  rw [ghost_star_pow n hn,ghost_psi q E hE n hn hq,ghost_psi q E hE n hn hq]
  split <;> simp_all [Nat.ne_of_gt hk]


variable {S : Type v} [CommRing S]
theorem map_der (f : R →+* S) (F : PowerSeries R) :
    map f (derivative F) = derivative (map f F) := by
  ext n
  simp only [coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]

theorem map_inv_unit (f : R →+* S) (F : PowerSeries R) (hF : constantCoeff F=1) :
    map f (invOfUnit F 1) = invOfUnit (map f F) 1 := by
  have hh : map f (invOfUnit F 1) * map f F = 1 := by
    rw [← map_mul, invOfUnit_mul _ _ (by simpa using hF),map_one]
  have hc : constantCoeff (map f F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hF,map_one]
  calc
    map f (invOfUnit F 1) =
      (map f (invOfUnit F 1) * map f F) * invOfUnit (map f F) 1 := by
      rw [mul_assoc,mul_invOfUnit _ _ (by simpa using hc),mul_one]
    _ = _ := by rw [hh,one_mul]

theorem ghost_map (f : R →+* S) (F : PowerSeries R) (hF : constantCoeff F=1) (n : Nat) :
    ghost n (map f F) = f (ghost n F) := by
  unfold ghost EnePair.ghost EnePair.ghostSeries
  rw [← coeff_map]
  simp only [map_mul,map_neg,map_X,map_der,map_inv_unit f F hF]

section Genuine
variable (q : Nat) [Fact q.Prime] {I : Type*} {σ : Type*}
def signalsPS (reduced : PowerSeries (ZMod q)) (x : I → ZMod q) :
    PowerSeries (I → ZMod q) :=
  PowerSeries.mk (fun n i => coeff n (reduced ^ (x i).val))

theorem signals_eval (reduced : PowerSeries (ZMod q)) (x : I → ZMod q) (i : I) :
    PowerSeries.map (Pi.evalRingHom (fun _ : I => ZMod q) i) (signalsPS q reduced x) =
      reduced ^ (x i).val := by
  ext n
  simp [signalsPS,coeff_map,Pi.evalRingHom]
  rfl

theorem signals_const (reduced : PowerSeries (ZMod q)) (h : constantCoeff reduced=1) (x : I → ZMod q) :
    constantCoeff (signalsPS q reduced x)=1 := by
  funext i
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [signalsPS,coeff_zero_eq_constantCoeff_apply,h]

def phiOne (reduced : PowerSeries (ZMod q)) (x : I → ZMod q) : PowerSeries (MvPolynomial σ (I → ZMod q)) :=
  PowerSeries.mk (fun n => MvPolynomial.C (fun i => coeff n (reduced ^ (x i).val)))

theorem phi_eq (reduced : PowerSeries (ZMod q)) (x : I → ZMod q) :
    phiOne (σ:=σ) q reduced x =
      PowerSeries.map MvPolynomial.C (signalsPS q reduced x) := by
  ext n
  simp [phiOne,signalsPS,coeff_map]

theorem phi_const (reduced : PowerSeries (ZMod q)) (h : constantCoeff reduced=1) (x : I → ZMod q) :
    constantCoeff (phiOne (σ:=σ) q reduced x)=1 := by
  rw [phi_eq,← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,signals_const q reduced h x,map_one]

theorem signals_ghost (reduced : PowerSeries (ZMod q)) (h : constantCoeff reduced=1) (x : I → ZMod q)
    (hG : ∀ n : Nat, 0<n → n<q → ghost n reduced = if n=1 then 1 else 0)
    (n : Nat) (hn : 0<n) (hq : n<q) :
    ghost n (signalsPS q reduced x) = if n=1 then x else 0 := by
  funext i
  have he := (ghost_map (Pi.evalRingHom (fun _ : I => ZMod q) i) (signalsPS q reduced x)
    (signals_const q reduced h x) n).symm
  change ghost n (signalsPS q reduced x) i = _ at he
  rw [he,signals_eval]
  have hh := EnePair.ghost_pow n reduced h (x i).val
  change ghost n (reduced ^ (x i).val) = ((x i).val : ZMod q) * ghost n reduced at hh
  rw [hh,hG n hn hq,ZMod.natCast_zmod_val]
  split <;> simp_all

theorem phi_ghost (reduced : PowerSeries (ZMod q)) (h : constantCoeff reduced=1) (x : I → ZMod q)
    (hG : ∀ n : Nat, 0<n → n<q → ghost n reduced = if n=1 then 1 else 0)
    (n : Nat) (hn : 0<n) (hq : n<q) :
    ghost n (phiOne (σ:=σ) q reduced x) = if n=1 then MvPolynomial.C x else 0 := by
  rw [phi_eq,ghost_map _ _ (signals_const q reduced h x), signals_ghost q reduced h x hG n hn hq]
  split <;> simp_all

def scalar : ZMod q →+* MvPolynomial σ (I → ZMod q) :=
  MvPolynomial.C.comp (Pi.constRingHom I (ZMod q))

theorem scalar_ghost (reduced : PowerSeries (ZMod q)) (h : constantCoeff reduced=1)
    (hG : ∀ n : Nat, 0<n → n<q → ghost n reduced = if n=1 then 1 else 0)
    (n : Nat) (hn : 0<n) (hq : n<q) :
    ghost n (PowerSeries.mk (fun k => scalar (I:=I) (σ:=σ) q (coeff k reduced))) =
      if n=1 then 1 else 0 := by
  have he : PowerSeries.mk (fun k => scalar (I:=I) (σ:=σ) q (coeff k reduced)) =
      PowerSeries.map (scalar (I:=I) (σ:=σ) q) reduced := by
    ext k
    simp [coeff_map]
  rw [he,ghost_map _ _ h,hG n hn hq]
  split <;> simp_all
end Genuine

end PFTAlgebra
namespace PFTFrob
open PowerSeries
variable (q : Nat) [Fact q.Prime] {I σ : Type*}
abbrev A := MvPolynomial σ (I → ZMod q)
abbrev W := {F : PowerSeries (A q (I:=I) (σ:=σ)) // constantCoeff F = 1}

lemma charA [Nonempty I] : CharP (A q (I:=I) (σ:=σ)) q := by
  have h : (q : A q (I:=I) (σ:=σ)) = 0 := by
    rw [← map_natCast (MvPolynomial.C : (I → ZMod q) →+* A q)]
    have hz : (q : I → ZMod q) = 0 := by funext i; simp
    rw [hz, map_zero]
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : q.Prime)).2 h

lemma frob_add (j : Nat) (x y : A q (I:=I) (σ:=σ)) :
    (x+y)^(q^j) = x^(q^j)+y^(q^j) := by
  classical
  by_cases h : Nonempty I
  · letI := h
    letI := charA (I:=I) (σ:=σ) q
    exact add_pow_char_pow x y q j
  · letI : IsEmpty I := not_nonempty_iff.mp h
    letI : Subsingleton (I → ZMod q) := ⟨fun f g => funext fun i => isEmptyElim i⟩
    exact Subsingleton.elim _ _

lemma frob_genuine (j : Nat) (x : I → ZMod q) :
    (MvPolynomial.C x : A q (I:=I) (σ:=σ))^(q^j) = MvPolynomial.C x := by
  rw [← map_pow]
  congr 1
  funext i
  exact ZMod.pow_card_pow (x i)

lemma X_nonfixed [Nonempty I] (s : σ) :
    (MvPolynomial.X s : A q (I:=I) (σ:=σ))^q ≠ MvPolynomial.X s := by
  classical
  intro h
  have hcoeff := congrArg (fun f : A q (I:=I) (σ:=σ) => AddMonoidAlgebra.coeff f (Finsupp.single s 1)) h
  rw [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_same] at hcoeff
  have hne : Finsupp.single s (1:Nat) ≠ Finsupp.single s q := by
    intro he
    have hx := congrArg (fun f : σ →₀ Nat => f s) he
    simp at hx
    exact (Fact.out : q.Prime).ne_one hx.symm
  rw [if_neg hne] at hcoeff
  exact zero_ne_one hcoeff

lemma neg_X_nonfixed [Nonempty I] (s : σ) :
    (-(MvPolynomial.X s : A q (I:=I) (σ:=σ)))^q ≠ -MvPolynomial.X s := by
  intro h
  have he := frob_add (I:=I) q 1 (MvPolynomial.X s : A q) (-MvPolynomial.X s)
  rw [pow_one, add_neg_cancel, zero_pow (Fact.out : q.Prime).ne_zero, h] at he
  apply X_nonfixed (I:=I) q s
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using he.symm)

lemma trunc_mul_congr {R : Type*} [CommRing R] (n : Nat)
    {f f' g g' : PowerSeries R} (hf : trunc n f = trunc n f')
    (hg : trunc n g = trunc n g') :
    trunc n (f*g) = trunc n (f'*g') := by
  rw [← trunc_trunc_mul_trunc f g, ← trunc_trunc_mul_trunc f' g', hf, hg]

lemma jet_inj (psi : A q (I:=I) (σ:=σ) → W q)
    (hcoeff : ∀ x, -coeff 1 (psi x).val = x) :
    Function.Injective (fun x => trunc q (psi x).val) := by
  intro x y h
  have hc := congrArg (fun p : Polynomial (A q) => p.coeff 1) h
  rw [coeff_trunc, coeff_trunc, if_pos (Fact.out : q.Prime).one_lt,
    if_pos (Fact.out : q.Prime).one_lt] at hc
  rw [← hcoeff x, ← hcoeff y, hc]

lemma finish [CommRing (W q (I:=I) (σ:=σ))] (psi : A q (I:=I) (σ:=σ) → W q)
    (hp : ∀ (h : Nat), 0 < h → ∀ x, trunc q ((psi x)^h).val = trunc q (psi (x^h)).val)
    (ha : ∀ x y, trunc q (psi (x+y)).val = trunc q ((psi x).val*(psi y).val))
    (hc : ∀ x, -coeff 1 (psi x).val = x) :
    let frobenius (j : Nat) (x : A q) := ((psi x)^(q^j)).val
    (∀ j : Nat,
      (∀ x : A q, trunc q (frobenius j x) = trunc q (psi (x^(q^j))).val) ∧
      (∀ x y : A q, trunc q (frobenius j (x+y)) = trunc q (frobenius j x * frobenius j y)) ∧
      (∀ x : I → ZMod q, trunc q (frobenius j (MvPolynomial.C x)) = trunc q (psi (MvPolynomial.C x)).val) ∧
      (∀ (x : I → ZMod q) (u : A q), trunc q (frobenius j (u + (MvPolynomial.C x-u))) =
        trunc q (psi (MvPolynomial.C x)).val)) ∧
    (Nonempty I → Nonempty σ → ∃ (j : Nat) (x : I → ZMod q) (s : σ),
      let u : A q := MvPolynomial.X s
      0 < j ∧ trunc q (frobenius j u) ≠ trunc q (psi u).val ∧
      trunc q (frobenius j (MvPolynomial.C x-u)) ≠ trunc q (psi (MvPolynomial.C x-u)).val) := by
  dsimp only
  have hjet := jet_inj q psi hc
  have hp' (j : Nat) (x : A q) := hp (q^j) (pow_pos (Fact.out : q.Prime).pos _) x
  constructor
  · intro j
    refine ⟨hp' j, ?_, ?_, ?_⟩
    · intro x y
      rw [hp' j, frob_add q j, ha]
      exact trunc_mul_congr q (hp' j x).symm (hp' j y).symm
    · intro x
      rw [hp' j, frob_genuine q j]
    · intro x u
      rw [show u + (MvPolynomial.C x-u) = MvPolynomial.C x by abel, hp' j, frob_genuine q j]
  · intro hI hσ
    letI := hI
    obtain ⟨s⟩ := hσ
    refine ⟨1, 0, s, Nat.zero_lt_succ 0, ?_, ?_⟩
    · intro h
      apply X_nonfixed (I:=I) q s
      rw [hp' 1, pow_one] at h
      exact hjet h
    · intro h
      apply neg_X_nonfixed (I:=I) q s
      rw [hp' 1, pow_one, map_zero, zero_sub] at h
      exact hjet h

end PFTFrob

theorem PolynomialFirstTruncationAndFrobenius : (
∀ (q : _root_.Nat) (hq : _root_.Nat.Prime q)
    (I J : Type*) [_root_.Fintype I] [_root_.Fintype J]
    (dims : J → _root_.Nat) (labels : (j : J) → I → _root_.Fin (dims j))
    (T : I × ((j : J) → _root_.Fin (dims j)) → _root_.ZMod q),
  letI : _root_.Fact (_root_.Nat.Prime q) := ⟨hq⟩
  letI := _root_.Classical.propDecidable
  (∀ (i : I) (b : (j : J) → _root_.Fin (dims j)),
    T (i, b) = if ∀ j : J, b j = labels j i then 1 else 0) →
  ∀ (σ : Type*),
    let Signals := I → _root_.ZMod q
    let A := _root_.MvPolynomial σ Signals
    let genuine : Signals →+* A := _root_.MvPolynomial.C
    let scalar (a : _root_.ZMod q) : A := genuine (fun _ => a)
    let W := {F : _root_.PowerSeries A // _root_.PowerSeries.constantCoeff F = 1}
    letI : _root_.CommRing W :=
      _root_.Classical.choose ((_root_.Classical.choose_spec _root_.EneRingOverArbitraryBase) A)
    let logarithm : _root_.PowerSeries _root_.Rat :=
      _root_.PowerSeries.mk (fun n =>
        if 0 < n ∧ ∃ a : _root_.Nat, n = q ^ a then -(1 / (n : _root_.Rat)) else 0)
    let artinHasse : _root_.PowerSeries _root_.Rat :=
      _root_.PowerSeries.subst (S := _root_.Rat) logarithm (_root_.PowerSeries.exp _root_.Rat)
    let reduced : _root_.PowerSeries (_root_.ZMod q) :=
      _root_.PowerSeries.mk (fun n =>
        let c := _root_.PowerSeries.coeff n artinHasse
        (_root_.Rat.num c : _root_.ZMod q) / (_root_.Rat.den c : _root_.ZMod q))
    let E : W :=
      ⟨_root_.PowerSeries.mk (fun n => scalar (_root_.PowerSeries.coeff n reduced)), by
        have hlog : _root_.PowerSeries.constantCoeff logarithm = 0 := by
          simp [logarithm]
        have hart : _root_.PowerSeries.constantCoeff artinHasse = 1 := by
          change _root_.MvPowerSeries.constantCoeff artinHasse = 1
          simpa [artinHasse, _root_.PowerSeries.constantCoeff_exp] using
            (_root_.PowerSeries.constantCoeff_subst_of_constantCoeff_zero hlog
              (_root_.PowerSeries.exp _root_.Rat))
        simp [reduced, _root_.PowerSeries.coeff_zero_eq_constantCoeff, hart, scalar]
        exact _root_.map_one genuine⟩
    let teich (x : A) : W :=
      ⟨1 - _root_.PowerSeries.C x * _root_.PowerSeries.X, by simp⟩
    let psi (x : A) : W := E * teich x
    let jet (F : _root_.PowerSeries A) : _root_.Polynomial A := _root_.PowerSeries.trunc q F
    let exponentialJet (x : A) : _root_.PowerSeries A :=
      _root_.Finset.sum (_root_.Finset.range q) (fun d =>
        (-(_root_.PowerSeries.C x * _root_.PowerSeries.X)) ^ d *
          _root_.PowerSeries.C (scalar ((_root_.Nat.factorial d : _root_.ZMod q)⁻¹)))
    let phiOne (x : Signals) : _root_.PowerSeries A :=
      _root_.PowerSeries.mk (fun n => genuine (fun i =>
        _root_.PowerSeries.coeff n (reduced ^ (_root_.ZMod.val (x i)))))
    let frobenius (j : _root_.Nat) (x : A) : _root_.PowerSeries A :=
      (psi x ^ (q ^ j)).val
    (∀ x : A,
      jet (psi x).val = jet (_root_.PowerSeries.rescale x E.val) ∧
      jet (psi x).val = jet (exponentialJet x) ∧
      -_root_.PowerSeries.coeff 1 (psi x).val = x) ∧
    (∀ x y : A,
      jet (psi (x + y)).val = jet ((psi x).val * (psi y).val) ∧
      jet (psi (x * y)).val = jet (psi x * psi y).val) ∧
    (∀ x : Signals, jet (psi (genuine x)).val = jet (phiOne x)) ∧
    (∀ j : _root_.Nat,
      (∀ x : A, jet (frobenius j x) = jet (psi (x ^ (q ^ j))).val) ∧
      (∀ x y : A,
        jet (frobenius j (x + y)) = jet (frobenius j x * frobenius j y)) ∧
      (∀ x : Signals, jet (frobenius j (genuine x)) = jet (psi (genuine x)).val) ∧
      (∀ (x : Signals) (u : A),
        jet (frobenius j (u + (genuine x - u))) = jet (psi (genuine x)).val)) ∧
    (_root_.Nonempty I → _root_.Nonempty σ →
      ∃ (j : _root_.Nat) (x : Signals) (s : σ),
        let u : A := _root_.MvPolynomial.X s
        0 < j ∧
        jet (frobenius j u) ≠ jet (psi u).val ∧
        jet (frobenius j (genuine x - u)) ≠ jet (psi (genuine x - u)).val)
) :=
(by
  classical
  intro q hq I J iI iJ dims labels T hT σ
  letI : Fact q.Prime := ⟨hq⟩
  let A := MvPolynomial σ (I → ZMod q)
  let scalar := PFTAlgebra.scalar (I:=I) (σ:=σ) q
  let red := PFTRational.reduced q
  let hred := PFTRational.reduced_const q hq
  let redW : EneDescent.W (ZMod q) := ⟨red,hred⟩
  have hredJet : PowerSeries.trunc q red =
      PowerSeries.trunc q (PFTJet.expJet (RingHom.id (ZMod q)) 1) := by
    ext n
    by_cases hn : n<q
    · rw [PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,if_pos hn,if_pos hn,PFTRational.reduced_low q hq n hn,
          PFTJet.coeff_expJet (RingHom.id (ZMod q)) 1 n hn]
      rfl
    · simp [PowerSeries.coeff_trunc, hn]
  have hG (n : Nat) (hn : 0<n) (hnq : n<q) :
      EnePair.ghost n red = if n=1 then 1 else 0 :=
    (PFTJet.jet_ghost redW (PFTJet.expW (RingHom.id (ZMod q)) 1) hredJet n hnq).trans
      (PFTJet.expJet_ghost (RingHom.id (ZMod q)) 1 n hn hnq)
  let E : EneDescent.W A := ⟨PowerSeries.mk (fun n => scalar (PowerSeries.coeff n red)), by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,PowerSeries.coeff_zero_eq_constantCoeff_apply,hred,map_one]⟩
  let psi := PFTAlgebra.psi E
  have hE (n : Nat) (hn : 0<n) (hnq : n<q) :
      EnePair.ghost n E.val = if n=1 then 1 else 0 :=
    PFTAlgebra.scalar_ghost q red hred hG n hn hnq
  have hEcoeff (n : Nat) (hnq : n<q) :
      PowerSeries.coeff n E.val = (-1:A)^n * scalar ((n.factorial:ZMod q)⁻¹) := by
    change PowerSeries.coeff n (PowerSeries.mk (fun k => scalar (PowerSeries.coeff k red))) = _
    rw [PowerSeries.coeff_mk,PFTRational.reduced_low q hq n hnq,map_mul,map_pow,map_neg,map_one]
  have hExp (x : A) :
      PowerSeries.trunc q (psi x).val = PowerSeries.trunc q (PFTJet.expJet scalar x) :=
    PFTJet.jet_inj scalar (psi x) (PFTJet.expW scalar x)
      (fun n hn hnq => (PFTAlgebra.ghost_psi q E hE n hn hnq x).trans
        (PFTJet.expJet_ghost scalar x n hn hnq).symm)
  have hc (x : A) : -PowerSeries.coeff 1 (psi x).val = x := by
    rw [← PFTJet.ghost_one_coeff]
    change EnePair.ghost 1 (psi x).val = x
    have h := PFTAlgebra.ghost_psi q E hE 1 (by omega) hq.one_lt x
    rw [if_pos rfl] at h
    exact h
  have hAdd (x y : A) :
      PowerSeries.trunc q (psi (x+y)).val = PowerSeries.trunc q ((psi x).val * (psi y).val) :=
    PFTJet.jet_inj scalar (psi (x+y)) (EneDescent.add (psi x) (psi y))
      (fun n hn hnq => PFTAlgebra.ghost_psi_add q E hE n hn hnq x y)
  letI := PFTAlgebra.eneRing A
  have hMul (x y : A) :
      PowerSeries.trunc q (psi (x*y)).val = PowerSeries.trunc q (psi x * psi y).val :=
    PFTJet.jet_inj scalar (psi (x*y)) (psi x * psi y)
      (fun n hn hnq => PFTAlgebra.ghost_psi_mul q E hE n hn hnq x y)
  have hPow (h : Nat) (hh : 0<h) (x : A) :
      PowerSeries.trunc q ((psi x)^h).val = PowerSeries.trunc q (psi (x^h)).val :=
    PFTJet.jet_inj scalar ((psi x)^h) (psi (x^h))
      (fun n hn hnq => PFTAlgebra.ghost_psi_pow q E hE n hn hnq x h hh)
  intro Sig0 A0 genuine0 scalar0 W0 logarithm0 art0 reduced0 E0 teich0 psi0 jet0 exp0 phi0 frob0
  have hlog : logarithm0 = PFTRational.logSeries q := by
    ext n
    simp only [logarithm0, PFTRational.logSeries, PowerSeries.coeff_mk]
    by_cases h : 0<n ∧ ∃ a : Nat, n=q^a <;> simp [h]
  have hred0 : reduced0 = red := by
    change PowerSeries.mk (fun n => let c := PowerSeries.coeff n art0; (c.num:ZMod q)/(c.den:ZMod q)) = _
    have hart0 : art0 = PFTRational.art q := by change PowerSeries.subst logarithm0 _ = _; rw [hlog]; rfl
    rw [hart0]; rfl
  have hE0 : E0 = E := by
    apply Subtype.ext
    change PowerSeries.mk (fun n => scalar0 (PowerSeries.coeff n reduced0)) =
      PowerSeries.mk (fun n => scalar (PowerSeries.coeff n red))
    rw [hred0]
    rfl
  letI : CommRing W0 := PFTAlgebra.eneRing A
  letI : CommRing (PFTFrob.W q (I:=I) (σ:=σ)) := PFTAlgebra.eneRing A
  have hpsi0 : psi0 = psi := by
    funext x
    change (show EneDescent.W A from E0) * PFTAlgebra.teich (show A from x) = E * PFTAlgebra.teich x
    rw [hE0]
  have hexp0 : exp0 = PFTJet.expJet scalar := rfl
  have hphi0 : phi0 = PFTAlgebra.phiOne q red := by
    funext x
    change PowerSeries.mk (fun n => genuine0 (fun i => PowerSeries.coeff n (reduced0 ^ (x i).val))) = _
    rw [hred0]
    rfl
  have hfrob0 : frob0 = fun j x => ((psi x)^(q^j)).val := by
    funext j x
    change ((show EneDescent.W A from psi0 x)^(q^j)).val = _
    rw [hpsi0]
  rw [hfrob0,hpsi0,hE0,hexp0,hphi0]
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact ⟨(hExp x).trans (PFTJet.expJet_rescale scalar x E.val hEcoeff).symm,hExp x,hc x⟩
  · intro x y; exact ⟨hAdd x y,hMul x y⟩
  · intro x
    exact PFTJet.jet_inj scalar (psi (MvPolynomial.C x))
      ⟨PFTAlgebra.phiOne q red x,PFTAlgebra.phi_const q red hred x⟩
      (fun n hn hnq => (PFTAlgebra.ghost_psi q E hE n hn hnq (MvPolynomial.C x)).trans
        (PFTAlgebra.phi_ghost q red hred x hG n hn hnq).symm)
  · exact PFTFrob.finish (I:=I) (σ:=σ) q psi hPow hAdd hc)
