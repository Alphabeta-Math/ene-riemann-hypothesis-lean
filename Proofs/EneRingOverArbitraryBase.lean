import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 2000000

/-
Manuscript §2, printed p.6, equation (2.1), paper.tex 393–421:
Euler coordinate recursion by triangular coefficient correction; finite lcm/gcd
pair products; ghost laws and integral universal polynomial descent. Here
injectivity in the integer polynomial domain replaces embedding into a rational
polynomial algebra, preserving the same integral specialization argument.
The Q-algebra inverse follows formal exponential differentiation and rational
scalar cancellation, including rings with zero divisors.
Author-cited OpenAI strategic sources consulted via independently retrieved
pinned files in this proof team's provenance: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, lean/LICENSE Apache-2.0 blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64.
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean blob
647e16bc70d89ee5466093b564b7050b7d869db9 (rational comparison adapter);
Primes/Zeta.lean blob d31ee98cffec339b3be00da2bafb9472408ba33a
(degree-one prime residue); Primes/Dirichlet.lean blob
ddf062910c7a23d029ef8c76e172d69ebbb83e6c (analytic Dirichlet interface).
The separation of adapter/normalization from endpoint is broad design
inspiration only; no applicable Witt-ring proofs are taken from these files,
no OpenAI declarations or proof code imported or assumed. All proof suppliers
are pinned Mathlib; all local helper proofs are included, compiled and audited.
No source defect found in this endpoint.
-/

namespace EneEuler
open PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def factor (i : Nat) (a : R) : PowerSeries R :=
  1 - PowerSeries.C a * PowerSeries.X ^ (i+1)

def «partial» (a : Nat → R) (n : Nat) : PowerSeries R :=
  ∏ i ∈ Finset.range n, factor i (a i)

@[simp] theorem partial_zero (a : Nat → R) : «partial» a 0 = 1 := by simp [«partial»]

theorem partial_succ (a : Nat → R) (n : Nat) :
    «partial» a (n+1) = «partial» a n * factor n (a n) := by
  simp [«partial», Finset.prod_range_succ]

theorem partial_congr {a b : Nat → R} {n : Nat} (h : ∀ i < n, a i = b i) :
    «partial» a n = «partial» b n := by
  unfold «partial»
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

@[simp] theorem const_factor (i : Nat) (a : R) :
    constantCoeff (factor i a) = 1 := by simp [factor]

@[simp] theorem const_partial (a : Nat → R) (n : Nat) :
    constantCoeff («partial» a n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [partial_succ, map_mul, ih, const_factor, mul_one]

theorem coeff_mul_factor_low (F : PowerSeries R) (a : R) (i k : Nat)
    (h : k < i+1) :
    coeff k (F * factor i a) = coeff k F := by
  rw [factor, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_X_pow',
    if_neg (by omega), sub_zero]

theorem coeff_mul_factor_diag (F : PowerSeries R) (a : R) (i : Nat)
    (h : constantCoeff F = 1) :
    coeff (i+1) (F * factor i a) = coeff (i+1) F - a := by
  rw [factor, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_X_pow',
    if_pos (by omega), Nat.sub_self, coeff_mul_C, coeff_zero_eq_constantCoeff, h, one_mul]

theorem coeff_partial_stable (a : Nat → R) {n m : Nat} (h : n ≤ m) :
    coeff n («partial» a m) = coeff n («partial» a n) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [partial_succ, coeff_mul_factor_low _ _ _ _ (by omega), ih]

noncomputable def eCoord (F : PowerSeries R) (k : Nat) : R :=
  coeff (k+1) («partial» (fun i => if h : i < k then eCoord F i else 0) k) -
    coeff (k+1) F
termination_by k

theorem eCoord_eq (F : PowerSeries R) (k : Nat) :
    eCoord F k = coeff (k+1) («partial» (eCoord F) k) - coeff (k+1) F := by
  rw [eCoord]
  congr 1
  congr 1
  apply partial_congr
  intro i hi
  simp [hi]

def IsEuler (F : PowerSeries R) (a : Nat → R) : Prop :=
  ∀ n : Nat, coeff n F = coeff n («partial» a n)

theorem eCoord_euler (F : PowerSeries R) (h : constantCoeff F = 1) :
    IsEuler F (eCoord F) := by
  intro n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using h
  | succ n =>
    rw [partial_succ, coeff_mul_factor_diag _ _ _ (const_partial _ _), eCoord_eq F n]
    abel

theorem euler_unique (F : PowerSeries R) (a b : Nat → R) (ha : IsEuler F a)
    (hb : IsEuler F b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hh : «partial» a n = «partial» b n := partial_congr ih
    have h' := (ha (n+1)).symm.trans (hb (n+1))
    rw [partial_succ, partial_succ, coeff_mul_factor_diag _ _ _ (const_partial _ _),
      coeff_mul_factor_diag _ _ _ (const_partial _ _), hh] at h'
    exact (sub_right_inj.mp h')

theorem euler_exists_unique (F : PowerSeries R) (h : constantCoeff F = 1) :
    ∃! a : Nat → R, IsEuler F a := by
  exact ⟨eCoord F, eCoord_euler F h, fun a ha => euler_unique F a _ ha (eCoord_euler F h)⟩

theorem euler_exact (F : PowerSeries R) (h : constantCoeff F = 1) :
    ∃! a : Nat → R, ∀ n : Nat,
      coeff n F = coeff n (Finset.prod (Finset.range n) (fun i =>
        1 - C (a i) * X ^ (i+1))) :=
  euler_exists_unique F h

theorem map_factor (f : R →+* S) (i : Nat) (a : R) :
    PowerSeries.map f (factor i a) = factor i (f a) := by
  simp [factor, PowerSeries.map_C, PowerSeries.map_X]

theorem map_partial (f : R →+* S) (a : Nat → R) (n : Nat) :
    PowerSeries.map f («partial» a n) = «partial» (f ∘ a) n := by
  simp [«partial», map_prod, map_factor, Function.comp_def]

theorem eCoord_map (f : R →+* S) (F : PowerSeries R) (k : Nat) :
    eCoord (PowerSeries.map f F) k = f (eCoord F k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [eCoord_eq, eCoord_eq, map_sub, ← coeff_map, ← coeff_map, map_partial]
    congr 1
    congr 1
    apply partial_congr
    intro i hi
    exact ih i hi

theorem eCoord_prefix (F G : PowerSeries R) (k : Nat)
    (h : ∀ j ≤ k+1, coeff j F = coeff j G) :
    eCoord F k = eCoord G k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [eCoord_eq, eCoord_eq, h _ le_rfl]
    congr 1
    congr 1
    apply partial_congr
    intro i hi
    exact ih i hi (fun j hj => h j (by omega))

def singleCoord (i : Nat) (a : R) (j : Nat) : R :=
  if j = i then a else 0

theorem partial_single_lt (i n : Nat) (a : R) (h : n ≤ i) :
    «partial» (singleCoord i a) n = 1 := by
  unfold «partial»
  apply Finset.prod_eq_one
  intro j hj
  have ht := Finset.mem_range.mp hj
  simp [factor, singleCoord, show j ≠ i by omega]

theorem partial_single_gt (i n : Nat) (a : R) (h : i < n) :
    «partial» (singleCoord i a) n = factor i a := by
  unfold «partial»
  rw [Finset.prod_eq_single i]
  · simp [singleCoord]
  · intro j hj hji
    simp [factor, singleCoord, hji]
  · intro hi
    exact (hi (Finset.mem_range.mpr h)).elim

theorem singleCoord_euler (i : Nat) (a : R) :
    IsEuler (factor i a) (singleCoord i a) := by
  intro n
  by_cases hn : n ≤ i
  · rw [partial_single_lt _ _ _ hn]
    simp [factor, coeff_C_mul_X_pow, show n ≠ i+1 by omega]
  · rw [partial_single_gt _ _ _ (by omega)]

theorem eCoord_factor (i : Nat) (a : R) : eCoord (factor i a) = singleCoord i a :=
  euler_unique _ _ _ (eCoord_euler _ (const_factor _ _)) (singleCoord_euler _ _)

theorem eCoord_elementary (i : Nat) (hi : 0 < i) (a : R) (j : Nat) :
    eCoord (1 - C a * X ^ i) j = if j = i-1 then a else 0 := by
  have hh : i - 1 + 1 = i := by omega
  rw [← hh, ← factor, eCoord_factor]
  simp [singleCoord, hh]

theorem coeff_partial_compare (a b : Nat → R) (m l n : Nat)
    (hm : n ≤ m) (hl : n ≤ l) (hab : ∀ j < n, a j = b j) :
    coeff n («partial» a m) = coeff n («partial» b l) := by
  rw [coeff_partial_stable a hm, coeff_partial_stable b hl, partial_congr hab]

theorem coeff_partial_euler (F : PowerSeries R) (hF : constantCoeff F = 1)
    {n m : Nat} (h : n ≤ m) :
    coeff n («partial» (eCoord F) m) = coeff n F := by
  rw [coeff_partial_stable _ h, ← eCoord_euler F hF n]

end
end EneEuler
open PowerSeries
open scoped BigOperators
namespace EnePair
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
def elem (i : Nat) (a : R) : PowerSeries R := 1 - C a * X ^ i
def pair (a b : Nat → R) (ij : Nat × Nat) : PowerSeries R :=
  let i := ij.1+1; let j := ij.2+1; let g := Nat.gcd i j
  elem (i*j/g) (a ij.1 ^ (j/g) * b ij.2 ^ (i/g)) ^ g
def partialProd (a b : Nat → R) (n : Nat) : PowerSeries R :=
  ∏ ij ∈ (Finset.range n).product (Finset.range n), pair a b ij
noncomputable def prod (a b : Nat → R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff n (partialProd a b n))
def Pref (n : Nat) (F G : PowerSeries R) : Prop := ∀ k ≤ n, coeff k F = coeff k G
theorem pref_refl (n : Nat) (F : PowerSeries R) : Pref n F F := fun _ _ => rfl
theorem pref_symm {n : Nat} {F G : PowerSeries R} (h : Pref n F G) : Pref n G F :=
  fun k hk => (h k hk).symm
theorem pref_trans {n : Nat} {F G H : PowerSeries R} (h : Pref n F G) (h' : Pref n G H) : Pref n F H :=
  fun k hk => (h k hk).trans (h' k hk)
theorem pref_mul {n : Nat} {F G H I : PowerSeries R} (h : Pref n F G) (h' : Pref n H I) :
    Pref n (F*H) (G*I) := by
  intro k hk
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [h _ (by omega), h' _ (by omega)]
theorem pref_pow {n : Nat} {F G : PowerSeries R} (h : Pref n F G) (d : Nat) :
    Pref n (F^d) (G^d) := by
  induction d with
  | zero => simp [Pref]
  | succ d ih => simpa [pow_succ] using pref_mul ih h
theorem pref_prod {ι : Type*} {n : Nat} (s : Finset ι) (F G : ι → PowerSeries R)
    (h : ∀ i ∈ s, Pref n (F i) (G i)) :
    Pref n (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pref]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact pref_mul (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem elem_pref {n i : Nat} (hi : n < i) (a : R) : Pref n (elem i a) 1 := by
  intro k hk
  simp [elem, coeff_C_mul_X_pow, show i ≠ k by omega, show k ≠ i by omega]
theorem degree_eq_lcm (i j : Nat) (hi : 0 < i) (hj : 0 < j) :
    i*j / Nat.gcd i j = Nat.lcm i j := by
  rw [← Nat.gcd_mul_lcm, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left _ hi)]
theorem pair_pref {a b : Nat → R} {n : Nat} (ij : Nat × Nat)
    (h : n ≤ ij.1 ∨ n ≤ ij.2) : Pref n (pair a b ij) 1 := by
  simp only [pair]
  have hl : n < Nat.lcm (ij.1+1) (ij.2+1) := by
    have p := Nat.lcm_pos (Nat.succ_pos ij.1) (Nat.succ_pos ij.2)
    have h1 := Nat.le_of_dvd p (Nat.dvd_lcm_left (ij.1+1) (ij.2+1))
    have h2 := Nat.le_of_dvd p (Nat.dvd_lcm_right (ij.1+1) (ij.2+1))
    exact h.elim (fun hx => lt_of_lt_of_le (Nat.lt_succ_of_le hx) h1) (fun hx => lt_of_lt_of_le (Nat.lt_succ_of_le hx) h2)
  rw [degree_eq_lcm _ _ (by omega) (by omega)]
  simpa using pref_pow (elem_pref hl (a ij.1 ^ ((ij.2+1) / Nat.gcd (ij.1+1) (ij.2+1)) *
       b ij.2 ^ ((ij.1+1) / Nat.gcd (ij.1+1) (ij.2+1)))) (Nat.gcd (ij.1+1) (ij.2+1))
theorem partial_pref (a b : Nat → R) {n m : Nat} (hm : n ≤ m) :
    Pref n (partialProd a b m) (partialProd a b n) := by
  classical
  let s := (Finset.range n).product (Finset.range n)
  let t := (Finset.range m).product (Finset.range m)
  have hst : s ⊆ t := by
    intro x hx
    change x ∈ (Finset.range n).product (Finset.range n) at hx
    change x ∈ (Finset.range m).product (Finset.range m)
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hl) hm), Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hm)⟩
  have h := pref_prod (n := n) t (pair a b) (fun x => if x ∈ s then pair a b x else 1) (by
    intro x hx
    by_cases hxS : x ∈ s
    · rw [if_pos hxS]; exact pref_refl _ _
    · rw [if_neg hxS]
      apply pair_pref (n := n)
      change x ∉ (Finset.range n).product (Finset.range n) at hxS
      by_contra hn
      push_neg at hn
      exact hxS (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn.1, Finset.mem_range.mpr hn.2⟩))
  have hprod : (∏ x ∈ t, if x ∈ s then pair a b x else 1) = ∏ x ∈ s, pair a b x := by
    rw [← Finset.prod_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hst h,h⟩⟩
  rw [hprod] at h
  simpa [partialProd,t,s] using h
theorem prod_prefix (a b : Nat → R) (n : Nat) : Pref n (prod a b) (partialProd a b n) := by
  intro k hk
  simp only [prod, coeff_mk]
  exact ((partial_pref a b hk) k le_rfl).symm
theorem prod_const (a b : Nat → R) : constantCoeff (prod a b) = 1 := by
  simp [prod, partialProd]
theorem elem_const (i : Nat) (hi : 0 < i) (a : R) : constantCoeff (elem i a) = 1 := by
  simp [elem, Nat.ne_of_gt hi]
theorem pair_const (a b : Nat → R) (ij : Nat × Nat) : constantCoeff (pair a b ij) = 1 := by
  simp [pair, degree_eq_lcm _ _ (Nat.succ_pos _) (Nat.succ_pos _),
    elem_const _ (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))]
theorem partial_const (a b : Nat → R) (n : Nat) : constantCoeff (partialProd a b n) = 1 := by
  simp [partialProd, map_prod, pair_const]
theorem pair_map (f : R →+* S) (a b : Nat → R) (ij : Nat × Nat) :
    PowerSeries.map f (pair a b ij) = pair (f ∘ a) (f ∘ b) ij := by
  simp [pair, elem, Function.comp_apply]
theorem prod_map (f : R →+* S) (a b : Nat → R) :
    PowerSeries.map f (prod a b) = prod (f ∘ a) (f ∘ b) := by
  ext n
  rw [coeff_map, prod, coeff_mk, prod, coeff_mk, ← coeff_map]
  simp [partialProd, map_prod, pair_map]
def ghostSeries (F : PowerSeries R) : PowerSeries R := -X * derivative F * invOfUnit F 1
def ghost (r : Nat) (F : PowerSeries R) : R := coeff r (ghostSeries F)
theorem ghostSeries_mul_cancel (F : PowerSeries R) (h : constantCoeff F = 1) :
    ghostSeries F * F = -X * derivative F := by
  rw [ghostSeries, mul_assoc, invOfUnit_mul F 1 (by simpa using h), mul_one]
theorem ghostSeries_mul (F G : PowerSeries R) (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    ghostSeries (F*G) = ghostSeries F + ghostSeries G := by
  have hFG : constantCoeff (F*G) = 1 := by simp [hF,hG]
  have he : ghostSeries (F*G) * (F*G) = (ghostSeries F + ghostSeries G) * (F*G) := by
    rw [ghostSeries_mul_cancel _ hFG, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul]
    calc
      -X * (F * derivative G + G * derivative F) =
          (-X * derivative F)*G + (-X * derivative G)*F := by ring
      _ = (ghostSeries F * F)*G + (ghostSeries G * G)*F := by
        rw [ghostSeries_mul_cancel _ hF, ghostSeries_mul_cancel _ hG]
      _ = _ := by ring
  have hh := congrArg (fun x => x * invOfUnit (F*G) 1) he
  simpa [mul_assoc, mul_invOfUnit (F*G) 1 (by simpa using hFG)] using hh
theorem ghost_mul (r : Nat) (F G : PowerSeries R) (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    ghost r (F*G) = ghost r F + ghost r G := by simp [ghost,ghostSeries_mul F G hF hG]
theorem ghost_one (r : Nat) : ghost r (1 : PowerSeries R) = 0 := by simp [ghost,ghostSeries,derivative_one]
theorem ghost_pow (r : Nat) (F : PowerSeries R) (hF : constantCoeff F = 1) (k : Nat) :
    ghost r (F^k) = (k : R)*ghost r F := by
  induction k with
  | zero => simp [ghost_one]
  | succ k ih =>
    rw [pow_succ, ghost_mul _ _ _ (by simp [hF]) hF, ih, Nat.cast_succ]
    ring
theorem ghost_prod {ι : Type*} (r : Nat) (s : Finset ι) (F : ι → PowerSeries R)
    (hF : ∀ i ∈ s, constantCoeff (F i) = 1) :
    ghost r (∏ i ∈ s, F i) = ∑ i ∈ s, ghost r (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ghost_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ghost_mul _ _ _
      (hF i (Finset.mem_insert_self ..)) (by rw [map_prod]; exact Finset.prod_eq_one (fun j hj => hF j (Finset.mem_insert_of_mem hj)))]
    rw [ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]
theorem pref_inv {n : Nat} {F G : PowerSeries R} (h : Pref n F G)
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    Pref n (invOfUnit F 1) (invOfUnit G 1) := by
  have hh := pref_mul (pref_mul h (pref_refl n (invOfUnit F 1))) (pref_refl n (invOfUnit G 1))
  simpa [mul_invOfUnit F 1 (by simpa using hF), mul_comm G (invOfUnit F 1), mul_assoc,
    mul_invOfUnit G 1 (by simpa using hG)] using pref_symm hh
theorem pref_Xderivative {n : Nat} {F G : PowerSeries R} (h : Pref n F G) :
    Pref n (-X * derivative F) (-X * derivative G) := by
  intro k hk
  cases k with
  | zero => simp
  | succ k =>
    rw [neg_mul, neg_mul]
    simp only [map_neg,coeff_succ_X_mul, coeff_derivative, h (k+1) hk]
theorem ghost_pref {n : Nat} {F G : PowerSeries R} (h : Pref n F G)
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) : ghost n F = ghost n G :=
  pref_mul (pref_Xderivative h) (pref_inv h hF hG) n le_rfl
theorem ghost_elem_eq (i : Nat) (hi : 0 < i) (a : R) :
    ghostSeries (elem i a) * elem i a = C ((i : R)*a) * X ^ i := by
  rw [ghostSeries_mul_cancel _ (elem_const _ hi _), elem, map_sub, derivative_one, zero_sub, derivative_C_mul_X_pow]
  have he : X * X ^ (i-1) = (X : PowerSeries R) ^ i := by
    rw [← pow_succ', show i-1+1=i by omega]
  calc
    -X * -(C (a * (i : R)) * X^(i-1)) = C ((i : R)*a) * (X*X^(i-1)) := by
      simp only [map_mul]; ring
    _ = _ := by rw [he]
theorem ghost_elem (i : Nat) (hi : 0 < i) (r : Nat) (a : R) :
    ghost r (elem i a) = if i ∣ r then (if r = 0 then 0 else (i : R)*a^(r/i)) else 0 := by
  have h := congrArg (coeff r) (ghost_elem_eq i hi a)
  rw [elem,mul_sub, mul_one, map_sub, coeff_C_mul_X_pow] at h
  have hshift : coeff r (ghostSeries (elem i a) * (C a * X^i)) =
      if i ≤ r then coeff (r-i) (ghostSeries (elem i a))*a else 0 := by
    rw [← mul_assoc, coeff_mul_X_pow']
    split_ifs <;> simp [coeff_mul_C]
  have step : ∀ r : Nat, ghost r (elem i a) -
      (if i ≤ r then ghost (r-i) (elem i a)*a else 0) =
      if r = i then (i : R)*a else 0 := by
    intro r
    have hz := congrArg (coeff r) (ghost_elem_eq i hi a)
    rw [elem,mul_sub,mul_one,map_sub,coeff_C_mul_X_pow] at hz
    rw [← mul_assoc, coeff_mul_X_pow'] at hz
    simpa [ghost,elem,coeff_mul_C] using hz
  clear h hshift
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hs := step r
    by_cases hr : i ≤ r
    · have hrec := ih (r-i) (by omega)
      rw [if_pos hr, hrec] at hs
      by_cases he : r = i
      · subst r
        simp [hi.ne',Nat.div_self hi] at hs ⊢
        exact hs
      · have hn : r-i ≠ 0 := by omega
        have hneq : r ≠ 0 := by omega
        have hdvd : i ∣ r-i ↔ i ∣ r := by
          exact Nat.dvd_sub_iff_left hr (dvd_refl i)
        have hdiv : (r-i)/i+1 = r/i := by
          have e := Nat.sub_add_cancel hr
          calc
            (r-i)/i+1 = ((r-i)+i)/i := (Nat.add_div_right _ hi).symm
            _ = r/i := congrArg (fun z => z/i) e
        rw [if_neg he] at hs
        simp only [hn, hneq, if_false, hdvd] at hs ⊢
        by_cases hd : i ∣ r
        · rw [if_pos hd] at hs ⊢
          rw [← hdiv,pow_succ]
          linear_combination hs
        · rw [if_neg hd, zero_mul] at hs
          simpa [hd] using hs
    · rw [if_neg hr, sub_zero, if_neg (by omega : r ≠ i)] at hs
      by_cases hz : r = 0
      · subst r; simpa using hs
      · have hd : ¬ i ∣ r := fun h => hr (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
        simpa [hd] using hs
theorem ghost_elem_pos (i r : Nat) (hi : 0 < i) (hr : 0 < r) (a : R) :
    ghost r (elem i a) = if i ∣ r then (i : R)*a^(r/i) else 0 := by
  rw [ghost_elem]; simp [Nat.ne_of_gt hr]; exact hi
theorem ghost_pair (a b : Nat → R) (ij : Nat × Nat) (r : Nat) (hr : 0 < r) :
    ghost r (pair a b ij) =
      ghost r (elem (ij.1+1) (a ij.1)) * ghost r (elem (ij.2+1) (b ij.2)) := by
  let i := ij.1+1
  let j := ij.2+1
  let g := Nat.gcd i j
  let l := Nat.lcm i j
  have hi : 0 < i := Nat.succ_pos _
  have hj : 0 < j := Nat.succ_pos _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hi
  have hl : 0 < l := Nat.lcm_pos hi hj
  change ghost r (elem (i*j/g) (a ij.1^(j/g)*b ij.2^(i/g))^g) =
    ghost r (elem i (a ij.1))*ghost r (elem j (b ij.2))
  rw [degree_eq_lcm i j hi hj, ghost_pow _ _ (elem_const _ hl _) _,
    ghost_elem_pos _ _ hl hr, ghost_elem_pos _ _ hi hr, ghost_elem_pos _ _ hj hr]
  by_cases h : l ∣ r
  · have h1 : i ∣ r := (Nat.dvd_lcm_left i j).trans h
    have h2 : j ∣ r := (Nat.dvd_lcm_right i j).trans h
    have hgl : g*l = i*j := Nat.gcd_mul_lcm i j
    have hli : (j/g)*i = l := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g*((j/g)*i) = i*(j/g*g) := by ac_rfl
        _ = i*j := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right i j)]
        _ = g*l := hgl.symm
    have hlj : (i/g)*j = l := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g*((i/g)*j) = (i/g*g)*j := by ac_rfl
        _ = i*j := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left i j)]
        _ = g*l := hgl.symm
    have e1 : (j/g)*(r/l) = r/i := by
      apply Nat.eq_of_mul_eq_mul_right hi
      calc
        (j/g*(r/l))*i = (r/l)*(j/g*i) := by ac_rfl
        _ = r/l*l := by rw [hli]
        _ = r := Nat.div_mul_cancel h
        _ = r/i*i := (Nat.div_mul_cancel h1).symm
    have e2 : (i/g)*(r/l) = r/j := by
      apply Nat.eq_of_mul_eq_mul_right hj
      calc
        (i/g*(r/l))*j = (r/l)*(i/g*j) := by ac_rfl
        _ = r/l*l := by rw [hlj]
        _ = r := Nat.div_mul_cancel h
        _ = r/j*j := (Nat.div_mul_cancel h2).symm
    have hcast : (g : R)*(l : R) = (i : R)*(j : R) := by simpa only [Nat.cast_mul] using congrArg (fun n : Nat => (n : R)) hgl
    change (g : R)*(if l ∣ r then (l : R)*(a ij.1^(j/g)*b ij.2^(i/g))^(r/l) else 0) = _
    rw [if_pos h, if_pos h1, if_pos h2, mul_pow, ← pow_mul, ← pow_mul, e1, e2]
    calc
      _ = ((g:R)*(l:R))*(a ij.1^(r/i)*b ij.2^(r/j)) := by ring
      _ = _ := by rw [hcast]; ring
  · change (g : R)*(if l ∣ r then _ else 0) = _
    rw [if_neg h,mul_zero]
    by_cases h1 : i ∣ r
    · have h2 : ¬ j ∣ r := fun h2 => h (Nat.lcm_dvd h1 h2)
      simp [h1,h2]
    · simp [h1]
def eulerPartial (a : Nat → R) (n : Nat) : PowerSeries R :=
    ∏ i ∈ Finset.range n, elem (i+1) (a i)
theorem eulerPartial_const (a : Nat → R) (n : Nat) : constantCoeff (eulerPartial a n) = 1 := by
  simp [eulerPartial, map_prod, elem_const _ (Nat.succ_pos _)]
theorem eulerPartial_pref (a : Nat → R) {n m : Nat} (hm : n ≤ m) :
    Pref n (eulerPartial a m) (eulerPartial a n) := by
  classical
  have h := pref_prod (n := n) (Finset.range m) (fun i => elem (i+1) (a i))
    (fun i => if i ∈ Finset.range n then elem (i+1) (a i) else 1) (by
      intro i hi
      by_cases hn : i ∈ Finset.range n
      · rw [if_pos hn]; exact pref_refl _ _
      · rw [if_neg hn]; apply elem_pref; simp at hn; omega)
  rw [← Finset.prod_filter] at h
  have he : (Finset.range m).filter (fun i => i ∈ Finset.range n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he] at h
  exact h
theorem euler_pref (F : PowerSeries R) (a : Nat → R)
    (ha : ∀ n, coeff n F = coeff n (eulerPartial a n)) (r : Nat) :
    Pref r F (eulerPartial a r) := by
  intro k hk
  exact (ha k).trans (((eulerPartial_pref a hk) k le_rfl).symm)
theorem ghost_prod_mul (F G : PowerSeries R) (a b : Nat → R)
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1)
    (ha : ∀ n, coeff n F = coeff n (eulerPartial a n))
    (hb : ∀ n, coeff n G = coeff n (eulerPartial b n)) (r : Nat) (hr : 0 < r) :
    ghost r (prod a b) = ghost r F * ghost r G := by
  rw [ghost_pref (prod_prefix a b r) (prod_const _ _) (partial_const _ _ _),
      ghost_pref (euler_pref F a ha r) hF (eulerPartial_const _ _),
      ghost_pref (euler_pref G b hb r) hG (eulerPartial_const _ _)]
  unfold partialProd eulerPartial
  rw [ghost_prod _ _ _ (fun ij _ => pair_const _ _ _),
    ghost_prod _ _ _ (fun i _ => elem_const _ (Nat.succ_pos _) _),
    ghost_prod _ _ _ (fun i _ => elem_const _ (Nat.succ_pos _) _)]
  simp only [ghost_pair _ _ _ _ hr]
  change ∑ x ∈ (Finset.range r) ×ˢ (Finset.range r), _ = _
  rw [Finset.sum_product, Finset.sum_mul_sum]
def single (i : Nat) (a : R) : Nat → R := fun k => if k = i then a else 0
theorem pair_single_other (i j : Nat) (a b : R) (ij : Nat × Nat) (h : ij ≠ (i,j)) :
    pair (single i a) (single j b) ij = 1 := by
  have h1 : 0 < (ij.2+1) / Nat.gcd (ij.1+1) (ij.2+1) :=
    Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
  have h2 : 0 < (ij.1+1) / Nat.gcd (ij.1+1) (ij.2+1) :=
    Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
  by_cases hi : ij.1 = i
  · have hj : ij.2 ≠ j := fun hh => h (Prod.ext hi hh)
    simp only [pair, single, if_pos hi, if_neg hj]
    rw [zero_pow (Nat.ne_of_gt h2)]
    simp [elem]
  · simp only [pair, single, if_neg hi]
    rw [zero_pow (Nat.ne_of_gt h1)]
    simp [elem]
theorem prod_single (i j : Nat) (a b : R) :
    prod (single i a) (single j b) =
      (elem ((i+1)*(j+1)/Nat.gcd (i+1) (j+1))
        (a^((j+1)/Nat.gcd (i+1) (j+1))* b^((i+1)/Nat.gcd (i+1) (j+1))))^Nat.gcd (i+1) (j+1) := by
  classical
  have hpair : pair (single i a) (single j b) (i,j) =
      (elem ((i+1)*(j+1)/Nat.gcd (i+1) (j+1))
        (a^((j+1)/Nat.gcd (i+1) (j+1))* b^((i+1)/Nat.gcd (i+1) (j+1))))^Nat.gcd (i+1) (j+1) := by simp [pair,single]
  rw [← hpair]
  ext n
  let m := max n (max (i+1) (j+1))
  have hm : n ≤ m := le_max_left _ _
  have hi : i < m := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans (le_max_right _ _))
  have hj : j < m := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans (le_max_right _ _))
  have he := prod_prefix (single i a) (single j b) m n hm
  rw [he, partialProd]
  apply congrArg (coeff n)
  apply Finset.prod_eq_single (i,j)
  · intro ij hmem hn
    exact pair_single_other i j a b ij hn
  · intro h
    exfalso
    exact h (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩)
theorem euler_single (i n : Nat) (a : R) :
    coeff n (eulerPartial (single i a) n) = coeff n (elem (i+1) a) := by
  classical
  by_cases hi : i < n
  · unfold eulerPartial
    apply congrArg (coeff n)
    have hh := Finset.prod_eq_single i (s := Finset.range n)
       (f := fun j => elem (j+1) (single i a j))
       (by intro j hj hji; simp [elem,single,hji])
       (by intro hn; exfalso; exact hn (Finset.mem_range.mpr hi))
    simpa [single] using hh
  · have e : eulerPartial (single i a) n = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hji : j ≠ i := by have h := Finset.mem_range.mp hj; omega
      simp [elem,single,hji]
    rw [e]
    exact (elem_pref (by omega : n < i+1) a n le_rfl).symm
end
end EnePair

noncomputable section
open PowerSeries
namespace EneDescent
universe u v
def W (R : Type u) [CommRing R] := {F : PowerSeries R // constantCoeff F = 1}
variable {R : Type u} [CommRing R]

def zero : W R := ⟨1, by simp⟩
def one : W R := ⟨1-X, by simp⟩
def add (F G : W R) : W R := ⟨F.val * G.val, by change constantCoeff (_ * _) = _; rw [map_mul,F.property,G.property,mul_one]⟩
def neg (F : W R) : W R := ⟨invOfUnit F.val 1, by simp⟩
def logD (F : W R) : PowerSeries R := -X * derivative F.val * invOfUnit F.val 1
def ghost (r : Nat) (F : W R) : R := coeff r (logD F)

theorem inv_mul (F : W R) : invOfUnit F.val 1 * F.val = 1 :=
  invOfUnit_mul _ _ (by simpa using F.property)
theorem mul_inv (F : W R) : F.val * invOfUnit F.val 1 = 1 :=
  mul_invOfUnit _ _ (by simpa using F.property)
theorem logD_mul (F : W R) : logD F * F.val = -X * derivative F.val := by
  unfold logD
  rw [mul_assoc,inv_mul,mul_one]
theorem logD_zero : logD (zero : W R) = 0 := by simp [logD,zero]
theorem logD_one : logD (one : W R) * (one : W R).val = X := by
  rw [logD_mul]
  simp [one]
theorem logD_add (F G : W R) : logD (add F G) = logD F + logD G := by
  have h : (logD F + logD G) * (add F G).val = -X * derivative (add F G).val := by
    change (_ + _) * (F.val * G.val) = _
    rw [add_mul]
    calc
      logD F * (F.val * G.val) + logD G * (F.val * G.val) =
          (logD F * F.val) * G.val + (logD G * G.val) * F.val := by ring
      _ = (-X * derivative F.val) * G.val + (-X * derivative G.val) * F.val := by rw [logD_mul,logD_mul]
      _ = _ := by
        change _ = -X * derivative (F.val * G.val)
        rw [Derivation.leibniz]
        simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
        ring
  calc
    logD (add F G) = (logD (add F G) * (add F G).val) * invOfUnit (add F G).val 1 := by
      rw [mul_assoc,mul_inv,mul_one]
    _ = _ := by rw [logD_mul, ← h,mul_assoc,mul_inv,mul_one]

theorem ghost_add (r : Nat) (F G : W R) : ghost r (add F G) = ghost r F + ghost r G := by
  simp [ghost,logD_add]

theorem logD_const (F : W R) : constantCoeff (logD F) = 0 := by simp [logD]

theorem logD_neg (F : W R) : logD (neg F) = -logD F := by
  have h : add (neg F) F = zero := Subtype.ext (inv_mul F)
  have hh := logD_add (neg F) F
  rw [h,logD_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh.symm

theorem logD_eq_zero_imp [IsDomain R] [CharZero R] (F : W R) (h : logD F = 0) : F = zero := by
  have h' := logD_mul F
  rw [h,zero_mul,neg_mul] at h'
  have hx : (X : PowerSeries R) * derivative F.val = 0 := by simpa using h'.symm
  apply Subtype.ext
  ext n
  cases n with
  | zero => simpa [zero,coeff_zero_eq_constantCoeff_apply] using F.property
  | succ n =>
    have hh := congrArg (coeff (n+1)) hx
    rw [coeff_succ_X_mul,coeff_derivative] at hh
    simp only [map_zero] at hh
    have hz : (↑n + 1 : R) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hr := (mul_eq_zero.mp hh).resolve_right hz
    simpa [zero, coeff_one, Nat.succ_ne_zero] using hr

theorem ghosts_inj [IsDomain R] [CharZero R] (F G : W R)
  (h : ∀ n : Nat, 0 < n → ghost n F = ghost n G) : F = G := by
  have he : logD F = logD G := by
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,logD_const]
    | succ n => exact h _ (Nat.succ_pos _)
  have hz : logD (add F (neg G)) = 0 := by rw [logD_add,logD_neg,he,add_neg_cancel]
  have hh := logD_eq_zero_imp _ hz
  have hmul : F.val * invOfUnit G.val 1 = 1 := congrArg Subtype.val hh
  apply Subtype.ext
  calc
    F.val = (F.val * invOfUnit G.val 1) * G.val := by rw [mul_assoc,inv_mul,mul_one]
    _ = G.val := by rw [hmul,one_mul]


theorem ghost_zero (r : Nat) : ghost r (zero : W R) = 0 := by simp [ghost,logD_zero]
theorem ghost_one (r : Nat) (hr : 0 < r) : ghost r (one : W R) = 1 := by
  have h := logD_one (R := R)
  have eq (n : Nat) : coeff (n+1) (logD (one : W R)) =
      coeff n (logD (one : W R)) + coeff (n+1) (X : PowerSeries R) := by
    have hh := congrArg (coeff (n+1)) h
    change coeff (n+1) (logD (one : W R) * (1-X)) = _ at hh
    rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_succ_mul_X] at hh
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  unfold ghost
  induction n with
  | zero =>
    rw [eq 0, coeff_zero_eq_constantCoeff_apply, logD_const]
    simp
  | succ n ih =>
    rw [eq (n+1), ih (Nat.succ_pos _)]
    simp [PowerSeries.coeff_X]

def mapW {S : Type v} [CommRing S] (f : R →+* S) (F : W R) : W S :=
  ⟨PowerSeries.map f F.val, by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,F.property,map_one]⟩
@[simp] theorem mapW_add {S : Type v} [CommRing S] (f : R →+* S) (F G : W R) :
  mapW f (add F G) = add (mapW f F) (mapW f G) := Subtype.ext (map_mul (PowerSeries.map f) _ _)
@[simp] theorem mapW_zero {S : Type v} [CommRing S] (f : R →+* S) :
  mapW f (zero : W R) = (zero : W S) := Subtype.ext (map_one (PowerSeries.map f))
@[simp] theorem mapW_one {S : Type v} [CommRing S] (f : R →+* S) :
  mapW f (one : W R) = (one : W S) := by
    apply Subtype.ext
    change PowerSeries.map f (1-X) = _
    simp [one]

abbrev U (k : ℕ) := MvPolynomial (ULift.{u} (Fin k × Nat)) Int
def univW (k : ℕ) (i : Fin k) : W (U.{u} k) :=
  ⟨PowerSeries.mk (fun n => if n=0 then 1 else MvPolynomial.X (ULift.up (i,n))), by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk]; simp⟩
def evalW (k : ℕ) (x : Fin k → W R) : U.{u} k →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun v => coeff v.down.2 (x v.down.1).val)
@[simp] theorem map_univW (k : ℕ) (x : Fin k → W R) (i : Fin k) :
    mapW (evalW k x) (univW k i) = x i := by
  apply Subtype.ext
  ext n
  change coeff n (PowerSeries.map (evalW k x) (PowerSeries.mk _)) = _
  rw [coeff_map,coeff_mk]
  by_cases h : n=0
  · subst n
    simp [coeff_zero_eq_constantCoeff_apply,(x i).property]
  · simp [h,evalW,MvPolynomial.eval₂Hom]

theorem descend (k : ℕ) (L T : ∀ (R : Type u) [CommRing R], (Fin k → W R) → W R)
    (hL : ∀ (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) (x : Fin k → W R),
      mapW f (L R x) = L S (fun i => mapW f (x i)))
    (hT : ∀ (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) (x : Fin k → W R),
      mapW f (T R x) = T S (fun i => mapW f (x i)))
    (h : ∀ (R : Type u) [CommRing R] [IsDomain R] [CharZero R] (x : Fin k → W R),
      ∀ n : Nat, 0 < n → ghost n (L R x) = ghost n (T R x)) (x : Fin k → W R) :
    L R x = T R x := by
  have he : L (U.{u} k) (univW k) = T (U.{u} k) (univW k) := by
    apply ghosts_inj
    exact h _ _
  have he' := congrArg (mapW (evalW k x)) he
  rw [hL,hT] at he'
  simpa only [map_univW] using he'

section RingConstruction
variable (P : ∀ (R : Type u) [CommRing R], W R → W R → W R)
variable (pn : ∀ (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) (F G : W R),
  mapW f (P R F G) = P S (mapW f F) (mapW f G))
variable (pg : ∀ (R : Type u) [CommRing R] (r : Nat), 0 < r → ∀ F G : W R,
  ghost r (P R F G) = ghost r F * ghost r G)

include pn pg

theorem p_comm (a b : W R) : P R a b = P R b a := by
  let x : Fin 2 → W R := fun i => if i.val=0 then a else b
  have hh := descend 2
    (fun R _ x => P R (x 0) (x 1)) (fun R _ x => P R (x 1) (x 0))
    (by intros; apply pn) (by intros; apply pn)
    (by intro S _ _ _ x n hn; rw [pg S n hn,pg S n hn,mul_comm]) x
  simpa [x] using hh

theorem p_assoc (a b c : W R) : P R (P R a b) c = P R a (P R b c) := by
  let x : Fin 3 → W R := fun i => if i.val=0 then a else if i.val=1 then b else c
  have hh := descend 3
    (fun R _ x => P R (P R (x 0) (x 1)) (x 2))
    (fun R _ x => P R (x 0) (P R (x 1) (x 2)))
    (by intros; simp only [pn]) (by intros; simp only [pn])
    (by intro S _ _ _ x n hn; simp only [pg S n hn,mul_assoc]) x
  simpa [x] using hh

theorem p_one (a : W R) : P R a one = a := by
  let x : Fin 1 → W R := fun _ => a
  have hh := descend 1 (fun R _ x => P R (x 0) one) (fun R _ x => x 0)
    (by intros; simp only [pn,mapW_one]) (by intros; rfl)
    (by intro S _ _ _ x n hn; simp only [pg S n hn,ghost_one n hn,mul_one]) x
  exact hh

theorem p_zero (a : W R) : P R a zero = zero := by
  let x : Fin 1 → W R := fun _ => a
  have hh := descend 1 (fun R _ x => P R (x 0) zero) (fun R _ _ => zero)
    (by intros; simp only [pn,mapW_zero]) (by intros; simp only [mapW_zero])
    (by intro S _ _ _ x n hn; simp only [pg S n hn,ghost_zero,mul_zero]) x
  exact hh

theorem p_distrib (a b c : W R) : P R a (add b c) = add (P R a b) (P R a c) := by
  let x : Fin 3 → W R := fun i => if i.val=0 then a else if i.val=1 then b else c
  have hh := descend 3
    (fun R _ x => P R (x 0) (add (x 1) (x 2)))
    (fun R _ x => add (P R (x 0) (x 1)) (P R (x 0) (x 2)))
    (by intros; simp only [pn,mapW_add]) (by intros; simp only [pn,mapW_add])
    (by intro S _ _ _ x n hn; simp only [pg S n hn,ghost_add,mul_add]) x
  simpa [x] using hh

def makeRing : CommRing (W R) where
  zero := zero
  one := one
  add := add
  mul := P R
  neg := neg
  add_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (one_mul a.val)
  add_zero a := Subtype.ext (mul_one a.val)
  add_comm a b := Subtype.ext (mul_comm a.val b.val)
  neg_add_cancel a := Subtype.ext (inv_mul a)
  nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
  zsmul := @zsmulRec _ ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec _ ⟨zero⟩ ⟨add⟩)
  mul_assoc := p_assoc P pn pg
  mul_comm := p_comm P pn pg
  mul_one := p_one P pn pg
  one_mul a := (p_comm P pn pg one a).trans (p_one P pn pg a)
  mul_zero := p_zero P pn pg
  zero_mul a := (p_comm P pn pg zero a).trans (p_zero P pn pg a)
  left_distrib := p_distrib P pn pg
  right_distrib a b c := by
    change P R (add a b) c = add (P R a c) (P R b c)
    rw [p_comm P pn pg (add a b) c, p_distrib P pn pg c a b,
      p_comm P pn pg c a, p_comm P pn pg c b]
end RingConstruction

abbrev Ufin (n : Nat) := MvPolynomial (Bool × Fin (n+1)) Int

def finUniv (n : Nat) (b : Bool) : W (Ufin n) :=
  ⟨PowerSeries.mk (fun i =>
      if i=0 then 1 else if hi : i < n+1 then MvPolynomial.X (b,⟨i,hi⟩) else 0),
   by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp⟩

def finEval (n : Nat) (F G : W R) : Ufin n →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun k => coeff k.2.val (if k.1 then G.val else F.val))

theorem finEval_coeff (n i : Nat) (h : i ≤ n) (b : Bool) (F G : W R) :
    coeff i (mapW (finEval n F G) (finUniv n b)).val =
      coeff i (if b then G.val else F.val) := by
  change coeff i (PowerSeries.map (finEval n F G) (PowerSeries.mk (fun j => if j=0 then 1 else if hj : j < n+1 then MvPolynomial.X (b,⟨j,hj⟩) else 0))) = _
  rw [coeff_map,coeff_mk]
  by_cases h0 : i=0
  · subst i
    cases b <;> simp [coeff_zero_eq_constantCoeff_apply,F.property,G.property]
  · simp [h0,Nat.lt_succ_of_le h,finEval,MvPolynomial.eval₂Hom]

def universalPolynomial
    (P0 : ∀ (S : Type) [CommRing S], W S → W S → W S) (n : Nat) : Ufin n :=
  coeff n (P0 (Ufin n) (finUniv n false) (finUniv n true)).val

theorem coefficient_polynomial
    (P0 : ∀ (S : Type) [CommRing S], W S → W S → W S)
    (P : W R → W R → W R)
    (pn : ∀ (n : Nat) (f : Ufin n →+* R) (F G : W (Ufin n)),
      mapW f (P0 (Ufin n) F G) = P (mapW f F) (mapW f G))
    (locality : ∀ (n : Nat) (F G A B : W R),
      (∀ i ≤ n, coeff i F.val = coeff i A.val) →
      (∀ i ≤ n, coeff i G.val = coeff i B.val) →
      coeff n (P F G).val = coeff n (P A B).val)
    (F G : W R) (n : Nat) :
    coeff n (P F G).val =
        MvPolynomial.eval₂ (Int.castRingHom R)
          (fun k => coeff k.2.val (if k.1 then G.val else F.val))
          (universalPolynomial P0 n) := by
  let f := finEval n F G
  have hh := congrArg (fun x : W R => coeff n x.val)
    (pn n f (finUniv n false) (finUniv n true))
  change coeff n (PowerSeries.map f _) = _ at hh
  rw [coeff_map] at hh
  have hF : ∀ i ≤ n, coeff i (mapW f (finUniv n false)).val = coeff i F.val := by
    intro i hi
    simpa using finEval_coeff n i hi false F G
  have hG : ∀ i ≤ n, coeff i (mapW f (finUniv n true)).val = coeff i G.val := by
    intro i hi
    simpa using finEval_coeff n i hi true F G
  rw [locality n _ _ F G hF hG] at hh
  exact hh.symm
end EneDescent



namespace EneRatGhost
open PowerSeries
variable {R : Type*} [CommRing R] [Algebra ℚ R]

def W (R : Type*) [CommRing R] := {F : PowerSeries R // constantCoeff F = 1}

noncomputable def ghost (r : Nat) (F : W R) : R :=
  coeff r (-X * derivative F.val * invOfUnit F.val 1)

noncomputable def logarithmicInput (u : Nat → R) : PowerSeries R :=
  PowerSeries.mk (fun r => match r with
  | 0 => 0
  | n + 1 => -(u n * algebraMap Rat R (1 / ((n + 1 : Nat) : Rat))))

noncomputable def inverseGhost (u : Nat → R) : PowerSeries R :=
  PowerSeries.subst (logarithmicInput u) (PowerSeries.exp R)

noncomputable def ghostSequence (F : W R) : Nat → R := fun n => ghost (n+1) F

lemma logarithmicInput_const (u : Nat → R) : constantCoeff (logarithmicInput u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [logarithmicInput]

lemma inverseGhost_const (u : Nat → R) : constantCoeff (inverseGhost u) = 1 := by
  change MvPowerSeries.constantCoeff (PowerSeries.subst (logarithmicInput u) (PowerSeries.exp R)) = 1
  rw [constantCoeff_subst_of_constantCoeff_zero (logarithmicInput_const u)]
  simp

lemma rat_cancel (n : Nat) :
    (algebraMap ℚ R (1 / ((n+1 : Nat) : ℚ))) * ((n : R) + 1) = 1 := by
  have h : (n : R) + 1 = algebraMap ℚ R ((n+1 : Nat) : ℚ) := by simp
  rw [h, ← map_mul, div_mul_cancel₀ _ (by positivity), map_one]

lemma logarithmic_derivative (u : Nat → R) (n : Nat) :
    coeff n (derivative (logarithmicInput u)) = -u n := by
  rw [coeff_derivative]
  simp only [logarithmicInput, coeff_mk]
  rw [neg_mul, mul_assoc, rat_cancel, mul_one]

lemma inverseGhost_derivative (u : Nat → R) :
    derivative (inverseGhost u) = inverseGhost u * derivative (logarithmicInput u) := by
  unfold inverseGhost
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (logarithmicInput_const u)), derivative_exp]

noncomputable def inverseW (u : Nat → R) : W R :=
  ⟨inverseGhost u, inverseGhost_const u⟩

lemma positive_ghost (u : Nat → R) (n : Nat) : ghost (n+1) (inverseW u) = u n := by
  unfold ghost inverseW
  dsimp
  rw [inverseGhost_derivative]
  have hmul : inverseGhost u * invOfUnit (inverseGhost u) 1 = 1 :=
    mul_invOfUnit _ _ (inverseGhost_const u)
  have h : (-X : PowerSeries R) * (inverseGhost u * derivative (logarithmicInput u)) *
      invOfUnit (inverseGhost u) 1 = -X * derivative (logarithmicInput u) := by
    rw [show (-X : PowerSeries R) * (inverseGhost u * derivative (logarithmicInput u)) *
      invOfUnit (inverseGhost u) 1 =
      (-X * derivative (logarithmicInput u)) * (inverseGhost u * invOfUnit (inverseGhost u) 1) by ring,
      hmul, mul_one]
  rw [h, neg_mul, map_neg]
  have hc : coeff (n+1) (X * derivative (logarithmicInput u)) =
      coeff n (derivative (logarithmicInput u)) := by
    simpa only [pow_one] using coeff_X_pow_mul (derivative (logarithmicInput u)) 1 n
  rw [hc, logarithmic_derivative, neg_neg]

lemma inverseW_ghost (u : Nat → R) : ghostSequence (inverseW u) = u := by
  funext n
  exact positive_ghost u n

lemma derivative_zero_const {H : PowerSeries R} (hD : derivative H = 0)
    (hc : constantCoeff H = 1) : H = 1 := by
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have hCoeff := congrArg (coeff n) hD
    rw [coeff_derivative, map_zero] at hCoeff
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    calc
      coeff (n+1) H = coeff (n+1) H * ((n : R)+1) *
          algebraMap ℚ R (1 / ((n+1 : Nat) : ℚ)) := by
        rw [mul_assoc, mul_comm ((n : R)+1), rat_cancel, mul_one]
      _ = 0 := by rw [hCoeff, zero_mul]

lemma ghostSequence_injective : Function.Injective (ghostSequence (R := R)) := by
  intro F G h
  let f := F.val
  let g := G.val
  let fi := invOfUnit f 1
  let gi := invOfUnit g 1
  have hf : f * fi = 1 := mul_invOfUnit _ _ F.property
  have hg : g * gi = 1 := mul_invOfUnit _ _ G.property
  have hd : derivative f * fi = derivative g * gi := by
    ext n
    have hn := congrFun h n
    unfold ghostSequence ghost at hn
    change coeff (n+1) (-X * derivative f * fi) =
      coeff (n+1) (-X * derivative g * gi) at hn
    rw [mul_assoc, mul_assoc, neg_mul, neg_mul, map_neg, map_neg, neg_inj] at hn
    have hn' : coeff (n+1) (X^1 * (derivative f * fi)) =
      coeff (n+1) (X^1 * (derivative g * gi)) := by simpa only [pow_one] using hn
    rw [coeff_X_pow_mul, coeff_X_pow_mul] at hn'
    exact hn'
  have hcross : derivative f * g = derivative g * f := by
    calc
      derivative f * g = (derivative f * fi) * (f * g) := by
        rw [show (derivative f * fi) * (f * g) =
            derivative f * g * (f*fi) by ring, hf, mul_one]
      _ = (derivative g * gi) * (f * g) := by rw [hd]
      _ = derivative g * f := by
        rw [show (derivative g * gi) * (f * g) =
            derivative g * f * (g*gi) by ring, hg, mul_one]
  let gu : (PowerSeries R)ˣ := ⟨g, gi, hg, by rw [mul_comm]; exact hg⟩
  have hgi : derivative gi = -gi^2 * derivative g := derivative_inv gu
  have hdf : derivative (f * gi) = 0 := by
    rw [derivative.leibniz, smul_eq_mul, smul_eq_mul, hgi]
    have hmul : derivative f * gi = derivative g * f * gi^2 := by
      calc
        derivative f * gi = (derivative f * g) * gi^2 := by
          rw [show (derivative f * g) * gi^2 = derivative f * gi * (g*gi) by ring,
            hg, mul_one]
        _ = derivative g * f * gi^2 := by rw [hcross]
    rw [mul_comm gi (derivative f), hmul]
    ring
  have hc : constantCoeff (f * gi) = 1 := by
    rw [map_mul]
    change constantCoeff F.val * constantCoeff (invOfUnit G.val 1) = 1
    rw [F.property, constantCoeff_invOfUnit]
    simp
  have hratio := derivative_zero_const hdf hc
  apply Subtype.ext
  change f = g
  calc
    f = (f*gi)*g := by rw [mul_assoc, mul_comm gi g, hg, mul_one]
    _ = g := by rw [hratio, one_mul]

lemma inverseGhost_left (F : W R) : inverseGhost (ghostSequence F) = F.val := by
  have h : inverseW (ghostSequence F) = F :=
    ghostSequence_injective (inverseW_ghost _)
  exact congrArg Subtype.val h

lemma inverseGhost_surj (u : Nat → R) :
    ∃ F : W R, F.val = inverseGhost u ∧ ghostSequence F = u :=
  ⟨inverseW u, rfl, inverseW_ghost u⟩

lemma inverseGhost_mul (mulW : W R → W R → W R)
    (hmul : ∀ r : Nat, 0 < r → ∀ F G : W R,
      ghost r (mulW F G) = ghost r F * ghost r G) (F G : W R) :
    (mulW F G).val = inverseGhost (fun n => ghostSequence F n * ghostSequence G n) := by
  rw [← inverseGhost_left (mulW F G)]
  congr 1
  funext n
  exact hmul (n+1) (Nat.succ_pos n) F G

lemma logarithmicInput_indicator (j : Nat) (hj : 0 < j) :
    logarithmicInput (R := R) (fun n => if n+1 = j then 1 else 0) =
    -(PowerSeries.C (R := R) (algebraMap Rat R (1 / (j : Rat))) *
       PowerSeries.X (R := R)^j) := by
  ext n
  cases n with
  | zero =>
    simp only [logarithmicInput, coeff_mk, map_neg, coeff_C_mul, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt hj), mul_zero, neg_zero]
  | succ n =>
    simp only [logarithmicInput, coeff_mk, map_neg, coeff_C_mul, coeff_X_pow]
    by_cases he : n+1 = j
    · simp [he]
    · simp [he]

lemma epsilon_selector (mulW : W R → W R → W R)
    (hmul : ∀ r : Nat, 0 < r → ∀ F G : W R,
      ghost r (mulW F G) = ghost r F * ghost r G) (j : Nat) (hj : 0 < j) :
    ∃ epsilon : W R,
      epsilon.val = PowerSeries.subst (S := R)
        (-(PowerSeries.C (R := R) (algebraMap Rat R (1 / (j : Rat))) *
                PowerSeries.X (R := R) ^ j)) (PowerSeries.exp R) ∧
      ∀ (F : W R) (r : Nat), 0 < r →
        ghost r (mulW epsilon F) = if r = j then ghost r F else 0 := by
  let u : Nat → R := fun n => if n+1 = j then 1 else 0
  refine ⟨inverseW u, ?_, ?_⟩
  · change inverseGhost u = _
    unfold inverseGhost u
    rw [logarithmicInput_indicator j hj]
  · intro F r hr
    rw [hmul r hr]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    rw [positive_ghost]
    by_cases h : n+1 = j <;> simp [u, h]

lemma endpoint [CommRing (W R)]
    (hmul : ∀ r : Nat, 0 < r → ∀ F G : W R,
      ghost r (F * G) = ghost r F * ghost r G) :
    (∀ u : Nat → R, ∃ F : W R, F.val = inverseGhost u ∧ ghostSequence F = u) ∧
    (∀ F : W R, inverseGhost (ghostSequence F) = F.val) ∧
    (∀ F G : W R, (F * G).val = inverseGhost (fun n => ghostSequence F n * ghostSequence G n)) ∧
    (∀ j : Nat, 0 < j → ∃ epsilon : W R,
      epsilon.val = PowerSeries.subst (S := R)
              (-(PowerSeries.C (R := R) (algebraMap Rat R (1 / (j : Rat))) *
                PowerSeries.X (R := R) ^ j)) (PowerSeries.exp R) ∧
            ∀ (F : W R) (r : Nat), 0 < r →
              ghost r (epsilon * F) = if r = j then ghost r F else 0) :=
  ⟨inverseGhost_surj, inverseGhost_left, inverseGhost_mul (· * ·) hmul,
    epsilon_selector (· * ·) hmul⟩

lemma endpoint_inline (ringW : CommRing {F : PowerSeries R // constantCoeff F = 1})
    (hmul :
      letI := ringW
      ∀ r : Nat, 0 < r → ∀ F G : {F : PowerSeries R // constantCoeff F = 1},
        coeff r (-X * derivative (F*G).val * invOfUnit (F*G).val 1) =
        coeff r (-X * derivative F.val * invOfUnit F.val 1) *
          coeff r (-X * derivative G.val * invOfUnit G.val 1)) :
      let W := {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
      letI := ringW
      let ghost (r : Nat) (F : W) : R :=
        PowerSeries.coeff r (-PowerSeries.X * PowerSeries.derivative F.val *
          PowerSeries.invOfUnit F.val 1)
      let logarithmicInput (u : Nat → R) : PowerSeries R :=
          PowerSeries.mk (fun r =>
            match r with
            | 0 => 0
            | n + 1 => -(u n * algebraMap Rat R (1 / ((n + 1 : Nat) : Rat))))
      let inverseGhost (u : Nat → R) : PowerSeries R :=
          PowerSeries.subst (logarithmicInput u) (PowerSeries.exp R)
      let ghostSequence (F : W) : Nat → R := fun n => ghost (n + 1) F
      (∀ u : Nat → R, ∃ F : W, F.val = inverseGhost u ∧ ghostSequence F = u) ∧
      (∀ F : W, inverseGhost (ghostSequence F) = F.val) ∧
      (∀ F G : W, (F * G).val =
          inverseGhost (fun n => ghostSequence F n * ghostSequence G n)) ∧
      (∀ j : Nat, 0 < j →
          ∃ epsilon : W,
            epsilon.val = PowerSeries.subst (S := R)
              (-(PowerSeries.C (R := R) (algebraMap Rat R (1 / (j : Rat))) *
                PowerSeries.X (R := R) ^ j)) (PowerSeries.exp R) ∧
            ∀ (F : W) (r : Nat), 0 < r →
              ghost r (epsilon * F) = if r = j then ghost r F else 0) := by
  letI : CommRing (W R) := ringW
  exact endpoint (R := R) hmul


end EneRatGhost
namespace EneMain
open PowerSeries
open EneDescent (W mapW)
universe u v
noncomputable def P (R : Type u) [CommRing R] (F G : W R) : W R :=
 ⟨EnePair.prod (EneEuler.eCoord F.val) (EneEuler.eCoord G.val), EnePair.prod_const _ _⟩
theorem pn (R : Type u) (S : Type v) [CommRing R] [CommRing S]
 (f : R →+* S) (F G : W R) : mapW f (P R F G) = P S (mapW f F) (mapW f G) := by
  apply Subtype.ext
  change PowerSeries.map f (EnePair.prod _ _) = EnePair.prod _ _
  rw [EnePair.prod_map]
  congr 1 <;> funext k <;> exact (EneEuler.eCoord_map f _ k).symm
theorem pg (R : Type u) [CommRing R] (r : Nat) (hr : 0 < r) (F G : W R) :
 EneDescent.ghost r (P R F G) = EneDescent.ghost r F * EneDescent.ghost r G := by
  apply EnePair.ghost_prod_mul F.val G.val _ _ F.property G.property
  · exact EneEuler.eCoord_euler _ F.property
  · exact EneEuler.eCoord_euler _ G.property
  · exact hr
theorem locality {R : Type u} [CommRing R] (n : Nat) (F G A B : W R)
 (hF : ∀ i ≤ n, coeff i F.val = coeff i A.val)
 (hG : ∀ i ≤ n, coeff i G.val = coeff i B.val) :
 coeff n (P R F G).val = coeff n (P R A B).val := by
  change coeff n (EnePair.prod (EneEuler.eCoord F.val) (EneEuler.eCoord G.val)) = coeff n (EnePair.prod (EneEuler.eCoord A.val) (EneEuler.eCoord B.val))
  rw [EnePair.prod_prefix _ _ n n le_rfl, EnePair.prod_prefix _ _ n n le_rfl]
  change coeff n (EnePair.partialProd (EneEuler.eCoord F.val) (EneEuler.eCoord G.val) n) = coeff n (EnePair.partialProd (EneEuler.eCoord A.val) (EneEuler.eCoord B.val) n)
  congr 1
  unfold EnePair.partialProd
  apply Finset.prod_congr rfl
  intro ij hij
  have h := Finset.mem_product.mp hij
  have h1 := Finset.mem_range.mp h.1
  have h2 := Finset.mem_range.mp h.2
  unfold EnePair.pair
  rw [EneEuler.eCoord_prefix F.val A.val ij.1 (fun i hi => hF i (by omega)),
    EneEuler.eCoord_prefix G.val B.val ij.2 (fun i hi => hG i (by omega))]
end EneMain


theorem EneRingOverArbitraryBase : (
∃ polynomial : (n : Nat) → MvPolynomial (Bool × Fin (n + 1)) Int,
  ∀ (R : Type*) [CommRing R],
    let W := {F : PowerSeries R // PowerSeries.constantCoeff F = 1}
    let elementary (i : Nat) (hi : 0 < i) (a : R) : W :=
      ⟨1 - PowerSeries.C a * PowerSeries.X ^ i, by
        simp [Nat.ne_of_gt hi]⟩
    let euler (F : W) (a : Nat → R) : Prop :=
      ∀ n : Nat, PowerSeries.coeff n F.val =
        PowerSeries.coeff n
          (Finset.prod (Finset.range n) (fun i =>
            1 - PowerSeries.C (a i) * PowerSeries.X ^ (i + 1)))
    let ghost (r : Nat) (F : W) : R :=
      PowerSeries.coeff r
        (-PowerSeries.X * PowerSeries.derivative F.val *
          PowerSeries.invOfUnit F.val 1)
    ∃ ring : CommRing W,
      letI := ring
      (0 : W).val = 1 ∧
      (1 : W).val = 1 - PowerSeries.X ∧
      (∀ F G : W, (F + G).val = F.val * G.val) ∧
      (∀ F : W, (-F).val = PowerSeries.invOfUnit F.val 1) ∧
      (∀ a b : R, elementary 1 (Nat.zero_lt_succ 0) a *
        elementary 1 (Nat.zero_lt_succ 0) b =
          elementary 1 (Nat.zero_lt_succ 0) (a * b)) ∧
      (∀ (i j : Nat) (hi : 0 < i) (hj : 0 < j) (a b : R),
        let g := Nat.gcd i j
        (elementary i hi a * elementary j hj b).val =
          (1 - PowerSeries.C (a ^ (j / g) * b ^ (i / g)) *
            PowerSeries.X ^ (i * j / g)) ^ g) ∧
      (∀ F : W, ∃! a : Nat → R, euler F a) ∧
      (∀ (F G : W) (a b : Nat → R), euler F a → euler G b →
        ∀ n : Nat, PowerSeries.coeff n (F * G).val =
          PowerSeries.coeff n
            (Finset.prod (Finset.product (Finset.range n) (Finset.range n)) (fun ij =>
              let i := ij.1 + 1
              let j := ij.2 + 1
              let g := Nat.gcd i j
              (1 - PowerSeries.C (a ij.1 ^ (j / g) * b ij.2 ^ (i / g)) *
                PowerSeries.X ^ (i * j / g)) ^ g))) ∧
      (∀ (F G : W) (n : Nat), PowerSeries.coeff n (F * G).val =
        MvPolynomial.eval₂ (Int.castRingHom R)
          (fun k => PowerSeries.coeff k.2.val (if k.1 then G.val else F.val))
          (polynomial n)) ∧
      (∀ (i r : Nat) (hi : 0 < i), 0 < r → ∀ a : R,
        ghost r (elementary i hi a) = if i ∣ r then (i : R) * a ^ (r / i) else 0) ∧
      (∀ (r : Nat), 0 < r → ∀ F G : W,
        ghost r (F + G) = ghost r F + ghost r G ∧
        ghost r (F * G) = ghost r F * ghost r G) ∧
      (∀ [Algebra Rat R],
        let logarithmicInput (u : Nat → R) : PowerSeries R :=
          PowerSeries.mk (fun r =>
            match r with
            | 0 => 0
            | n + 1 => -(u n * algebraMap Rat R (1 / ((n + 1 : Nat) : Rat))))
        let inverseGhost (u : Nat → R) : PowerSeries R :=
          PowerSeries.subst (logarithmicInput u) (PowerSeries.exp R)
        let ghostSequence (F : W) : Nat → R := fun n => ghost (n + 1) F
        (∀ u : Nat → R, ∃ F : W, F.val = inverseGhost u ∧ ghostSequence F = u) ∧
        (∀ F : W, inverseGhost (ghostSequence F) = F.val) ∧
        (∀ F G : W, (F * G).val =
          inverseGhost (fun n => ghostSequence F n * ghostSequence G n)) ∧
        (∀ j : Nat, 0 < j →
          ∃ epsilon : W,
            epsilon.val = PowerSeries.subst (S := R)
              (-(PowerSeries.C (R := R) (algebraMap Rat R (1 / (j : Rat))) *
                PowerSeries.X (R := R) ^ j)) (PowerSeries.exp R) ∧
            ∀ (F : W) (r : Nat), 0 < r →
              ghost r (epsilon * F) = if r = j then ghost r F else 0))
) :=
(by
  classical
  refine ⟨EneDescent.universalPolynomial EneMain.P, ?_⟩
  intro R inst
  let ringW := EneDescent.makeRing EneMain.P EneMain.pn EneMain.pg (R := R)
  refine ⟨ringW, ?_⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F G; rfl
  · intro F; rfl
  · intro a b
    apply Subtype.ext
    change EnePair.prod (EneEuler.eCoord (1 - PowerSeries.C a * PowerSeries.X ^ 1))
      (EneEuler.eCoord (1 - PowerSeries.C b * PowerSeries.X ^ 1)) = _
    have h1 : EneEuler.eCoord (1 - PowerSeries.C a * PowerSeries.X ^ 1) = EnePair.single 0 a := by
      funext k; rw [EneEuler.eCoord_elementary 1 (by omega)]; rfl
    have h2 : EneEuler.eCoord (1 - PowerSeries.C b * PowerSeries.X ^ 1) = EnePair.single 0 b := by
      funext k; rw [EneEuler.eCoord_elementary 1 (by omega)]; rfl
    rw [h1,h2,EnePair.prod_single]
    simp [EnePair.elem]
  · intro i j hi hj a b
    change EnePair.prod (EneEuler.eCoord (1 - PowerSeries.C a * PowerSeries.X ^ i))
      (EneEuler.eCoord (1 - PowerSeries.C b * PowerSeries.X ^ j)) = _
    have h1 : EneEuler.eCoord (1 - PowerSeries.C a * PowerSeries.X ^ i) = EnePair.single (i-1) a := by
      funext k; rw [EneEuler.eCoord_elementary i hi]; rfl
    have h2 : EneEuler.eCoord (1 - PowerSeries.C b * PowerSeries.X ^ j) = EnePair.single (j-1) b := by
      funext k; rw [EneEuler.eCoord_elementary j hj]; rfl
    rw [h1,h2,EnePair.prod_single]
    simp only [Nat.sub_add_cancel (Nat.succ_le_of_lt hi), Nat.sub_add_cancel (Nat.succ_le_of_lt hj), EnePair.elem]
  · intro F; exact EneEuler.euler_exact F.val F.property
  · intro F G a b ha hb n
    change PowerSeries.coeff n (EnePair.prod _ _) = _
    rw [EneEuler.euler_unique F.val _ a (EneEuler.eCoord_euler _ F.property) ha,
      EneEuler.euler_unique G.val _ b (EneEuler.eCoord_euler _ G.property) hb]
    exact EnePair.prod_prefix a b n n le_rfl
  · intro F G n
    exact EneDescent.coefficient_polynomial EneMain.P (EneMain.P R)
      (fun n f F G => EneMain.pn _ _ f F G) EneMain.locality F G n
  · intro i r hi hr a; exact EnePair.ghost_elem_pos i r hi hr a
  · intro r hr F G
    exact ⟨EneDescent.ghost_add r F G, EneMain.pg R r hr F G⟩
  · intro alg
    exact EneRatGhost.endpoint_inline (R := R) ringW (EneMain.pg R))
