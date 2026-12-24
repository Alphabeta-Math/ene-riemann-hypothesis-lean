import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Proofs.Selection

set_option maxHeartbeats 2000000

/- Lemma 4.6 (Field change and closure), p.17, source paper.tex 1240–1274 https://hexagonmath.org/pdf/2612.02867v1#page=17. Exact endpoint. Descent uses actual degree-n monomial expansion of each power restriction matrix, a base-field linear retraction fixing 1 and explicit polynomial-sized families of restricted tensors. The source's n-th-root estimate follows by polynomial-vs-exponential domination; then the corrected Selection endpoint applied to all old, genuinely normalized and precisely prescribed spectral values gives every extension along the actual ring hom range. Closure follows from the source annihilator argument: a linear functional on power arrays is polynomial, vanishing on S means it vanishes throughout the exact zero locus. Explicit finite exponent profiles bound the span dimension by (n+1)^D instead of the sharper binomial in the paper; this polynomial bound suffices for the same n-th-root limit. Actual same-format folding and scalar maps give the closure bound, including empty S and zero-dimensional formats. No genuine source defect established. TE-002 was a prior translation error in Selection, not a source amendment.
Actual author-cited OpenAI Price/Defs.lean (blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc), Price/Movement.lean (blob 7982d21b9c5d3a14d17ac613a61b0957db43401b), Price/Joint/Convex.lean (blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa) at rev 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0, https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis, inspire explicit local tensor representation and kernel/convex/rank methods only. The proof uses pinned Mathlib 6174942a3eb82a0cae809731eeda21bf09eece8c and registered Selection and its checked local suppliers, never importing or assuming OpenAI proofs. -/
set_option maxHeartbeats 4000000
namespace FCDescent
open SpectralCompact StrictTensor
open scoped BigOperators
noncomputable section
set_option allowUnsafeReducibility true
attribute [local reducible] StrictTensor.power SpectralCompact.tensorProduct SpectralCompact.one
variable {k K J : Type*} [Field k] [Field K] [Fintype J] [DecidableEq J]

def base (i : k →+* K) (U : Tensor k J) : Tensor K J :=
  ⟨U.1, fun x => i (U.2 x)⟩

abbrev Label (U V : Tensor k J) := Σ j : J, Fin (V.1 j) × Fin (U.1 j)

def count (U V : Tensor k J) (j : J) :
    (n : ℕ) → Fin ((power V n).1 j) → Fin ((power U n).1 j) → Label U V → ℕ
  | 0, _, _, _ => 0
  | n+1, y, x, l =>
      count U V j n (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1 l +
      if l = (⟨j, (finProdFinEquiv.symm y).2, (finProdFinEquiv.symm x).2⟩ : Label U V) then 1 else 0

theorem count_le (U V : Tensor k J) (j : J) (n : ℕ)
    (y : Fin ((power V n).1 j)) (x : Fin ((power U n).1 j)) (l : Label U V) :
    count U V j n y x l ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    have h := ih (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1
    split <;> omega

theorem count_sum (U V : Tensor k J) (j : J) (n : ℕ)
    (y : Fin ((power V n).1 j)) (x : Fin ((power U n).1 j)) :
    ∑ l : Label U V, count U V j n y x l = n := by
  classical
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count, Finset.sum_add_distrib]
    rw [ih (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1]
    simp

def ccode (U V : Tensor k J) (j : J) (n : ℕ)
    (y : Fin ((power V n).1 j)) (x : Fin ((power U n).1 j)) :
    Label U V → Fin (n+1) :=
  fun l => ⟨count U V j n y x l, Nat.lt_succ_of_le (count_le U V j n y x l)⟩

def entry {U V : Tensor k J}
    (A : ∀ j, Matrix (Fin (V.1 j)) (Fin (U.1 j)) K) (l : Label U V) : K :=
  A l.1 l.2.1 l.2.2

def pmap {U V : Tensor k J}
    (A : ∀ j, Matrix (Fin (V.1 j)) (Fin (U.1 j)) K) (j : J) :
    (n : ℕ) → Fin ((power V n).1 j) → Fin ((power U n).1 j) → K
  | 0, _, _ => 1
  | n+1, y, x =>
    pmap A j n (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1 *
      A j (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).2

theorem pmap_monomial {U V : Tensor k J}
    (A : ∀ j, Matrix (Fin (V.1 j)) (Fin (U.1 j)) K) (j : J) (n : ℕ)
    (y : Fin ((power V n).1 j)) (x : Fin ((power U n).1 j)) :
    pmap A j n y x = ∏ l : Label U V, entry A l ^ count U V j n y x l := by
  classical
  induction n with
  | zero => simp [pmap,count]
  | succ n ih =>
    rw [pmap, ih (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm x).1]
    simp only [count,pow_add,Finset.prod_mul_distrib]
    congr 1
    simp [pow_ite, entry, Finset.prod_ite_eq']

theorem formula {U V : Tensor k J} (i : k →+* K)
    (A : ∀ j, Matrix (Fin (V.1 j)) (Fin (U.1 j)) K)
    (hA : ∀ y, i (V.2 y) = ∑ x, i (U.2 x) * ∏ j, A j (y j) (x j))
    (n : ℕ) (y : ∀ j, Fin ((power V n).1 j)) :
    i ((power V n).2 y) =
      ∑ x, i ((power U n).2 x) * ∏ j, pmap A j n (y j) (x j) := by
  classical
  induction n with
  | zero =>
    change (i 1) = ∑ x : (∀ j : J, Fin 1), i 1 * ∏ j, (1 : K)
    simp only [map_one,one_mul,Finset.prod_const_one,Finset.sum_const]
    change (1 : K) = Fintype.card (∀ j : J, Fin 1) • (1 : K)
    simp
  | succ n ih =>
    let z1 := fun j => (finProdFinEquiv.symm (y j)).1
    let z2 := fun j => (finProdFinEquiv.symm (y j)).2
    change i ((power V n).2 z1 * V.2 z2) = _
    rw [map_mul,ih z1,hA z2,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : ((j:J) → Fin ((power U n).1 j)) × ((j:J) → Fin (U.1 j)) ≃
        ((j:J) → Fin ((power U (n+1)).1 j)) :=
      { toFun := fun p j => finProdFinEquiv (p.1 j,p.2 j)
        invFun := fun x => (fun j => (finProdFinEquiv.symm (x j)).1,fun j => (finProdFinEquiv.symm (x j)).2)
        left_inv := by intro p; apply Prod.ext <;> funext j <;> simp
        right_inv := by intro x; funext j; exact finProdFinEquiv.apply_symm_apply (x j) }
    let f := fun p : ((j:J) → Fin ((power U n).1 j)) × ((j:J) → Fin (U.1 j)) =>
      (i ((power U n).2 p.1) * ∏ j, pmap A j n (z1 j) (p.1 j)) *
      (i (U.2 p.2) * ∏ j, A j (z2 j) (p.2 j))
    change (∑ x, ∑ z, f (x,z)) = _
    rw [← Fintype.sum_prod_type f]
    apply Fintype.sum_equiv e
    intro p
    change _ = i ((power U n).2 (fun j => (finProdFinEquiv.symm (e p j)).1) *
        U.2 (fun j => (finProdFinEquiv.symm (e p j)).2)) *
        ∏ j, (pmap A j n (z1 j) (finProdFinEquiv.symm (e p j)).1 *
          A j (z2 j) (finProdFinEquiv.symm (e p j)).2)
    have he (j : J) : finProdFinEquiv.symm (e p j) = (p.1 j,p.2 j) :=
      finProdFinEquiv.symm_apply_apply _
    simp only [f,he,Finset.prod_mul_distrib,map_mul]
    ring

variable [Nonempty J]

abbrev Index (U V : Tensor k J) (n : ℕ) := J → Label U V → Fin (n+1)

def mono {U V : Tensor k J}
    (A : ∀ j, Matrix (Fin (V.1 j)) (Fin (U.1 j)) K)
    (n : ℕ) (a : Index U V n) : K :=
  ∏ j, ∏ l, entry A l ^ (a j l).val

theorem prod_pmap {U V : Tensor k J}
    (A : ∀ j, Matrix (Fin (V.1 j)) (Fin (U.1 j)) K)
    (n : ℕ) (y : ∀ j, Fin ((power V n).1 j)) (x : ∀ j, Fin ((power U n).1 j)) :
    (∏ j, pmap A j n (y j) (x j)) =
      mono A n (fun j => ccode U V j n (y j) (x j)) := by
  unfold mono
  apply Finset.prod_congr rfl
  intro j hj
  exact pmap_monomial A j n (y j) (x j)

theorem prod_select (j₀ : J) (c : k) {α : Type*} [DecidableEq α]
    (a b : J → α) :
    (∏ j, if a j = b j then if j = j₀ then c else 1 else 0) =
      if a = b then c else 0 := by
  classical
  by_cases h : a = b
  · subst b
    simp only [if_pos rfl]
    rw [Finset.prod_eq_single j₀]
    · simp
    · intro j hj hne
      simp [hne]
    · simp
  · rw [if_neg h]
    obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := by
      contrapose! h
      exact funext h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem expansion (i : k →+* K) (U V : Tensor k J)
    (h : restricts (base i U) (base i V)) (n : ℕ) :
    ∃ W : Index U V n → (∀ j, Fin ((power V n).1 j)) → k,
      (∀ a, restricts (power U n) ⟨(power V n).1,W a⟩) ∧
      ∀ y, (power V n).2 y = ∑ a, W a y := by
  classical
  letI : Algebra k K := i.toAlgebra
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (x := (1 : K)) one_ne_zero
  have hf (r : k) (z : K) : φ (i r * z) = r * φ z := by
    change φ (algebraMap k K r * z) = r * φ z
    rw [← Algebra.smul_def,map_smul]
    rfl
  have hfix (r : k) : φ (i r) = r := by
    rw [← mul_one (i r),hf,hφ,mul_one]
  obtain ⟨A,hA⟩ := h
  change (∀ j, Matrix (Fin (V.1 j)) (Fin (U.1 j)) K) at A
  change ∀ y, i (V.2 y) = ∑ x, i (U.2 x) * ∏ j, A j (y j) (x j) at hA
  let j₀ : J := Classical.choice ‹Nonempty J›
  let M (a : Index U V n) (j : J) (y : Fin ((power V n).1 j))
      (x : Fin ((power U n).1 j)) : k :=
    if a j = ccode U V j n y x then if j = j₀ then φ (mono A n a) else 1 else 0
  refine ⟨fun a y => ∑ x, (power U n).2 x * ∏ j, M a j (y j) (x j), ?_, ?_⟩
  · intro a
    exact ⟨M a,fun _ => rfl⟩
  · intro y
    have hh : (power V n).2 y =
        ∑ x, (power U n).2 x * φ (mono A n (fun j => ccode U V j n (y j) (x j))) := by
      calc
        (power V n).2 y = φ (i ((power V n).2 y)) := (hfix _).symm
        _ = φ (∑ x, i ((power U n).2 x) * ∏ j, pmap (U := U) (V := V) A j n (y j) (x j)) :=
          congrArg φ (formula i A hA n y)
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [hf,prod_pmap (U := U) (V := V) A n y x]
    rw [hh,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    simp_rw [M,prod_select,← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (fun j => ccode U V j n (y j) (x j))]
    · simp
    · intro a ha hne
      simp [hne]
    · simp

theorem expansion_fin (i : k →+* K) (U V : Tensor k J)
    (h : restricts (base i U) (base i V)) :
    ∃ r : Nat, ∀ n : Nat, 0<n →
      ∃ m : Nat, m≤(n+1)^r ∧
        ∃ X : Fin m → (∀ j, Fin ((power V n).1 j)) → k,
          (power V n).2 = ∑ a, X a ∧
          ∀ a, restricts (power U n) ⟨(power V n).1, X a⟩ := by
  classical
  refine ⟨Fintype.card (Label U V) * Fintype.card J,?_⟩
  intro n hn
  obtain ⟨W,hW,hEq⟩ := expansion i U V h n
  let m := Fintype.card (Index U V n)
  let e := (Fintype.equivFin (Index U V n)).symm
  refine ⟨m, ?_, fun a => W (e a), ?_, fun a => hW (e a)⟩
  · simp [m,Fintype.card_fun,pow_mul]
  · funext y
    rw [Finset.sum_apply,hEq]
    exact Fintype.sum_equiv e.symm _ _ (fun a => by simp)


end
end FCDescent
noncomputable section
open scoped BigOperators
namespace FCExt
open SpectralCompact
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] {J : Type w} [Fintype J] [DecidableEq J]
def mapT (ι : k →+* K) (U : Tensor k J) : Tensor K J := ⟨U.1,fun x => ι (U.2 x)⟩
theorem map_restrict (ι : k →+* K) (U V : Tensor k J) (h : restricts U V) :
    restricts (mapT ι U) (mapT ι V) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨fun j y x => ι (M j y x),?_⟩
  intro y
  change ι (V.2 y) = _
  rw [hM y,map_sum]
  simp only [map_mul,map_prod,mapT]
  congr!
def mapQ (ι : k →+* K) : Quot (@equivalent k J _ _ _) → Quot (@equivalent K J _ _ _) :=
  Quot.lift (fun U => cl (mapT ι U)) (fun U V h => Quot.sound ⟨map_restrict ι U V h.1,map_restrict ι V U h.2⟩)
@[simp] lemma mapQ_cl (ι : k →+* K) (U : Tensor k J) : mapQ ι (cl U) = cl (mapT ι U) := rfl
@[simp] lemma map_zero (ι : k →+* K) : mapT ι (zero : Tensor k J) = zero := by
  unfold mapT zero
  simp
@[simp] lemma map_one (ι : k →+* K) : mapT ι (one : Tensor k J) = one := by
  unfold mapT one
  simp
@[simp] lemma map_sum (ι : k →+* K) (U V : Tensor k J) :
    mapT ι (directSum U V) = directSum (mapT ι U) (mapT ι V) := by
  unfold mapT directSum
  congr 1
  funext a
  dsimp only
  by_cases hl : ∀ j : J,(a j).val < U.1 j
  · simp [hl]
  · by_cases hr : ∀ j : J,U.1 j ≤ (a j).val <;> simp [hl,hr]
@[simp] lemma map_mul (ι : k →+* K) (U V : Tensor k J) :
    mapT ι (tensorProduct U V) = tensorProduct (mapT ι U) (mapT ι V) := by
  unfold mapT tensorProduct
  simp
@[simp] lemma map_power (ι : k →+* K) (U : Tensor k J) (n : Nat) :
    mapT ι (StrictTensor.power U n) = StrictTensor.power (mapT ι U) n := by
  induction n with
  | zero => exact map_one ι
  | succ n ih => exact (map_mul ι (StrictTensor.power U n) U).trans (by rw [ih]; rfl)
@[simp] lemma map_diag (ι : k →+* K) (r : Nat) :
    mapT ι (D (k:=k) (J:=J) r) = D r := by
  unfold mapT D
  congr 1
  funext a
  dsimp only
  by_cases h : ∀ j l : J,a j=a l <;> simp [h]
@[simp] lemma map_comp {R : Type*} [Field R] (f : K →+* R) (g : k →+* K) (U : Tensor k J) :
    mapT f (mapT g U) = mapT (f.comp g) U := rfl
@[simp] lemma map_id (U : Tensor k J) : mapT (RingHom.id k) U = U := by cases U; rfl
lemma value_power (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F ∈ SpectralCompact.spectrum)
    (U : Tensor k J) (n : Nat) : F (cl (StrictTensor.power U n)) = F (cl U)^n := by
  induction n with
  | zero => exact hF.2.1
  | succ n ih =>
    change F (cl (tensorProduct (StrictTensor.power U n) U)) = _
    rw [hF.2.2.2.1,ih,pow_succ]
lemma value_sum_le [Nonempty J] (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F∈SpectralCompact.spectrum)
    (d : J→Nat) {I : Type*} (s : Finset I) (X : I→(∀ j,Fin (d j))→k) :
    F (cl ⟨d,∑ i∈s,X i⟩) ≤ ∑ i∈s,F (cl ⟨d,X i⟩) :=
  SWNormalize.F_sum_le F hF d s X
theorem le_of_poly_pow (a b : NNReal) (r : Nat)
    (h : ∀ n : Nat, 0<n → a^n ≤ ((n+1:Nat):NNReal)^r*b^n) : a≤b := by
  by_contra! hab
  have ha : 0<a := zero_le.trans_lt hab
  have hb : 0<b := by
    by_contra! hn
    have hh := h 1 (by decide)
    rw [le_antisymm hn zero_le] at hh
    simp at hh
    exact ha.ne' hh
  let q : ℝ := (a:ℝ)/(b:ℝ)
  have hq : 1<q := (one_lt_div (by exact_mod_cast hb)).2 (by exact_mod_cast hab)
  have hl := tendsto_pow_const_div_const_pow_of_one_lt r hq
  have hv : ∀ᶠ n : Nat in Filter.atTop, (n:ℝ)^r / q^n < 1/(2:ℝ)^r :=
    hl.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hv
  let n := max N 1
  have hn : 0<n := by omega
  have hsmall := hN n (le_max_left ..)
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : ((n:ℝ)+1)^r ≤ (2*(n:ℝ))^r :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hlarge := h n hn
  have hlargeR : (a:ℝ)^n ≤ ((n:ℝ)+1)^r * (b:ℝ)^n := by exact_mod_cast hlarge
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hratio : q^n ≤ ((n:ℝ)+1)^r := by
    dsimp [q]
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hbR n)).2 hlargeR
  rw [div_lt_iff₀ (pow_pos (lt_trans zero_lt_one hq) n)] at hsmall
  have hsmall' : (2:ℝ)^r*(n:ℝ)^r < q^n := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) r)] at hsmall
    nlinarith
  rw [mul_pow] at hc
  exact (hsmall'.not_ge (hratio.trans hc))
theorem descent_of_expansion [Nonempty J] (ι : k →+* K)
    (F : Quot (@equivalent k J _ _ _) → NNReal) (hF : F∈SpectralCompact.spectrum)
    (U V : Tensor k J)
    (hex : ∃ r : Nat,∀ n : Nat,0<n → ∃ m : Nat,m≤(n+1)^r ∧
      ∃ X : Fin m → (∀ j,Fin ((StrictTensor.power V n).1 j))→k,
      (StrictTensor.power V n).2 = ∑ i,X i ∧
      ∀ i,restricts (StrictTensor.power U n) ⟨_,X i⟩) :
    F (cl V) ≤ F (cl U) := by
  obtain ⟨r,hr⟩ := hex
  apply le_of_poly_pow _ _ r
  intro n hn
  obtain ⟨m,hm,X,hX,hrest⟩ := hr n hn
  rw [← value_power F hF U n,← value_power F hF V n]
  have hh := value_sum_le F hF (StrictTensor.power V n).1 Finset.univ X
  have hEq : (⟨(StrictTensor.power V n).1,∑ i,X i⟩ : Tensor k J) = StrictTensor.power V n :=
    Sigma.ext rfl (heq_of_eq hX.symm)
  rw [hEq] at hh
  refine hh.trans ((Finset.sum_le_sum fun i _ => hF.2.2.2.2 _ _ (hrest i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm' : (m:NNReal) ≤ ((n+1:Nat):NNReal)^r := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right hm' zero_le
end FCExt
end

noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000
namespace FCExt
open SpectralCompact
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] {J : Type w} [Fintype J]
local instance : DecidableEq J := Classical.decEq J
abbrev Point (k : Type*) (J : Type*) [Field k] [Fintype J] [DecidableEq J] :=
  Quot (@equivalent k J _ _ _) → NNReal
lemma map_nonzero [Nonempty J] (ι : k →+* K) (U : Tensor k J)
    (hU : cl U ≠ cl (zero : Tensor k J)) : cl (mapT ι U) ≠ cl (zero : Tensor K J) := by
  intro hh
  apply hU
  apply (SeparationTensorBridge.zero_iff U).2
  have hz := (SeparationTensorBridge.zero_iff (mapT ι U)).1 hh
  funext a
  have hh' : ι (U.2 a) = 0 := congrFun hz a
  exact ι.injective (hh'.trans (_root_.map_zero ι).symm)
lemma map_spectral (ι : k →+* K) (F : Point K J) (hF : F ∈ SpectralCompact.spectrum) :
    (F ∘ mapQ ι : Point k J) ∈ SpectralCompact.spectrum := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [Function.comp_def] using hF.1
  · simpa [Function.comp_def] using hF.2.1
  · intro U V
    simpa [Function.comp_def] using hF.2.2.1 (mapT ι U) (mapT ι V)
  · intro U V
    simpa [Function.comp_def] using hF.2.2.2.1 (mapT ι U) (mapT ι V)
  · intro U V h
    exact hF.2.2.2.2 _ _ (map_restrict ι U V h)
def oldBounds (S : Subfield K) (F : Point ↥S J) : SelectionSpectral.Bounds (k:=K) (J:=J) :=
  {e | ∃ U : Tensor ↥S J,cl U ≠ cl (zero : Tensor ↥S J) ∧
      e=(cl (mapT S.subtype U),Real.log (F (cl U) : ℝ))}
lemma old_nz [Nonempty J] (S : Subfield K) (F : Point ↥S J)
    (e : Quot (@equivalent K J _ _ _) × ℝ) (he : e∈oldBounds S F) :
    e.1 ≠ cl (zero : Tensor K J) := by
  obtain ⟨U,hU,rfl⟩ := he
  exact map_nonzero S.subtype U hU
lemma old_anchor [Nonempty J] (S : Subfield K) (F : Point ↥S J) (hF : F∈SpectralCompact.spectrum) :
    ∃ e∈oldBounds S F,0<e.2 := by
  have hz : cl (D (k:=↥S) (J:=J) 2) ≠ cl (zero : Tensor ↥S J) := by
    intro hh
    have h := congrArg F hh
    rw [D_eval hF,hF.1] at h
    norm_num at h
  refine ⟨(cl (mapT S.subtype (D (k:=↥S) (J:=J) 2)),Real.log (F (cl (D (k:=↥S) (J:=J) 2)):ℝ)),⟨D 2,hz,rfl⟩,?_⟩
  rw [D_eval hF]
  norm_num [Real.log_pos (by norm_num : (1:ℝ)<2)]
lemma mul_class_eq [Nonempty J] (U U' V V' : Tensor k J) (hu : cl U=cl U') (hv : cl V=cl V') :
    cl (tensorProduct U V)=cl (tensorProduct U' V') := by
  rw [← StrictTensor.actualMul_cl,← StrictTensor.actualMul_cl,hu,hv]
lemma power_class_eq [Nonempty J] (U V : Tensor k J) (h : cl U=cl V) (n : Nat) :
    cl (StrictTensor.power U n)=cl (StrictTensor.power V n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact mul_class_eq _ _ _ _ ih h
lemma old_product [Nonempty J] (S : Subfield K) (F : Point ↥S J) (hF : F∈SpectralCompact.spectrum)
    (l : List (SelectionSpectral.Entry (k:=K) (J:=J)))
    (hl : ∀ e∈l,(cl e.1,e.2)∈oldBounds S F) :
    ∃ U : Tensor ↥S J, cl (mapT S.subtype U)=cl (SelectionSpectral.prodEntries l) ∧
      cl U ≠ cl (zero : Tensor ↥S J) ∧
      Real.log (F (cl U):ℝ)=SelectionApprox.sumVals l Prod.snd := by
  induction l with
  | nil =>
    refine ⟨one,by simp [SelectionSpectral.prodEntries],?_,?_⟩
    · intro hh
      have he := congrArg F hh
      rw [hF.2.1,hF.1] at he
      exact one_ne_zero he
    · simp [SelectionApprox.sumVals,hF.2.1]
  | cons a l ih =>
    obtain ⟨A,hA,hAc⟩ := hl a List.mem_cons_self
    obtain ⟨U,hU,hz,hlog⟩ := ih (fun e he=>hl e (List.mem_cons_of_mem _ he))
    have hcl : cl (mapT S.subtype A)=cl a.1 := (congrArg Prod.fst hAc).symm
    have hlogA : Real.log (F (cl A):ℝ)=a.2 := (congrArg Prod.snd hAc).symm
    have hposA := SelectionSpectral.Fpos F hF A hA
    have hposU := SelectionSpectral.Fpos F hF U hz
    refine ⟨tensorProduct A U, ?_, ?_,?_⟩
    · rw [map_mul]
      exact mul_class_eq _ _ _ _ hcl hU
    · intro hh
      have he := congrArg F hh
      rw [hF.2.2.2.1,hF.1] at he
      exact (mul_pos (by exact_mod_cast hposA) (by exact_mod_cast hposU)).ne' he
    · rw [hF.2.2.2.1,NNReal.coe_mul,Real.log_mul hposA.ne' hposU.ne',hlogA,hlog]
      rfl
lemma compare_of_descent [Nonempty J] (S : Subfield K) (F : Point ↥S J) (hF : F∈SpectralCompact.spectrum)
    (desc : ∀ U V : Tensor ↥S J,restricts (mapT S.subtype U) (mapT S.subtype V) → F (cl V)≤F (cl U))
    (u l : List (SelectionSpectral.Entry (k:=K) (J:=J)))
    (hu : ∀ e∈u,(cl e.1,e.2)∈oldBounds S F)
    (hl : ∀ e∈l,(cl e.1,e.2)∈oldBounds S F)
    (hC : ∃ C : Nat,1≤C ∧ ∀ j : Nat,1≤j →
      restricts (tensorProduct (D C) (StrictTensor.power (SelectionSpectral.prodEntries u) j))
        (StrictTensor.power (SelectionSpectral.prodEntries l) j)) :
    SelectionApprox.sumVals l Prod.snd ≤ SelectionApprox.sumVals u Prod.snd := by
  obtain ⟨U,hU,hnzU,hlogU⟩ := old_product S F hF u hu
  obtain ⟨L,hL,hnzL,hlogL⟩ := old_product S F hF l hl
  obtain ⟨C,hCp,hC⟩ := hC
  have hle : F (cl L) ≤ F (cl U) := by
    apply le_of_poly_pow _ _ C
    intro n hn
    have hu' := power_class_eq _ _ hU n
    have hl' := power_class_eq _ _ hL n
    have hU' : cl (mapT S.subtype (tensorProduct (D C) (StrictTensor.power U n))) =
        cl (tensorProduct (D C) (StrictTensor.power (SelectionSpectral.prodEntries u) n)) := by
      rw [map_mul,map_diag,map_power]
      exact mul_class_eq _ _ _ _ rfl hu'
    have hL' : cl (mapT S.subtype (StrictTensor.power L n)) =
        cl (StrictTensor.power (SelectionSpectral.prodEntries l) n) := by rw [map_power]; exact hl'
    have hUV := SeparationTensorBridge.restrict_trans _ _ _
      ((StrictTensor.class_eq_iff _ _).mp hU').1
      (SeparationTensorBridge.restrict_trans _ _ _ (hC n hn)
        ((StrictTensor.class_eq_iff _ _).mp hL').2)
    have hh := desc _ _ hUV
    rw [value_power F hF L n,hF.2.2.2.1,D_eval hF,value_power F hF U n] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    have hm : C ≤ (n+1)^C := by
      exact (show C<2^C from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega : 2≤n+1) _)
    exact_mod_cast hm
  rw [← hlogL,← hlogU]
  exact Real.log_le_log (SelectionSpectral.Fpos F hF L hnzL) (by exact_mod_cast hle)
end FCExt
end

noncomputable section
open scoped BigOperators
set_option maxHeartbeats 3000000
namespace FCExt
open SpectralCompact
universe u w
variable {k : Type u} [Field k] {J : Type w} [Fintype J] [DecidableEq J]
lemma diag_univ (r : Nat) :
    SpectralWidthBase.diagonal (k:=k) (Finset.univ : Finset J) r = D r := by
  classical
  unfold SpectralWidthBase.diagonal D
  have hd : (fun j : J => if j ∈ (Finset.univ : Finset J) then r else 1) = (fun _ => r) := by funext j; simp
  generalize hdd : (fun j : J => if j ∈ (Finset.univ : Finset J) then r else 1) = d
  rw [hd] at hdd
  subst d
  congr 1
  funext a
  congr 1
  apply propext
  constructor
  · intro h i j
    apply Fin.ext
    exact h ⟨i,Finset.mem_univ _⟩ ⟨j,Finset.mem_univ _⟩
  · intro h i j
    exact congrArg Fin.val (h i.val j.val)
lemma width_univ [Nonempty J] (F : Point k J) (hF : F ∈ SpectralCompact.spectrum) :
    SpectralWidthBase.width F (Finset.univ : Finset J) = 1 := by
  unfold SpectralWidthBase.width SpectralWidthBase.logValue
  rw [diag_univ]
  change Real.log (F (cl (D 2)):ℝ) / Real.log 2 = 1
  rw [D_eval hF]
  norm_num [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)]
def localT (U : Tensor k J) : Tensor k ↥(Finset.univ : Finset J) :=
  ⟨fun j => U.1 j.val, fun a => U.2 (fun j => a ⟨j,Finset.mem_univ _⟩)⟩
lemma embed_local (U : Tensor k J) :
    cl (SpectralWidthBase.embed Finset.univ (localT U)) = cl U := by
  apply SWNormalize.class_congr
  case h =>
    funext j
    simp [SpectralWidthBase.embed,localT]
  case hv =>
    intro y
    unfold SpectralWidthBase.embed localT
    dsimp only
    congr 1
lemma full_norm [Nonempty J] (hJ : 2 ≤ Fintype.card J) (F : Point k J)
    (hF : F∈SpectralCompact.spectrum) :
    ∃ G : Point k ↥(Finset.univ : Finset J), G∈SpectralCompact.spectrum ∧
      ∀ X : Tensor k ↥(Finset.univ : Finset J), G (cl X) = F (cl (SpectralWidthBase.embed Finset.univ X)) := by
  classical
  let B : Finset J := Finset.univ
  have hB : B.Nonempty := Finset.univ_nonempty
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  have hw : SpectralWidthBase.width F B = 1 := width_univ F hF
  have hpos (U : Tensor k J) (hnz : U.2≠0) :
      0 < F (cl U) := by
    have hh := hF.2.2.2.2 U one (SeparationTensorBridge.restrict_one U hnz)
    rw [hF.2.1] at hh
    exact zero_lt_one.trans_le hh
  have hd (r : Nat) (hr : 0<r) : (F (SpectralWidthBase.tensorClass J (SpectralWidthBase.diagonal B r)):ℝ) =
      Real.rpow (r:ℝ) (SpectralWidthBase.width F B) := by
    change (F (cl (SpectralWidthBase.diagonal (Finset.univ : Finset J) r)):ℝ) =
      (r:ℝ) ^ (SpectralWidthBase.width F B)
    rw [hw,Real.rpow_one]
    rw [diag_univ,D_eval hF]
    rfl
  obtain ⟨G,hG,hGval⟩ := SWNormalize.normalization F hF hJ hpos B hB (by rw [hw]; norm_num) hd
  refine ⟨G,hG,?_⟩
  intro X
  by_cases hz : cl X = cl (zero : Tensor k ↥B)
  · have hzero : G (cl (zero : Tensor k ↥B)) = 0 := hG.1
    rw [hz,hzero]
    have he := SWNormalize.embed_value_respect F hF B X zero ((StrictTensor.class_eq_iff _ _).1 hz)
    exact (he.trans (SWNormalize.F_embed_zero F hF B hB)).symm
  · have hh := hGval X hz
    rw [hw,div_one] at hh
    unfold SpectralWidthBase.logValue at hh
    have hX : X.2≠0 := fun h=>hz ((SeparationTensorBridge.zero_iff X).2 h)
    have hE : (SpectralWidthBase.embed B X).2≠0 := (SWNormalize.embed_ne_zero_iff B X).2 hX
    have hp : 0 < (F (cl (SpectralWidthBase.embed B X)):ℝ) := by exact_mod_cast hpos _ hE
    change (G (cl X):ℝ) = Real.exp (Real.log (F (cl (SpectralWidthBase.embed B X)):ℝ)) at hh
    rw [Real.exp_log hp] at hh
    exact_mod_cast hh
end FCExt
end

noncomputable section
open scoped BigOperators
set_option maxHeartbeats 3000000
namespace FCExt
open SpectralCompact
open SelectionCompact.Literal (Test)
universe v w
variable {K : Type v} [Field K] {J : Type w} [Fintype J]
local instance : DecidableEq J := Classical.decEq J
lemma extT_eq (S : Subfield K) (B : Finset J) (X : Tensor ↥S ↥B) :
    SelBridge.extT B S X = mapT S.subtype (SpectralWidthBase.embed B X) := rfl
theorem extend_subfield (hJ : 2 ≤ Fintype.card J) (S : Subfield K)
    (F : Point ↥S J) (hF : F∈SpectralCompact.spectrum)
    (desc : ∀ U V : Tensor ↥S J,
        restricts (mapT S.subtype U) (mapT S.subtype V) → F (cl V)≤F (cl U)) :
    ∃ G : Point K J,G∈SpectralCompact.spectrum ∧
      ∀ U : Tensor ↥S J,G (cl (mapT S.subtype U))=F (cl U) := by
  letI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let E : SelectionSpectral.Bounds (k:=K) (J:=J) := oldBounds S F
  have hne : (SpectralCompact.spectrum (k:=K) (J:=J)).Nonempty :=
    (SpectralCompactnessAndFlattenings K J hJ).2.1
  have hcomp := SpectralCompact.compact (k:=K) (J:=J)
  have hnz (e : Quot (@equivalent K J _ _ _) × ℝ) (he : e∈E∪E) :
      e.1 ≠ cl (zero : Tensor K J) :=
    old_nz S F e (by simpa using he)
  obtain ⟨G,hG,_,_,hScale⟩ := SelFinish.finish K J hJ
    SpectralCompact.spectrum E E hne hcomp (fun _ h=>h) hnz (old_anchor S F hF)
    (Or.inr ⟨rfl,by
      intro u l hu hl hC
      apply compare_of_descent S F hF desc u l hu hl
      obtain ⟨C,hC,hp⟩ := hC
      refine ⟨C,hC,?_⟩
      intro n hn
      have hd : (⟨fun _=>C,fun x=>@ite K (∀ i j:J,x i=x j) (Classical.propDecidable _) 1 0⟩ : Tensor K J) = D C := by
        unfold D
        congr 1
        funext a
        by_cases h : ∀ i j:J,a i=a j <;> simp [h]
      have hh := hp n hn
      change restricts (tensorProduct
        (⟨fun _=>C,fun x=>@ite K (∀ i j:J,x i=x j) (Classical.propDecidable _) 1 0⟩ : Tensor K J)
        (StrictTensor.power (SelectionSpectral.prodEntries u) n))
        (StrictTensor.power (SelectionSpectral.prodEntries l) n) at hh
      rwa [hd] at hh⟩)
    ∅ ([],[]) (by simp) (by simp)
  refine ⟨G,hG,?_⟩
  let B : Finset J := Finset.univ
  have hB : B.Nonempty := Finset.univ_nonempty
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  obtain ⟨F0,hF0,hF0val⟩ := full_norm hJ F hF
  let H : Quot (@equivalent ↥S ↥B _ _ _) → ℝ := fun q => Real.log (F0 q:ℝ)
  have hd : SelBridge.diag B S 2 = D (k:=↥S) (J:=↥B) 2 := by
    unfold SelBridge.diag D
    congr 1
    funext a
    by_cases h : ∀ i j : ↥B,a i=a j <;> simp [h]
  have hw : SelBridge.w B S H = 1 := by
    unfold SelBridge.w SelBridge.hv H
    rw [hd]
    change Real.log (F0 (cl (D 2)):ℝ)/Real.log 2=1
    rw [D_eval hF0]
    norm_num [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)]
  have hW : SpectralWidthBase.logValue G (SelBridge.extT B S (SelBridge.diag B S 2))/Real.log 2=1 := by
    rw [SelBridge.ext_diag]
    exact width_univ G hG
  have hmem (X : Tensor ↥S ↥B) (hX : cl X ≠ cl (zero : Tensor ↥S ↥B)) :
      (cl (SelBridge.extT B S X),H (cl X)) ∈ E ∧ (cl (SelBridge.extT B S X),H (cl X))∈E := by
    have he : cl (SpectralWidthBase.embed B X) ≠ cl (zero : Tensor ↥S J) := by
      intro hz
      apply hX
      exact (SeparationTensorBridge.zero_iff X).2
        (by by_contra! h; exact ((SWNormalize.embed_ne_zero_iff B X).2 h) ((SeparationTensorBridge.zero_iff _).1 hz))
    have hh : (cl (SelBridge.extT B S X),H (cl X)) ∈ E := by
      refine ⟨SpectralWidthBase.embed B X,he,?_⟩
      rw [extT_eq]
      congr 1
      unfold H
      rw [hF0val]
    exact ⟨hh,hh⟩
  have hsc (X : Tensor ↥S ↥B) (hX : cl X ≠ cl (zero : Tensor ↥S ↥B)) :
      SpectralWidthBase.logValue G (SelBridge.extT B S X) = H (cl X) := by
    have hh := hScale B S H hB (show 0 < SelBridge.w B S H from by rw [hw]; norm_num) hmem
      ⟨F0,hF0,by intro X hX; change H (cl X) = H (cl X) / SelBridge.w B S H; rw [hw,div_one]⟩ X hX
    change SpectralWidthBase.logValue G (SelBridge.extT B S X) =
      (SpectralWidthBase.logValue G (SelBridge.extT B S (SelBridge.diag B S 2))/Real.log 2) * H (cl X) /
        SelBridge.w B S H at hh
    rwa [hW,hw,one_mul,div_one] at hh
  intro U
  by_cases hnz : cl U = cl (zero : Tensor ↥S J)
  · rw [← mapQ_cl S.subtype U,hnz,mapQ_cl,map_zero,hG.1,hF.1]
  · let X := localT U
    have hX : cl X ≠ cl (zero : Tensor ↥S ↥B) := by
      intro hz
      have he := embed_local U
      have hf := SWNormalize.embed_value_respect F hF B X zero ((StrictTensor.class_eq_iff _ _).1 hz)
      change F (cl (SpectralWidthBase.embed B X)) = F (cl (SpectralWidthBase.embed B zero)) at hf
      have hzF : F (cl (SpectralWidthBase.embed B (zero : Tensor ↥S ↥B))) = 0 := SWNormalize.F_embed_zero F hF B hB
      rw [hzF,he] at hf
      exact (SelectionSpectral.Fpos F hF U hnz).ne' (by exact_mod_cast hf)
    have hh := hsc X hX
    unfold SpectralWidthBase.logValue H at hh
    rw [hF0val,embed_local] at hh
    have hcl : cl (SelBridge.extT B S X) = cl (mapT S.subtype U) := by
      rw [extT_eq,← mapQ_cl,← mapQ_cl,embed_local]
    change Real.log (G (cl (SelBridge.extT B S X)):ℝ)=Real.log (F (cl U):ℝ) at hh
    rw [hcl] at hh
    exact NNReal.coe_injective (Real.log_injOn_pos (SelectionSpectral.Fpos G hG _ (map_nonzero S.subtype U hnz))
      (SelectionSpectral.Fpos F hF U hnz) hh)
theorem extend_ringHom {k : Type*} [Field k] (hJ : 2 ≤ Fintype.card J)
    (ι : k →+* K) (F : Point k J) (hF : F ∈ SpectralCompact.spectrum)
    (desc : ∀ U V : Tensor ↥ι.fieldRange J,
      restricts (mapT ι.fieldRange.subtype U) (mapT ι.fieldRange.subtype V) →
        F (cl (mapT ι.rangeRestrictFieldEquiv.symm.toRingHom V)) ≤
          F (cl (mapT ι.rangeRestrictFieldEquiv.symm.toRingHom U))) :
    ∃ G : Point K J,G∈SpectralCompact.spectrum ∧
      ∀ U : Tensor k J,G (cl (mapT ι U))=F (cl U) := by
  let e := ι.rangeRestrictFieldEquiv
  let F' : Point ↥ι.fieldRange J := F ∘ mapQ e.symm.toRingHom
  have hF' : F' ∈ SpectralCompact.spectrum := map_spectral e.symm.toRingHom F hF
  obtain ⟨G,hG,he⟩ := extend_subfield hJ ι.fieldRange F' hF' desc
  refine ⟨G,hG,?_⟩
  intro U
  have hh := he (mapT e.toRingHom U)
  change G (cl (mapT ι.fieldRange.subtype (mapT e.toRingHom U))) =
    F (cl (mapT e.symm.toRingHom (mapT e.toRingHom U))) at hh
  rw [map_comp,map_comp] at hh
  have h1 : ι.fieldRange.subtype.comp e.toRingHom = ι := by ext x; rfl
  have h2 : e.symm.toRingHom.comp e.toRingHom = RingHom.id k := by
    ext x
    exact e.symm_apply_apply x
  rwa [h1,h2,map_id] at hh

end FCExt

end

noncomputable section
open Classical BigOperators
namespace FieldClosure
universe u v
variable {K : Type u} [Field K] {A : Type v} [Fintype A]
abbrev Words (A : Type v) (n : ℕ) := Fin n → A
abbrev Profile (A : Type v) (n : ℕ) := A → Fin (n+1)
def powerArray (n : ℕ) (U : A → K) : Words A n → K :=
  fun x => ∏ i, U (x i)

def profile (n : ℕ) (x : Words A n) : Profile A n :=
  fun a => ⟨Fintype.card {i : Fin n // x i = a},
    Nat.lt_succ_of_le (by
      have h := Fintype.card_le_of_injective
        (fun i : {i : Fin n // x i = a} => i.val) Subtype.val_injective
      simpa using h)⟩

def monomialArray (n : ℕ) (U : A → K) : Profile A n → K :=
  fun p => ∏ a, U a ^ (p a).val

def profilePull (n : ℕ) : (Profile A n → K) →ₗ[K] (Words A n → K) :=
  { toFun := fun f x => f (profile n x)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem power_eq_pull (n : ℕ) (U : A → K) :
    powerArray n U = profilePull n (monomialArray n U) := by
  funext x
  change (∏ i, U (x i)) = ∏ a, U a ^ Fintype.card {i : Fin n // x i = a}
  rw [← Fintype.prod_fiberwise' x U]
  congr 1
  funext a
  simp

def powerSpan (S : Set (A → K)) (n : ℕ) : Submodule K (Words A n → K) :=
  Submodule.span K (powerArray n '' S)

theorem span_le_range (S : Set (A → K)) (n : ℕ) :
    powerSpan S n ≤ LinearMap.range (profilePull (A:=A) (K:=K) n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨U,hU,rfl⟩
  exact ⟨monomialArray n U, (power_eq_pull n U).symm⟩

theorem span_finrank (S : Set (A → K)) (n : ℕ) :
    Module.finrank K (powerSpan S n) ≤ (n+1) ^ Fintype.card A := by
  apply (Submodule.finrank_mono (span_le_range S n)).trans
  apply (LinearMap.finrank_range_le (profilePull (A:=A) (K:=K) n)).trans
  simp [Module.finrank_fintype_fun_eq_card,Fintype.card_fun]

def testPolynomial (n : ℕ) (f : (Words A n → K) →ₗ[K] K) : MvPolynomial A K :=
  ∑ x : Words A n, MvPolynomial.C (f (Pi.single x 1)) * ∏ i, MvPolynomial.X (x i)

theorem power_expand (n : ℕ) (U : A → K) :
    powerArray n U = ∑ x : Words A n, (powerArray n U x) • Pi.single x 1 := by
  funext y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x hx hxy
    simp [Pi.single_eq_of_ne hxy.symm]
  · simp

theorem eval_testPolynomial (n : ℕ) (f : (Words A n → K) →ₗ[K] K) (U : A → K) :
    MvPolynomial.aeval U (testPolynomial n f) = f (powerArray n U) := by
  rw [power_expand n U,map_sum]
  simp [testPolynomial, map_mul, map_prod, powerArray, mul_comm]

theorem closure_mem_powerSpan (S : Set (A → K)) (U : A → K)
    (hU : U ∈ MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K S))
    (n : ℕ) : powerArray n U ∈ powerSpan S n := by
  by_contra hn
  obtain ⟨f,hf,hvan⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hp : testPolynomial n f ∈ MvPolynomial.vanishingIdeal K S := by
    intro V hV
    rw [eval_testPolynomial]
    have hm : powerArray n V ∈ powerSpan S n :=
      Submodule.subset_span ⟨V,hV,rfl⟩
    have h' : f (powerArray n V) ∈ (powerSpan S n).map f := ⟨powerArray n V,hm,rfl⟩
    rwa [hvan,Submodule.mem_bot] at h'
  have h := hU (testPolynomial n f) hp
  rw [eval_testPolynomial] at h
  exact hf h

theorem finite_power_span (S : Set (A → K)) (U : A → K)
    (hU : U ∈ MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K S))
    (n : ℕ) :
    ∃ m : Nat, m ≤ (n+1)^(Fintype.card A) ∧
      ∃ s : Fin m → (A→K), (∀ j, s j ∈ S) ∧
      ∃ c : Fin m → K, ∀ x : Words A n, (∏ i,U (x i)) = ∑ j,c j * ∏ i,s j (x i) := by
  let m := Module.finrank K (powerSpan S n)
  obtain ⟨b,hb,hs,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (powerArray n '' S)
  have hex (j : Fin m) : ∃ V : A → K, V∈S ∧ powerArray n V=b j := hb j
  choose s hS hs' using hex
  have hu : powerArray n U ∈ Submodule.span K (Set.range b) := by
    rw [hs]
    exact closure_mem_powerSpan S U hU n
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
  refine ⟨m,span_finrank S n,s,hS,c,?_⟩
  intro x
  have h := congrFun hc x
  calc
    _ = ∑ j, c j * b j x := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,powerArray] using h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg (c j * ·) (congrFun (hs' j).symm x)
end FieldClosure
end
namespace FieldClosureBound
open Classical SpectralWidthBase Filter
open scoped BigOperators Topology
universe u v
noncomputable section
variable {J : Type v} [Fintype J] [DecidableEq J] [Nonempty J]
variable {K : Type u} [Field K]
abbrev Coord (d : J→Nat) := ∀ j, Fin (d j)

def powerDims (d : J→Nat) : Nat→J→Nat
  | 0 => fun _=>1
  | n+1 => fun j=>d j * powerDims d n j

def decode (d : J→Nat) : (n : Nat)→ Coord (powerDims d n)→Fin n→ Coord d
  | 0, _ => Fin.elim0
  | n+1, x => Fin.cons (fun j=>(finProdFinEquiv.symm (x j)).1)
      (decode d n (fun j=>(finProdFinEquiv.symm (x j)).2))

def power (d : J→Nat) (X : Coord d→K) (n : Nat) : Tensor (k:=K) J :=
  ⟨powerDims d n,fun x=>∏ i, X (decode d n x i)⟩

theorem power_zero (d : J→Nat) (X : Coord d→K) :
    power d X 0 = one J := by
  unfold power one
  congr 1

theorem power_succ (d : J→Nat) (X : Coord d→K) (n : Nat) :
    power d X (n+1) = tensorProduct J ⟨d,X⟩ (power d X n) := by
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  funext x
  change (∏ i, X (decode d (n+1) x i)) =
    X (fun j=>(finProdFinEquiv.symm (x j)).1) * ∏ i, X (decode d n (fun j=>(finProdFinEquiv.symm (x j)).2) i)
  rw [Fin.prod_univ_succ]
  simp [decode]

theorem power_eval (F : Quot (equivalent (k:=K) J)→NNReal) (hF : isSpectral J F)
    (d : J→Nat) (X : Coord d→K) (n : Nat) :
    F (tensorClass J (power d X n)) = F (tensorClass J ⟨d,X⟩)^n := by
  induction n with
  | zero => rw [power_zero,hF.2.1,pow_zero]
  | succ n ih => rw [power_succ,hF.2.2.2.1,ih,pow_succ,mul_comm]

theorem scalar_restrict (d : J→Nat) (X : Coord d→K) (c : K) :
    restricts J ⟨d,X⟩ ⟨d,fun x=>c * X x⟩ := by
  let j0 : J := Classical.choice inferInstance
  let M (j : J) (y x : Fin (d j)) : K :=
    if y = x then (if j=j0 then c else 1) else 0
  refine ⟨M,fun y=>?_⟩
  rw [Finset.sum_eq_single y]
  · have hprod : ∏ j, M j (y j) (y j) = c := by
      simp only [M,ite_true,Finset.prod_ite_eq',Finset.mem_univ]
    rw [hprod,mul_comm]
  · intro x hx hxy
    obtain ⟨j,hj⟩ : ∃ j, y j ≠ x j := by
      by_contra! hh
      exact hxy (funext hh).symm
    have hm : M j (y j) (x j) = 0 := by simp [M,hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hm,mul_zero]
  · simp

theorem polynomial_bound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (D : Nat)
    (h : ∀ n : Nat, 0<n → a^n ≤ ((n:ℝ)+1)^D*b^n) : a≤b := by
  by_contra! hba
  have ha' : 0<a := hb.trans_lt hba
  let r := b/a
  have hr : 0≤r := div_nonneg hb ha
  have hr' : r<1 := (div_lt_one ha').2 hba
  have hlim : Tendsto (fun n : Nat=>2^D*(n:ℝ)^D*r^n) atTop (𝓝 0) := by
    simpa [←mul_assoc] using (tendsto_pow_const_mul_const_pow_of_lt_one D hr hr').const_mul ((2:ℝ)^D)
  have hev : ∀ᶠ n : Nat in atTop, (1:ℝ) ≤ 2^D*(n:ℝ)^D*r^n := by
    filter_upwards [eventually_ge_atTop (1:Nat)] with n hn
    have hn' : 0<n := hn
    have h1 : 1 ≤ ((n:ℝ)+1)^D*r^n := by
      have hp : 0<a^n := pow_pos ha' _
      dsimp [r]
      rw [div_pow,←mul_div_assoc]
      apply (le_div_iff₀ hp).2
      simpa only [one_mul] using h n hn'
    have h2 : ((n:ℝ)+1)^D ≤ 2^D*(n:ℝ)^D := by
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have : (1:ℝ)≤n := by exact_mod_cast hn
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hr _))
  have : (1:ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  norm_num at this

theorem closure_of_span (F : Quot (equivalent (k:=K) J)→NNReal) (hF : isSpectral J F)
    (d : J→Nat) (S : Set (Coord d→K)) (B : ℝ)
    (hB : ∀ U∈S, (F (tensorClass J ⟨d,U⟩):ℝ) ≤ B)
    (U : Coord d→K)
    (hU : U∈MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K S))
    (hspan : ∀ n : Nat, ∃ m : Nat, m ≤ (n+1)^(Fintype.card (Coord d)) ∧
      ∃ s : Fin m→(Coord d→K), (∀ j, s j∈S) ∧ ∃ c : Fin m→K,
        ∀ x : Fin n→ Coord d, (∏ i,U (x i)) = ∑ j,c j * ∏ i,s j (x i)) :
    (F (tensorClass J ⟨d,U⟩):ℝ) ≤ B := by
  have hSn : S.Nonempty := by
    by_contra! he
    rw [he,MvPolynomial.vanishingIdeal_empty,MvPolynomial.zeroLocus_top] at hU
    exact hU
  obtain ⟨Y,hY⟩ := hSn
  have hb : 0≤B := (NNReal.coe_nonneg _).trans (hB Y hY)
  apply polynomial_bound _ B (NNReal.coe_nonneg _) hb (Fintype.card (Coord d))
  intro n hn
  obtain ⟨m,hm,s,hs,c,hc⟩ := hspan n
  let X (j : Fin m) : Coord (powerDims d n)→K := fun x=>c j * (power d (s j) n).2 x
  have he : power d U n = ⟨powerDims d n,∑ j, X j⟩ := by
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    funext x
    change Coord (powerDims d n) at x
    change (∏ i, U (decode d n x i)) = (∑ j, X j) x
    rw [Finset.sum_apply]
    exact hc (decode d n x)
  have hfold := SWNormalize.F_sum_le F hF (powerDims d n) Finset.univ X
  rw [←he] at hfold
  have hval (j : Fin m) : (F (tensorClass J ⟨powerDims d n,X j⟩):ℝ) ≤ B^n := by
    have hsc := hF.2.2.2.2 _ _ (scalar_restrict (powerDims d n) (power d (s j) n).2 (c j))
    have hsc' : F (tensorClass J ⟨powerDims d n,X j⟩) ≤ F (tensorClass J (power d (s j) n)) := hsc
    rw [power_eval F hF] at hsc'
    have hscR : (F (tensorClass J ⟨powerDims d n,X j⟩):ℝ) ≤ (F (tensorClass J ⟨d,s j⟩):ℝ)^n := by
      exact_mod_cast hsc'
    exact hscR.trans (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hB (s j) (hs j)) n)
  rw [power_eval F hF] at hfold
  have hfoldR : (F (tensorClass J ⟨d,U⟩):ℝ)^n ≤ ∑ j,(F (tensorClass J ⟨powerDims d n,X j⟩):ℝ) := by
    exact_mod_cast hfold
  calc
    _ ≤ ∑ _j : Fin m, B^n := hfoldR.trans (Finset.sum_le_sum (fun j _=>hval j))
    _ = (m:ℝ)*B^n := by simp
    _ ≤ ((n:ℝ)+1)^Fintype.card (Coord d)*B^n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
      exact_mod_cast hm
end
end FieldClosureBound

theorem FieldChangeAndClosure : (
∀ (J : Type*) [_root_.Fintype J], 2 ≤ _root_.Fintype.card J →
  letI : _root_.DecidableEq J := _root_.Classical.decEq J
  let Coordinates (dims : J → _root_.Nat) := ∀ j : J, _root_.Fin (dims j)
  let Tensor (R : Type*) := Σ dims : J → _root_.Nat, Coordinates dims → R
  let restricts (R : Type _) [_root_.Field R] (U V : Tensor R) : Prop :=
    ∃ maps : ∀ j : J, _root_.Matrix (_root_.Fin (V.1 j)) (_root_.Fin (U.1 j)) R,
      ∀ y : Coordinates V.1,
        V.2 y = _root_.Finset.sum _root_.Finset.univ
          (fun x : Coordinates U.1 =>
            U.2 x * _root_.Finset.prod _root_.Finset.univ (fun j : J => maps j (y j) (x j)))
  let equivalent (R : Type _) [_root_.Field R] (U V : Tensor R) : Prop :=
    restricts R U V ∧ restricts R V U
  let tensorClass (R : Type _) [_root_.Field R] := _root_.Quot.mk (equivalent R)
  let zero (R : Type _) [_root_.Field R] : Tensor R := ⟨fun _ => 0, fun _ => 0⟩
  let one (R : Type _) [_root_.Field R] : Tensor R := ⟨fun _ => 1, fun _ => 1⟩
  let directSum (R : Type _) [_root_.Field R] (U V : Tensor R) : Tensor R :=
    ⟨fun j => U.1 j + V.1 j, fun x =>
      if h : ∀ j : J, (x j).val < U.1 j then
        U.2 (fun j => _root_.Fin.castLT (x j) (h j))
      else if h : ∀ j : J, U.1 j ≤ (x j).val then
        V.2 (fun j => _root_.Fin.subNat (U.1 j)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x j)) (h j))
      else 0⟩
  let tensorProduct (R : Type _) [_root_.Field R] (U V : Tensor R) : Tensor R :=
    ⟨fun j => U.1 j * V.1 j, fun x =>
      U.2 (fun j => (_root_.Equiv.symm _root_.finProdFinEquiv (x j)).1) *
      V.2 (fun j => (_root_.Equiv.symm _root_.finProdFinEquiv (x j)).2)⟩
  let Point (R : Type _) [_root_.Field R] := _root_.Quot (equivalent R) → _root_.NNReal
  let isSpectral (R : Type _) [_root_.Field R] (F : Point R) : Prop :=
    F (tensorClass R (zero R)) = 0 ∧
    F (tensorClass R (one R)) = 1 ∧
    (∀ U V : Tensor R, F (tensorClass R (directSum R U V)) =
      F (tensorClass R U) + F (tensorClass R V)) ∧
    (∀ U V : Tensor R, F (tensorClass R (tensorProduct R U V)) =
      F (tensorClass R U) * F (tensorClass R V)) ∧
    (∀ U V : Tensor R, restricts R U V → F (tensorClass R V) ≤ F (tensorClass R U))
  (∀ (k K : Type _) [_root_.Field k] [_root_.Field K] (ι : _root_.RingHom k K)
      (F : Point k), isSpectral k F →
    ∃ G : Point K, isSpectral K G ∧
      ∀ U : Tensor k, G (tensorClass K ⟨U.1, fun x => ι (U.2 x)⟩) = F (tensorClass k U)) ∧
  (∀ (K : Type _) [_root_.Field K] [_root_.IsAlgClosed K] (F : Point K), isSpectral K F →
    ∀ (dims : J → _root_.Nat) (S : _root_.Set (Coordinates dims → K)) (B : _root_.Real),
      (∀ U ∈ S, (F (tensorClass K ⟨dims, U⟩) : _root_.Real) ≤ B) →
      ∀ U ∈ _root_.MvPolynomial.zeroLocus K (_root_.MvPolynomial.vanishingIdeal K S),
        (F (tensorClass K ⟨dims, U⟩) : _root_.Real) ≤ B)
) :=
(by
  intro J _ hJ
  letI : DecidableEq J := Classical.decEq J
  letI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  dsimp only
  constructor
  · intro k K _ _ ι F hF
    change F ∈ SpectralCompact.spectrum at hF
    change ∃ G : FCExt.Point K J, G ∈ SpectralCompact.spectrum ∧
      ∀ U : SpectralCompact.Tensor k J, G (SpectralCompact.cl (FCExt.mapT ι U)) = F (SpectralCompact.cl U)
    apply FCExt.extend_ringHom hJ ι F hF
    intro U V h
    let F' : FCExt.Point ↥ι.fieldRange J := F ∘ FCExt.mapQ ι.rangeRestrictFieldEquiv.symm.toRingHom
    have hf' : F' ∈ SpectralCompact.spectrum :=
      FCExt.map_spectral ι.rangeRestrictFieldEquiv.symm.toRingHom F hF
    change F' (SpectralCompact.cl V) ≤ F' (SpectralCompact.cl U)
    exact FCExt.descent_of_expansion ι.fieldRange.subtype F' hf' U V
      (FCDescent.expansion_fin ι.fieldRange.subtype U V h)
  · intro K _ _ F hF d S B hB U hU
    exact FieldClosureBound.closure_of_span F hF d S B hB U hU
      (fun n => FieldClosure.finite_power_span S U hU n)
)
