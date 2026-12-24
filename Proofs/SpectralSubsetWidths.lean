import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Proofs.DirectSumsOnASubset

set_option maxHeartbeats 2000000

/- Source: Lemma 4.4, p.16; paper.tex 1131–1159. The proof follows the source's diagonal multiplicative monotonicity, explicit tensor restriction to a diagonal, comparison of r^n with consecutive powers of 2, and ordinary-sum folding combined with previously proved corrected DirectSumsOnASubset. For the tree bound the finite edge-wire tensor product is built recursively; its actual local matrices impose agreement, connectedness makes the admissible global label unique, and the result follows by restriction monotonicity, including singleton and repeated-party cases. The pseudoMetric record and diameter bound are proved from these exact inequalities. The independent helper support is integrated here; no unproved prerequisite remains. No justified original paper defect is identified for this lemma.
Actual author-cited OpenAI Price/Defs.lean, revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Git blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, and lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64 (Apache-2.0) fetched and hash verified by main/helpers. Its FlexPrice.mono_kernel and soft valuation inspire the strategy only. No OpenAI theorem/proof copied, imported or assumed. Actual suppliers are pinned Mathlib and verified DirectSumsOnASubset. -/
/- Shared exact reviewed tensor vocabulary; before helper integration, common definitions independently typechecked via native compilation slot. Cited actual OpenAI FlexPrice.mono_kernel and soft checked at fixed revision for strategy inspiration only; no imports. -/
noncomputable section
namespace SpectralWidthBase
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k]
abbrev Tensor (I : Type v) := Σ dims : I → ℕ, (∀ i : I, Fin (dims i)) → k
def restricts (I : Type v) [Fintype I] [DecidableEq I] (U V : Tensor (k:=k) I) : Prop :=
  ∃ maps : ∀ i : I, Matrix (Fin (V.1 i)) (Fin (U.1 i)) k,
    ∀ y : ∀ i : I, Fin (V.1 i),
      V.2 y = ∑ x : ∀ i : I, Fin (U.1 i), U.2 x * ∏ i : I, maps i (y i) (x i)
def equivalent (I : Type v) [Fintype I] [DecidableEq I] (U V : Tensor (k:=k) I) :=
  restricts I U V ∧ restricts I V U
def tensorClass (I : Type v) [Fintype I] [DecidableEq I] := Quot.mk (equivalent (k:=k) I)
def zero (I : Type v) : Tensor (k:=k) I := ⟨fun _ => 0, fun _ => 0⟩
def one (I : Type v) : Tensor (k:=k) I := ⟨fun _ => 1, fun _ => 1⟩
def directSum (I : Type v) [Fintype I] (U V : Tensor (k:=k) I) : Tensor (k:=k) I :=
  ⟨fun i => U.1 i + V.1 i, fun x =>
    if h : ∀ i : I, (x i).val < U.1 i then
      U.2 (fun i => Fin.castLT (x i) (h i))
    else if h : ∀ i : I, U.1 i ≤ (x i).val then
      V.2 (fun i => Fin.subNat (U.1 i) (Fin.cast (Nat.add_comm _ _) (x i)) (h i))
    else 0⟩
def tensorProduct (I : Type v) (U V : Tensor (k:=k) I) : Tensor (k:=k) I :=
  ⟨fun i => U.1 i * V.1 i, fun x =>
    U.2 (fun i => (finProdFinEquiv.symm (x i)).1) * V.2 (fun i => (finProdFinEquiv.symm (x i)).2)⟩
def isSpectral (I : Type v) [Fintype I] [DecidableEq I]
    (F : Quot (equivalent (k:=k) I) → NNReal) : Prop :=
  F (tensorClass I (zero I)) = 0 ∧ F (tensorClass I (one I)) = 1 ∧
  (∀ U V : Tensor (k:=k) I, F (tensorClass I (directSum I U V)) =
    F (tensorClass I U) + F (tensorClass I V)) ∧
  (∀ U V : Tensor (k:=k) I, F (tensorClass I (tensorProduct I U V)) =
    F (tensorClass I U) * F (tensorClass I V)) ∧
  (∀ U V : Tensor (k:=k) I, restricts I U V → F (tensorClass I V) ≤ F (tensorClass I U))
variable {J : Type v} [Fintype J] [DecidableEq J]
def embed (B : Finset J) (X : Tensor (k:=k) ↥B) : Tensor (k:=k) J :=
  let dims (j : J) := if h : j ∈ B then X.1 ⟨j,h⟩ else 1
  ⟨dims, fun x => X.2 (fun j => Fin.cast (dite_eq_left j.property) (x j.val))⟩
def diagonal (B : Finset J) (r : ℕ) : Tensor (k:=k) J :=
  ⟨fun j => if j ∈ B then r else 1, fun x =>
    @ite k (∀ i j : ↥B, (x i.val).val = (x j.val).val) (Classical.propDecidable _) 1 0⟩
def logValue (F : Quot (equivalent (k:=k) J) → NNReal) (X : Tensor (k:=k) J) : ℝ :=
  Real.log (F (tensorClass J X) : ℝ)
def width (F : Quot (equivalent (k:=k) J) → NNReal) (B : Finset J) : ℝ :=
  logValue F (diagonal B 2) / Real.log 2
def distance (F : Quot (equivalent (k:=k) J) → NNReal) (x y : J) : ℝ := width F {x,y}
end SpectralWidthBase

namespace SWDiagonal
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
noncomputable def dc (B : Finset J) (r : ℕ) (t : Fin r) :
    (j : J) → Fin ((diagonal (k:=k) B r).1 j) :=
  fun j => if h:j∈B then Fin.cast (if_pos h).symm t
             else Fin.cast (if_neg h).symm (0 : Fin 1)

theorem dc_val (B : Finset J) (r : ℕ) (t : Fin r) (j : J) (h:j∈B) :
    (dc (k:=k) B r t j).val=t.val := by simp [dc,h]; rfl
theorem dc_val_not (B : Finset J) (r : ℕ) (t : Fin r) (j : J) (h:j∉B) :
    (dc (k:=k) B r t j).val=0 := by simp [dc,h]; rfl
theorem dc_inj (B : Finset J) (r : ℕ) (hB:B.Nonempty) :
    Function.Injective (dc (k:=k) B r) := by
  intro t s he
  obtain ⟨b,hb⟩:=hB
  apply Fin.ext
  simpa [dc_val B r t b hb,dc_val B r s b hb] using congrArg (fun x => (x b).val) he

theorem dc_range (B : Finset J) (r : ℕ) (hB:B.Nonempty)
    (x : (j:J)→Fin ((diagonal (k:=k) B r).1 j)) :
    (∃ t, dc (k:=k) B r t=x) ↔ ∀ i j : ↥B,(x i.val).val=(x j.val).val := by
  constructor
  · rintro ⟨t,rfl⟩ i j
    simp [dc_val B r t i.val i.property,dc_val B r t j.val j.property]
  · intro hx
    obtain ⟨b,hb⟩:=hB
    let t : Fin r := Fin.cast (if_pos hb) (x b)
    refine ⟨t,funext fun j => ?_⟩
    apply Fin.ext
    by_cases hj:j∈B
    · rw [dc_val B r t j hj]
      exact hx ⟨b,hb⟩ ⟨j,hj⟩
    · rw [dc_val_not B r t j hj]
      have hh: (x j).val < 1 := by simpa [diagonal,hj] using (x j).isLt
      omega

theorem diagonal_sum (B : Finset J) (r : ℕ) (hB:B.Nonempty)
    (f : ((j:J)→Fin ((diagonal (k:=k) B r).1 j)) → k) :
    (∑ x, (diagonal (k:=k) B r).2 x * f x) = ∑ t : Fin r, f (dc B r t) := by
  classical
  let e : Fin r ↪ ((j:J)→Fin ((diagonal (k:=k) B r).1 j)) :=
    ⟨dc B r,dc_inj B r hB⟩
  change _ = ∑ t : Fin r, f (e t)
  rw [← Finset.sum_map]
  have hsub : Finset.univ.map e ⊆ Finset.univ := Finset.subset_univ _
  calc
    _ = ∑ x ∈ Finset.univ.map e, (diagonal (k:=k) B r).2 x * f x := by
      symm
      apply Finset.sum_subset hsub
      intro x _ hx
      have hn : ¬ ∀ i j : ↥B, (x i.val).val=(x j.val).val := by
        intro hh
        obtain ⟨t,ht⟩ := (dc_range B r hB x).mpr hh
        apply hx
        exact Finset.mem_map.mpr ⟨t,Finset.mem_univ _,ht⟩
      simp only [diagonal, if_neg hn, zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hx
      have hh : ∀ i j : ↥B, (e t i.val).val = (e t j.val).val :=
        (dc_range B r hB _).mp ⟨t,rfl⟩
      change (@ite k _ (Classical.propDecidable _) 1 0) * _ = _
      rw [if_pos hh,one_mul]
end SWDiagonal

namespace SWDiagonal
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]

theorem diag_mono (B : Finset J) (r s : ℕ) (hB:B.Nonempty) (hrs : r ≤ s) :
    restricts J (diagonal (k:=k) B s) (diagonal B r) := by
  classical
  refine ⟨fun j y x => if j∈B then if y.val=x.val then 1 else 0 else 1,?_⟩
  intro y
  rw [diagonal_sum B s hB]
  have he (t:Fin s) :
      (∏ j : J, (if j∈B then if (y j).val=(dc (k:=k) B s t j).val then (1:k) else 0 else 1)) =
      if ∀ j : ↥B,(y j.val).val=t.val then 1 else 0 := by
    split_ifs with h
    · apply Finset.prod_eq_one
      intro j hj
      by_cases hjB:j∈B
      · simp [hjB,dc_val B s t j hjB,h ⟨j,hjB⟩]
      · simp [hjB]
    · push_neg at h
      obtain ⟨j,hj⟩:=h
      apply Finset.prod_eq_zero (Finset.mem_univ j.val)
      simp [j.property,dc_val B s t j.val j.property,hj]
  simp_rw [he]
  by_cases hy:∀ i j : ↥B,(y i.val).val=(y j.val).val
  · obtain ⟨b,hb⟩:=hB
    let t : Fin s := ⟨(y b).val,lt_of_lt_of_le (by simpa [diagonal,hb] using (y b).isLt) hrs⟩
    have ht:∀ j:↥B,(y j.val).val=t.val := fun j=>hy j ⟨b,hb⟩
    simp only [diagonal,hy,if_true]
    symm
    rw [Finset.sum_eq_single t]
    · simp [ht]
    · intro z hz hne
      apply if_neg
      intro hz'
      apply hne
      apply Fin.ext
      exact (hz' ⟨b,hb⟩).symm
    · simp
  · simp only [diagonal,hy,if_false]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    apply if_neg
    intro hall
    exact hy fun i j => (hall i).trans (hall j).symm

theorem diag_subset (B C : Finset J) (r : ℕ) (hB:B.Nonempty) (hBC:B⊆C) :
    restricts J (diagonal (k:=k) C r) (diagonal B r) := by
  classical
  have hC := hB.mono hBC
  refine ⟨fun j y x => if j∈B then if y.val=x.val then 1 else 0 else 1,?_⟩
  intro y
  rw [diagonal_sum C r hC]
  have he (t:Fin r) :
      (∏ j : J, (if j∈B then if (y j).val=(dc (k:=k) C r t j).val then (1:k) else 0 else 1)) =
      if ∀ j : ↥B,(y j.val).val=t.val then 1 else 0 := by
    split_ifs with h
    · apply Finset.prod_eq_one
      intro j hj
      by_cases hjB:j∈B
      · simp [hjB,dc_val C r t j (hBC hjB),h ⟨j,hjB⟩]
      · simp [hjB]
    · push_neg at h
      obtain ⟨j,hj⟩:=h
      apply Finset.prod_eq_zero (Finset.mem_univ j.val)
      simp [j.property,dc_val C r t j.val (hBC j.property),hj]
  simp_rw [he]
  by_cases hy:∀ i j : ↥B,(y i.val).val=(y j.val).val
  · obtain ⟨b,hb⟩:=hB
    let t : Fin r := ⟨(y b).val,by simpa [diagonal,hb] using (y b).isLt⟩
    have ht:∀ j:↥B,(y j.val).val=t.val := fun j=>hy j ⟨b,hb⟩
    simp only [diagonal,hy,if_true]
    symm
    rw [Finset.sum_eq_single t]
    · simp [ht]
    · intro z hz hne
      apply if_neg
      intro hz'
      apply hne
      apply Fin.ext
      exact (hz' ⟨b,hb⟩).symm
    · simp
  · simp only [diagonal,hy,if_false]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    apply if_neg
    intro hall
    exact hy fun i j => (hall i).trans (hall j).symm
end SWDiagonal

namespace SWDiagonal
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]

theorem reindex_equivalent (U V : Tensor (k:=k) J)
    (e : ∀ j : J, Fin (U.1 j) ≃ Fin (V.1 j))
    (h : ∀ x, V.2 (fun j => e j (x j)) = U.2 x) : equivalent J U V := by
  classical
  have forward (U V : Tensor (k:=k) J)
      (e : ∀ j:J, Fin (U.1 j) ≃ Fin (V.1 j))
      (h:∀ x,V.2 (fun j=>e j (x j))=U.2 x) :
      restricts J U V := by
    refine ⟨fun j y x => if y=e j x then 1 else 0,?_⟩
    intro y
    let x₀ : ∀ j:J,Fin (U.1 j) := fun j => (e j).symm (y j)
    rw [Finset.sum_eq_single x₀]
    · have hh : (fun j=>e j (x₀ j)) = y := funext fun j=>Equiv.apply_symm_apply _ _
      rw [← h x₀,hh]
      have hprod : (∏ j : J, (if y j=e j (x₀ j) then (1:k) else 0))=1 := by
        apply Finset.prod_eq_one
        intro j hj
        have heq : y j=e j (x₀ j) := (congrFun hh j).symm
        simp [heq]
      rw [hprod,mul_one]
    · intro x hx hne
      have hh : ∃ j:J, y j ≠ e j (x j) := by
        by_contra hn
        push_neg at hn
        apply hne
        funext j
        apply (e j).injective
        simpa [x₀] using (hn j).symm
      obtain ⟨j,hj⟩:=hh
      rw [Finset.prod_eq_zero (Finset.mem_univ j)]
      · simp
      · simp [hj]
    · simp
  refine ⟨forward U V e h,forward V U (fun j=>(e j).symm) ?_⟩
  intro y
  specialize h (fun j=>(e j).symm (y j))
  simpa using h.symm

theorem diag_one (B : Finset J) :
    equivalent J (diagonal (k:=k) B 1) (one J) := by
  classical
  have hd (j:J) : (diagonal (k:=k) B 1).1 j = (one (k:=k) J).1 j := by simp [diagonal,one]
  apply reindex_equivalent
    (e := fun j => ⟨Fin.cast (hd j),Fin.cast (hd j).symm,fun z=>Fin.ext rfl,fun z=>Fin.ext rfl⟩)
  intro x
  symm
  change (@ite k (∀ i j : ↥B,(x i.val).val=(x j.val).val) (Classical.propDecidable _) 1 0)=1
  rw [if_pos]
  intro i j
  have hi: (x i.val).val < 1 := by simpa [diagonal] using (x i.val).isLt
  have hj: (x j.val).val < 1 := by simpa [diagonal] using (x j.val).isLt
  omega

theorem diag_mul (B : Finset J) (r s : ℕ) :
    equivalent J (tensorProduct J (diagonal (k:=k) B r) (diagonal B s)) (diagonal B (r*s)) := by
  classical
  have hd (j:J) : (tensorProduct J (diagonal (k:=k) B r) (diagonal B s)).1 j = (diagonal (k:=k) B (r*s)).1 j := by
    by_cases hj:j∈B <;> simp [tensorProduct,diagonal,hj]
  let e : ∀ j:J, Fin ((tensorProduct J (diagonal (k:=k) B r) (diagonal B s)).1 j) ≃
      Fin ((diagonal (k:=k) B (r*s)).1 j) :=
    fun j=>⟨Fin.cast (hd j),Fin.cast (hd j).symm,fun z=>Fin.ext rfl,fun z=>Fin.ext rfl⟩
  apply reindex_equivalent (e:=e)
  intro x
  let a := fun j:J => (finProdFinEquiv.symm (x j)).1
  let b := fun j:J => (finProdFinEquiv.symm (x j)).2
  have hex (i j:↥B) : (e i.val (x i.val)).val=(e j.val (x j.val)).val ↔
      (a i.val).val=(a j.val).val ∧ (b i.val).val=(b j.val).val := by
    have hi : (x i.val).val = (a i.val).val * s + (b i.val).val := by
      have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (x i.val))
      change (b i.val).val + ((diagonal (k:=k) B s).1 i.val) * (a i.val).val = (x i.val).val at h
      calc
        _ = (b i.val).val + ((diagonal (k:=k) B s).1 i.val) * (a i.val).val := h.symm
        _ = (b i.val).val + s * (a i.val).val := congrArg (fun n : Nat => (b i.val).val + n * (a i.val).val) (by simp [diagonal,i.property])
        _ = _ := by ac_rfl
    have hj : (x j.val).val = (a j.val).val * s + (b j.val).val := by
      have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (x j.val))
      change (b j.val).val + ((diagonal (k:=k) B s).1 j.val) * (a j.val).val = (x j.val).val at h
      calc
        _ = (b j.val).val + ((diagonal (k:=k) B s).1 j.val) * (a j.val).val := h.symm
        _ = (b j.val).val + s * (a j.val).val := congrArg (fun n : Nat => (b j.val).val + n * (a j.val).val) (by simp [diagonal,j.property])
        _ = _ := by ac_rfl
    have hb : (b i.val).val < s := by simpa [b,diagonal,i.property] using (b i.val).isLt
    have hc : (b j.val).val < s := by simpa [b,diagonal,j.property] using (b j.val).isLt
    have ev (j:J) : (e j (x j)).val = (x j).val := by rfl
    rw [ev,ev]
    rw [hi,hj]
    constructor
    · intro h
      constructor
      · apply Nat.le_antisymm
        · by_contra hn
          have hm : (a j.val).val + 1 ≤ (a i.val).val := by omega
          have hh := Nat.mul_le_mul_right s hm
          rw [Nat.add_mul,one_mul] at hh
          omega
        · by_contra hn
          have hm : (a i.val).val + 1 ≤ (a j.val).val := by omega
          have hh := Nat.mul_le_mul_right s hm
          rw [Nat.add_mul,one_mul] at hh
          omega
      · have ha : (a i.val).val=(a j.val).val := by
          by_contra hh
          rcases Nat.lt_or_gt_of_ne hh with hl|hl
          · have hm := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hl)
            rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hm
            omega
          · have hm := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hl)
            rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hm
            omega
        rw [ha] at h
        omega
    · rintro ⟨ha,hb⟩
      rw [ha,hb]
  have he : (∀ i j : ↥B, (e i.val (x i.val)).val=(e j.val (x j.val)).val) ↔
      (∀ i j : ↥B,(a i.val).val=(a j.val).val) ∧
      (∀ i j : ↥B,(b i.val).val=(b j.val).val) := by
    constructor
    · intro h
      exact ⟨fun i j=>(hex i j).mp (h i j) |>.1,fun i j=>(hex i j).mp (h i j) |>.2⟩
    · rintro ⟨ha,hb⟩ i j
      exact (hex i j).mpr ⟨ha i j,hb i j⟩
  change (@ite k (∀ i j : ↥B,(e i.val (x i.val)).val=(e j.val (x j.val)).val) (Classical.propDecidable _) 1 0) =
    (@ite k (∀ i j : ↥B,(a i.val).val=(a j.val).val) (Classical.propDecidable _) 1 0) *
    (@ite k (∀ i j : ↥B,(b i.val).val=(b j.val).val) (Classical.propDecidable _) 1 0)
  rw [he]
  by_cases ha : ∀ i j : ↥B,(a i.val).val=(a j.val).val
  · by_cases hb : ∀ i j : ↥B,(b i.val).val=(b j.val).val
    · rw [if_pos ⟨ha,hb⟩, if_pos ha, if_pos hb,one_mul]
    · rw [if_neg (fun h=>hb h.2),if_pos ha,if_neg hb,mul_zero]
  · rw [if_neg (fun h=>ha h.1),if_neg ha,zero_mul]
end SWDiagonal
namespace SWDiagonal
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]

theorem zero_iff {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (U : Tensor (k:=k) I) :
    tensorClass I U = tensorClass I (zero I) ↔ U.2 = 0 := by
  classical
  -- The backward direction is direct. For the forward direction, use a quotient invariant.
  constructor
  · intro h
    let z : Tensor (k:=k) I → Prop := fun T=>T.2 = 0
    have hz (A B : Tensor (k:=k) I) (hAB:restricts I A B) (ha:z A) : z B := by
      obtain ⟨maps,hm⟩:=hAB
      funext y
      rw [hm]
      simp [z] at ha
      simp [ha]
    let q : Quot (equivalent (k:=k) I) → Prop :=
      Quot.lift z fun A B hab => propext ⟨hz A B hab.1,hz B A hab.2⟩
    have hq : q (tensorClass I U) = q (tensorClass I (zero I)) := congrArg q h
    change (U.2 = 0) = ((zero (k:=k) I).2 = 0) at hq
    rw [hq]
    rfl
  · intro h
    apply Quot.sound
    constructor
    · refine ⟨fun _ _ _ => 0,?_⟩
      intro y
      rw [h]
      simp [zero]
    · refine ⟨fun _ _ _ => 0,?_⟩
      intro y
      rw [h]
      simp [zero]

theorem restrict_one {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (U : Tensor (k:=k) I) (hU : U.2 ≠ 0) : restricts I U (one I) := by
  classical
  have hex : ∃ x,U.2 x ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hU (funext hn)
  obtain ⟨x,hx⟩:=hex
  let i₀ : I := Classical.choice inferInstance
  refine ⟨fun i y z=>if z=x i then if i=i₀ then (U.2 x)⁻¹ else 1 else 0,?_⟩
  intro y
  rw [Finset.sum_eq_single x]
  · have hp : (∏ i : I, (if x i=x i then if i=i₀ then (U.2 x)⁻¹ else 1 else 0))=(U.2 x)⁻¹ := by
      simp only [if_true]
      rw [Finset.prod_eq_single i₀]
      · simp
      · intro b hb hne
        simp [hne]
      · simp
    rw [hp,mul_inv_cancel₀ hx]
    rfl
  · intro z hz hne
    have h : ∃ i,z i≠x i := by
      by_contra hn
      push_neg at hn
      exact hne (funext hn)
    obtain ⟨i,hi⟩:=h
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [hi]
  · simp

theorem positive_nonzero {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Quot (equivalent (k:=k) I) → NNReal) (hF:isSpectral I F)
    (U : Tensor (k:=k) I) (hU:U.2≠0) : 1 ≤ F (tensorClass I U) := by
  have h:=hF.2.2.2.2 U (one I) (restrict_one U hU)
  rw [hF.2.1] at h
  exact h

theorem diag_singleton (j : J) (r : ℕ) (hr:0<r) :
    equivalent J (diagonal (k:=k) {j} r) (one J) := by
  classical
  haveI : Nonempty J := ⟨j⟩
  constructor
  · apply restrict_one
    intro h
    let t : Fin r := ⟨0,hr⟩
    have hh := congrFun h (dc (k:=k) {j} r t)
    have hd : ∀ i l : ↥({j}:Finset J), (dc (k:=k) {j} r t i.val).val = (dc (k:=k) {j} r t l.val).val :=
      (dc_range {j} r (Finset.singleton_nonempty j) _).mp ⟨t,rfl⟩
    have : (diagonal (k:=k) {j} r).2 (dc (k:=k) {j} r t)=1 := by
      change (@ite k _ (Classical.propDecidable _) 1 0)=1
      rw [if_pos hd]
    rw [this] at hh
    exact one_ne_zero hh
  · refine ⟨fun _ _ _=>1,?_⟩
    intro y
    have h : ∀ i l : ↥({j}:Finset J), (y i.val).val=(y l.val).val := by
      intro i l
      have h' : i=l := Subtype.ext ((Finset.mem_singleton.mp i.property).trans (Finset.mem_singleton.mp l.property).symm)
      rw [h']
    have hy : (diagonal (k:=k) {j} r).2 y=1 := by
      change (@ite k _ (Classical.propDecidable _) 1 0)=1
      rw [if_pos h]
    rw [hy]
    haveI : Unique ((i:J)→Fin 1) := inferInstance
    simp only [one, Finset.prod_const_one, mul_one]
    change 1 = ∑ _ : (J → Fin 1), (1:k)
    simp [Fintype.card_unique]

theorem diag_bounds_embed (B : Finset J) (hB:B.Nonempty)
    (X : Tensor (k:=k) ↥B) (hX:X.2≠0) :
    ∃ r : ℕ, 0 < r ∧ restricts J (diagonal B r) (embed B X) := by
  classical
  let I := ((i : ↥B)→Fin (X.1 i))
  let r := Fintype.card I
  have hnonempty : Nonempty I := by
    by_contra hn
    haveI : IsEmpty I := not_nonempty_iff.mp hn
    apply hX
    exact funext fun x=>isEmptyElim x
  have hr:0<r := Fintype.card_pos_iff.mpr hnonempty
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  have hBcopy := hB
  obtain ⟨b,hb⟩:=hBcopy
  let active (j:J) (hj:j∈B) (y:Fin ((embed B X).1 j)) : Fin (X.1 ⟨j,hj⟩) :=
     Fin.cast (dite_eq_left hj) y
  let maps : ∀ j:J, Matrix (Fin ((embed B X).1 j)) (Fin ((diagonal (k:=k) B r).1 j)) k :=
    fun j y x=> if hj:j∈B then
      let t : Fin r := Fin.cast (if_pos hj) x
      if active j hj y = e t ⟨j,hj⟩ then
        if j=b then X.2 (e t) else 1
      else 0
    else 1
  refine ⟨r,hr,maps,?_⟩
  intro y
  rw [diagonal_sum B r hB]
  let z : I := fun j=>active j.val j.property (y j.val)
  let t₀ : Fin r := e.symm z
  have ht : e t₀=z := e.apply_symm_apply z
  rw [Finset.sum_eq_single t₀]
  · rw [Finset.prod_eq_single b]
    · have hbr : active b hb (y b) = e t₀ ⟨b,hb⟩ := by rw [ht]
      have heq : Fin.cast (if_pos hb) (dc (k:=k) B r t₀ b) = t₀ := by
        apply Fin.ext
        exact dc_val B r t₀ b hb
      simp [maps,hb,heq,hbr,ht,z,active,embed]
    · intro j hj hne
      by_cases hjB:j∈B
      · have heq : Fin.cast (if_pos hjB) (dc (k:=k) B r t₀ j) = t₀ := by
          apply Fin.ext
          exact dc_val B r t₀ j hjB
        have hm : active j hjB (y j) = e t₀ ⟨j,hjB⟩ := by rw [ht]
        simp [maps,hjB,heq,hm,hne]
      · simp [maps,hjB]
    · simp
  · intro t ht' hne
    have hex : ∃ j:↥B, z j ≠ e t j := by
      by_contra hn
      push_neg at hn
      apply hne
      apply e.injective
      rw [ht]
      exact (funext hn).symm
    obtain ⟨j,hj⟩:=hex
    apply Finset.prod_eq_zero (Finset.mem_univ j.val)
    have heq : Fin.cast (if_pos j.property) (dc (k:=k) B r t j.val) = t := by
      apply Fin.ext
      exact dc_val B r t j.val j.property
    simp [maps,j.property,heq,show active j.val j.property (y j.val) ≠ e t j from hj]
  · simp
end SWDiagonal

namespace SWDiagonal
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]

theorem diag_nonzero (B : Finset J) (r : ℕ) (hB:B.Nonempty) (hr : 0 < r) :
    (diagonal (k:=k) B r).2 ≠ 0 := by
  classical
  intro h
  let t : Fin r := ⟨0,hr⟩
  have hh := congrFun h (dc (k:=k) B r t)
  have hd := (dc_range (k:=k) B r hB (dc (k:=k) B r t)).mp ⟨t,rfl⟩
  have : (diagonal (k:=k) B r).2 (dc (k:=k) B r t)=1 := by
    change (@ite k _ (Classical.propDecidable _) 1 0)=1
    rw [if_pos hd]
  rw [this] at hh
  exact one_ne_zero hh

theorem diag_F_one (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF:isSpectral J F) (B : Finset J) : F (tensorClass J (diagonal B 1)) = 1 := by
  rw [show tensorClass J (diagonal (k:=k) B 1) = tensorClass J (one J) from Quot.sound (diag_one B),hF.2.1]
theorem diag_F_mul (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF:isSpectral J F) (B : Finset J) (r s:ℕ) :
    F (tensorClass J (diagonal B (r*s))) =
    F (tensorClass J (diagonal B r)) * F (tensorClass J (diagonal B s)) := by
  rw [← show tensorClass J (tensorProduct J (diagonal (k:=k) B r) (diagonal B s)) =
         tensorClass J (diagonal B (r*s)) from Quot.sound (diag_mul B r s)]
  exact hF.2.2.2.1 _ _
theorem diag_F_mono (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF:isSpectral J F) (B : Finset J) (hB:B.Nonempty) :
    Monotone (fun r=>F (tensorClass J (diagonal B r))) := by
  intro r s hrs
  exact hF.2.2.2.2 _ _ (diag_mono B r s hB hrs)
theorem diag_F_subset (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF:isSpectral J F) (B C : Finset J) (hB:B.Nonempty) (hBC:B⊆C) (r:ℕ) :
    F (tensorClass J (diagonal B r)) ≤ F (tensorClass J (diagonal C r)) :=
  hF.2.2.2.2 _ _ (diag_subset B C r hB hBC)
theorem diag_F_singleton (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF:isSpectral J F) (j:J) (r:ℕ) (hr:0<r) :
    F (tensorClass J (diagonal {j} r))=1 := by
  rw [show tensorClass J (diagonal (k:=k) {j} r)=tensorClass J (one J) from Quot.sound (diag_singleton j r hr),hF.2.1]
end SWDiagonal

namespace SWNormalize
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
theorem restrict_pull (a b : J → ℕ) (e : ∀ j, Fin (a j) → Fin (b j))
    (Y : (∀ j, Fin (b j)) → k) :
    restricts J ⟨b,Y⟩ ⟨a,fun i => Y (fun j => e j (i j))⟩ := by
  classical
  refine ⟨fun j y x => if e j y = x then 1 else 0, ?_⟩
  intro y
  change Y (fun j => e j (y j)) = ∑ x, Y x * ∏ i, (if e i (y i) = x i then (1:k) else 0)
  rw [Finset.sum_eq_single (fun j => e j (y j))]
  · simp
  · intro x hx hne
    obtain ⟨i,hi⟩ : ∃ i, e i (y i) ≠ x i := by
      contrapose! hne
      funext j
      exact (hne j).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),mul_zero]
  · simp
theorem restrict_inc (a b : J → ℕ) (e : ∀ j, Fin (a j) ↪ Fin (b j))
    (X : (∀ j, Fin (a j)) → k) :
    restricts J ⟨a,X⟩ ⟨b,Function.extend (fun x : ∀ j, Fin (a j) => fun j => e j (x j)) X 0⟩ := by
  classical
  let E : (∀ j, Fin (a j)) → (∀ j, Fin (b j)) := fun x j => e j (x j)
  have hE : Function.Injective E := fun x y h => funext fun j => (e j).injective (congrFun h j)
  refine ⟨fun j y x => if e j x = y then 1 else 0, ?_⟩
  intro y
  change Function.extend E X 0 y = ∑ x, X x * ∏ i, (if e i (x i) = y i then (1:k) else 0)
  by_cases h : ∃ x, E x = y
  · obtain ⟨x,rfl⟩ := h
    rw [hE.extend_apply, Finset.sum_eq_single x]
    · simp [E]
    · intro z hz hne
      obtain ⟨i,hi⟩ : ∃ i, e i (z i) ≠ E x i := by
        contrapose! hne
        exact hE (funext hne)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),mul_zero]
    · simp
  · rw [Function.extend_apply' _ _ _ h]
    simp only [Pi.zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨i,hi⟩ : ∃ i, e i (x i) ≠ y i := by
      contrapose! h
      exact ⟨x,funext h⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),mul_zero]

def Q (F : Quot (equivalent (k:=k) J) → NNReal) (d : J → ℕ) (X : (∀ j, Fin (d j)) → k) : EReal :=
  @ite EReal (X = 0) (Classical.propDecidable _) ⊥ ↑(Real.log (F (tensorClass J ⟨d,X⟩) : ℝ))

theorem tensor_val_ne_zero {a b : J → ℕ} {X : (∀ j, Fin (a j)) → k} {Y : (∀ j, Fin (b j)) → k}
    (hX : X ≠ 0) (hY : Y ≠ 0) : (tensorProduct J ⟨a,X⟩ ⟨b,Y⟩).2 ≠ 0 := by
  classical
  have hx : ∃ x, X x ≠ 0 := by contrapose! hX; funext x; exact hX x
  have hy : ∃ y, Y y ≠ 0 := by contrapose! hY; funext y; exact hY y
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  intro hz
  have hh := congrFun hz (fun j => finProdFinEquiv (x j,y j))
  change _ = (0:k) at hh
  have hz' : X x * Y y = 0 := by simpa only [tensorProduct, Equiv.symm_apply_apply] using hh
  exact (mul_ne_zero hx hy) hz'

theorem Q_mono (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (U V : Tensor (k:=k) J) (hUV : restricts J U V) : Q F V.1 V.2 ≤ Q F U.1 U.2 := by
  classical
  by_cases hV : V.2 = 0
  · simp [Q,hV]
  have hU : U.2 ≠ 0 := by
    intro h
    obtain ⟨maps,hm⟩ := hUV
    apply hV
    funext y
    rw [hm,h]
    simp
  have h := hF.2.2.2.2 U V hUV
  simp only [Q,if_neg hV,if_neg hU,EReal.coe_le_coe_iff]
  exact Real.log_le_log (by exact_mod_cast hpos V hV) (by exact_mod_cast h)

theorem Q_product (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (a b : J → ℕ) (X : (∀ j, Fin (a j)) → k) (Y : (∀ j, Fin (b j)) → k) :
    Q F (tensorProduct J ⟨a,X⟩ ⟨b,Y⟩).1 (tensorProduct J ⟨a,X⟩ ⟨b,Y⟩).2 =
      Q F a X + Q F b Y := by
  classical
  by_cases hX : X = 0
  · subst X
    have hT : (tensorProduct (k:=k) J ⟨a,0⟩ ⟨b,Y⟩).2 = 0 := by funext i; simp [tensorProduct]
    simp [Q,hT]
  by_cases hY : Y = 0
  · subst Y
    have hT : (tensorProduct (k:=k) J ⟨a,X⟩ ⟨b,0⟩).2 = 0 := by funext i; simp [tensorProduct]
    simp [Q,hT,hX]
  have hT := tensor_val_ne_zero hX hY
  simp only [Q,if_neg hT,if_neg hX,if_neg hY]
  rw [hF.2.2.2.1,NNReal.coe_mul,Real.log_mul (by exact_mod_cast (hpos ⟨a,X⟩ hX).ne') (by exact_mod_cast (hpos ⟨b,Y⟩ hY).ne'), EReal.coe_add]


def extDim (B : Finset J) (d : ↥B → ℕ) (j : J) : ℕ :=
  if h : j ∈ B then d ⟨j,h⟩ else 1

def coordEquiv (B : Finset J) (d : ↥B → ℕ) :
    ((j : J) → Fin (extDim B d j)) ≃ ((i : ↥B) → Fin (d i)) where
  toFun x i := Fin.cast (dite_eq_left i.property) (x i.val)
  invFun y j := if h : j ∈ B then Fin.cast (dite_eq_left h).symm (y ⟨j,h⟩)
    else Fin.cast (dite_eq_right h).symm (0 : Fin 1)
  left_inv x := by
    funext j
    by_cases h : j ∈ B
    · simp [h]; apply Fin.ext; rfl
    · apply Fin.ext
      have hx := (x j).isLt
      have hd : extDim B d j = 1 := by simp [extDim,h]
      have hx1 : (x j).val < 1 := hx.trans_le (le_of_eq hd)
      simp only [dif_neg h, Fin.val_cast, Fin.val_zero]
      omega
  right_inv x := by funext j; simp [j.property]; apply Fin.ext; rfl

theorem embed_restrict (B : Finset J) (U V : Tensor (k:=k) ↥B) (hUV : restricts ↥B U V) :
    restricts J (embed B U) (embed B V) := by
  classical
  obtain ⟨maps, hmaps⟩ := hUV
  let eU := coordEquiv B U.1
  let eV := coordEquiv B V.1
  let maps' : ∀ j : J, Matrix (Fin (extDim B V.1 j)) (Fin (extDim B U.1 j)) k :=
    fun j y x => if h : j ∈ B then maps ⟨j,h⟩ (Fin.cast (dite_eq_left h) y) (Fin.cast (dite_eq_left h) x)
      else 1
  refine ⟨maps',?_⟩
  intro y
  change V.2 (eV y) = ∑ x, U.2 (eU x) * ∏ j, maps' j (y j) (x j)
  rw [hmaps]
  symm
  apply Fintype.sum_equiv eU
  intro x
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ B) (f := fun j => maps' j (y j) (x j))]
  · rw [Finset.prod_subtype B (fun j => Iff.rfl)]
    apply Finset.prod_congr rfl
    intro j hj
    simp [maps', eU, eV, coordEquiv,j.property]
  · intro j hj hnot
    simp [maps',hnot]


theorem Q_permute (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (a b : J → ℕ) (e : ∀ j, Fin (a j) ≃ Fin (b j))
    (Y : (∀ j, Fin (b j)) → k) : Q F a (fun i => Y (fun j => e j (i j))) = Q F b Y := by
  apply le_antisymm
  · exact Q_mono F hF hpos _ _ (restrict_pull a b (fun j => e j) Y)
  · have hh := Q_mono F hF hpos _ _ (restrict_pull b a (fun j => (e j).symm)
        (fun i => Y (fun j => e j (i j))))
    simpa only [Equiv.apply_symm_apply] using hh

theorem Q_finite (F : Quot (equivalent (k:=k) J) → NNReal) (d : J → ℕ)
    (X : (∀ j, Fin (d j)) → k) (hX : X ≠ 0) : Q F d X ≠ ⊤ ∧ Q F d X ≠ ⊥ := by
  simp [Q,hX]

theorem Q_inc_mono (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (a b : J → ℕ) (e : ∀ j, Fin (a j) ↪ Fin (b j)) :
    (∀ X : (∀ j, Fin (a j)) → k,
      Q F b (Function.extend (fun x : ∀ j, Fin (a j) => fun j => e j (x j)) X 0) ≤ Q F a X) ∧
    (∀ Y : (∀ j, Fin (b j)) → k, Q F a (fun i => Y (fun j => e j (i j))) ≤ Q F b Y) := by
  exact ⟨fun X => Q_mono F hF hpos _ _ (restrict_inc a b e X),
         fun Y => Q_mono F hF hpos _ _ (restrict_pull a b (fun j => e j) Y)⟩

theorem fold_restrict [Nonempty J] (d : J → ℕ) (X Y : (∀ j, Fin (d j)) → k) :
    restricts J (directSum J ⟨d,X⟩ ⟨d,Y⟩) ⟨d,X+Y⟩ := by
  classical
  let L (j : J) (i : Fin (d j)) := Fin.castAdd (d j) i
  let R (j : J) (i : Fin (d j)) := Fin.natAdd (d j) i
  let maps (j : J) (y : Fin (d j)) (x : Fin (d j + d j)) : k :=
    if x = L j y ∨ x = R j y then 1 else 0
  refine ⟨maps,?_⟩
  intro y
  let a : (j:J) → Fin (d j + d j) := fun j => L j (y j)
  let b : (j:J) → Fin (d j + d j) := fun j => R j (y j)
  have hab : a ≠ b := by
    intro h
    let j := Classical.choice (inferInstance : Nonempty J)
    have hv := congrArg Fin.val (congrFun h j)
    simp [a,b,L,R] at hv
    have hj := (y j).isLt
    change (y j).val < d j at hj
    omega
  let t := fun x : (j:J) → Fin (d j + d j) => (directSum J ⟨d,X⟩ ⟨d,Y⟩).2 x * ∏ j, maps j (y j) (x j)
  have ha : t a = X y := by
    have hh : ∀ j, (a j).val < d j := fun j => (y j).isLt
    simp [t, directSum, hh, a,L,maps]
  have hb : t b = Y y := by
    have hh : ∀ j, d j ≤ (b j).val := by intro j; simp [b,R]
    have hnot : ¬ ∀ j, (b j).val < d j := by
      intro hn
      exact (not_lt_of_ge (hh (Classical.choice (inferInstance : Nonempty J)))) (hn _)
    simp [t,directSum,hnot,hh,b,R,maps]
  have hzero : ∀ x, x ≠ a → x ≠ b → t x = 0 := by
    intro x hxa hxb
    by_cases hL : ∀ i, (x i).val < d i
    · obtain ⟨j,hj⟩ : ∃ j, x j ≠ a j := by contrapose! hxa; exact funext hxa
      have hnr : x j ≠ b j := by
        intro he
        have hh := hL j
        rw [he] at hh
        simp [b,R] at hh
      have hm : maps j (y j) (x j) = 0 := by simp [maps, show x j ≠ L j (y j) from hj, show x j ≠ R j (y j) from hnr]
      change _ * ∏ i, maps i (y i) (x i) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hm, mul_zero]
    · by_cases hR : ∀ i, d i ≤ (x i).val
      · obtain ⟨j,hj⟩ : ∃ j, x j ≠ b j := by contrapose! hxb; exact funext hxb
        have hnl : x j ≠ a j := by
          intro he
          have hh := hR j
          rw [he] at hh
          have hy := (y j).isLt
          simp [a,L] at hh
          omega
        have hm : maps j (y j) (x j) = 0 := by simp [maps, show x j ≠ L j (y j) from hnl, show x j ≠ R j (y j) from hj]
        change _ * ∏ i, maps i (y i) (x i) = 0
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hm, mul_zero]
      · simp [t,directSum,hL,hR]
  change X y + Y y = ∑ x, t x
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset _))]
  · simpa [hab,ha,hb]
  · intro x hx hnot
    apply hzero x
    · intro h; exact hnot (by simp [h])
    · intro h; exact hnot (by simp [h])

theorem F_add_le [Nonempty J] (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (d : J → ℕ) (X Y : (∀ j, Fin (d j)) → k) :
    F (tensorClass J ⟨d,X+Y⟩) ≤ F (tensorClass J ⟨d,X⟩) + F (tensorClass J ⟨d,Y⟩) := by
  rw [← hF.2.2.1]
  exact hF.2.2.2.2 _ _ (fold_restrict d X Y)

theorem zero_restrict [Nonempty J] (d : J → ℕ) :
    restricts J (zero (k:=k) J) ⟨d,0⟩ := by
  classical
  refine ⟨fun _ _ _ => 0,?_⟩
  intro y
  simp [zero]

theorem F_zero [Nonempty J] (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F) (d : J → ℕ) :
    F (tensorClass J ⟨d,0⟩) = 0 := by
  have h := hF.2.2.2.2 _ _ (zero_restrict (k:=k) d)
  rw [hF.1] at h
  exact le_antisymm h zero_le

theorem F_sum_le [Nonempty J] (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (d : J → ℕ) {I : Type*} (s : Finset I) (X : I → (∀ j, Fin (d j)) → k) :
    F (tensorClass J ⟨d, ∑ i ∈ s, X i⟩) ≤ ∑ i ∈ s, F (tensorClass J ⟨d,X i⟩) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F_zero F hF]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (F_add_le F hF d (X i) (∑ i ∈ s, X i)).trans (add_le_add_right ih _)

theorem Q_sum [Nonempty J] (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (d : J → ℕ) (r : ℕ) (hr : 0 < r) (X : Fin r → (∀ j, Fin (d j)) → k) :
    ∃ m : Fin r, (∀ i, Q F d (X i) ≤ Q F d (X m)) ∧
      Q F d (∑ i, X i) ≤ Q F d (X m) + ↑((1:ℝ) * Real.log (r:ℝ)) := by
  classical
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨m,hm,hmmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun i => F (tensorClass J ⟨d,X i⟩)) Finset.univ_nonempty
  have hmax : ∀ i, F (tensorClass J ⟨d,X i⟩) ≤ F (tensorClass J ⟨d,X m⟩) := fun i => hmmax i (Finset.mem_univ i)
  by_cases hXm : X m = 0
  · have hXi : ∀ i, X i = 0 := by
      intro i
      by_contra hc
      have hi := hmax i
      rw [hXm,F_zero F hF] at hi
      exact (not_lt_of_ge hi) (hpos ⟨d,X i⟩ hc)
    refine ⟨m,?_,?_⟩
    · intro i; simp [Q,hXi]
    · simp [Q,hXi,EReal.bot_add]
  have hFm : 0 < (F (tensorClass J ⟨d,X m⟩) : ℝ) := by exact_mod_cast hpos ⟨d,X m⟩ hXm
  refine ⟨m,?_,?_⟩
  · intro i
    by_cases hi : X i = 0
    · simp [Q,hi]
    · simp only [Q,ite_eq_right hi,ite_eq_right hXm,EReal.coe_le_coe_iff]
      exact Real.log_le_log (by exact_mod_cast hpos ⟨d,X i⟩ hi) (by exact_mod_cast hmax i)
  by_cases hz : (∑ i, X i) = 0
  · simp [Q,hz]
  have hFsum : F (tensorClass J ⟨d,∑ i, X i⟩) ≤ r * F (tensorClass J ⟨d,X m⟩) := by
    apply (F_sum_le F hF d Finset.univ X).trans
    calc
      _ ≤ ∑ i : Fin r, F (tensorClass J ⟨d,X m⟩) := Finset.sum_le_sum fun i _ => hmax i
      _ = _ := by simp [nsmul_eq_mul]
  simp only [Q,ite_eq_right hz, ite_eq_right hXm, one_mul, ← EReal.coe_add,EReal.coe_le_coe_iff]
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [← Real.log_mul hFm.ne' hrR.ne']
  apply Real.log_le_log (by exact_mod_cast hpos ⟨d,∑ i, X i⟩ hz)
  rw [mul_comm]
  exact_mod_cast hFsum

theorem Q_diag (F : Quot (equivalent (k:=k) J) → NNReal) (B : Finset J)
    (hw : 0 ≤ width F B)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (hd : ∀ r : ℕ, 0 < r → (F (tensorClass J (diagonal B r)) : ℝ) = Real.rpow (r:ℝ) (width F B))
    (r : ℕ) (hr : 0 < r) :
    Q F (diagonal (k:=k) B r).1 (diagonal B r).2 = ↑(width F B * Real.log (r:ℝ)) := by
  classical
  have hn : (diagonal (k:=k) B r).2 ≠ 0 := by
    intro hz
    let x : (j : J) → Fin ((diagonal (k:=k) B r).1 j) := fun j =>
      ⟨0,by by_cases h : j ∈ B <;> simp [diagonal,h,hr]⟩
    have hh := congrFun hz x
    have hval : (diagonal (k:=k) B r).2 x = 1 := by simp [diagonal,x]
    rw [hval] at hh
    exact one_ne_zero hh
  simp only [Q,ite_eq_right hn]
  rw [hd r hr]
  change (↑(Real.log ((r:ℝ) ^ width F B)) : EReal) = _
  rw [Real.log_rpow (by exact_mod_cast hr),mul_comm]

theorem Q_soft (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hJ : 2 ≤ Fintype.card J)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (B : Finset J) (hB : B.Nonempty) (hw : 0 < width F B)
    (hd : ∀ r : ℕ, 0 < r → (F (tensorClass J (diagonal B r)) : ℝ) = Real.rpow (r:ℝ) (width F B))
    (a b : J → ℕ) (X : (∀ j, Fin (a j)) → k) (Y : (∀ j, Fin (b j)) → k)
    (ha : ∀ j, j ∉ B → a j = 1) (hb : ∀ j, j ∉ B → b j = 1)
    (hx : X ≠ 0) (hy : Y ≠ 0) :
    Real.exp ((Q F (DSBridge.s B a b) (DSBridge.S B a b X Y)).toReal / width F B) =
    Real.exp ((Q F a X).toReal / width F B) + Real.exp ((Q F b Y).toReal / width F B) := by
  classical
  haveI : Nonempty J := ⟨hB.choose⟩
  have hh := DirectSumsOnASubset k J hJ B hB (Q F) 1 (width F B) hw.le
    (Q_finite F) (Q_product F hF hpos) (Q_inc_mono F hF hpos) (Q_permute F hF hpos)
    (Q_sum F hF hpos) (Q_diag F B hw.le hpos hd) a b X Y ha hb hx hy
  exact hh.2 hw

theorem zero_width_value (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hw : width F B = 0)
    (hd : ∀ r : ℕ, 0 < r → (F (tensorClass J (diagonal B r)) : ℝ) = Real.rpow (r:ℝ) (width F B))
    (X : Tensor (k:=k) ↥B)
    (hlo : 1 ≤ F (tensorClass J (embed B X)))
    (hhi : ∃ r : ℕ, 0 < r ∧ restricts J (diagonal B r) (embed B X)) :
    logValue F (embed B X) = 0 := by
  obtain ⟨r,hr,hres⟩ := hhi
  have hh := hF.2.2.2.2 _ _ hres
  have hd1 := hd r hr
  change (F (tensorClass J (diagonal B r)) : ℝ) = (r:ℝ) ^ width F B at hd1
  rw [hw,Real.rpow_zero] at hd1
  have h1 : F (tensorClass J (diagonal B r)) = 1 := by exact_mod_cast hd1
  rw [h1] at hh
  simp [logValue,le_antisymm hh hlo]


theorem embed_ne_zero_iff (B : Finset J) (X : Tensor (k:=k) ↥B) :
    (embed B X).2 ≠ 0 ↔ X.2 ≠ 0 := by
  classical
  constructor
  · intro h hz
    apply h
    funext i
    simp [embed,hz]
  · intro h hz
    apply h
    funext i
    have hh := congrFun hz ((coordEquiv B X.1).symm i)
    change X.2 (coordEquiv B X.1 ((coordEquiv B X.1).symm i)) = 0 at hh
    simpa using hh

theorem zero_class [Nonempty J] (X : Tensor (k:=k) J) (hz : X.2 = 0) :
    tensorClass J X = tensorClass J (zero J) := by
  apply Quot.sound
  constructor
  · refine ⟨fun _ _ _ => 0,?_⟩
    intro y
    simp [zero,hz]
  · rcases X with ⟨d,X⟩
    change X = 0 at hz
    subst X
    exact zero_restrict d

theorem embed_value_respect (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (U V : Tensor (k:=k) ↥B) (h : equivalent ↥B U V) :
    F (tensorClass J (embed B U)) = F (tensorClass J (embed B V)) := by
  apply le_antisymm
  · exact hF.2.2.2.2 _ _ (embed_restrict B V U h.2)
  · exact hF.2.2.2.2 _ _ (embed_restrict B U V h.1)

def normalize (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) : Quot (equivalent (k:=k) ↥B) → NNReal :=
  Quot.lift (fun U => F (tensorClass J (embed B U)) ^ (width F B)⁻¹)
    (fun U V h => congrArg (fun x : NNReal => x ^ (width F B)⁻¹) (embed_value_respect F hF B U V h))

theorem normalize_eval (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hB : B.Nonempty)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (X : Tensor (k:=k) ↥B)
    (hX : tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)) :
    (normalize F hF B (tensorClass ↥B X) : ℝ) = Real.exp (logValue F (embed B X) / width F B) := by
  haveI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  have hx : X.2 ≠ 0 := fun h => hX (zero_class X h)
  have h0 : 0 < (F (tensorClass J (embed B X)) : ℝ) := by exact_mod_cast hpos _ ((embed_ne_zero_iff B X).2 hx)
  change ((F (tensorClass J (embed B X)) ^ (width F B)⁻¹ : NNReal) : ℝ) = _
  rw [NNReal.coe_rpow,Real.rpow_def_of_pos h0]
  simp [logValue,div_eq_mul_inv,mul_comm]

theorem normalize_spectral (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hB : B.Nonempty) (hw : 0 < width F B)
    (hzero : F (tensorClass J (embed B (zero ↥B))) = 0)
    (hone : F (tensorClass J (embed B (one ↥B))) = 1)
    (hmul : ∀ U V : Tensor (k:=k) ↥B, F (tensorClass J (embed B (tensorProduct ↥B U V))) =
      F (tensorClass J (embed B U)) * F (tensorClass J (embed B V)))
    (hadd : ∀ U V : Tensor (k:=k) ↥B,
      F (tensorClass J (embed B (directSum ↥B U V))) ^ (width F B)⁻¹ =
       F (tensorClass J (embed B U)) ^ (width F B)⁻¹ + F (tensorClass J (embed B V)) ^ (width F B)⁻¹) :
    isSpectral ↥B (normalize F hF B) := by
  refine ⟨?_,?_,hadd,?_,?_⟩
  · change F (tensorClass J (embed B (zero ↥B))) ^ (width F B)⁻¹ = 0
    rw [hzero,NNReal.zero_rpow (inv_ne_zero hw.ne')]
  · change F (tensorClass J (embed B (one ↥B))) ^ (width F B)⁻¹ = 1
    rw [hone,NNReal.one_rpow]
  · intro U V
    change F (tensorClass J (embed B (tensorProduct ↥B U V))) ^ (width F B)⁻¹ = _
    rw [hmul,NNReal.mul_rpow]
    rfl
  · intro U V hr
    exact NNReal.rpow_le_rpow (hF.2.2.2.2 _ _ (embed_restrict B U V hr)) (inv_nonneg.mpr hw.le)


theorem F_embed_sum_positive (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hJ : 2 ≤ Fintype.card J)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (B : Finset J) (hB : B.Nonempty) (hw : 0 < width F B)
    (hd : ∀ r : ℕ, 0 < r → (F (tensorClass J (diagonal B r)) : ℝ) = Real.rpow (r:ℝ) (width F B))
    (a b : J → ℕ) (X : (∀ j, Fin (a j)) → k) (Y : (∀ j, Fin (b j)) → k)
    (ha : ∀ j, j ∉ B → a j = 1) (hb : ∀ j, j ∉ B → b j = 1)
    (hx : X ≠ 0) (hy : Y ≠ 0) :
    F (tensorClass J ⟨DSBridge.s B a b,DSBridge.S B a b X Y⟩) ^ (width F B)⁻¹ =
      F (tensorClass J ⟨a,X⟩) ^ (width F B)⁻¹ + F (tensorClass J ⟨b,Y⟩) ^ (width F B)⁻¹ := by
  classical
  have hs := DSBridge.S_nonzero B hB a b ha hb X Y hx
  have hX0 : 0 < (F (tensorClass J ⟨a,X⟩) : ℝ) := by exact_mod_cast hpos ⟨a,X⟩ hx
  have hY0 : 0 < (F (tensorClass J ⟨b,Y⟩) : ℝ) := by exact_mod_cast hpos ⟨b,Y⟩ hy
  have hS0 : 0 < (F (tensorClass J ⟨DSBridge.s B a b,DSBridge.S B a b X Y⟩) : ℝ) :=
    by exact_mod_cast hpos _ hs
  have hh := Q_soft F hF hJ hpos B hB hw hd a b X Y ha hb hx hy
  apply NNReal.eq
  simp only [NNReal.coe_add,NNReal.coe_rpow]
  rw [Real.rpow_def_of_pos hX0,Real.rpow_def_of_pos hY0,Real.rpow_def_of_pos hS0]
  simpa [Q,hs,hx,hy,div_eq_mul_inv,mul_comm] using hh

theorem F_embed_zero (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (hB : B.Nonempty) : F (tensorClass J (embed B (zero ↥B))) = 0 := by
  haveI : Nonempty J := ⟨hB.choose⟩
  unfold embed zero
  change F (tensorClass J ⟨_,0⟩) = 0
  exact F_zero F hF _

theorem class_congr (U V : Tensor (k:=k) J)
    (h : U.1 = V.1)
    (hv : ∀ y : ∀ j, Fin (V.1 j), V.2 y = U.2 (fun j => Fin.cast (congrFun h.symm j) (y j))) :
    tensorClass J U = tensorClass J V := by
  apply Quot.sound
  constructor
  · have hr := restrict_pull V.1 U.1 (fun j => Fin.cast (congrFun h.symm j)) U.2
    have he : V = ⟨V.1,fun y => U.2 (fun j => Fin.cast (congrFun h.symm j) (y j))⟩ := by
      refine Sigma.ext ?_ ?_
      · rfl
      exact heq_of_eq (funext hv)
    rwa [← he] at hr
  · have hr := restrict_pull U.1 V.1 (fun j => Fin.cast (congrFun h j)) V.2
    have he : U = ⟨U.1,fun y => V.2 (fun j => Fin.cast (congrFun h j) (y j))⟩ := by
      refine Sigma.ext ?_ ?_
      · rfl
      apply heq_of_eq
      funext y
      rw [hv]
      congr 1
    rwa [← he] at hr

theorem F_embed_one (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) : F (tensorClass J (embed B (one ↥B))) = 1 := by
  have hc := class_congr (embed B (one (k:=k) ↥B)) (one J)
    (by funext j; simp [embed,one])
    (by intro y; rfl)
  rw [hc,hF.2.1]


theorem embed_prod_class (B : Finset J) (U V : Tensor (k:=k) ↥B) :
    tensorClass J (embed B (tensorProduct ↥B U V)) =
      tensorClass J (tensorProduct J (embed B U) (embed B V)) := by
  classical
  have hd : (embed B (tensorProduct ↥B U V)).1 =
      (tensorProduct J (embed B U) (embed B V)).1 := by
    funext j
    by_cases h : j ∈ B <;> simp [embed,tensorProduct,h]
  refine class_congr _ _ hd ?_
  intro y
  change U.2 (fun i => Fin.cast _ ((finProdFinEquiv.symm (y i.val)).1)) *
    V.2 (fun i => Fin.cast _ ((finProdFinEquiv.symm (y i.val)).2)) =
    U.2 (fun i => (finProdFinEquiv.symm (Fin.cast _ (Fin.cast _ (y i.val)))).1) *
    V.2 (fun i => (finProdFinEquiv.symm (Fin.cast _ (Fin.cast _ (y i.val)))).2)
  congr 1
  · apply congrArg U.2
    funext i
    apply Fin.ext
    change (y i.val).val / (embed B V).1 i.val = (y i.val).val / V.1 i
    simp [embed,i.property]
  · apply congrArg V.2
    funext i
    apply Fin.ext
    change (y i.val).val % (embed B V).1 i.val = (y i.val).val % V.1 i
    simp [embed,i.property]

theorem F_embed_mul (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (U V : Tensor (k:=k) ↥B) :
    F (tensorClass J (embed B (tensorProduct ↥B U V))) =
      F (tensorClass J (embed B U)) * F (tensorClass J (embed B V)) := by
  rw [embed_prod_class,hF.2.2.2.1]


theorem embed_sum_class (B : Finset J) (hB : B.Nonempty) (U V : Tensor (k:=k) ↥B) :
    tensorClass J (embed B (directSum ↥B U V)) =
    tensorClass J ⟨DSBridge.s B (embed B U).1 (embed B V).1,
      DSBridge.S B (embed B U).1 (embed B V).1 (embed B U).2 (embed B V).2⟩ := by
  classical
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  let a := (embed B U).1
  let b := (embed B V).1
  have ha : ∀ j, j ∉ B → a j = 1 := by intro j hj; simp [a,embed,hj]
  have hb : ∀ j, j ∉ B → b j = 1 := by intro j hj; simp [b,embed,hj]
  have hd : (embed B (directSum ↥B U V)).1 = DSBridge.s B a b := by
    funext j
    by_cases h : j ∈ B <;> simp [a,b,DSBridge.s,embed,directSum,h]
  refine class_congr _ _ hd ?_
  intro c
  change DSBridge.S B a b (embed B U).2 (embed B V).2 c = _
  rw [DSBridge.sum_bridge B a b ha hb]
  let p : (j : ↥B) → Fin (U.1 j + V.1 j) := fun j =>
    Fin.cast (by simp [DSBridge.s,a,b,embed,j.property]) (c j.val)
  have hh : (embed B (directSum ↥B U V)).2 (fun j => Fin.cast (congrFun hd.symm j) (c j)) =
      (directSum ↥B U V).2 p := by
    unfold embed
    dsimp
    congr 1
  rw [hh]
  have heL (x : (j:↥B) → Fin (a j.val)) :
      (embed B U).2 (DSBridge.extendCoord B a ha x) =
        U.2 (fun j => Fin.cast (by simp [a,embed,j.property]) (x j)) := by
    unfold embed
    dsimp
    apply congrArg
    funext j
    simp [DSBridge.extendCoord,j.property]
    rfl
  have heR (x : (j:↥B) → Fin (b j.val)) :
      (embed B V).2 (DSBridge.extendCoord B b hb x) =
        V.2 (fun j => Fin.cast (by simp [b,embed,j.property]) (x j)) := by
    unfold embed
    dsimp
    apply congrArg
    funext j
    simp [DSBridge.extendCoord,j.property]
    rfl
  by_cases hL : ∀ j : ↥B, (p j).val < U.1 j
  · let x : (j:↥B) → Fin (a j.val) := fun j => Fin.cast (by simp [a,embed,j.property]) (Fin.castLT (p j) (hL j))
    have hdL : (fun j : ↥B => DSBridge.decode B a b j (c j.val)) = fun j => Sum.inl (x j) := by
      funext j
      unfold DSBridge.decode
      rw [← finSumFinEquiv_symm_apply_castAdd]
      congr 1
    rw [hdL,BinomialGroup.sumValue_inl,heL]
    simp only [directSum,dif_pos hL]
    congr 1
  · by_cases hR : ∀ j : ↥B, U.1 j ≤ (p j).val
    · let y : (j:↥B) → Fin (b j.val) := fun j =>
        Fin.cast (by simp [b,embed,j.property]) (Fin.subNat (U.1 j) (Fin.cast (Nat.add_comm _ _) (p j)) (hR j))
      have hdR : (fun j : ↥B => DSBridge.decode B a b j (c j.val)) = fun j => Sum.inr (y j) := by
        funext j
        unfold DSBridge.decode
        rw [← finSumFinEquiv_symm_apply_natAdd]
        congr 1
        apply Fin.ext
        simp only [Fin.val_cast,Fin.val_natAdd,y,Fin.val_subNat]
        have hj := hR j
        have hp : (p j).val = (c j.val).val := rfl
        have ha1 : a j.val = U.1 j := by simp [a,embed,j.property]
        omega
      rw [hdR,BinomialGroup.sumValue_inr,heR]
      simp only [directSum,dif_neg hL,dif_pos hR]
      congr 1
    · obtain ⟨jl,hjl⟩ : ∃ j : ↥B, (p j).val < U.1 j := by push_neg at hR; exact hR
      obtain ⟨jr,hjr⟩ : ∃ j : ↥B, U.1 j ≤ (p j).val := by push_neg at hL; exact hL
      let x : Fin (a jl.val) := Fin.cast (by simp [a,embed,jl.property]) (Fin.castLT (p jl) hjl)
      let y : Fin (b jr.val) := Fin.cast (by simp [b,embed,jr.property]) (Fin.subNat (U.1 jr) (Fin.cast (Nat.add_comm _ _) (p jr)) hjr)
      have hl : DSBridge.decode B a b jl (c jl.val) = Sum.inl x := by
        unfold DSBridge.decode
        rw [← finSumFinEquiv_symm_apply_castAdd]
        congr 1
      have hr : DSBridge.decode B a b jr (c jr.val) = Sum.inr y := by
        unfold DSBridge.decode
        rw [← finSumFinEquiv_symm_apply_natAdd]
        congr 1
        apply Fin.ext
        simp only [Fin.val_cast,Fin.val_natAdd,y,Fin.val_subNat]
        have hp : (p jr).val = (c jr.val).val := rfl
        have ha1 : a jr.val = U.1 jr := by simp [a,embed,jr.property]
        omega
      rw [BinomialGroup.sumValue_mixed _ _ _ jl jr x y hl hr]
      simp only [directSum,dif_neg hL,dif_neg hR]


theorem inc_class (a b : J → ℕ) (e : ∀ j, Fin (a j) ↪ Fin (b j))
    (X : (∀ j, Fin (a j)) → k) :
    tensorClass J ⟨b,Function.extend (fun x : ∀ j, Fin (a j) => fun j => e j (x j)) X 0⟩ =
      tensorClass J ⟨a,X⟩ := by
  apply Quot.sound
  constructor
  · have hr := restrict_pull a b (fun j => e j)
      (Function.extend (fun x : ∀ j, Fin (a j) => fun j => e j (x j)) X 0)
    have he : (fun i => Function.extend (fun x : ∀ j, Fin (a j) => fun j => e j (x j)) X 0 (fun j => e j (i j))) = X := by
      funext i
      apply (DirectSumHelpers.coord_inj e).extend_apply
    rw [he] at hr
    exact hr
  · exact restrict_inc a b e X

theorem DSBridge_zero_left (B : Finset J) (a b : J → ℕ) (hb : ∀ j, j ∉ B → b j = 1)
    (Y : (∀ j, Fin (b j)) → k) :
    tensorClass J ⟨DSBridge.s B a b,DSBridge.S B a b 0 Y⟩ = tensorClass J ⟨b,Y⟩ := by
  classical
  let e (j : J) : Fin (b j) ↪ Fin (DSBridge.s B a b j) :=
    ⟨DSBridge.secondBlock B a b j,by
      intro x y h
      by_cases hj : j ∈ B
      · change DSBridge.secondBlock B a b j x = DSBridge.secondBlock B a b j y at h
        have hv (i : Fin (b j)) : (DSBridge.secondBlock B a b j i).val = a j + i.val := by
          simp [DSBridge.secondBlock,hj]
          rfl
        apply Fin.ext
        have h1 := (hv x).symm.trans ((congrArg Fin.val h).trans (hv y))
        exact Nat.add_left_cancel h1
      · apply Fin.ext
        have hx := x.isLt
        have hy := y.isLt
        have hh := hb j hj
        omega⟩
  change tensorClass J ⟨DSBridge.s B a b,DSBridge.S B a b 0 Y⟩ = _
  unfold DSBridge.S
  have hz : Function.extend (fun i : ∀ j, Fin (a j) => fun j => DSBridge.firstBlock B a b j (i j))
      (0 : (∀ j, Fin (a j)) → k) (fun _ => 0) = 0 := Function.extend_const _ _
  rw [hz,zero_add]
  exact inc_class b _ e Y

theorem DSBridge_zero_right (B : Finset J) (a b : J → ℕ) (ha : ∀ j, j ∉ B → a j = 1)
    (X : (∀ j, Fin (a j)) → k) :
    tensorClass J ⟨DSBridge.s B a b,DSBridge.S B a b X 0⟩ = tensorClass J ⟨a,X⟩ := by
  classical
  let e (j : J) : Fin (a j) ↪ Fin (DSBridge.s B a b j) :=
    ⟨DSBridge.firstBlock B a b j,by
      intro x y h
      by_cases hj : j ∈ B
      · have hh := congrArg Fin.val h
        simp [DSBridge.firstBlock,hj] at hh
        exact Fin.ext hh
      · apply Fin.ext
        have hx := x.isLt
        have hy := y.isLt
        have hh := ha j hj
        omega⟩
  unfold DSBridge.S
  have hz : Function.extend (fun i : ∀ j, Fin (b j) => fun j => DSBridge.secondBlock B a b j (i j))
      (0 : (∀ j, Fin (b j)) → k) (fun _ => 0) = 0 := Function.extend_const _ _
  rw [hz,add_zero]
  exact inc_class a _ e X

theorem F_embed_add (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hJ : 2 ≤ Fintype.card J)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (B : Finset J) (hB : B.Nonempty) (hw : 0 < width F B)
    (hd : ∀ r : ℕ, 0 < r → (F (tensorClass J (diagonal B r)) : ℝ) = Real.rpow (r:ℝ) (width F B))
    (U V : Tensor (k:=k) ↥B) :
    F (tensorClass J (embed B (directSum ↥B U V))) ^ (width F B)⁻¹ =
       F (tensorClass J (embed B U)) ^ (width F B)⁻¹ + F (tensorClass J (embed B V)) ^ (width F B)⁻¹ := by
  classical
  haveI : Nonempty J := ⟨hB.choose⟩
  rw [embed_sum_class B hB]
  have ha : ∀ j, j ∉ B → (embed B U).1 j = 1 := by intro j hj; simp [embed,hj]
  have hb : ∀ j, j ∉ B → (embed B V).1 j = 1 := by intro j hj; simp [embed,hj]
  by_cases hu : (embed B U).2 = 0
  · rw [hu,DSBridge_zero_left B _ _ hb]
    have he : embed B U = ⟨(embed B U).1,0⟩ := by exact Sigma.ext (by rfl) (heq_of_eq hu)
    rw [he,F_zero F hF,NNReal.zero_rpow (inv_ne_zero hw.ne'),zero_add]
  · by_cases hv : (embed B V).2 = 0
    · rw [hv,DSBridge_zero_right B _ _ ha]
      have he : embed B V = ⟨(embed B V).1,0⟩ := by exact Sigma.ext (by rfl) (heq_of_eq hv)
      rw [he,F_zero F hF,NNReal.zero_rpow (inv_ne_zero hw.ne'),add_zero]
    · exact F_embed_sum_positive F hF hJ hpos B hB hw hd _ _ _ _ ha hb hu hv

theorem normalization (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (hJ : 2 ≤ Fintype.card J)
    (hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U))
    (B : Finset J) (hB : B.Nonempty) (hw : 0 < width F B)
    (hd : ∀ r : ℕ, 0 < r → (F (tensorClass J (diagonal B r)) : ℝ) = Real.rpow (r:ℝ) (width F B)) :
    ∃ G : Quot (equivalent (k:=k) ↥B) → NNReal, isSpectral ↥B G ∧
      ∀ X : Tensor (k:=k) ↥B, tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B) →
        (G (tensorClass ↥B X) : ℝ) = Real.exp (logValue F (embed B X) / width F B) := by
  refine ⟨normalize F hF B, normalize_spectral F hF B hB hw (F_embed_zero F hF B hB)
      (F_embed_one F hF B) (F_embed_mul F hF B) (F_embed_add F hF hJ hpos B hB hw hd), ?_⟩
  exact normalize_eval F hF B hB hpos

end SWNormalize

namespace SWTree
open Classical
local instance (p : Prop) : Decidable p := Classical.propDecidable p
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]

def wire (L : List (Finset J)) : Tensor (k:=k) J :=
  match L with
  | [] => one J
  | S :: L => tensorProduct J (diagonal S 2) (wire L)

def edgeCoord (B S : Finset J) (y : ∀ j : J, Fin ((diagonal (k:=k) B 2).1 j))
    (j : J) : Fin ((diagonal (k:=k) S 2).1 j) :=
  ⟨(y j).val % (if j ∈ S then 2 else 1), Nat.mod_lt _ (by
     change 0 < if j ∈ S then 2 else 1
     split <;> decide)⟩

def code (B : Finset J)
    (y : ∀ j : J, Fin ((diagonal (k:=k) B 2).1 j)) (L : List (Finset J))
    (j : J) : Fin ((wire (k:=k) L).1 j) :=
  match L with
  | [] => ⟨0, by change 0 < 1; decide⟩
  | S :: L => finProdFinEquiv (edgeCoord B S y j, code B y L j)

theorem edgeCoord_val {B S : Finset J} (hSB : S ⊆ B)
    (y : ∀ j : J, Fin ((diagonal (k:=k) B 2).1 j)) {j : J} (hj : j ∈ S) :
    (edgeCoord B S y j).val = (y j).val := by
  change (y j).val % (if j ∈ S then 2 else 1) = (y j).val
  have hb := (y j).isLt
  change (y j).val < (if j ∈ B then 2 else 1) at hb
  rw [if_pos (hSB hj)] at hb
  rw [if_pos hj, Nat.mod_eq_of_lt hb]

def agrees {B : Finset J} (y : ∀ j : J, Fin ((diagonal (k:=k) B 2).1 j))
    (S : Finset J) : Prop := ∀ i j : ↥S, (y i.val).val = (y j.val).val

theorem eval_edge {B S : Finset J} (hSB : S ⊆ B)
    (y : ∀ j : J, Fin ((diagonal (k:=k) B 2).1 j)) :
    (diagonal (k:=k) S 2).2 (edgeCoord B S y) =
      if agrees y S then 1 else 0 := by
  have hiff : (∀ i j : ↥S, (edgeCoord B S y i.val).val = (edgeCoord B S y j.val).val) ↔ agrees y S := by
    constructor
    · intro h i j
      have hh := h i j
      rw [edgeCoord_val hSB y i.property, edgeCoord_val hSB y j.property] at hh
      exact hh
    · intro h i j
      rw [edgeCoord_val hSB y i.property, edgeCoord_val hSB y j.property]
      exact h i j
  calc
    (diagonal (k:=k) S 2).2 (edgeCoord B S y) =
      @ite k (∀ i j : ↥S, (edgeCoord B S y i.val).val = (edgeCoord B S y j.val).val)
        (Classical.propDecidable _) 1 0 := rfl
    _ = _ := by
      by_cases h : agrees y S
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

theorem wire_eval (B : Finset J)
    (y : ∀ j : J, Fin ((diagonal (k:=k) B 2).1 j))
    (L : List (Finset J)) (hsub : ∀ S ∈ L, S ⊆ B) :
    (wire (k:=k) L).2 (code B y L) =
      if ∀ S ∈ L, agrees y S then 1 else 0 := by
  induction L with
  | nil => simp [wire, one]
  | cons S L ih =>
    simp only [wire, code, tensorProduct, Equiv.symm_apply_apply]
    rw [eval_edge (hsub S (by simp)) y, ih (fun A h => hsub A (by simp [h]))]
    simp only [List.mem_cons, forall_eq_or_imp]
    split_ifs <;> simp_all

theorem select_map {U V : Tensor (k:=k) J}
    (c : ∀ y : ∀ j, Fin (V.1 j), ∀ j, Fin (U.1 j))
    (loc : ∀ j, Fin (V.1 j) → Fin (U.1 j))
    (hc : ∀ y j, c y j = loc j (y j))
    (hv : ∀ y, V.2 y = U.2 (c y)) :
    restricts J U V := by
  classical
  refine ⟨fun j y x => if x = loc j y then 1 else 0, ?_⟩
  intro y
  rw [hv]
  rw [Finset.sum_eq_single (c y)]
  · simp [hc]
  · intro x _ hne
    have hbad : ∃ j, x j ≠ loc j (y j) := by
      by_contra! h
      apply hne
      funext j
      rw [hc]
      exact h j
    obtain ⟨j,hj⟩ := hbad
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  · simp

-- The chosen loc code uses only the vertex's output bit.
def localCode (B : Finset J) (L : List (Finset J))
    (j : J) (a : Fin ((diagonal (k:=k) B 2).1 j)) : Fin ((wire (k:=k) L).1 j) :=
  match L with
  | [] => ⟨0, by change 0 < 1; decide⟩
  | S :: L =>
    finProdFinEquiv (⟨a.val % (if j ∈ S then 2 else 1),
      Nat.mod_lt _ (by split <;> decide)⟩, localCode B L j a)

theorem code_local (B : Finset J) (L : List (Finset J))
    (y : ∀ j, Fin ((diagonal (k:=k) B 2).1 j)) (j : J) :
    code B y L j = localCode B L j (y j) := by
  induction L with
  | nil => rfl
  | cons S L ih => simp only [code, localCode, edgeCoord, ih]; rfl

theorem wire_restrict (B : Finset J) (L : List (Finset J))
    (hsub : ∀ S ∈ L, S ⊆ B)
    (hconn : ∀ y : ∀ j, Fin ((diagonal (k:=k) B 2).1 j),
      (∀ S ∈ L, agrees y S) → agrees y B) :
    restricts J (wire (k:=k) L) (diagonal B 2) := by
  apply select_map (code B · L) (localCode B L) (code_local B L)
  intro y
  rw [wire_eval B y L hsub]
  change (if agrees y B then (1:k) else 0) = _
  have hiff : agrees y B ↔ ∀ S ∈ L, agrees y S := by
    constructor
    · intro h S hs i j
      exact h ⟨i.val,hsub S hs i.property⟩ ⟨j.val,hsub S hs j.property⟩
    · exact hconn y
  simp [hiff]

theorem wire_value (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (L : List (Finset J)) :
    F (tensorClass J (wire L)) = (L.map fun S => F (tensorClass J (diagonal S 2))).prod := by
  induction L with
  | nil => simpa [wire] using hF.2.1
  | cons S L ih => simp only [wire, hF.2.2.2.1, List.map_cons, List.prod_cons, ih]

theorem diag_one (B : Finset J) : restricts J (diagonal (k:=k) B 2) (one J) := by
  let c : ∀ j : J, Fin ((diagonal (k:=k) B 2).1 j) :=
    fun j => ⟨0, by change 0 < if j ∈ B then 2 else 1; split <;> decide⟩
  apply select_map (fun _ => c) (fun j _ => c j) (by intros; rfl)
  intro y
  simp [one, diagonal, c]

theorem diag_ge_one (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) : 1 ≤ F (tensorClass J (diagonal B 2)) := by
  rw [← hF.2.1]
  exact hF.2.2.2.2 _ _ (diag_one B)

theorem wire_positive (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (L : List (Finset J)) : 0 < (F (tensorClass J (wire L)) : ℝ) := by
  induction L with
  | nil => simp [wire,hF.2.1]
  | cons S L ih =>
    rw [wire,hF.2.2.2.1, NNReal.coe_mul]
    exact mul_pos (by exact_mod_cast (lt_of_lt_of_le zero_lt_one (diag_ge_one F hF S))) ih

theorem wire_width (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (L : List (Finset J)) :
    logValue F (wire L) / Real.log 2 = (L.map fun S => width F S).sum := by
  induction L with
  | nil => simp [wire,logValue,hF.2.1]
  | cons S L ih =>
    simp only [logValue,wire,hF.2.2.2.1,NNReal.coe_mul,List.map_cons,List.sum_cons,width]
    rw [Real.log_mul (ne_of_gt (by exact_mod_cast (lt_of_lt_of_le zero_lt_one (diag_ge_one F hF S)))) (ne_of_gt (wire_positive F hF L)), add_div]
    exact congrArg ((Real.log ↑(F (tensorClass J (diagonal S 2))) / Real.log 2) + ·) ih

theorem width_le_wire (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (L : List (Finset J)) (hsub : ∀ S ∈ L, S ⊆ B)
    (hconn : ∀ y : ∀ j, Fin ((diagonal (k:=k) B 2).1 j),
      (∀ S ∈ L, agrees y S) → agrees y B) :
    width F B ≤ (L.map fun S => width F S).sum := by
  rw [← wire_width F hF L]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log
  · exact_mod_cast (lt_of_lt_of_le zero_lt_one (diag_ge_one F hF B))
  · exact_mod_cast hF.2.2.2.2 _ _ (wire_restrict B L hsub hconn)
end SWTree
namespace SWTree
open SpectralWidthBase
open scoped BigOperators Sym2
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
def edgeSupport (B : Finset J) : Sym2 ↥B → Finset J :=
  Sym2.lift ⟨fun x y => {x.val,y.val}, fun x y => Finset.insert_comm x.val y.val ∅⟩

theorem edgeSupport_sub (B : Finset J) (e : Sym2 ↥B) : edgeSupport B e ⊆ B := by
  induction e using Sym2.inductionOn with
  | _ x y => simp [edgeSupport, Finset.insert_subset_iff, x.property, y.property]

theorem connected_width (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (B : Finset J) (G : SimpleGraph ↥B) (hG : G.Connected) :
    width F B ≤ ∑ e ∈ @SimpleGraph.edgeFinset _ G (Fintype.ofFinite _),
      Sym2.lift ⟨fun x y : ↥B => distance F x.val y.val,
        fun x y => congrArg (width F) (Finset.insert_comm x.val y.val ∅)⟩ e := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  let E := G.edgeFinset
  let L := E.toList.map (edgeSupport B)
  have hsub : ∀ S ∈ L, S ⊆ B := by
    intro S hs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    exact edgeSupport_sub B e
  have hconn : ∀ y : ∀ j, Fin ((diagonal (k:=k) B 2).1 j),
      (∀ S ∈ L, agrees y S) → agrees y B := by
    intro y hS x z
    have hadj : ∀ a b : ↥B, G.Adj a b → (y a.val).val = (y b.val).val := by
      intro a b hab
      have he : s(a,b) ∈ E := by
        change s(a,b) ∈ G.edgeFinset
        exact SimpleGraph.mem_edgeFinset.mpr hab
      have hL : edgeSupport B s(a,b) ∈ L := List.mem_map.mpr ⟨_, Finset.mem_toList.mpr he, rfl⟩
      have h := hS _ hL
      exact h ⟨a.val,by simp [edgeSupport]⟩ ⟨b.val,by simp [edgeSupport]⟩
    obtain ⟨w⟩ := hG.preconnected x z
    induction w with
    | nil => rfl
    | cons hab w ih => exact (hadj _ _ hab).trans ih
  have hw := width_le_wire F hF B L hsub hconn
  calc
    width F B ≤ (L.map fun S => width F S).sum := hw
    _ = _ := by
      unfold L
      rw [List.map_map, Finset.sum_map_toList]
      apply Finset.sum_congr rfl
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b => rfl

theorem triangle_wire_width (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (x y z : J) :
    width F {x,y,z} ≤ distance F x y + distance F y z := by
  let B : Finset J := {x,y,z}
  let L : List (Finset J) := [{x,y},{y,z}]
  have hsub : ∀ S ∈ L, S ⊆ B := by
    intro S hs
    simp [L] at hs
    rcases hs with rfl | rfl <;> simp [B, Finset.insert_subset_iff]
  have hconn : ∀ t : ∀ j, Fin ((diagonal (k:=k) B 2).1 j),
      (∀ S ∈ L, agrees t S) → agrees t B := by
    intro t hS a b
    have hxy : (t x).val = (t y).val := hS {x,y} (by simp [L]) ⟨x,by simp⟩ ⟨y,by simp⟩
    have hyz : (t y).val = (t z).val := hS {y,z} (by simp [L]) ⟨y,by simp⟩ ⟨z,by simp⟩
    have ha : a.val = x ∨ a.val = y ∨ a.val = z := by
      simpa only [B, Finset.mem_insert, Finset.mem_singleton] using a.property
    have hb : b.val = x ∨ b.val = y ∨ b.val = z := by
      simpa only [B, Finset.mem_insert, Finset.mem_singleton] using b.property
    rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> rw [ha,hb] <;> first | rfl | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm | exact hxy.trans hyz | exact hyz.symm.trans hxy.symm
  simpa [B,L,distance] using width_le_wire F hF B L hsub hconn
end SWTree

namespace SWAnalytic

theorem powers (f : ℕ → NNReal) (hone : f 1 = 1)
    (hmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → f (a*b) = f a * f b)
    (r : ℕ) (hr : 1 ≤ r) (n : ℕ) : f (r^n) = f r ^ n := by
  induction n with
  | zero => simpa using hone
  | succ n ih =>
    rw [pow_succ, hmul _ _ (one_le_pow₀ hr) hr, ih, pow_succ]

theorem log_sandwich (f : ℕ → NNReal) (hone : f 1 = 1)
    (hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → f a ≤ f b)
    (hmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → f (a*b) = f a * f b)
    (r : ℕ) (hr : 1 ≤ r) :
    Real.log (f r : ℝ) = (Real.log (r : ℝ) / Real.log 2) * Real.log (f 2 : ℝ) := by
  have h1 : ∀ a : ℕ, 1 ≤ a → (1 : ℝ) ≤ (f a : ℝ) := by
    intro a ha
    exact_mod_cast (hone ▸ hmono 1 a le_rfl ha)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let x := Real.log (r : ℝ) / Real.log 2
  let b := Real.log (f 2 : ℝ)
  let a := Real.log (f r : ℝ)
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg hrR) hlog2.le
  have hb : 0 ≤ b := Real.log_nonneg (h1 2 (by norm_num))
  have hxb : x * Real.log 2 = Real.log (r : ℝ) := div_mul_cancel₀ _ hlog2.ne'
  have bounds (n : ℕ) : |(n : ℝ) * (a - x*b)| ≤ b := by
    let m : ℕ := ⌊(n : ℝ) * x⌋₊
    have hm : (m : ℝ) ≤ (n : ℝ)*x := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx)
    have hn : (n : ℝ)*x < (m : ℝ)+1 := Nat.lt_floor_add_one _
    have hfirst : 2^m ≤ r^n := by
      have hh : Real.log ((2 : ℝ)^m) ≤ Real.log ((r : ℝ)^n) := by
        rw [Real.log_pow, Real.log_pow]
        calc
          (m : ℝ)*Real.log 2 ≤ ((n : ℝ)*x)*Real.log 2 := mul_le_mul_of_nonneg_right hm hlog2.le
          _ = (n : ℝ)*Real.log (r : ℝ) := by rw [mul_assoc, hxb]
      have hh' := (Real.log_le_log_iff (pow_pos (by norm_num : (0:ℝ)<2) m)
        (pow_pos (by linarith : (0:ℝ)<r) n)).mp hh
      exact_mod_cast hh'
    have hsecond : r^n ≤ 2^(m+1) := by
      have hh : Real.log ((r : ℝ)^n) ≤ Real.log ((2 : ℝ)^(m+1)) := by
        rw [Real.log_pow, Real.log_pow]
        push_cast
        calc
          (n : ℝ)*Real.log (r : ℝ) = ((n : ℝ)*x)*Real.log 2 := by rw [mul_assoc, hxb]
          _ ≤ ((m : ℝ)+1)*Real.log 2 := mul_le_mul_of_nonneg_right hn.le hlog2.le
      have hh' := (Real.log_le_log_iff (pow_pos (by linarith : (0:ℝ)<r) n)
        (pow_pos (by norm_num : (0:ℝ)<2) (m+1))).mp hh
      exact_mod_cast hh'
    have hlow : f 2 ^ m ≤ f r ^ n := by
      rw [← powers f hone hmul 2 (by norm_num), ← powers f hone hmul r hr]
      exact hmono _ _ (one_le_pow₀ (by norm_num)) hfirst
    have hupp : f r ^ n ≤ f 2 ^ (m+1) := by
      rw [← powers f hone hmul 2 (by norm_num), ← powers f hone hmul r hr]
      exact hmono _ _ (one_le_pow₀ hr) hsecond
    have hlowR : ((f 2 : ℝ)^m) ≤ (f r : ℝ)^n := by exact_mod_cast hlow
    have huppR : ((f r : ℝ)^n) ≤ (f 2 : ℝ)^(m+1) := by exact_mod_cast hupp
    have hlo := Real.log_le_log (pow_pos (by linarith [h1 2 (by norm_num)] : (0:ℝ)<(f 2:ℝ)) m) hlowR
    have hup := Real.log_le_log (pow_pos (by linarith [h1 r hr] : (0:ℝ)<(f r:ℝ)) n) huppR
    rw [Real.log_pow, Real.log_pow] at hlo hup
    push_cast at hup
    change (m : ℝ)*b ≤ (n : ℝ)*a at hlo
    change (n : ℝ)*a ≤ ((m : ℝ)+1)*b at hup
    have hm' := mul_le_mul_of_nonneg_right hm hb
    have hn' := mul_le_mul_of_nonneg_right hn.le hb
    rw [abs_le]
    constructor <;> nlinarith
  have heq : a - x*b = 0 := by
    by_contra hne
    have hp : 0 < |a-x*b| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (b / |a-x*b|)
    have ht := (div_lt_iff₀ hp).mp hn
    have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hh := bounds n
    rw [abs_mul, abs_of_nonneg hn0] at hh
    linarith
  exact sub_eq_zero.mp heq

theorem numeric_power (f : ℕ → NNReal) (hone : f 1 = 1)
    (hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → f a ≤ f b)
    (hmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → f (a*b) = f a * f b)
    (r : ℕ) (hr : 1 ≤ r) :
    (f r : ℝ) = Real.rpow (r : ℝ) (Real.log (f 2 : ℝ) / Real.log 2) := by
  have hf1 : (1 : ℝ) ≤ (f r : ℝ) := by exact_mod_cast (hone ▸ hmono 1 r le_rfl hr)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : 0 < (r : ℝ) := by linarith
  calc
    (f r : ℝ) = Real.exp (Real.log (f r : ℝ)) := (Real.exp_log (by linarith)).symm
    _ = Real.exp (Real.log (r : ℝ) * (Real.log (f 2 : ℝ) / Real.log 2)) := by
      congr 1
      rw [log_sandwich f hone hmono hmul r hr]
      ring
    _ = Real.rpow (r : ℝ) (Real.log (f 2 : ℝ) / Real.log 2) :=
      (Real.rpow_def_of_pos hrpos _).symm

theorem width_nonneg (a : NNReal) (ha : 1 ≤ a) : 0 ≤ Real.log (a : ℝ) / Real.log 2 :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) (Real.log_pos (by norm_num)).le

variable {J : Type*} [DecidableEq J]

theorem metric_assembly (w : Finset J → ℝ)
    (hnonneg : ∀ B : Finset J, B.Nonempty → 0 ≤ w B)
    (hsingle : ∀ x : J, w {x} = 0)
    (hmono : ∀ B C : Finset J, B.Nonempty → B ⊆ C → w B ≤ w C)
    (htriangle : ∀ x y z : J, w {x,z} ≤ w {x,y} + w {y,z})
    (htree : ∀ B : Finset J, B.Nonempty →
      ∀ tree : SimpleGraph ↥B, tree.IsTree →
        w B ≤ Finset.sum (@SimpleGraph.edgeFinset _ tree (Fintype.ofFinite _))
          (Sym2.lift ⟨fun x y => w {x.val,y.val},
            fun x y => congrArg w (Finset.insert_comm x.val y.val ∅)⟩)) :
    ∃ metric : PseudoMetricSpace J,
      letI : PseudoMetricSpace J := metric
      (∀ x y : J, Dist.dist x y = w {x,y}) ∧
      ∀ B : Finset J, B.Nonempty →
        ∀ tree : SimpleGraph ↥B, tree.IsTree →
          let edgeLength : Sym2 ↥B → ℝ :=
            Sym2.lift ⟨fun x y => w {x.val,y.val},
              fun x y => congrArg w (Finset.insert_comm x.val y.val ∅)⟩
          Metric.diam (↑B : Set J) ≤ w B ∧
            w B ≤ Finset.sum (@SimpleGraph.edgeFinset _ tree (Fintype.ofFinite _)) edgeLength := by
  let metric : PseudoMetricSpace J := {
    dist := fun x y => w {x,y}
    dist_self := fun x => by simpa using hsingle x
    dist_comm := fun x y => congrArg w (Finset.insert_comm x y ∅)
    dist_triangle := htriangle
  }
  refine ⟨metric, ?_⟩
  letI : PseudoMetricSpace J := metric
  refine ⟨fun _ _ => rfl, ?_⟩
  intro B hB tree hT
  refine ⟨?_, htree B hB tree hT⟩
  apply Metric.diam_le_of_forall_dist_le (hnonneg B hB)
  intro x hx y hy
  change w {x,y} ≤ w B
  apply hmono {x,y} B
  · simp
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
#print axioms powers
#print axioms log_sandwich
#print axioms numeric_power
#print axioms width_nonneg
#print axioms metric_assembly
end SWAnalytic

namespace SWEndpoint
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]

theorem finish (hJ : 2 ≤ Fintype.card J)
    (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F) :
    (∀ B : Finset J, B.Nonempty →
      (∀ r : ℕ, 1 ≤ r → (F (tensorClass J (diagonal B r)) : ℝ) =
         Real.rpow (r : ℝ) (width F B)) ∧
      (width F B = 0 → ∀ X : Tensor (k:=k) ↥B,
        tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B) → logValue F (embed B X) = 0) ∧
      (width F B ≠ 0 → ∃ G : Quot (equivalent (k:=k) ↥B) → NNReal,
        isSpectral ↥B G ∧ ∀ X : Tensor (k:=k) ↥B,
          tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B) →
          (G (tensorClass ↥B X) : ℝ) = Real.exp (logValue F (embed B X) / width F B))) ∧
    ∃ metric : PseudoMetricSpace J,
      letI : PseudoMetricSpace J := metric
      (∀ x y : J, Dist.dist x y = distance F x y) ∧
      ∀ B : Finset J, B.Nonempty → ∀ tree : SimpleGraph ↥B, tree.IsTree →
        let edgeLength : Sym2 ↥B → ℝ :=
          Sym2.lift ⟨fun x y => distance F x.val y.val,
            fun x y => congrArg (width F) (Finset.insert_comm x.val y.val ∅)⟩
        Metric.diam (↑B : Set J) ≤ width F B ∧
        width F B ≤ Finset.sum (@SimpleGraph.edgeFinset _ tree (Fintype.ofFinite _)) edgeLength := by
  classical
  letI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hpos : ∀ U : Tensor (k:=k) J, U.2 ≠ 0 → 0 < F (tensorClass J U) :=
    fun U hU => lt_of_lt_of_le zero_lt_one (SWDiagonal.positive_nonzero F hF U hU)
  have hge : ∀ B : Finset J, B.Nonempty → 1 ≤ F (tensorClass J (diagonal B 2)) := by
    intro B hB
    rw [← SWDiagonal.diag_F_one F hF B]
    exact SWDiagonal.diag_F_mono F hF B hB (by decide)
  have hn : ∀ B : Finset J, B.Nonempty → 0 ≤ width F B :=
    fun B hB => SWAnalytic.width_nonneg _ (hge B hB)
  have hm : ∀ B C : Finset J, B.Nonempty → B ⊆ C → width F B ≤ width F C := by
    intro B C hB hBC
    have hC := hB.mono hBC
    unfold width logValue
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    apply Real.log_le_log
    · exact_mod_cast (lt_of_lt_of_le zero_lt_one (hge B hB))
    · exact_mod_cast SWDiagonal.diag_F_subset F hF B C hB hBC 2
  constructor
  · intro B hB
    letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
    have hd : ∀ r : ℕ, 1 ≤ r → (F (tensorClass J (diagonal B r)) : ℝ) =
        Real.rpow (r : ℝ) (width F B) := by
      intro r hr
      exact SWAnalytic.numeric_power (fun n => F (tensorClass J (diagonal B n)))
        (SWDiagonal.diag_F_one F hF B)
        (fun a b _ hab => SWDiagonal.diag_F_mono F hF B hB hab)
        (fun a b _ _ => SWDiagonal.diag_F_mul F hF B a b) r hr
    refine ⟨hd, ?_, ?_⟩
    · intro hw X hX
      have hX' := fun h => hX ((SWDiagonal.zero_iff X).2 h)
      exact SWNormalize.zero_width_value F hF B hw (fun r hr => hd r hr) X
        (SWDiagonal.positive_nonzero F hF _ ((SWNormalize.embed_ne_zero_iff B X).2 hX'))
        (SWDiagonal.diag_bounds_embed B hB X hX')
    · intro hw
      exact SWNormalize.normalization F hF hJ hpos B hB (lt_of_le_of_ne (hn B hB) (Ne.symm hw))
        (fun r hr => hd r hr)
  · refine SWAnalytic.metric_assembly (width F) hn ?_ hm ?_ ?_
    · intro x
      unfold width logValue
      rw [SWDiagonal.diag_F_singleton F hF x 2 (by decide)]
      simp
    · intro x y z
      exact (hm {x,z} {x,y,z} (by simp) (by simp [Finset.insert_subset_iff])).trans
        (SWTree.triangle_wire_width F hF x y z)
    · intro B hB tree ht
      exact SWTree.connected_width F hF B tree ht.connected
end SWEndpoint


theorem SpectralSubsetWidths : (
∀ (k : Type*) (J : Type*) [_root_.Field k] [_root_.Fintype J],
  2 ≤ _root_.Fintype.card J →
  letI : _root_.DecidableEq J := _root_.Classical.decEq J
  let Tensor (I : Type _) := Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → k
  let restricts (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) k,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
          U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) := restricts I U V ∧ restricts I V U
  let tensorClass (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I] :=
    _root_.Quot.mk (equivalent I)
  let zero (I : Type _) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum (I : Type _) [_root_.Fintype I] (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (I : Type _) (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let isSpectral (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent I) → _root_.NNReal) : Prop :=
    F (tensorClass I (zero I)) = 0 ∧
    F (tensorClass I (one I)) = 1 ∧
    (∀ U V : Tensor I, F (tensorClass I (directSum I U V)) =
      F (tensorClass I U) + F (tensorClass I V)) ∧
    (∀ U V : Tensor I, F (tensorClass I (tensorProduct I U V)) =
      F (tensorClass I U) * F (tensorClass I V)) ∧
    (∀ U V : Tensor I, restricts I U V → F (tensorClass I V) ≤ F (tensorClass I U))
  let embed (B : _root_.Finset J) (X : Tensor ↥B) : Tensor J :=
    let dims (j : J) := if h : j ∈ B then X.1 ⟨j, h⟩ else 1
    ⟨dims, fun x => X.2 (fun j => _root_.Fin.cast (_root_.dite_eq_left j.property) (x j.val))⟩
  let diagonal (B : _root_.Finset J) (r : _root_.Nat) : Tensor J :=
    ⟨fun j => if j ∈ B then r else 1, fun x =>
      @_root_.ite k (∀ i j : ↥B, (x i.val).val = (x j.val).val)
        (_root_.Classical.propDecidable _) 1 0⟩
  ∀ F : _root_.Quot (equivalent J) → _root_.NNReal, isSpectral J F →
    let logValue (X : Tensor J) : _root_.Real :=
      _root_.Real.log (F (tensorClass J X) : _root_.Real)
    let width (B : _root_.Finset J) : _root_.Real :=
      logValue (diagonal B 2) / _root_.Real.log 2
    let distance (x y : J) : _root_.Real :=
      width (_root_.Insert.insert x (_root_.Insert.insert y ∅))
    (∀ B : _root_.Finset J, _root_.Finset.Nonempty B →
      (∀ r : _root_.Nat, 1 ≤ r →
        (F (tensorClass J (diagonal B r)) : _root_.Real) =
          _root_.Real.rpow (r : _root_.Real) (width B)) ∧
      (width B = 0 → ∀ X : Tensor ↥B,
        tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B) → logValue (embed B X) = 0) ∧
      (width B ≠ 0 →
        ∃ G : _root_.Quot (equivalent ↥B) → _root_.NNReal, isSpectral ↥B G ∧
          ∀ X : Tensor ↥B, tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B) →
            (G (tensorClass ↥B X) : _root_.Real) =
              _root_.Real.exp (logValue (embed B X) / width B))) ∧
    ∃ metric : _root_.PseudoMetricSpace J,
      letI : _root_.PseudoMetricSpace J := metric
      (∀ x y : J, _root_.Dist.dist x y = distance x y) ∧
      ∀ B : _root_.Finset J, _root_.Finset.Nonempty B →
        ∀ tree : _root_.SimpleGraph ↥B, _root_.SimpleGraph.IsTree tree →
          let edgeLength : _root_.Sym2 ↥B → _root_.Real :=
            _root_.Sym2.lift ⟨fun x y => distance x.val y.val,
              fun x y => _root_.congrArg width (_root_.Finset.insert_comm x.val y.val ∅)⟩
          _root_.Metric.diam (↑B : _root_.Set J) ≤ width B ∧
            width B ≤ _root_.Finset.sum
              (@_root_.SimpleGraph.edgeFinset _ tree (_root_.Fintype.ofFinite _)) edgeLength
) :=
(by
  intro k J _ _ hJ
  letI : DecidableEq J := Classical.decEq J
  exact SWEndpoint.finish (k:=k) hJ)
