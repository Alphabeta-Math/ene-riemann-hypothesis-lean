import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Proofs.ShiftedCrossingIdentity
import Proofs.CrossingRationalExpansions
import Proofs.ExteriorGradingAsymptotic

set_option maxHeartbeats 2000000

noncomputable section
open scoped BigOperators Topology
set_option maxHeartbeats 2000000
/- Lemma 12.4 paper.tex 4045–4098. The checked local SpectralSubsetWidths source supplies only its finite tensor vocabulary, diagonal comparison, actual sum restriction, tensor nonzero, and log sandwich helpers inlined below (no extra imported project edge). Its already checked code independently replayed in this file. Actual ShiftedCrossingIdentity gives rank bounds; its dependencies CrossingRationalExpansions and ExteriorGradingAsymptotic provide its crossing/grade ingredients. Smooth density is obtained via Mathlib Rademacher instead of source countable 1D slope discontinuities, followed by exact dual support hull and polarization via Frechet–Jordan theorem. Actual author-cited OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2 Apache-2.0 LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64: checked Price/Movement.lean via_wire/move_leg_left blob 7982d21b9c5d3a14d17ac613a61b0957db43401b, Price/Defs.lean FlexPrice.mono_kernel blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, Price/Joint/Convex.lean convexOn_real/translation_le blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa, and Geom Theorem 4.1 pp16–19 PDF blob 454c78cb02f90e80dd10cfa59c3e46ea16a5b818 as mathematical strategy inspiration. No imported or assumed OpenAI proof. -/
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

theorem diag_singleton (j : J) (r : ℕ) (hr:0< r) :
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
  have hr:0< r := Fintype.card_pos_iff.mpr hnonempty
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
    (hF:isSpectral J F) (j:J) (r:ℕ) (hr:0< r) :
    F (tensorClass J (diagonal {j} r))=1 := by
  rw [show tensorClass J (diagonal (k:=k) {j} r)=tensorClass J (one J) from Quot.sound (diag_singleton j r hr),hF.2.1]
end SWDiagonal


namespace SWNormalize
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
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
end SWNormalize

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
        (pow_pos (by linarith : (0:ℝ)< r) n)).mp hh
      exact_mod_cast hh'
    have hsecond : r^n ≤ 2^(m+1) := by
      have hh : Real.log ((r : ℝ)^n) ≤ Real.log ((2 : ℝ)^(m+1)) := by
        rw [Real.log_pow, Real.log_pow]
        push_cast
        calc
          (n : ℝ)*Real.log (r : ℝ) = ((n : ℝ)*x)*Real.log 2 := by rw [mul_assoc, hxb]
          _ ≤ ((m : ℝ)+1)*Real.log 2 := mul_le_mul_of_nonneg_right hn.le hlog2.le
      have hh' := (Real.log_le_log_iff (pow_pos (by linarith : (0:ℝ)< r) n)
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
end SWAnalytic

namespace ENOSpectral
open scoped BigOperators
open SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {X : Type v} [MetricSpace X]
local instance : DecidableEq X := Classical.decEq X
abbrev T (B : Finset X) := Tensor (k:=k) ↥B
abbrev Values := (B : Finset X) → T (k:=k) B → ℝ
def diag (I : Type v) (r : Nat) : Tensor (k:=k) I := ⟨fun _=>r,fun x=>@ite k (∀ i j : I,x i=x j) (Classical.propDecidable _) 1 0⟩
def incl {B C : Finset X} (h : B⊆C) (A : T (k:=k) B) : T (k:=k) C :=
  let dims (j : ↥C) := if p : j.val∈B then A.1 ⟨j.val,p⟩ else 1
  ⟨dims,fun x => A.2 (fun j => Fin.cast (dite_eq_left j.property) (x ⟨j.val,h j.property⟩))⟩
def width (H : Values (k:=k) (X:=X)) (B : Finset X) := H B (diag _ 2)/Real.log 2
def spectral (I : Type v) [Fintype I] [DecidableEq I] (F : Tensor (k:=k) I → NNReal) :=
  F (zero I)=0 ∧ F (one I)=1 ∧ (∀ U V,F (directSum I U V)=F U+F V) ∧ (∀ U V,F (tensorProduct I U V)=F U*F V) ∧ (∀ U V,restricts I U V → F V≤F U)
def space (H : Values (k:=k) (X:=X)) :=
  (∀ B C (h : B⊆C) (A : T (k:=k) B), A.2≠0 → H C (incl h A)=H B A) ∧
  (∀ x (A : T (k:=k) ({x}:Finset X)), A.2≠0 → H {x} A=0) ∧
  (∀ x y : X, dist x y = width H {x,y}) ∧
  ∀ (B : Finset X), 0< Metric.diam (↑B:Set X) → 0< width H B ∧ ∃ F : T (k:=k) B→NNReal, spectral ↥B F ∧ ∀ A, A.2≠0 → H B A=width H B*Real.log (F A:ℝ)
def toQuot {I : Type v} [Fintype I] [DecidableEq I] (F : Tensor (k:=k) I → NNReal) (hF : spectral I F) : Quot (equivalent (k:=k) I) → NNReal :=
  Quot.lift F (fun U V h => le_antisymm (hF.2.2.2.2 V U h.2) (hF.2.2.2.2 U V h.1))
theorem toQuot_spectral {I : Type v} [Fintype I] [DecidableEq I] (F : Tensor (k:=k) I → NNReal) (hF : spectral I F) : isSpectral I (toQuot F hF) := hF

theorem diag_univ (I : Type v) [Fintype I] [DecidableEq I] (r : Nat) : diag (k:=k) I r = SpectralWidthBase.diagonal (Finset.univ : Finset I) r := by
  classical
  unfold diag SpectralWidthBase.diagonal
  have he : (fun j : I => if j ∈ (Finset.univ : Finset I) then r else 1) = (fun _ => r) := by funext j; simp
  generalize hd : (fun j : I => if j ∈ (Finset.univ : Finset I) then r else 1) = d
  rw [he] at hd
  subst d
  congr 1
  funext a
  congr 1
  apply propext
  constructor
  · intro h i j
    exact congrArg Fin.val (h i.val j.val)
  · intro h i j
    apply Fin.ext
    exact h ⟨i,Finset.mem_univ _⟩ ⟨j,Finset.mem_univ _⟩
theorem diag_ne (I : Type v) (r : Nat) (hr : 0< r) : (diag (k:=k) I r).2≠0 := by
  intro h
  have he := congrFun h (fun _=>⟨0,hr⟩)
  simp [diag] at he

theorem diag_log {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I] (F : Tensor (k:=k) I → NNReal) (hF : spectral I F) (r : Nat) (hr : 0< r) :
    Real.log (F (diag I r):ℝ) = Real.log (r:ℝ)/Real.log 2 * Real.log (F (diag I 2):ℝ) := by
  rw [diag_univ,diag_univ]
  let Q := toQuot F hF
  have hQ := toQuot_spectral F hF
  apply SWAnalytic.log_sandwich (fun r => Q (tensorClass I (SpectralWidthBase.diagonal Finset.univ r)))
  · exact SWDiagonal.diag_F_one Q hQ _
  · intro a b ha hb
    exact SWDiagonal.diag_F_mono Q hQ _ Finset.univ_nonempty hb
  · intro a b ha hb
    exact SWDiagonal.diag_F_mul Q hQ _ _ _
  · exact hr

theorem pair_diam_pos {x y : X} (hxy : x≠y) : 0< Metric.diam (↑({x,y}:Finset X):Set X) := by
  rw [Finset.coe_pair,Metric.diam_pair]
  exact dist_pos.mpr hxy

theorem wire_value (H : Values (k:=k) (X:=X)) (hH : space H) (x y : X) (hxy : x≠y) (r : Nat) (hr : 0< r) (B : Finset X) (hb : ({x,y}:Finset X)⊆B) :
    H B (incl hb (diag _ r)) = dist x y * Real.log (r:ℝ) := by
  let C : Finset X := {x,y}
  letI : Nonempty ↥C := ⟨⟨x,by simp [C]⟩⟩
  obtain ⟨hw,F,hF,hval⟩ := hH.2.2.2 C (pair_diam_pos hxy)
  have h2 : H C (diag ↥C 2)=width H C * Real.log 2 := by
    unfold width
    exact (div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').symm
  have hf2 : Real.log (F (diag ↥C 2):ℝ)=Real.log 2 := mul_left_cancel₀ hw.ne' ((hval _ (diag_ne _ 2 (by decide))).symm.trans h2)
  change H B (incl hb (diag ↥C r)) = _
  rw [hH.1 C B hb _ (diag_ne _ r hr),hval _ (diag_ne _ r hr),diag_log F hF r hr,hf2, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',←hH.2.2.1 x y]

theorem spectral_pos {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I] (F : Tensor (k:=k) I→NNReal) (hF : spectral I F) (U : Tensor (k:=k) I) (hU : U.2≠0) : 0<(F U:ℝ) := by
  exact_mod_cast (zero_lt_one.trans_le (SWDiagonal.positive_nonzero (toQuot F hF) (toQuot_spectral F hF) U hU))
theorem Hmul (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X) (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B] (U V : T (k:=k) B) (hU : U.2≠0) (hV : V.2≠0) :
    H B (tensorProduct ↥B U V) = H B U + H B V := by
  obtain ⟨hw,F,hF,hval⟩ := hH.2.2.2 B hB
  have hp := SWNormalize.tensor_val_ne_zero hU hV
  rw [hval _ hp,hval _ hU,hval _ hV,hF.2.2.2.1 U V,NNReal.coe_mul,Real.log_mul (spectral_pos F hF U hU).ne' (spectral_pos F hF V hV).ne',mul_add]
theorem Hmono (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X) (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B] (U V : T (k:=k) B) (hV : V.2≠0) (hUV : restricts ↥B U V) : H B V ≤ H B U := by
  have hU : U.2≠0 := by intro hu; obtain ⟨maps,hm⟩ := hUV; apply hV; funext y; rw [hm,hu]; simp
  obtain ⟨hw,F,hF,hval⟩ := hH.2.2.2 B hB
  rw [hval U hU,hval V hV]
  have hh := hF.2.2.2.2 U V hUV
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (spectral_pos F hF V hV) (by exact_mod_cast hh)) hw.le

theorem Hfold (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X) (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (d : ↥B→Nat) (U V : (∀ j,Fin (d j))→k) (hU : U≠0) (hV : V≠0) (hS : U+V≠0) :
    H B ⟨d,U+V⟩ ≤ max (H B ⟨d,U⟩) (H B ⟨d,V⟩) + width H B * Real.log 2 := by
  obtain ⟨hw,F,hF,hval⟩ := hH.2.2.2 B hB
  have hsum := SWNormalize.F_add_le (toQuot F hF) (toQuot_spectral F hF) d U V
  change F ⟨d,U+V⟩ ≤ F ⟨d,U⟩+F ⟨d,V⟩ at hsum
  have hsum' : (F ⟨d,U+V⟩:ℝ) ≤ 2*max (F ⟨d,U⟩:ℝ) (F ⟨d,V⟩:ℝ) := by
    have h : (F ⟨d,U+V⟩:ℝ) ≤ (F ⟨d,U⟩:ℝ)+(F ⟨d,V⟩:ℝ) := by exact_mod_cast hsum
    linarith [le_max_left (F ⟨d,U⟩:ℝ) (F ⟨d,V⟩:ℝ),le_max_right (F ⟨d,U⟩:ℝ) (F ⟨d,V⟩:ℝ)]
  have hmax : 0< max (F ⟨d,U⟩:ℝ) (F ⟨d,V⟩:ℝ) := (spectral_pos F hF ⟨d,U⟩ hU).trans_le (le_max_left ..)
  have hlog := Real.log_le_log (spectral_pos F hF ⟨d,U+V⟩ hS) hsum'
  rw [Real.log_mul (by norm_num) hmax.ne'] at hlog
  rw [hval _ hS,hval _ hU,hval _ hV]
  rcases le_total (F ⟨d,U⟩:ℝ) (F ⟨d,V⟩:ℝ) with h|h
  · rw [max_eq_right h] at hlog
    rw [max_eq_right (mul_le_mul_of_nonneg_left (Real.log_le_log (spectral_pos F hF _ hU) h) hw.le)]
    nlinarith [mul_le_mul_of_nonneg_left hlog hw.le]
  · rw [max_eq_left h] at hlog
    rw [max_eq_left (mul_le_mul_of_nonneg_left (Real.log_le_log (spectral_pos F hF _ hV) h) hw.le)]
    nlinarith [mul_le_mul_of_nonneg_left hlog hw.le]
theorem rank_factor {m n : Type v} [Fintype m] [Fintype n] (A : Matrix m n k) : ∃ L : Matrix m (Fin A.rank) k, ∃ R : Matrix (Fin A.rank) n k, A=L*R := by
  classical
  let B := Module.finBasisOfFinrankEq k (LinearMap.range A.mulVecLin) (Matrix.finrank_range_mulVecLin A)
  let c (j:n) : LinearMap.range A.mulVecLin := ⟨A.col j,by rw [Matrix.range_mulVecLin]; exact Submodule.subset_span ⟨j,rfl⟩⟩
  refine ⟨fun i t => (B t).val i,fun t j => B.repr (c j) t,?_⟩
  ext i j
  have h := congrArg (fun v : LinearMap.range A.mulVecLin => v.val i) (B.sum_repr (c j))
  change A i j = ∑ t, (B t).val i * B.repr (c j) t
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,c,Matrix.col_apply] at h
  simpa only [mul_comm] using h.symm





end ENOSpectral

namespace ENOSpectral
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
def wire (L : List (Finset J × Nat)) : Tensor (k:=k) J := match L with
  | [] => one J
  | (S,r)::L => tensorProduct J (diagonal S r) (wire L)
def Label : List (Finset J × Nat) → Type
  | [] => Unit
  | (_,r)::L => Fin r × Label L
instance (L : List (Finset J × Nat)) : Fintype (Label L) := by
  induction L with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons e L ih => exact inferInstanceAs (Fintype (Fin e.2 × Label L))
def code (L : List (Finset J × Nat)) : Label L → (j:J)→Fin ((wire (k:=k) L).1 j) := match L with
  | [] => fun _ _ => ⟨0,by change 0<1; decide⟩
  | (S,r)::L => fun z j => finProdFinEquiv (SWDiagonal.dc S r z.1 j,code L z.2 j)
def splitCoords (a b : J→Nat) : ((j:J)→Fin (a j*b j)) ≃ (((j:J)→Fin (a j)) × ((j:J)→Fin (b j))) where
  toFun x := (fun j=>(finProdFinEquiv.symm (x j)).1,fun j=>(finProdFinEquiv.symm (x j)).2)
  invFun y j := finProdFinEquiv (y.1 j,y.2 j)
  left_inv x := by funext j; exact finProdFinEquiv.apply_symm_apply _
  right_inv y := by ext <;> simp

theorem wireSum (L : List (Finset J × Nat)) (hL : ∀ e∈L,e.1.Nonempty)
    (g : ((j:J)→Fin ((wire (k:=k) L).1 j))→k) :
    (∑ x, (wire (k:=k) L).2 x*g x) = ∑ z : Label L, g (code L z) := by
  classical
  induction L with
  | nil =>
    let x : (j:J)→Fin ((wire (k:=k) []).1 j) := fun _=>⟨0,by change 0<1; decide⟩
    have hx : ∀ y : (j:J)→Fin ((wire (k:=k) []).1 j), y=x := by
      intro y; funext j; apply Fin.ext
      have hy := (y j).isLt
      change (y j).val < 1 at hy
      change (y j).val=0
      omega
    rw [Finset.sum_eq_single x]
    · change (1:k)*g x = ∑ z : Unit, g x
      simp
    · intro y _ hy; exact (hy (hx y)).elim
    · simp
  | cons e L ih =>
    rcases e with ⟨S,r⟩
    let A : Tensor (k:=k) J := diagonal S r
    let W : Tensor (k:=k) J := wire L
    let f (a : (j:J)→Fin (A.1 j)) (b : (j:J)→Fin (W.1 j)) := g (fun j => finProdFinEquiv (a j,b j))
    have he : (∑ x, (wire (k:=k) ((S,r)::L)).2 x*g x) = ∑ p : ((j:J)→Fin (A.1 j)) × ((j:J)→Fin (W.1 j)), A.2 p.1*W.2 p.2*f p.1 p.2 := by
      apply Fintype.sum_equiv (splitCoords A.1 W.1)
      intro x
      change A.2 _ * W.2 _ * g x = _
      change A.2 _ * W.2 _ * g x = A.2 _ * W.2 _ * g (fun j => finProdFinEquiv ((finProdFinEquiv.symm (x j)).1,(finProdFinEquiv.symm (x j)).2))
      have hx : (fun j => finProdFinEquiv ((finProdFinEquiv.symm (x j)).1,(finProdFinEquiv.symm (x j)).2)) = x := funext fun j=>finProdFinEquiv.apply_symm_apply _
      rw [hx]
      rfl
    rw [he,Fintype.sum_prod_type]
    simp_rw [mul_assoc,←Finset.mul_sum]
    have hh (a : (j:J)→Fin (A.1 j)) : (∑ b, W.2 b*f a b) = ∑ z : Label L, f a (code L z) := ih (fun e h=> hL e (by simp [h])) (f a)
    simp_rw [hh]
    rw [SWDiagonal.diagonal_sum S r (hL (S,r) (by simp))]
    change _ = ∑ z : Fin r × Label L, _
    rw [Fintype.sum_prod_type]
    rfl
theorem code_head {S : Finset J} {r : Nat} {L : List (Finset J × Nat)} {z z' : Label ((S,r)::L)} {j : J} (hj : j∈S) (h : code (k:=k) ((S,r)::L) z j = code ((S,r)::L) z' j) : z.1=z'.1 := by
  change finProdFinEquiv (SWDiagonal.dc S r z.1 j,code L z.2 j) = finProdFinEquiv (SWDiagonal.dc S r z'.1 j,code L z'.2 j) at h
  apply Fin.ext
  have hh := congrArg (fun p => p.1.val) (finProdFinEquiv.injective h)
  rwa [SWDiagonal.dc_val _ _ _ _ hj,SWDiagonal.dc_val _ _ _ _ hj] at hh

theorem code_tail {S : Finset J} {r : Nat} {L : List (Finset J × Nat)} {z z' : Label ((S,r)::L)} {j : J} (h : code (k:=k) ((S,r)::L) z j = code ((S,r)::L) z' j) : code (k:=k) L z.2 j = code L z'.2 j := by
  change finProdFinEquiv (SWDiagonal.dc S r z.1 j,code L z.2 j) = finProdFinEquiv (SWDiagonal.dc S r z'.1 j,code L z'.2 j) at h
  exact congrArg Prod.snd (finProdFinEquiv.injective h)

def netTensor (L : List (Finset J × Nat)) (d : J→Nat) (g : ∀ j, Fin (d j) → Label L→k) : Tensor (k:=k) J := ⟨d,fun y=>∑ z : Label L, ∏ j, g j (y j) z⟩
theorem netRestrict (L : List (Finset J × Nat)) (hL : ∀ e∈L,e.1.Nonempty) (d : J→Nat) (g : ∀ j, Fin (d j) → Label L→k)
    (h : ∀ j y z z', code (k:=k) L z j=code L z' j → g j y z=g j y z') : restricts J (wire L) (netTensor L d g) := by
  classical
  let maps (j : J) (y : Fin (d j)) (x : Fin ((wire (k:=k) L).1 j)) : k := if hx : ∃ z : Label L, code (k:=k) L z j=x then g j y hx.choose else 0
  refine ⟨maps,?_⟩
  intro y
  rw [wireSum L hL (fun x => ∏ j, maps j (y j) (x j))]
  unfold netTensor
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.prod_congr rfl
  intro j hj
  dsimp [maps]
  rw [dif_pos ⟨z,rfl⟩]
  symm
  apply h
  exact Classical.choose_spec (show ∃ z' : Label L, code L z' j=code L z j from ⟨z,rfl⟩)


end ENOSpectral


namespace ENOSpectral
open SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {X : Type v} [MetricSpace X]
local instance : DecidableEq X := Classical.decEq X
open scoped BigOperators

theorem wire_ne {J : Type v} [Fintype J] [DecidableEq J] (L : List (Finset J × Nat)) (hL : ∀ e∈L,0< e.2) : (wire (k:=k) L).2≠0 := by
  induction L with
  | nil => intro h; have hh:=congrFun h (fun _=> (0:Fin 1)); change (1:k)=0 at hh; exact one_ne_zero hh
  | cons e L ih =>
    rcases e with ⟨S,r⟩
    apply SWNormalize.tensor_val_ne_zero
    · intro h
      let a (j:J) : Fin ((diagonal (k:=k) S r).1 j) := ⟨0,by change 0 < if j∈S then r else 1; split <;> simp_all [hL (S,r) (by simp)]⟩
      have hh:=congrFun h a
      change (@ite k (∀ i j : ↥S,(a i.val).val=(a j.val).val) (Classical.propDecidable _) 1 0) = 0 at hh
      simp [a] at hh
    · exact ih (fun e h=>hL e (by simp [h]))
theorem H_wire (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X) (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (L : List (Finset ↥B × Nat)) (hr : ∀ e∈L,0< e.2) : H B (wire L) = (L.map fun e => H B (diagonal e.1 e.2)).sum := by
  induction L with
  | nil =>
    obtain ⟨hw,F,hF,hval⟩ := hH.2.2.2 B hB
    have ho : (one (k:=k) ↥B).2≠0 := by intro h; have hh:=congrFun h (fun _=> (0:Fin 1)); change (1:k)=0 at hh; exact one_ne_zero hh
    simp only [wire,List.map_nil,List.sum_nil,hval _ ho,hF.2.1,NNReal.coe_one,Real.log_one,mul_zero]
  | cons e L ih =>
    rcases e with ⟨S,r⟩
    have hW := wire_ne (k:=k) L (fun e h=>hr e (by simp [h]))
    have hD : (diagonal (k:=k) S r).2≠0 := by
      intro h
      let a (j:↥B) : Fin ((diagonal (k:=k) S r).1 j) := ⟨0,by change 0 < if j∈S then r else 1; split <;> simp_all [hr (S,r) (by simp)]⟩
      have hh:=congrFun h a
      change (@ite k (∀ i j : ↥S,(a i.val).val=(a j.val).val) (Classical.propDecidable _) 1 0) = 0 at hh
      simp [a] at hh
    simp only [wire,List.map_cons,List.sum_cons,Hmul H hH B hB _ _ hD hW,ih (fun e h=>hr e (by simp [h]))]

end ENOSpectral

namespace ENOSpectral
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
def five (a b c d s t : J) (m n p q r : Nat) : List (Finset J × Nat) := [({a,s},m),({b,s},n),({c,t},p),({d,t},q),({s,t},r)]
def fiveGate (a b c d s t : J) (m n p q r : Nat) (D : J→Nat)
    (A : Matrix (Fin m × Fin n) (Fin r) k) (B : Matrix (Fin r) (Fin p × Fin q) k)
    (j : J) (y : Fin (D j)) (z : Label (five a b c d s t m n p q r)) : k :=
  (if j=a then if y.val=z.1.val then 1 else 0 else 1)*
  (if j=b then if y.val=z.2.1.val then 1 else 0 else 1)*
  (if j=c then if y.val=z.2.2.1.val then 1 else 0 else 1)*
  (if j=d then if y.val=z.2.2.2.1.val then 1 else 0 else 1)*
  (if j=s then A (z.1,z.2.1) z.2.2.2.2.1 else 1)*
  (if j=t then B z.2.2.2.2.1 (z.2.2.1,z.2.2.2.1) else 1)
theorem fiveLocal (a b c d s t : J) (m n p q r : Nat) (D : J→Nat)
    (A : Matrix (Fin m × Fin n) (Fin r) k) (B : Matrix (Fin r) (Fin p × Fin q) k)
    (j : J) (y : Fin (D j)) (z z' : Label (five a b c d s t m n p q r))
    (h : code (k:=k) (five a b c d s t m n p q r) z j = code (five a b c d s t m n p q r) z' j) :
    fiveGate a b c d s t m n p q r D A B j y z = fiveGate a b c d s t m n p q r D A B j y z' := by
  unfold five at h
  have h1 := code_tail h
  have h2 := code_tail h1
  have h3 := code_tail h2
  have h4 := code_tail h3
  have e0 (hj : j∈({a,s}:Finset J)) : z.1=z'.1 := code_head hj h
  have e1 (hj : j∈({b,s}:Finset J)) : z.2.1=z'.2.1 := code_head hj h1
  have e2 (hj : j∈({c,t}:Finset J)) : z.2.2.1=z'.2.2.1 := code_head hj h2
  have e3 (hj : j∈({d,t}:Finset J)) : z.2.2.2.1=z'.2.2.2.1 := code_head hj h3
  have e4 (hj : j∈({s,t}:Finset J)) : z.2.2.2.2.1=z'.2.2.2.2.1 := code_head hj h4
  unfold fiveGate
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · by_cases hj : j=a
            · simp only [if_pos hj]; rw [e0 (by simp [hj])]
            · simp [hj]
          · by_cases hj : j=b
            · simp only [if_pos hj]; rw [e1 (by simp [hj])]
            · simp [hj]
        · by_cases hj : j=c
          · simp only [if_pos hj]; rw [e2 (by simp [hj])]
          · simp [hj]
      · by_cases hj : j=d
        · simp only [if_pos hj]; rw [e3 (by simp [hj])]
        · simp [hj]
    · by_cases hj : j=s
      · simp only [if_pos hj]; rw [e0 (by simp [hj]),e1 (by simp [hj]),e4 (by simp [hj])]
      · simp [hj]
  · by_cases hj : j=t
    · simp only [if_pos hj]; rw [e2 (by simp [hj]),e3 (by simp [hj]),e4 (by simp [hj])]
    · simp [hj]

theorem five_restrict (a b c d s t : J) (m n p q r : Nat) (D : J→Nat)
    (A : Matrix (Fin m × Fin n) (Fin r) k) (B : Matrix (Fin r) (Fin p × Fin q) k) :
    restricts J (wire (five a b c d s t m n p q r)) (netTensor _ D (fiveGate a b c d s t m n p q r D A B)) := by
  apply netRestrict
  · intro e he
    simp [five] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> simp
  · exact fiveLocal a b c d s t m n p q r D A B

end ENOSpectral

namespace ENOSpectral
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
theorem five_eval (a b c d s t : J) (m n p q r : Nat) (D : J→Nat)
    (A : Matrix (Fin m × Fin n) (Fin r) k) (B : Matrix (Fin r) (Fin p × Fin q) k)
    (ha : D a=m) (hb : D b=n) (hc : D c=p) (hd : D d=q)
    (y : (j:J)→Fin (D j)) : (netTensor _ D (fiveGate a b c d s t m n p q r D A B)).2 y =
    (A*B) (Fin.cast ha (y a),Fin.cast hb (y b)) (Fin.cast hc (y c),Fin.cast hd (y d)) := by
  classical
  let α := Fin.cast ha (y a)
  let β := Fin.cast hb (y b)
  let γ := Fin.cast hc (y c)
  let δ := Fin.cast hd (y d)
  have hprod (z : Label (five a b c d s t m n p q r)) :
      (∏ j, fiveGate a b c d s t m n p q r D A B j (y j) z) =
      (if α=z.1 then 1 else 0)*(if β=z.2.1 then 1 else 0)*(if γ=z.2.2.1 then 1 else 0)*(if δ=z.2.2.2.1 then 1 else 0)* A (z.1,z.2.1) z.2.2.2.2.1 * B z.2.2.2.2.1 (z.2.2.1,z.2.2.2.1) := by
    unfold fiveGate
    simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]
    congr 1 <;> try congr 1 <;> try congr 1 <;> try congr 1 <;> try congr 1 <;> simp [α,β,γ,δ,Fin.ext_iff]
    exact propext ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  unfold netTensor
  simp_rw [hprod]
  change (∑ z : Fin m × Fin n × Fin p × Fin q × Fin r × Unit, _) = _
  simp only [Fintype.sum_prod_type,Matrix.mul_apply]
  simp only [ite_mul,one_mul,zero_mul,Fintype.sum_unique]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

end ENOSpectral

namespace ENOSpectral
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {X : Type v} [MetricSpace X]
local instance : DecidableEq X := Classical.decEq X

theorem tensor_ext {I : Type v} (U V : Tensor (k:=k) I) (hd : ∀ i,U.1 i=V.1 i)
    (hv : ∀ x,U.2 x=V.2 (fun i=>Fin.cast (hd i) (x i))) : U=V := by
  obtain ⟨d,u⟩:=U; obtain ⟨e,v⟩:=V
  have h : d=e := funext hd
  subst e
  have hfun : u=v := by funext a; exact hv a
  subst v; rfl

theorem edge_sub (B : Finset X) (a b : ↥B) : ({a.val,b.val}:Finset X)⊆B := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact a.property
  · have hh:=Finset.mem_singleton.mp hx; rw [hh]; exact b.property

theorem edge_mem (B : Finset X) (a b j : ↥B) : j∈({a,b}:Finset ↥B) ↔ j.val∈({a.val,b.val}:Finset X) := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact Finset.mem_insert_self _ _
    · have hh := Finset.mem_singleton.mp h; rw [hh]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro h
    rcases Finset.mem_insert.mp h with h|h
    · have hh : j=a := Subtype.ext h
      rw [hh]; exact Finset.mem_insert_self _ _
    · have hh : j=b := Subtype.ext (Finset.mem_singleton.mp h)
      rw [hh]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem edge_diag (B : Finset X) (a b : ↥B) (r : Nat) :
    diagonal (k:=k) ({a,b}:Finset ↥B) r = incl (edge_sub B a b) (diag _ r) := by
  refine tensor_ext _ _ ?_ ?_
  · intro j
    change (if j ∈ ({a,b}:Finset ↥B) then r else 1)=(if h : j.val∈({a.val,b.val}:Finset X) then r else 1)
    by_cases h : j∈({a,b}:Finset ↥B)
    · rw [if_pos h,dif_pos ((edge_mem B a b j).1 h)]
    · rw [if_neg h,dif_neg (fun hh=>h ((edge_mem B a b j).2 hh))]
  · intro x
    simp only [diagonal,incl,diag]
    congr 1
    apply propext
    constructor
    · intro hx i j
      apply Fin.ext
      exact hx ⟨⟨i.val,edge_sub B a b i.property⟩,(edge_mem B a b _).2 i.property⟩ ⟨⟨j.val,edge_sub B a b j.property⟩,(edge_mem B a b _).2 j.property⟩
    · intro hx i j
      exact congrArg Fin.val (hx ⟨i.val.val,(edge_mem B a b _).1 i.property⟩ ⟨j.val.val,(edge_mem B a b _).1 j.property⟩)
theorem edge_value (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X) (a b : ↥B) (hab : a≠b) (r : Nat) (hr : 0< r) :
    H B (diagonal ({a,b}:Finset ↥B) r) = dist a.val b.val * Real.log (r:ℝ) := by
  rw [edge_diag]
  exact wire_value H hH a.val b.val (fun h=>hab (Subtype.ext h)) r hr B (edge_sub B a b)
theorem five_bound (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X) (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (a b c d s t : ↥B) (has : a≠s) (hbs : b≠s) (hct : c≠t) (hdt : d≠t) (hst : s≠t)
    (m n p q : Nat) (hm : 0< m) (hn : 0< n) (hp : 0< p) (hq : 0< q) (D : ↥B→Nat)
    (ha : D a=m) (hb : D b=n) (hc : D c=p) (hd : D d=q)
    (M : Matrix (Fin m × Fin n) (Fin p × Fin q) k)
    (U : (∀ j,Fin (D j))→k) (hU : U≠0)
    (he : ∀ y,U y=M (Fin.cast ha (y a),Fin.cast hb (y b)) (Fin.cast hc (y c),Fin.cast hd (y d))) :
    H B ⟨D,U⟩ ≤ dist a.val s.val * Real.log (m:ℝ)+dist b.val s.val * Real.log (n:ℝ)+dist c.val t.val * Real.log (p:ℝ)+dist d.val t.val * Real.log (q:ℝ)+dist s.val t.val * Real.log (M.rank:ℝ) := by
  obtain ⟨L,R,hLR⟩ := rank_factor M
  have hr : 0< M.rank := by
    by_contra! h
    have hz : M.rank=0 := by omega
    apply hU
    funext y
    rw [he,hLR,Matrix.mul_apply]
    haveI : IsEmpty (Fin M.rank) := by rw [hz]; infer_instance
    simp
  let W := wire (k:=k) (five a b c d s t m n p q M.rank)
  have hrestr : restricts ↥B W ⟨D,U⟩ := by
    have hh := five_restrict a b c d s t m n p q M.rank D L R
    have hT : netTensor _ D (fiveGate a b c d s t m n p q M.rank D L R)= (⟨D,U⟩:T (k:=k) B) := by
      refine tensor_ext _ _ (fun _=>rfl) ?_
      intro y
      change (∀ j : ↥B, Fin (D j)) at y
      change (netTensor _ D (fiveGate a b c d s t m n p q M.rank D L R)).2 y = U y
      exact (five_eval a b c d s t m n p q M.rank D L R ha hb hc hd y).trans (by rw [←hLR,he])
    rw [hT] at hh
    exact hh
  refine (Hmono H hH B hB W ⟨D,U⟩ hU hrestr).trans ?_
  change H B (wire _) ≤ _
  rw [H_wire H hH B hB _ (by intro e he; simp [five] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> assumption)]
  simp only [five,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [edge_value H hH B a s has m hm,edge_value H hH B b s hbs n hn,edge_value H hH B c t hct p hp,edge_value H hH B d t hdt q hq,edge_value H hH B s t hst M.rank hr]
  ring_nf
  exact le_rfl


end ENOSpectral

namespace ENOFoldNetwork
open ENOSpectral SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {X : Type v} [MetricSpace X]
local instance : DecidableEq X := Classical.decEq X

def cost {B : Finset X} (a b c d s t : ↥B) (m n : Nat) (r : ℝ) : ℝ :=
    dist a.val s.val * Real.log (m:ℝ)+dist b.val s.val * Real.log (n:ℝ)+
    dist c.val t.val * Real.log (m:ℝ)+dist d.val t.val * Real.log (n:ℝ)+dist s.val t.val * r

theorem rank_pos {m n : Type v} [Fintype m] [Fintype n] {M : Matrix m n k} (hM : M ≠ 0) :
    0 < M.rank := by
  by_contra! h
  have hz : M.rank=0 := by omega
  obtain ⟨L,R,hLR⟩ := rank_factor M
  apply hM
  rw [hLR]
  ext i j
  rw [Matrix.mul_apply]
  haveI : IsEmpty (Fin M.rank) := by rw [hz]; infer_instance
  simp

theorem five_cost (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X)
    (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (a b c d s t : ↥B) (has : a≠s) (hbs : b≠s) (hct : c≠t) (hdt : d≠t) (hst : s≠t)
    (m n : Nat) (hm : 0< m) (hn : 0< n) (D : ↥B→Nat)
    (ha : D a=m) (hb : D b=n) (hc : D c=m) (hd : D d=n)
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) k)
    (U : (∀ j,Fin (D j))→k) (hU : U≠0)
    (he : ∀ y,U y=M (Fin.cast ha (y a),Fin.cast hb (y b)) (Fin.cast hc (y c),Fin.cast hd (y d)))
    (r : ℝ) (hr : (M.rank:ℝ) ≤ Real.exp r) :
    H B ⟨D,U⟩ ≤ cost a b c d s t m n r := by
  have hM : M ≠ 0 := by
    intro h
    apply hU
    funext y
    rw [he,h]
    rfl
  have hRank : (0:ℝ) < M.rank := by exact_mod_cast rank_pos hM
  have hlog := Real.log_le_log hRank hr
  rw [Real.log_exp] at hlog
  have hh := five_bound H hH B hB a b c d s t has hbs hct hdt hst m n m n hm hn hm hn D ha hb hc hd M U hU he
  apply hh.trans
  unfold cost
  gcongr

theorem bound (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X)
    (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (a b c d sp tp sm tm : ↥B)
    (has : a≠sp) (hbs : b≠sp) (hct : c≠tp) (hdt : d≠tp) (hst : sp≠tp)
    (hasm : a≠sm) (hdsm : d≠sm) (hctm : c≠tm) (hbtm : b≠tm) (hstm : sm≠tm)
    (m n : Nat) (hm : 0< m) (hn : 0< n) (D : ↥B→Nat)
    (ha : D a=m) (hb : D b=n) (hc : D c=m) (hd : D d=n)
    (P M : Matrix (Fin m × Fin n) (Fin m × Fin n) k)
    (U V : (∀ j,Fin (D j))→k) (hU : U+V≠0)
    (hP : ∀ y,U y=P (Fin.cast ha (y a),Fin.cast hb (y b)) (Fin.cast hc (y c),Fin.cast hd (y d)))
    (hM : ∀ y,V y=M (Fin.cast ha (y a),Fin.cast hd (y d)) (Fin.cast hc (y c),Fin.cast hb (y b)))
    (rp rm : ℝ) (hrp : (P.rank:ℝ) ≤ Real.exp rp) (hrm : (M.rank:ℝ) ≤ Real.exp rm) :
    H B ⟨D,U+V⟩ ≤ max (cost a b c d sp tp m n rp) (cost a d c b sm tm m n rm) + width H B * Real.log 2 := by
  have hw : 0 ≤ width H B * Real.log 2 := mul_nonneg (hH.2.2.2 B hB).1.le (Real.log_nonneg (by norm_num))
  have hp (h : U ≠ 0) : H B ⟨D,U⟩ ≤ cost a b c d sp tp m n rp :=
    five_cost H hH B hB a b c d sp tp has hbs hct hdt hst m n hm hn D ha hb hc hd P U h hP rp hrp
  have hm' (h : V ≠ 0) : H B ⟨D,V⟩ ≤ cost a d c b sm tm m n rm :=
    five_cost H hH B hB a d c b sm tm hasm hdsm hctm hbtm hstm m n hm hn D ha hd hc hb M V h hM rm hrm
  by_cases hu : U = 0
  · have hv : V ≠ 0 := by simpa [hu] using hU
    rw [hu,zero_add]
    exact (hm' hv).trans ((le_max_right _ _).trans (le_add_of_nonneg_right hw))
  · by_cases hv : V = 0
    · rw [hv,add_zero]
      exact (hp hu).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hw))
    · exact (Hfold H hH B hB D U V hu hv hU).trans
        (add_le_add (max_le_max (hp hu) (hm' hv)) le_rfl)

theorem bound_straight (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X)
    (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (a b c d sp tp sm tm : ↥B)
    (has : a≠sp) (hbs : b≠sp) (hct : c≠tp) (hdt : d≠tp) (hst : sp≠tp)
    (hasm : a≠sm) (hdsm : d≠sm) (hctm : c≠tm) (hbtm : b≠tm) (hstm : sm≠tm)
    (m n : Nat) (hm : 0< m) (hn : 0< n) (D : ↥B→Nat)
    (ha : D a=m) (hb : D b=n) (hc : D c=m) (hd : D d=n)
    (P M : Matrix (Fin m × Fin n) (Fin m × Fin n) k)
    (W U V : (∀ j,Fin (D j))→k) (hW : W≠0) (hdecomp : W=U+V)
    (hP : ∀ y,U y=P (Fin.cast ha (y a),Fin.cast hb (y b)) (Fin.cast hc (y c),Fin.cast hd (y d)))
    (hM : ∀ y,V y=M (Fin.cast ha (y a),Fin.cast hd (y d)) (Fin.cast hc (y c),Fin.cast hb (y b)))
    (rp rm : ℝ) (hrp : (P.rank:ℝ) ≤ Real.exp rp) (hrm : (M.rank:ℝ) ≤ Real.exp rm)
    (hstraight : H B ⟨D,W⟩ = dist a.val c.val * Real.log (m:ℝ)+dist b.val d.val * Real.log (n:ℝ)) :
    dist a.val c.val * Real.log (m:ℝ)+dist b.val d.val * Real.log (n:ℝ) ≤
      max (cost a b c d sp tp m n rp) (cost a d c b sm tm m n rm) + width H B * Real.log 2 := by
  rw [← hstraight,hdecomp]
  exact bound H hH B hB a b c d sp tp sm tm has hbs hct hdt hst hasm hdsm hctm hbtm hstm
    m n hm hn D ha hb hc hd P M U V (by rwa [← hdecomp]) hP hM rp rm hrp hrm



end ENOFoldNetwork

namespace ENOStraight
open SpectralWidthBase ENOSpectral
universe u v
variable {k : Type u} [Field k] {X : Type v} [MetricSpace X]
local instance : DecidableEq X := Classical.decEq X

def D {B : Finset X} (a c b d : ↥B) (m n : Nat) (j : ↥B) : Nat := if j∈({a,c}:Finset ↥B) then m else if j∈({b,d}:Finset ↥B) then n else 1

theorem D_left {B : Finset X} (a c b d : ↥B) (m n : Nat) (j : ↥B) (hj : j∈({a,c}:Finset ↥B)) : D a c b d m n j=m := by simp [D,hj]
theorem D_right {B : Finset X} (a c b d : ↥B) (m n : Nat) (hdis : Disjoint ({a,c}:Finset ↥B) {b,d}) (j : ↥B) (hj : j∈({b,d}:Finset ↥B)) : D a c b d m n j=n := by
  have hh : j∉({a,c}:Finset ↥B) := fun hh=>Finset.disjoint_left.mp hdis hh hj
  simp [D,hh,hj]
theorem D_pos {B : Finset X} (a c b d : ↥B) (m n : Nat) (hm : 0< m) (hn : 0< n) (j : ↥B) : 0< D a c b d m n j := by unfold D; split <;> first | assumption | split <;> omega

def straight {B : Finset X} (a c b d : ↥B) (m n : Nat) : T (k:=k) B :=
  ⟨D a c b d m n,fun y=> @ite k ((y a).val=(y c).val) (Classical.propDecidable _) 1 0 * @ite k ((y b).val=(y d).val) (Classical.propDecidable _) 1 0⟩
theorem straight_ne {B : Finset X} (a c b d : ↥B) (m n : Nat) (hm : 0< m) (hn : 0< n) : (straight (k:=k) a c b d m n).2≠0 := by
  intro h
  let y (j:↥B) : Fin (D a c b d m n j) := ⟨0,D_pos a c b d m n hm hn j⟩
  have hh:=congrFun h y
  change (@ite k ((y a).val=(y c).val) (Classical.propDecidable _) 1 0)*(@ite k ((y b).val=(y d).val) (Classical.propDecidable _) 1 0)=0 at hh
  simp [y] at hh

theorem pair_diag_coeff {J : Type v} [Fintype J] [DecidableEq J] (a b : J) (r : Nat) (x : (j:J)→Fin ((diagonal (k:=k) {a,b} r).1 j)) :
    (diagonal (k:=k) {a,b} r).2 x = @ite k ((x a).val=(x b).val) (Classical.propDecidable _) 1 0 := by
  change @ite k (∀ i j : ↥({a,b}:Finset J), (x i.val).val=(x j.val).val) (Classical.propDecidable _) 1 0 = _
  have h : (∀ i j : ↥({a,b}:Finset J), (x i.val).val=(x j.val).val) ↔ (x a).val=(x b).val := by
    constructor
    · intro h
      exact h ⟨a,by simp⟩ ⟨b,by simp⟩
    · intro h i j
      rcases Finset.mem_insert.mp i.property with hi|hi
      · rcases Finset.mem_insert.mp j.property with hj|hj
        · rw [hi,hj]
        · rw [hi,Finset.mem_singleton.mp hj]; exact h
      · rcases Finset.mem_insert.mp j.property with hj|hj
        · rw [Finset.mem_singleton.mp hi,hj]; exact h.symm
        · rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj]
  by_cases hh : (x a).val=(x b).val
  · rw [if_pos (h.mpr hh),if_pos hh]
  · rw [if_neg (fun hh' => hh (h.mp hh')),if_neg hh]

theorem straight_eq (B : Finset X) (a c b d : ↥B) (hdis : Disjoint ({a,c}:Finset ↥B) {b,d}) (m n : Nat) :
    tensorProduct ↥B (diagonal (k:=k) {a,c} m) (diagonal {b,d} n) = straight a c b d m n := by
  let A : T (k:=k) B := diagonal {a,c} m
  let C : T (k:=k) B := diagonal {b,d} n
  have hdim (j : ↥B) : (tensorProduct ↥B A C).1 j=D a c b d m n j := by
    change (if j∈({a,c}:Finset ↥B) then m else 1)*(if j∈({b,d}:Finset ↥B) then n else 1)=D a c b d m n j
    by_cases h : j∈({a,c}:Finset ↥B)
    · have hh : j∉({b,d}:Finset ↥B) := fun hh=>Finset.disjoint_left.mp hdis h hh
      simp [D,h,hh]
    · simp [D,h]
  refine ENOSpectral.tensor_ext _ _ hdim ?_
  intro x
  change A.2 (fun j=>(finProdFinEquiv.symm (x j)).1)*C.2 (fun j=>(finProdFinEquiv.symm (x j)).2)=_
  change (diagonal (k:=k) {a,c} m).2 _ * (diagonal (k:=k) {b,d} n).2 _ = _
  rw [pair_diag_coeff a c m,pair_diag_coeff b d n]
  have hfst (j : ↥B) (hj : j∈({a,c}:Finset ↥B)) : (finProdFinEquiv.symm (x j)).1.val=(x j).val := by
    have hh : j∉({b,d}:Finset ↥B) := fun hh=>Finset.disjoint_left.mp hdis hj hh
    change (x j).val/(C.1 j)=(x j).val
    simp [C,diagonal,hh]
  have hsnd (j : ↥B) (hj : j∈({b,d}:Finset ↥B)) : (finProdFinEquiv.symm (x j)).2.val=(x j).val := by
    have hh : j∉({a,c}:Finset ↥B) := fun hh=>Finset.disjoint_left.mp hdis hh hj
    change (x j).val%(C.1 j)=(x j).val
    apply Nat.mod_eq_of_lt
    have h := (x j).isLt
    change (x j).val< A.1 j*C.1 j at h
    simpa [A,diagonal,hh] using h
  simp only [straight,Fin.val_cast,hfst a (by simp),hfst c (by simp),hsnd b (by simp),hsnd d (by simp)]
  by_cases h1 : (x a).val=(x c).val <;> by_cases h2 : (x b).val=(x d).val <;> simp [h1,h2]

theorem Hstraight (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X) (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (a c b d : ↥B) (hac : a≠c) (hbd : b≠d) (hdis : Disjoint ({a,c}:Finset ↥B) {b,d}) (m n : Nat) (hm : 0< m) (hn : 0< n) :
    H B (straight a c b d m n) = dist a.val c.val*Real.log (m:ℝ)+dist b.val d.val*Real.log (n:ℝ) := by
  have hA := SWDiagonal.diag_nonzero (k:=k) ({a,c}:Finset ↥B) m ⟨a,by simp⟩ hm
  have hC := SWDiagonal.diag_nonzero (k:=k) ({b,d}:Finset ↥B) n ⟨b,by simp⟩ hn
  rw [←straight_eq B a c b d hdis m n,Hmul H hH B hB _ _ hA hC,edge_value H hH B a c hac m hm,edge_value H hH B b d hbd n hn]



end ENOStraight


namespace ENOFoldNetwork
open ENOSpectral SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {X : Type v} [MetricSpace X]
local instance : DecidableEq X := Classical.decEq X

theorem placed (H : Values (k:=k) (X:=X)) (hH : space H) (B : Finset X)
    (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (a b c d sp tp sm tm : ↥B)
    (hac : a≠c) (hbd : b≠d) (hdis : Disjoint ({a,c}:Finset ↥B) {b,d})
    (has : a≠sp) (hbs : b≠sp) (hct : c≠tp) (hdt : d≠tp) (hst : sp≠tp)
    (hasm : a≠sm) (hdsm : d≠sm) (hctm : c≠tm) (hbtm : b≠tm) (hstm : sm≠tm)
    (m n : Nat) (hm : 0< m) (hn : 0< n)
    (Tplus Tminus : Fin m → Fin m → Fin n → Fin n → k)
    (hsplit : ∀ xp xm yp ym, (if xp=xm then (1:k) else 0)*(if yp=ym then (1:k) else 0) =
        Tplus xp xm yp ym+Tminus xp xm yp ym)
    (rp rm : ℝ)
    (hrp : ((Matrix.of (fun (row col : Fin m × Fin n) => Tplus row.1 col.1 row.2 col.2)).rank:ℝ) ≤ Real.exp rp)
    (hrm : ((Matrix.of (fun (row col : Fin m × Fin n) => Tminus row.1 col.1 col.2 row.2)).rank:ℝ) ≤ Real.exp rm) :
    dist a.val c.val * Real.log (m:ℝ)+dist b.val d.val * Real.log (n:ℝ) ≤
      max (cost a b c d sp tp m n rp) (cost a d c b sm tm m n rm) + width H B * Real.log 2 := by
  let D := ENOStraight.D a c b d m n
  have ha : D a=m := ENOStraight.D_left a c b d m n a (by simp)
  have hb : D b=n := ENOStraight.D_right a c b d m n hdis b (by simp)
  have hc : D c=m := ENOStraight.D_left a c b d m n c (by simp)
  have hd : D d=n := ENOStraight.D_right a c b d m n hdis d (by simp)
  let U (y : (j:↥B)→Fin (D j)) := Tplus (Fin.cast ha (y a)) (Fin.cast hc (y c)) (Fin.cast hb (y b)) (Fin.cast hd (y d))
  let V (y : (j:↥B)→Fin (D j)) := Tminus (Fin.cast ha (y a)) (Fin.cast hc (y c)) (Fin.cast hb (y b)) (Fin.cast hd (y d))
  let W := (ENOStraight.straight (k:=k) a c b d m n).2
  have hdecomp : W=U+V := by
    funext y
    change (@ite k ((y a).val=(y c).val) (Classical.propDecidable _) 1 0)*(@ite k ((y b).val=(y d).val) (Classical.propDecidable _) 1 0) = U y+V y
    have he := hsplit (Fin.cast ha (y a)) (Fin.cast hc (y c)) (Fin.cast hb (y b)) (Fin.cast hd (y d))
    have h1 : Fin.cast ha (y a) = Fin.cast hc (y c) ↔ (y a).val=(y c).val := by
      constructor
      · exact fun h => congrArg Fin.val h
      · exact fun h => Fin.ext h
    have h2 : Fin.cast hb (y b) = Fin.cast hd (y d) ↔ (y b).val=(y d).val := by
      constructor
      · exact fun h => congrArg Fin.val h
      · exact fun h => Fin.ext h
    by_cases hx : (y a).val=(y c).val <;> by_cases hy : (y b).val=(y d).val <;>
      simp [h1,h2,hx,hy,U,V] at he ⊢ <;> exact he
  exact bound_straight H hH B hB a b c d sp tp sm tm has hbs hct hdt hst hasm hdsm hctm hbtm hstm
    m n hm hn D ha hb hc hd (Matrix.of fun row col => Tplus row.1 col.1 row.2 col.2)
      (Matrix.of fun row col => Tminus row.1 col.1 col.2 row.2) W U V
      (ENOStraight.straight_ne a c b d m n hm hn) hdecomp (fun _=>rfl) (fun _=>rfl) rp rm hrp hrm
      (ENOStraight.Hstraight H hH B hB a c b d hac hbd hdis m n hm hn)

end ENOFoldNetwork


namespace ENOSmooth
open Set Metric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev Dual := V →L[ℝ] ℝ
def smooth : Set (Dual (V:=V)) :=
  {f | ∃ x : V, ‖x‖ = 1 ∧ DifferentiableAt ℝ (‖·‖) x ∧ f = fderiv ℝ (‖·‖) x}
lemma unit_derivative [Nontrivial V] {x : V} (hx : ‖x‖ = 1) (hd : DifferentiableAt ℝ (‖·‖) x) :
    ‖fderiv ℝ (‖·‖) x‖ = 1 ∧ fderiv ℝ (‖·‖) x x = 1 :=
  ⟨norm_fderiv_norm hd, hd.fderiv_norm_self.trans hx⟩
lemma smooth_mem_ball [Nontrivial V] : smooth (V:=V) ⊆ closedBall 0 1 := by
  rintro f ⟨x,hx,hd,rfl⟩
  simpa [Metric.mem_closedBall,norm_fderiv_norm hd]
lemma derivative_mem [Nontrivial V] {x : V} (hd : DifferentiableAt ℝ (‖·‖) x) :
    fderiv ℝ (‖·‖) x ∈ smooth (V:=V) := by
  have hx : x ≠ 0 := fun h => not_differentiableAt_norm_zero V (h ▸ hd)
  have hpos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
  refine ⟨‖x‖⁻¹ • x, ?_, (differentiableAt_norm_smul hpos.ne').mp hd, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · exact (fderiv_norm_smul_pos hpos).symm
lemma support_approx [FiniteDimensional ℝ V] [Nontrivial V] (v : V) (ε : ℝ) (hε : 0 < ε) :
    ∃ f ∈ smooth (V:=V), ‖v‖ - ε < f v := by
  obtain ⟨y,hy,hdy⟩ := (dense_differentiableAt_norm (E:=V)).exists_dist_lt v (ε := ε/2) (by linarith)
  let f := fderiv ℝ (‖·‖) y
  have hd : DifferentiableAt ℝ (‖·‖) y := hy
  have hf : ‖f‖ = 1 := norm_fderiv_norm hd
  have hey : f y = ‖y‖ := hd.fderiv_norm_self
  have h1 : ‖v-y‖ < ε/2 := by simpa [dist_eq_norm,dist_comm] using hdy
  have h2 : ‖v‖ ≤ ‖v-y‖+‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v-y) y
  have h3 := f.le_opNorm (v-y)
  rw [hf,one_mul,map_sub,Real.norm_eq_abs] at h3
  have h4 := (abs_le.mp h3).1
  refine ⟨f,derivative_mem hd,?_⟩
  linarith
lemma support_bound [FiniteDimensional ℝ V] [Nontrivial V] (v : V) (u : ℝ)
    (h : ∀ f ∈ smooth (V:=V), f v ≤ u) : ‖v‖ ≤ u := by
  by_contra! h'
  obtain ⟨f,hf,hlt⟩ := support_approx v (‖v‖-u) (sub_pos.mpr h')
  linarith [h f hf]
lemma eval_surj [FiniteDimensional ℝ V] (L : Dual (V:=V) →L[ℝ] ℝ) :
    ∃ v : V, ∀ f : Dual (V:=V), L f = f v := by
  let T : Module.Dual ℝ V ≃ₗ[ℝ] Dual (V:=V) := LinearMap.toContinuousLinearMap
  let A : Module.Dual ℝ (Module.Dual ℝ V) := L.toLinearMap.comp T.toLinearMap
  obtain ⟨v,hv⟩ := (Module.evalEquiv ℝ V).surjective A
  refine ⟨v,?_⟩
  intro f
  obtain ⟨g,rfl⟩ := T.surjective f
  have h := congrArg (fun l : Module.Dual ℝ (Module.Dual ℝ V) => l g) hv
  exact h.symm
lemma hull_eq [FiniteDimensional ℝ V] [Nontrivial V] :
    closure (convexHull ℝ (smooth (V:=V))) = closedBall 0 1 := by
  apply Set.Subset.antisymm
  · exact closure_minimal (convexHull_min (smooth_mem_ball (V:=V)) (convex_closedBall _ _)) isClosed_closedBall
  · intro f hf
    by_contra hn
    obtain ⟨L,u,hLu,huf⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _).closure isClosed_closure hn
    obtain ⟨v,hv⟩ := eval_surj L
    have hu := support_bound v u (fun g hg => by
      rw [← hv]
      exact (hLu g (subset_closure (subset_convexHull ℝ _ hg))).le)
    rw [hv] at huf
    have hn1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hf
    have hval : f v ≤ ‖v‖ := calc
      _ ≤ ‖f v‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖f‖*‖v‖ := f.le_opNorm _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hn1 (norm_nonneg v)
    linarith
lemma extend_one [FiniteDimensional ℝ V] [Nontrivial V] (f : Dual (V:=V) → ℝ) (r : ℝ)
    (hf : Continuous f) (hc : ConvexOn ℝ Set.univ f)
    (hh : ∀ g ∈ smooth (V:=V), f g ≤ r) :
    ∀ g ∈ closedBall 0 1, f g ≤ r := by
  have hcv : Convex ℝ {g | f g ≤ r} := by simpa using hc.convex_le r
  have hcl : IsClosed {g | f g ≤ r} := isClosed_le hf continuous_const
  have hsubset : closure (convexHull ℝ (smooth (V:=V))) ⊆ {g | f g ≤ r} :=
    closure_minimal (convexHull_min hh hcv) hcl
  rw [hull_eq] at hsubset
  exact hsubset
lemma extend_two [FiniteDimensional ℝ V] [Nontrivial V]
    (F : Dual (V:=V) → Dual (V:=V) → ℝ) (r : ℝ)
    (hc₁ : ∀ g, Continuous (fun f => F f g) ∧ ConvexOn ℝ Set.univ (fun f => F f g))
    (hc₂ : ∀ f, Continuous (F f) ∧ ConvexOn ℝ Set.univ (F f))
    (h : ∀ f ∈ smooth (V:=V), ∀ g ∈ smooth (V:=V), F f g ≤ r) :
    ∀ f ∈ closedBall 0 1, ∀ g ∈ closedBall 0 1, F f g ≤ r := by
  intro f hf g hg
  apply extend_one (F f) r (hc₂ f).1 (hc₂ f).2 _ g hg
  intro g' hg'
  exact extend_one (fun x => F x g') r (hc₁ g').1 (hc₁ g').2 (fun x hx => h x hx g' hg') f hf
lemma norm_sq_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E => ‖x‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  have h := (convexOn_norm (E:=E) convex_univ).2 hx hy ha hb hab
  change ‖a • x+b • y‖ ≤ a*‖x‖+b*‖y‖ at h
  have ht : 0 ≤ a*‖x‖ + b*‖y‖ := add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _))
  have hs : ‖a • x + b • y‖^2 ≤ (a*‖x‖+b*‖y‖)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖a • x+b • y‖^2 ≤ a*‖x‖^2+b*‖y‖^2
  apply hs.trans
  have he : a*‖x‖^2+b*‖y‖^2 - (a*‖x‖+b*‖y‖)^2 = a*b*(‖x‖-‖y‖)^2 := by
    have h1 : b = 1-a := by linarith
    rw [h1]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖))]
lemma norm_sq_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (c : E) : ConvexOn ℝ Set.univ (fun x : E => ‖t • x+c‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h := (norm_sq_convex (E:=E)).2 (Set.mem_univ (t • x+c)) (Set.mem_univ (t • y+c)) ha hb hab
  have he : t • (a • x+b • y)+c = a • (t • x+c)+b • (t • y+c) := by
    rw [smul_add,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      mul_comm t a,mul_comm t b]
    have hsum : a • c + b • c = c := by rw [← add_smul,hab,one_smul]
    calc
      _ = (a*t) • x + (b*t) • y + (a • c+b • c) := congrArg (fun z => (a*t) • x+(b*t) • y+z) hsum.symm
      _ = _ := by abel
  dsimp only
  rw [he]
  exact h
lemma extend_parallelogram [FiniteDimensional ℝ V] [Nontrivial V] (t u : ℝ)
    (h : ∀ f ∈ smooth (V:=V), ∀ g ∈ smooth (V:=V),
      ‖t • f + u • g‖^2 + ‖t • f-u • g‖^2 ≤ 2*(t^2+u^2)) :
    ∀ f : Dual (V:=V), f ∈ closedBall 0 1 → ∀ g : Dual (V:=V), g ∈ closedBall 0 1 →
      ‖t • f+u • g‖^2 + ‖t • f-u • g‖^2 ≤ 2*(t^2+u^2) := by
  apply extend_two (V:=V) (fun f g => ‖t • f+u • g‖^2 + ‖t • f-u • g‖^2) (2*(t^2+u^2)) _ _ h
  · intro g
    constructor
    · fun_prop
    · rw [show (fun f : Dual (V:=V) => ‖t • f+u • g‖^2+‖t • f-u • g‖^2) =
          (fun f : Dual (V:=V) => ‖t • f+u • g‖^2) + (fun f => ‖t • f+(-(u • g))‖^2) from by funext f; simp [sub_eq_add_neg]]
      exact (norm_sq_affine t (u • g)).add (norm_sq_affine t (-(u • g)))
  · intro f
    constructor
    · fun_prop
    · have h₁ := (norm_sq_affine u (t • f)).add (norm_sq_affine (-u) (t • f))
      convert h₁ using 1
      funext g
      simp only [neg_smul,sub_eq_add_neg]
      simp only [Pi.add_apply]
      rw [add_comm (t • f) (u • g),add_comm (t • f) (-(u • g))]






end ENOSmooth


namespace ENOCross
open Filter Set
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev Dual := V →L[ℝ] ℝ

theorem choose_eta (t u A B : ℝ) (ht : 0< t) (hu : 0< u) (hA : 0≤A) (hB : 0≤B)
    (hAt : A≤t+u) (hBt : B≤t+u) (hbad : 2*(t^2+u^2)< A^2+B^2) :
    ∃ η : ℝ, |η|< t^2+u^2 ∧ Real.sqrt (t^2+u^2+η)< A ∧ Real.sqrt (t^2+u^2-η)< B := by
  let S := t^2+u^2
  have hs : 0< S := by dsimp [S]; positivity
  have ha2 : A^2 ≤ 2*S := by dsimp [S]; nlinarith [sq_nonneg (t-u),mul_nonneg (sub_nonneg.mpr hAt) (show 0≤t+u+A by linarith)]
  have hb2 : B^2 ≤ 2*S := by dsimp [S]; nlinarith [sq_nonneg (t-u),mul_nonneg (sub_nonneg.mpr hBt) (show 0≤t+u+B by linarith)]
  have hab : S-B^2 < A^2-S := by dsimp [S]; linarith
  let η := ((S-B^2)+(A^2-S))/2
  have hl : S-B^2<η := by dsimp [η]; linarith
  have hr : η< A^2-S := by dsimp [η]; linarith
  have hη : |η|< S := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hApos : 0< A := by
    by_contra! h
    have h0 : A=0 := le_antisymm h hA
    rw [h0] at hr
    have hh := (abs_lt.mp hη).1
    norm_num at hr
    linarith
  have hBpos : 0< B := by
    by_contra! h
    have h0 : B=0 := le_antisymm h hB
    rw [h0] at hl
    have hh := (abs_lt.mp hη).2
    norm_num at hl
    linarith
  refine ⟨η,hη,?_ ,?_⟩
  · rw [Real.sqrt_lt' hApos]
    dsimp [S] at hr
    linarith
  · rw [Real.sqrt_lt' hBpos]
    dsimp [S] at hl
    linarith

theorem unit_max [FiniteDimensional ℝ V] (x : V) (hx : ‖x‖=1) (f : Dual (V:=V)) :
    ∃ z : V, ‖z‖=1 ∧ f z=‖f‖ := by
  have hne : (Metric.sphere (0:V) 1).Nonempty := ⟨x,by simpa [Metric.mem_sphere,dist_eq_norm]⟩
  obtain ⟨z,hz,hmax⟩ := (isCompact_sphere (0:V) 1).exists_isMaxOn hne f.continuous.continuousOn
  have hz1 : ‖z‖=1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
  have hs : ∀ y:V, ‖y‖=1 → f y≤f z := fun y hy => hmax (by simpa [Metric.mem_sphere,dist_eq_norm] using hy)
  have hf : 0≤f z := by
    have h := hs (-z) (by simp [hz1])
    rw [map_neg] at h
    linarith
  refine ⟨z,hz1,le_antisymm ?_ ?_⟩
  · have h := f.le_opNorm z
    simpa [Real.norm_eq_abs,abs_of_nonneg hf,hz1] using h
  · apply f.opNorm_le_bound hf
    intro y
    by_cases hy : y=0
    · simp [hy]
    let w : V := ‖y‖⁻¹ • y
    have hnp : 0<‖y‖ := norm_pos_iff.mpr hy
    have hw : ‖w‖=1 := by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos hnp,hnp.ne']
    have h1 := hs w hw
    have h2 := hs (-w) (by simp [hw])
    have hh : |f w|≤f z := abs_le.mpr ⟨by rw [map_neg] at h2; linarith, h1⟩
    have hw' : f w = ‖y‖⁻¹ * f y := by simp [w]
    rw [hw',abs_mul,abs_of_pos (inv_pos.mpr hnp)] at hh
    rw [Real.norm_eq_abs]
    have hineq := mul_le_mul_of_nonneg_left hh hnp.le
    rw [← mul_assoc,mul_inv_cancel₀ hnp.ne',one_mul] at hineq
    simpa [mul_comm] using hineq

theorem deriv_norm_one {x : V} {f : Dual (V:=V)} (hx : ‖x‖=1)
    (hf : HasFDerivAt (fun v : V => ‖v‖) f x) : ‖f‖=1 := by
  haveI : Nontrivial V := ⟨⟨x,0,by intro h; simp [h] at hx⟩⟩
  rw [← hf.fderiv]
  exact norm_fderiv_norm hf.differentiableAt

theorem neg_deriv {y : V} {g : Dual (V:=V)}
    (hg : HasFDerivAt (fun v : V => ‖v‖) g y) :
    HasFDerivAt (fun v : V => ‖v‖) (-g) (-y) := by
  simpa using hg.hasFDerivAt_norm_smul_neg (t:=(-1:ℝ)) (by norm_num)

theorem strict_bound {x y z : V} {f g : Dual (V:=V)} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hf : HasFDerivAt (fun v : V => ‖v‖) f x) (hg : HasFDerivAt (fun v : V => ‖v‖) g y)
    (t u c : ℝ) (ht : 0< t) (hu : 0< u) (hc : c < t*f z+u*g z) :
    ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, 0<ε → ε<δ →
      t*‖x-ε•z‖+u*‖y-ε•z‖+ε*c < t+u := by
  let φ : ℝ → ℝ := fun ε => t*‖x-ε•z‖+u*‖y-ε•z‖+ε*c
  have hline (v : V) : HasDerivAt (fun ε : ℝ => v-ε•z) (-z) 0 := by
    simpa only [Pi.sub_apply,id,one_smul,zero_sub] using (hasDerivAt_const (0:ℝ) v).fun_sub ((hasDerivAt_id (0:ℝ)).smul_const z)
  have hx' : HasDerivAt (fun ε : ℝ => ‖x-ε•z‖) (-f z) 0 := by
    have h := hf.comp_hasDerivAt_of_eq 0 (hline x) (by simp)
    simpa [Function.comp_def] using h
  have hy' : HasDerivAt (fun ε : ℝ => ‖y-ε•z‖) (-g z) 0 := by
    have h := hg.comp_hasDerivAt_of_eq 0 (hline y) (by simp)
    simpa [Function.comp_def] using h
  have hφ : HasDerivAt φ (t*(-f z)+u*(-g z)+c) 0 := by
    simpa only [φ,Pi.add_apply,id,one_mul] using ((hx'.const_mul t).fun_add (hy'.const_mul u)).fun_add ((hasDerivAt_id (0:ℝ)).mul_const c)
  have hneg : t*(-f z)+u*(-g z)+c<0 := by linarith
  let b := -(t*(-f z)+u*(-g z)+c)/2
  have hb : 0< b := by dsimp [b]; linarith
  have hbound := hφ.isLittleO.bound hb
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp hbound
  refine ⟨δ,hδ,fun ε hε hlt => ?_⟩
  have h := hnear (y:=ε) (by simpa [Real.dist_eq,abs_of_pos hε] using hlt)
  simp only [sub_zero,smul_eq_mul,Real.norm_eq_abs,abs_of_pos hε] at h
  have hh := (abs_le.mp h).2
  have hp : φ 0 = t+u := by simp [φ,hx,hy]
  rw [hp] at hh
  dsimp [b] at hh
  change φ ε < t+u
  nlinarith

theorem geometry [FiniteDimensional ℝ V] {x y : V} {f g : Dual (V:=V)}
    (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hf : HasFDerivAt (fun v : V => ‖v‖) f x) (hg : HasFDerivAt (fun v : V => ‖v‖) g y)
    (t u : ℝ) (ht : 0< t) (hu : 0< u)
    (hbad : 2*(t^2+u^2)<‖t•f+u•g‖^2+‖t•f-u•g‖^2) :
    ∃ η ε : ℝ, ∃ zp zm : V, |η|< t^2+u^2 ∧ 0<ε ∧ ε<1 ∧ ‖zp‖=1 ∧ ‖zm‖=1 ∧
      t*‖x-ε•zp‖+u*‖y-ε•zp‖+ε*Real.sqrt (t^2+u^2+η)< t+u ∧
      t*‖x-ε•zm‖+u*‖-y-ε•zm‖+ε*Real.sqrt (t^2+u^2-η)< t+u := by
  have hfn := deriv_norm_one hx hf
  have hgn := deriv_norm_one hy hg
  have hplus : ‖t•f+u•g‖≤t+u := (norm_add_le _ _).trans (by simp [norm_smul,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hu,hfn,hgn])
  have hminus : ‖t•f-u•g‖≤t+u := (norm_sub_le _ _).trans (by simp [norm_smul,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hu,hfn,hgn])
  obtain ⟨η,hη,hp,hm⟩ := choose_eta t u _ _ ht hu (norm_nonneg _) (norm_nonneg _) hplus hminus hbad
  obtain ⟨zp,hzp,hzp'⟩ := unit_max x hx (t•f+u•g)
  obtain ⟨zm,hzm,hzm'⟩ := unit_max x hx (t•f-u•g)
  have hp' : Real.sqrt (t^2+u^2+η)< t*f zp+u*g zp := by simpa using hp.trans_eq hzp'.symm
  have hm' : Real.sqrt (t^2+u^2-η)< t*f zm+u*(-g) zm := by
    have h := hm.trans_eq hzm'.symm
    simpa [sub_eq_add_neg] using h
  obtain ⟨δp,hδp,hp⟩ := strict_bound hx hy hf hg t u _ ht hu hp'
  obtain ⟨δm,hδm,hm⟩ := strict_bound hx (by simp [hy]) hf (neg_deriv hg) t u _ ht hu hm'
  let ε := min 1 (min δp δm)/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have h1 : ε<1 := by dsimp [ε]; have := min_le_left (1:ℝ) (min δp δm); linarith
  have h2 : ε<δp := by
    dsimp [ε]
    have h := (min_le_right (1:ℝ) (min δp δm)).trans (min_le_left δp δm)
    linarith
  have h3 : ε<δm := by
    dsimp [ε]
    have h := (min_le_right (1:ℝ) (min δp δm)).trans (min_le_right δp δm)
    linarith
  exact ⟨η,ε,zp,zm,hη,hε,h1,hzp,hzm,hp ε hε h2,hm ε hε h3⟩
end ENOCross

namespace ENOCross
open Filter Set Asymptotics
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem fit {X : Type*} [MetricSpace X] (U : Set V) (hU : IsOpen U) (hUn : U.Nonempty)
    (f : U → X) (hf : Isometry f) {ι : Type*} [Fintype ι] (p : ι → V) :
    ∃ r : ℝ, 0< r ∧ ∃ F : ι → X, ∀ i j, dist (F i) (F j) = r*‖p i-p j‖ := by
  classical
  obtain ⟨c,hc⟩ := hUn
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU c hc
  let B : ℝ := ∑ i : ι, ‖p i‖
  have hB : 0≤B := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  let r := δ/(B+1)
  have hr : 0< r := by dsimp [r]; positivity
  have hmem (i : ι) : c+r•p i ∈ U := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have hle : ‖p i‖ ≤ B := Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0< B+1)).mpr
    nlinarith
  refine ⟨r,hr,fun i => f ⟨c+r•p i,hmem i⟩,fun i j => ?_⟩
  rw [hf.dist_eq]
  change dist (c+r•p i) (c+r•p j) = _
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

theorem normalized_limit (n : Nat → Int) (hn : Tendsto n atTop atTop)
    (err : Nat → ℝ) (herr : err =o[atTop] (fun i => (n i:ℝ))) :
    Tendsto (fun i => err i/(n i:ℝ)) atTop (𝓝 0) :=
  herr.tendsto_div_nhds_zero

theorem fold_limit (n : Nat → Int) (hn : Tendsto n atTop atTop)
    (ex ey ep em : Nat → ℝ)
    (hx : ex =o[atTop] (fun i => (n i:ℝ))) (hy : ey =o[atTop] (fun i => (n i:ℝ)))
    (hp : ep =o[atTop] (fun i => (n i:ℝ))) (hm : em =o[atTop] (fun i => (n i:ℝ)))
    (t u A B C D E F G W : ℝ)
    (hbound : ∀ᶠ i in atTop,
      (n i:ℝ)*(t+u)+ex i+ey i ≤
        max (((n i:ℝ)*t+ex i)*A+((n i:ℝ)*u+ey i)*B+((n i:ℝ)*E+ep i)*C)
            (((n i:ℝ)*t+ex i)*D+((n i:ℝ)*u+ey i)*F+((n i:ℝ)*G+em i)*C) + W) :
    t+u ≤ max (t*A+u*B+E*C) (t*D+u*F+G*C) := by
  have hs : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_intCast_atTop_atTop.comp hn
  have hpos : ∀ᶠ i in atTop, 0<(n i:ℝ) := (tendsto_atTop.1 hs 1).mono fun i hi => by linarith
  have hX := normalized_limit n hn ex hx
  have hY := normalized_limit n hn ey hy
  have hP := normalized_limit n hn ep hp
  have hM := normalized_limit n hn em hm
  have hW : Tendsto (fun i => W/(n i:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hs)
  let l : Nat → ℝ := fun i => t+u+ex i/(n i:ℝ)+ey i/(n i:ℝ)
  let r : Nat → ℝ := fun i =>
    max ((t+ex i/(n i:ℝ))*A+(u+ey i/(n i:ℝ))*B+(E+ep i/(n i:ℝ))*C)
      ((t+ex i/(n i:ℝ))*D+(u+ey i/(n i:ℝ))*F+(G+em i/(n i:ℝ))*C)+W/(n i:ℝ)
  have hl : Tendsto l atTop (𝓝 (t+u)) := by simpa [l] using (tendsto_const_nhds.add hX).add hY
  have hr : Tendsto r atTop (𝓝 (max (t*A+u*B+E*C) (t*D+u*F+G*C))) := by
    have p : Tendsto (fun i => (t+ex i/(n i:ℝ))*A+(u+ey i/(n i:ℝ))*B+(E+ep i/(n i:ℝ))*C) atTop (𝓝 (t*A+u*B+E*C)) := by
      simpa using (((tendsto_const_nhds (x:=t)).add hX).mul (tendsto_const_nhds (x:=A))).add (((tendsto_const_nhds (x:=u)).add hY).mul (tendsto_const_nhds (x:=B))) |>.add (((tendsto_const_nhds (x:=E)).add hP).mul (tendsto_const_nhds (x:=C)))
    have m : Tendsto (fun i => (t+ex i/(n i:ℝ))*D+(u+ey i/(n i:ℝ))*F+(G+em i/(n i:ℝ))*C) atTop (𝓝 (t*D+u*F+G*C)) := by
      simpa using (((tendsto_const_nhds (x:=t)).add hX).mul (tendsto_const_nhds (x:=D))).add (((tendsto_const_nhds (x:=u)).add hY).mul (tendsto_const_nhds (x:=F))) |>.add (((tendsto_const_nhds (x:=G)).add hM).mul (tendsto_const_nhds (x:=C)))
    simpa [r] using (p.max m).add hW
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hbound,hpos] with i hi hni
  have h := (div_le_div_iff_of_pos_right hni).2 hi
  have hmax (a b : ℝ) : max a b / (n i:ℝ) = max (a/(n i:ℝ)) (b/(n i:ℝ)) := by
    rcases le_total a b with hab|hba
    · rw [max_eq_right hab,max_eq_right ((div_le_div_iff_of_pos_right hni).2 hab)]
    · rw [max_eq_left hba,max_eq_left ((div_le_div_iff_of_pos_right hni).2 hba)]
  have he (v e : ℝ) : ((n i:ℝ)*v+e)/(n i:ℝ) = v+e/(n i:ℝ) := by field_simp
  have ht (v e a : ℝ) : ((n i:ℝ)*v+e)*a/(n i:ℝ) = (v+e/(n i:ℝ))*a := by field_simp
  have hleft : ((n i:ℝ)*(t+u)+ex i+ey i)/(n i:ℝ) = l i := by dsimp [l]; field_simp
  have hright : (max (((n i:ℝ)*t+ex i)*A+((n i:ℝ)*u+ey i)*B+((n i:ℝ)*E+ep i)*C)
            (((n i:ℝ)*t+ex i)*D+((n i:ℝ)*u+ey i)*F+((n i:ℝ)*G+em i)*C) + W)/(n i:ℝ) = r i := by
    rw [add_div,hmax]
    dsimp [r]
    simp only [add_div,ht]
  rw [hleft,hright] at h
  exact h

end ENOCross

namespace ENOCross
open Filter Set Asymptotics
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem terminals_distinct {x y : V} {f g : Dual (V:=V)} (hx : ‖x‖=1)
    (hf : HasFDerivAt (fun v : V => ‖v‖) f x) (hg : HasFDerivAt (fun v : V => ‖v‖) g y)
    (t u : ℝ)
    (hbad : 2*(t^2+u^2)<‖t•f+u•g‖^2+‖t•f-u•g‖^2) :
    x ≠ y ∧ x ≠ -y := by
  have hfn := deriv_norm_one hx hf
  have same : g=f ∨ g=-f → False := by
    intro h
    rcases h with rfl|rfl
    · have hs : t•g-u•g = (t-u)•g := by ext v; simp [sub_mul]
      rw [← add_smul,hs,norm_smul,norm_smul,hfn,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs] at hbad
      nlinarith
    · have hp : t•f+u•(-f) = (t-u)•f := by ext v; simp [sub_mul] <;> ring
      have hm : t•f-u•(-f) = (t+u)•f := by ext v; simp [add_mul] <;> ring
      rw [hp,hm,norm_smul,norm_smul,hfn,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs] at hbad
      nlinarith
  constructor
  · intro h
    subst y
    exact same (Or.inl (hg.unique hf))
  · intro h
    have h' : y = -x := by rw [h,neg_neg]
    subst y
    exact same (Or.inr (hg.unique (neg_deriv hf)))

theorem inner_sites {x z : V} (hx : ‖x‖=1) (hz : ‖z‖=1) (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    x ≠ ε•z ∧ x ≠ -(ε•z) ∧ ε•z ≠ -(ε•z) := by
  have hn : ‖ε•z‖=ε := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos he,hz]
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [h,hn] at hx
    linarith
  · intro h
    rw [h,norm_neg,hn] at hx
    linarith
  · intro h
    have hh : (2:ℝ) • (ε•z) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    have hnorm := congrArg norm hh
    simp [norm_smul,hn] at hnorm
    linarith

-- hnet is the sole geometric-network inequality, evaluated on exactly the
-- two tensors supplied by ShiftedCrossingIdentity, with a fixed normalized fold cost.
theorem scalar_assembly [FiniteDimensional ℝ V] {x y : V} {f g : Dual (V:=V)}
    (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hf : HasFDerivAt (fun v : V => ‖v‖) f x) (hg : HasFDerivAt (fun v : V => ‖v‖) g y)
    (t u : ℝ) (ht : 0< t) (hu : 0< u)
    (hnet : ∀ η ε : ℝ, ∀ zp zm : V, |η|< t^2+u^2 → 0<ε → ε<1 → ‖zp‖=1 → ‖zm‖=1 →
      x ≠ y → x ≠ -y →
      ∀ (n : Nat → Int) (dX dY : Nat → Nat) (ex ey ep em : Nat → ℝ),
      (∀ j, 0< dX j ∧ 0< dY j ∧ Real.log (dX j:ℝ)=(n j:ℝ)*t+ex j ∧ Real.log (dY j:ℝ)=(n j:ℝ)*u+ey j) →
      (∀ (K : Type*) [Field K] (j : Nat),
        ∃ (Tplus Tminus : Fin (dX j) → Fin (dX j) → Fin (dY j) → Fin (dY j) → K),
          (∀ xp xm yp ym, (if xp=xm then (1:K) else 0)*(if yp=ym then (1:K) else 0)=Tplus xp xm yp ym+Tminus xp xm yp ym) ∧
          (Matrix.rank (Matrix.of (fun (row col : Fin (dX j) × Fin (dY j)) => Tplus row.1 col.1 row.2 col.2)):ℝ) ≤ Real.exp ((n j:ℝ)*Real.sqrt (t^2+u^2+η)+ep j) ∧
          (Matrix.rank (Matrix.of (fun (row col : Fin (dX j) × Fin (dY j)) => Tminus row.1 col.1 col.2 row.2)):ℝ) ≤ Real.exp ((n j:ℝ)*Real.sqrt (t^2+u^2-η)+em j)) →
      ∃ W : ℝ, ∀ᶠ i in atTop,
      (n i:ℝ)*(t+u)+ex i+ey i ≤
        max (((n i:ℝ)*t+ex i)*‖x-ε•zp‖+((n i:ℝ)*u+ey i)*‖y-ε•zp‖+((n i:ℝ)*Real.sqrt (t^2+u^2+η)+ep i)*ε)
            (((n i:ℝ)*t+ex i)*‖x-ε•zm‖+((n i:ℝ)*u+ey i)*‖-y-ε•zm‖+((n i:ℝ)*Real.sqrt (t^2+u^2-η)+em i)*ε) + W) :
    ‖t•f+u•g‖^2+‖t•f-u•g‖^2 ≤ 2*(t^2+u^2) := by
  by_contra! hbad
  obtain ⟨η,ε,zp,zm,hη,hε,hε1,hzp,hzm,hplus,hminus⟩ := geometry hx hy hf hg t u ht hu hbad
  obtain ⟨hxy,hxny⟩ := terminals_distinct hx hf hg t u hbad
  obtain ⟨n,dX,dY,ex,ey,ep,em,hn,hex,hey,hep,hem,hd,hcross⟩ := ShiftedCrossingIdentity t u η ht hu hη
  obtain ⟨W,hbound⟩ := hnet η ε zp zm hη hε hε1 hzp hzm hxy hxny n dX dY ex ey ep em hd hcross
  have hlimit := fold_limit n hn ex ey ep em hex hey hep hem t u
    ‖x-ε•zp‖ ‖y-ε•zp‖ ε ‖x-ε•zm‖ (Real.sqrt (t^2+u^2+η)) ‖-y-ε•zm‖
    (Real.sqrt (t^2+u^2-η)) W hbound
  exact (not_le_of_gt (max_lt (by linarith [hplus]) (by linarith [hminus]))) hlimit
end ENOCross

namespace ENODual
open Set
variable {E : Type*} [NormedAddCommGroup E] [normedSpace : NormedSpace ℝ E]

def expr (t u : ℝ) (f g : E) : ℝ := ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2

lemma square_convex (x y : E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    ‖a • x + b • y‖^2 ≤ a * ‖x‖^2 + b * ‖y‖^2 := by
  have h := norm_add_le (a • x) (b • y)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at h
  have hp : 0 ≤ a * ‖x‖ + b * ‖y‖ := by positivity
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hn : 0 ≤ a*b*(‖x‖-‖y‖)^2 := by positivity
  nlinarith [congrArg (fun z : ℝ => z * (a*‖x‖^2 + b*‖y‖^2)) hab]

lemma expr_convex_left (t u : ℝ) (g : E) :
    ConvexOn ℝ univ (fun f : E => expr t u f g) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hp := square_convex (t • x + u • g) (t • y + u • g) a b ha hb hab
  have hm := square_convex (t • x - u • g) (t • y - u • g) a b ha hb hab
  have h1 : t • (a • x+b • y) + u • g = a • (t • x+u • g)+b • (t • y+u • g) := by
    rw [smul_add]
    have hb' : b = 1-a := by linarith
    rw [hb']
    module
  have h2 : t • (a • x+b • y) - u • g = a • (t • x-u • g)+b • (t • y-u • g) := by
    rw [smul_add]
    have hb' : b = 1-a := by linarith
    rw [hb']
    module
  dsimp [expr]
  rw [h1,h2]
  change _ ≤ a * (_ + _) + b * (_ + _)
  linarith

lemma expr_symm (t u : ℝ) (f g : E) : expr t u f g = expr u t g f := by
  unfold expr
  rw [add_comm (t • f), norm_sub_rev]

lemma expr_convex_right (t u : ℝ) (f : E) :
    ConvexOn ℝ univ (fun g : E => expr t u f g) := by
  simpa only [expr_symm t u f] using expr_convex_left u t f

lemma expr_cont_left (t u : ℝ) (g : E) : Continuous (fun f : E => expr t u f g) := by
  unfold expr
  fun_prop
lemma expr_cont_right (t u : ℝ) (f : E) : Continuous (fun g : E => expr t u f g) := by
  unfold expr
  fun_prop

lemma extend_left {S : Set E} {t u C : ℝ} {g : E}
    (h : ∀ f ∈ S, expr t u f g ≤ C) :
    ∀ f ∈ closure (convexHull ℝ S), expr t u f g ≤ C := by
  let T : Set E := {f | expr t u f g ≤ C}
  have hT : IsClosed T := isClosed_le (expr_cont_left t u g) continuous_const
  have hc : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    change expr t u x g ≤ C at hx
    change expr t u y g ≤ C at hy
    change expr t u (a • x+b • y) g ≤ C
    have hh := (expr_convex_left t u g).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hh
    exact hh.trans (calc
      _ ≤ a*C+b*C := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = C := by rw [← add_mul,hab,one_mul])
  exact closure_minimal (convexHull_min (fun x hx => h x hx) hc) hT

lemma extend {S : Set E} {t u C : ℝ}
    (h : ∀ f ∈ S, ∀ g ∈ S, expr t u f g ≤ C) :
    ∀ f ∈ closure (convexHull ℝ S), ∀ g ∈ closure (convexHull ℝ S), expr t u f g ≤ C := by
  intro f hf g hg
  rw [expr_symm]
  apply extend_left (S := S) (t := u) (u := t) (g := f) ?_ g hg
  intro g hg
  rw [expr_symm]
  exact extend_left (fun f hf => h f hf g hg) f hf

lemma upper {S : Set E}
    (hS : Metric.closedBall (0 : E) 1 ⊆ closure (convexHull ℝ S))
    (h : ∀ t u : ℝ, 0 < t → 0 < u → ∀ f ∈ S, ∀ g ∈ S,
      expr t u f g ≤ 2*(t^2+u^2)) :
    ∀ x y : E, ‖x+y‖^2 + ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx, norm_neg]; ring_nf <;> rfl
  by_cases hy : y = 0
  · simp [hy]; ring_nf <;> rfl
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let f := ‖x‖⁻¹ • x
  let g := ‖y‖⁻¹ • y
  have hfn : ‖f‖ = 1 := by simp [f, norm_smul, abs_of_pos hp, hp.ne']
  have hgn : ‖g‖ = 1 := by simp [g, norm_smul, abs_of_pos hq, hq.ne']
  have hf : f ∈ closure (convexHull ℝ S) := hS (by simp [Metric.mem_closedBall,hfn])
  have hg : g ∈ closure (convexHull ℝ S) := hS (by simp [Metric.mem_closedBall,hgn])
  have hh := extend (h ‖x‖ ‖y‖ hp hq) f hf g hg
  have hxf : ‖x‖ • f = x := by simp [f, smul_smul, hp.ne']
  have hyg : ‖y‖ • g = y := by simp [g, smul_smul, hq.ne']
  simpa [expr,hxf,hyg] using hh

lemma parallelogram (h : ∀ x y : E, ‖x+y‖^2 + ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2)) :
    ∀ x y : E, ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  intro x y
  apply le_antisymm (h x y)
  have hh := h (x+y) (x-y)
  have ha : x+y+(x-y) = (2 : ℝ) • x := by module
  have hb : x+y-(x-y) = (2 : ℝ) • y := by module
  rw [ha,hb,norm_smul,norm_smul] at hh
  norm_num at hh
  nlinarith

@[instance_reducible] def innerOfUpper (h : ∀ x y : E, ‖x+y‖^2 + ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2)) :
    InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ (by simpa only [pow_two] using parallelogram h)

lemma primal
    (h : ∀ x y : StrongDual ℝ E, ‖x+y‖^2 + ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2)) :
    ∃ ip : InnerProductSpace ℝ E, ip.toNormedSpace = normedSpace := by
  let j := NormedSpace.inclusionInDoubleDualLi (E := E) ℝ
  have ja (x y : E) := j.map_add x y
  have js (x y : E) := j.map_sub x y
  have jn (x : E) := j.norm_map x
  letI : InnerProductSpace ℝ (StrongDual ℝ E) := innerOfUpper h
  let J := InnerProductSpace.toDual ℝ (StrongDual ℝ E)
  have H (x y : E) : ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
    have hh := parallelogram_law_with_norm ℝ (J.symm (j x)) (J.symm (j y))
    rw [← J.symm.map_add, ← J.symm.map_sub, ← ja x y, ← js x y] at hh
    simpa only [J.symm.norm_map, jn] using hh
  exact ⟨InnerProductSpace.ofNorm ℝ (by simpa only [pow_two] using H), rfl⟩







end ENODual


namespace ENOFitNet
open Filter Set ENOSpectral
open scoped Topology
universe u v w
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {k : Type v} [Field k] {X : Type w} [MetricSpace X]
local instance : DecidableEq X := Classical.decEq X

def pcost {B : Finset X} (a b c d s t : ↥B) (m n : Nat) (rp : ℝ) : ℝ :=
  dist a.val s.val*Real.log (m:ℝ) + dist b.val s.val*Real.log (n:ℝ) +
  dist c.val t.val*Real.log (m:ℝ) + dist d.val t.val*Real.log (n:ℝ) + dist s.val t.val*rp

def PlacedNetwork (H : Values (k:=k) (X:=X)) : Prop :=
  ∀ (B : Finset X) (hB : 0< Metric.diam (↑B:Set X)) [Nonempty ↥B]
    (a b c d sp tp sm tm : ↥B),
    a≠c → b≠d → Disjoint ({a,c}:Finset ↥B) {b,d} →
    a≠sp → b≠sp → c≠tp → d≠tp → sp≠tp →
    a≠sm → d≠sm → c≠tm → b≠tm → sm≠tm →
    ∀ (m n : Nat), 0< m → 0< n →
    ∀ (Tp Tm : Fin m → Fin m → Fin n → Fin n → k),
    (∀ xp xm yp ym, (if xp=xm then (1:k) else 0)*(if yp=ym then (1:k) else 0)=Tp xp xm yp ym+Tm xp xm yp ym) →
    ∀ rp rm : ℝ,
    (Matrix.rank (Matrix.of (fun (row col : Fin m × Fin n) => Tp row.1 col.1 row.2 col.2)):ℝ) ≤ Real.exp rp →
    (Matrix.rank (Matrix.of (fun (row col : Fin m × Fin n) => Tm row.1 col.1 col.2 row.2)):ℝ) ≤ Real.exp rm →
    dist a.val c.val*Real.log (m:ℝ)+dist b.val d.val*Real.log (n:ℝ) ≤
      max (pcost a b c d sp tp m n rp) (pcost a d c b sm tm m n rm) + width H B*Real.log 2

theorem antipodal {x : V} (hx : ‖x‖=1) : x ≠ -x := by
  intro h
  have he : (2:ℝ)•x=0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  have hn := congrArg norm he
  simp [norm_smul,hx] at hn

theorem opposite_norm (x z : V) : ‖-x - -z‖ = ‖x-z‖ := by rw [neg_sub_neg,norm_sub_rev]
theorem span_norm {x : V} (hx : ‖x‖=1) : ‖x- -x‖=2 := by
  rw [sub_neg_eq_add,← two_smul ℝ x,norm_smul,hx]
  norm_num
theorem cut_norm {z : V} (hz : ‖z‖=1) {ε : ℝ} (he : 0<ε) : ‖ε•z - -(ε•z)‖=2*ε := by
  rw [sub_neg_eq_add,← two_smul ℝ (ε•z),norm_smul,norm_smul,hz]
  norm_num [Real.norm_eq_abs,abs_of_pos he]

theorem fit_network (H : Values (k:=k) (X:=X)) (hH : space H)
    (hplaced : PlacedNetwork H) (U : Set V) (hU : IsOpen U) (hUn : U.Nonempty)
    (φ : U → X) (hφ : Isometry φ) {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (t u : ℝ) :
    ∀ η ε : ℝ, ∀ zp zm : V, |η|< t^2+u^2 → 0<ε → ε<1 → ‖zp‖=1 → ‖zm‖=1 →
      x≠y → x≠ -y →
      ∀ (n : Nat → Int) (dX dY : Nat → Nat) (ex ey ep em : Nat → ℝ),
      (∀ j, 0< dX j ∧ 0< dY j ∧ Real.log (dX j:ℝ)=(n j:ℝ)*t+ex j ∧ Real.log (dY j:ℝ)=(n j:ℝ)*u+ey j) →
      (∀ (K : Type v) [Field K] (j : Nat),
        ∃ (Tplus Tminus : Fin (dX j) → Fin (dX j) → Fin (dY j) → Fin (dY j) → K),
          (∀ xp xm yp ym, (if xp=xm then (1:K) else 0)*(if yp=ym then (1:K) else 0)=Tplus xp xm yp ym+Tminus xp xm yp ym) ∧
          (Matrix.rank (Matrix.of (fun (row col : Fin (dX j) × Fin (dY j)) => Tplus row.1 col.1 row.2 col.2)):ℝ) ≤ Real.exp ((n j:ℝ)*Real.sqrt (t^2+u^2+η)+ep j) ∧
          (Matrix.rank (Matrix.of (fun (row col : Fin (dX j) × Fin (dY j)) => Tminus row.1 col.1 col.2 row.2)):ℝ) ≤ Real.exp ((n j:ℝ)*Real.sqrt (t^2+u^2-η)+em j)) →
      ∃ W : ℝ, ∀ᶠ i in atTop,
      (n i:ℝ)*(t+u)+ex i+ey i ≤
        max (((n i:ℝ)*t+ex i)*‖x-ε•zp‖+((n i:ℝ)*u+ey i)*‖y-ε•zp‖+((n i:ℝ)*Real.sqrt (t^2+u^2+η)+ep i)*ε)
            (((n i:ℝ)*t+ex i)*‖x-ε•zm‖+((n i:ℝ)*u+ey i)*‖-y-ε•zm‖+((n i:ℝ)*Real.sqrt (t^2+u^2-η)+em i)*ε) + W := by
  classical
  intro η ε zp zm hη he he1 hzp hzm hxy hxny n dX dY ex ey ep em hd hcross
  let p : Fin 8 → V := ![x,y,-x,-y,ε•zp,-(ε•zp),ε•zm,-(ε•zm)]
  obtain ⟨r,hr,F,hF⟩ := ENOCross.fit U hU hUn φ hφ p
  let B : Finset X := Finset.univ.image F
  let q : Fin 8 → ↥B := fun i => ⟨F i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  letI : Nonempty ↥B := ⟨q 0⟩
  have hdist (i j : Fin 8) : dist (q i).val (q j).val = r*‖p i-p j‖ := hF i j
  have hne (i j : Fin 8) (h : p i ≠ p j) : q i ≠ q j := by
    intro heq
    have hh := hdist i j
    rw [heq,dist_self] at hh
    exact (mul_pos hr (norm_pos_iff.mpr (sub_ne_zero.mpr h))).ne' hh.symm
  have hac : q 0≠q 2 := hne 0 2 (by simpa [p] using antipodal hx)
  have hbd : q 1≠q 3 := hne 1 3 (by simpa [p] using antipodal hy)
  have hab : q 0≠q 1 := hne 0 1 (by simpa [p] using hxy)
  have had : q 0≠q 3 := hne 0 3 (by simpa [p] using hxny)
  have hcb : q 2≠q 1 := hne 2 1 (by simpa [p,neg_eq_iff_eq_neg] using hxny)
  have hcd : q 2≠q 3 := hne 2 3 (by simpa [p] using hxy)
  have hdis : Disjoint ({q 0,q 2}:Finset ↥B) {q 1,q 3} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with h|h
    · exact hab h
    · exact had h
    · exact hcb h
    · exact hcd h
  have hB : 0< Metric.diam (↑B:Set X) := by
    have h := Metric.dist_le_diam_of_mem B.finite_toSet.isBounded (q 0).property (q 2).property
    exact (dist_pos.mpr (fun hh => hac (Subtype.ext hh))).trans_le h
  have hxzp := ENOCross.inner_sites hx hzp ε he he1
  have hyzp := ENOCross.inner_sites hy hzp ε he he1
  have hxzm := ENOCross.inner_sites hx hzm ε he he1
  have hnyzm := ENOCross.inner_sites (x := -y) (by simp [hy]) hzm ε he he1
  have h04 : q 0≠q 4 := hne 0 4 (by simpa [p] using hxzp.1)
  have h14 : q 1≠q 4 := hne 1 4 (by simpa [p] using hyzp.1)
  have h25 : q 2≠q 5 := hne 2 5 (by simpa [p] using hxzp.1)
  have h35 : q 3≠q 5 := hne 3 5 (by simpa [p] using hyzp.1)
  have h45 : q 4≠q 5 := hne 4 5 (by simpa [p] using hxzp.2.2)
  have h06 : q 0≠q 6 := hne 0 6 (by simpa [p] using hxzm.1)
  have h36 : q 3≠q 6 := hne 3 6 (by simpa [p] using hnyzm.1)
  have h27 : q 2≠q 7 := hne 2 7 (by simpa [p] using hxzm.1)
  have h17 : q 1≠q 7 := hne 1 7 (by simpa [p] using (show -(-y)≠ -(ε•zm) from fun h => hnyzm.1 (neg_injective h)))
  have h67 : q 6≠q 7 := hne 6 7 (by simpa [p] using hxzm.2.2)
  refine ⟨width H B*Real.log 2/(2*r),Eventually.of_forall fun i => ?_⟩
  obtain ⟨hm,hn,hlm,hln⟩ := hd i
  obtain ⟨Tp,Tm,hsplit,hRp,hRm⟩ := hcross k i
  have h := hplaced B hB (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7)
    hac hbd hdis h04 h14 h25 h35 h45 h06 h36 h27 h17 h67 (dX i) (dY i) hm hn Tp Tm hsplit _ _ hRp hRm
  unfold pcost at h
  simp only [hdist] at h
  simp [p] at h
  have hsx : ‖x+x‖=2 := by simpa only [sub_neg_eq_add] using span_norm hx
  have hsy : ‖y+y‖=2 := by simpa only [sub_neg_eq_add] using span_norm hy
  have hmirror (a b : V) : ‖-a+b‖=‖a-b‖ := by simpa only [sub_neg_eq_add] using opposite_norm a b
  have hcutp : ‖ε•zp+ε•zp‖=2*ε := by simpa only [sub_neg_eq_add] using cut_norm hzp he
  have hcutm : ‖ε•zm+ε•zm‖=2*ε := by simpa only [sub_neg_eq_add] using cut_norm hzm he
  have hmy : ‖y+ε•zm‖=‖-y-ε•zm‖ := by simpa only [neg_neg] using hmirror (-y) (ε•zm)
  rw [hsx,hsy,hmirror x (ε•zp),hmirror y (ε•zp),hmirror x (ε•zm),hmy,hcutp,hcutm] at h
  rw [hlm,hln] at h
  have hr2 : 0<2*r := by positivity
  have hmax (a b : ℝ) : max ((2*r)*a) ((2*r)*b) = (2*r)*max a b := by
    rcases le_total a b with hab|hba
    · rw [max_eq_right (mul_le_mul_of_nonneg_left hab hr2.le),max_eq_right hab]
    · rw [max_eq_left (mul_le_mul_of_nonneg_left hba hr2.le),max_eq_left hba]
  have hleft : r*2*((n i:ℝ)*t+ex i)+r*2*((n i:ℝ)*u+ey i) =
      (2*r)*((n i:ℝ)*(t+u)+ex i+ey i) := by ring
  -- each pair of mirror legs contributes twice, and the cut distance is 2*r*ε.
  have hp : r*‖x-ε•zp‖*((n i:ℝ)*t+ex i)+r*‖y-ε•zp‖*((n i:ℝ)*u+ey i)+
      r*‖x-ε•zp‖*((n i:ℝ)*t+ex i)+r*‖y-ε•zp‖*((n i:ℝ)*u+ey i)+
      r*(2*ε)*((n i:ℝ)*Real.sqrt (t^2+u^2+η)+ep i) =
      (2*r)*(((n i:ℝ)*t+ex i)*‖x-ε•zp‖+((n i:ℝ)*u+ey i)*‖y-ε•zp‖+((n i:ℝ)*Real.sqrt (t^2+u^2+η)+ep i)*ε) := by ring
  have hm' : r*‖x-ε•zm‖*((n i:ℝ)*t+ex i)+r*‖-y-ε•zm‖*((n i:ℝ)*u+ey i)+
      r*‖x-ε•zm‖*((n i:ℝ)*t+ex i)+r*‖-y-ε•zm‖*((n i:ℝ)*u+ey i)+
      r*(2*ε)*((n i:ℝ)*Real.sqrt (t^2+u^2-η)+em i) =
      (2*r)*(((n i:ℝ)*t+ex i)*‖x-ε•zm‖+((n i:ℝ)*u+ey i)*‖-y-ε•zm‖+((n i:ℝ)*Real.sqrt (t^2+u^2-η)+em i)*ε) := by ring
  rw [hleft,hp,hm',hmax] at h
  apply (le_of_mul_le_mul_left ?_ hr2)
  conv_rhs => rw [mul_add,mul_div_cancel₀ _ hr2.ne']
  exact h
end ENOFitNet

namespace ENOFitNet
open Filter Set ENOSpectral
open scoped Topology
universe u v w
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {k : Type v} [Field k] {X : Type w} [MetricSpace X]
theorem smooth_bound [FiniteDimensional ℝ V] (H : Values (k:=k) (X:=X)) (hH : space H)
    (hplaced : PlacedNetwork H) (U : Set V) (hU : IsOpen U) (hUn : U.Nonempty)
    (φ : U → X) (hφ : Isometry φ) {x y : V} {f g : ENOCross.Dual (V:=V)}
    (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hf : HasFDerivAt (fun v : V => ‖v‖) f x) (hg : HasFDerivAt (fun v : V => ‖v‖) g y)
    (t u : ℝ) (ht : 0< t) (hu : 0< u) :
    ‖t•f+u•g‖^2+‖t•f-u•g‖^2 ≤ 2*(t^2+u^2) :=
  ENOCross.scalar_assembly hx hy hf hg t u ht hu (fit_network H hH hplaced U hU hUn φ hφ hx hy t u)
end ENOFitNet

namespace ENOFinish
open Set Filter
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [normedSpace : NormedSpace ℝ V]
theorem finish (hrank : Module.finrank ℝ V = 2)
    (h : ∀ (x y : V) (f g : V →L[ℝ] ℝ), ‖x‖=1 → ‖y‖=1 →
      HasFDerivAt (fun v : V => ‖v‖) f x → HasFDerivAt (fun v : V => ‖v‖) g y →
      ∀ t u : ℝ, 0< t → 0< u → ‖t•f+u•g‖^2+‖t•f-u•g‖^2 ≤ 2*(t^2+u^2)) :
    ∃ ip : InnerProductSpace ℝ V, ip.toNormedSpace = normedSpace := by
  have hr : 0 < Module.finrank ℝ V := by omega
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos hr
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos hr
  apply ENODual.primal
  apply ENODual.upper (S := ENOSmooth.smooth (V := V))
  · rw [ENOSmooth.hull_eq]
  · intro t u ht hu f hf g hg
    obtain ⟨x,hx,hdx,rfl⟩ := hf
    obtain ⟨y,hy,hdy,rfl⟩ := hg
    exact h x y _ _ hx hy hdx.hasFDerivAt hdy.hasFDerivAt t u ht hu

theorem from_network (hrank : Module.finrank ℝ V = 2)
    (hnet : ∀ (x y : V) (t u : ℝ), ‖x‖=1 → ‖y‖=1 → 0< t → 0< u → ∀ η ε : ℝ, ∀ zp zm : V, |η|< t^2+u^2 → 0<ε → ε<1 → ‖zp‖=1 → ‖zm‖=1 →
      x ≠ y → x ≠ -y →
      ∀ (n : Nat → Int) (dX dY : Nat → Nat) (ex ey ep em : Nat → ℝ),
      (∀ j, 0< dX j ∧ 0< dY j ∧ Real.log (dX j:ℝ)=(n j:ℝ)*t+ex j ∧ Real.log (dY j:ℝ)=(n j:ℝ)*u+ey j) →
      (∀ (K : Type*) [Field K] (j : Nat),
        ∃ (Tplus Tminus : Fin (dX j) → Fin (dX j) → Fin (dY j) → Fin (dY j) → K),
          (∀ xp xm yp ym, (if xp=xm then (1:K) else 0)*(if yp=ym then (1:K) else 0)=Tplus xp xm yp ym+Tminus xp xm yp ym) ∧
          (Matrix.rank (Matrix.of (fun (row col : Fin (dX j) × Fin (dY j)) => Tplus row.1 col.1 row.2 col.2)):ℝ) ≤ Real.exp ((n j:ℝ)*Real.sqrt (t^2+u^2+η)+ep j) ∧
          (Matrix.rank (Matrix.of (fun (row col : Fin (dX j) × Fin (dY j)) => Tminus row.1 col.1 col.2 row.2)):ℝ) ≤ Real.exp ((n j:ℝ)*Real.sqrt (t^2+u^2-η)+em j)) →
      ∃ W : ℝ, ∀ᶠ i in atTop,
      (n i:ℝ)*(t+u)+ex i+ey i ≤
        max (((n i:ℝ)*t+ex i)*‖x-ε•zp‖+((n i:ℝ)*u+ey i)*‖y-ε•zp‖+((n i:ℝ)*Real.sqrt (t^2+u^2+η)+ep i)*ε)
            (((n i:ℝ)*t+ex i)*‖x-ε•zm‖+((n i:ℝ)*u+ey i)*‖-y-ε•zm‖+((n i:ℝ)*Real.sqrt (t^2+u^2-η)+em i)*ε) + W) :
    ∃ ip : InnerProductSpace ℝ V, ip.toNormedSpace = normedSpace := by
  have hr : 0 < Module.finrank ℝ V := by omega
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos hr
  apply finish hrank
  intro x y f g hx hy hf hg t u ht hu
  exact ENOCross.scalar_assembly hx hy hf hg t u ht hu (hnet x y t u hx hy ht hu)

universe uv ux uk
theorem exact_bridge
    (h : ∀ (V : Type uv) [NormedAddCommGroup V] [normedSpace : NormedSpace ℝ V]
      (X : Type ux) [MetricSpace X] (k : Type uk) [Field k],
      Module.finrank ℝ V = 2 →
      (∃ H : ENOSpectral.Values (X:=X) (k:=k), ENOSpectral.space H) →
      ∀ U : Set V, IsOpen U → U.Nonempty → (∃ f : ↥U → X, Isometry f) →
      ∃ ip : InnerProductSpace ℝ V, ip.toNormedSpace = normedSpace) :
∀ (V : Type uv) [_root_.NormedAddCommGroup V] [normedSpace : _root_.NormedSpace _root_.Real V]
    (X : Type ux) [_root_.MetricSpace X] (k : Type uk) [_root_.Field k],
  _root_.Module.finrank _root_.Real V = 2 →
  letI : _root_.DecidableEq X := _root_.Classical.decEq X
  let Tensor (B : _root_.Finset X) :=
    Σ dims : (↥B → _root_.Nat), ((j : ↥B) → _root_.Fin (dims j)) → k
  let nonzero {B : _root_.Finset X} (T : Tensor B) := T.2 ≠ 0
  let restricts {B : _root_.Finset X} (U T : Tensor B) :=
    ∃ maps : (j : ↥B) → _root_.Matrix (_root_.Fin (T.1 j)) (_root_.Fin (U.1 j)) k,
      ∀ y : (j : ↥B) → _root_.Fin (T.1 j),
        T.2 y = _root_.Finset.sum _root_.Finset.univ (fun x : (j : ↥B) → _root_.Fin (U.1 j) =>
          U.2 x * _root_.Finset.prod _root_.Finset.univ (fun j : ↥B => maps j (y j) (x j)))
  let zero (B : _root_.Finset X) : Tensor B := ⟨fun _ => 0, fun _ => 0⟩
  let one (B : _root_.Finset X) : Tensor B := ⟨fun _ => 1, fun _ => 1⟩
  let directSum {B : _root_.Finset X} (U T : Tensor B) : Tensor B :=
    ⟨fun j => U.1 j + T.1 j, fun x =>
      if h : ∀ j : ↥B, (x j).val < U.1 j then
        U.2 (fun j => _root_.Fin.castLT (x j) (h j))
      else if h : ∀ j : ↥B, U.1 j ≤ (x j).val then
        T.2 (fun j => _root_.Fin.subNat (U.1 j)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x j)) (h j))
      else 0⟩
  let tensorProduct {B : _root_.Finset X} (U T : Tensor B) : Tensor B :=
    ⟨fun j => U.1 j * T.1 j, fun x =>
      U.2 (fun j => (_root_.Equiv.symm _root_.finProdFinEquiv (x j)).1) *
      T.2 (fun j => (_root_.Equiv.symm _root_.finProdFinEquiv (x j)).2)⟩
  let diagonal (B : _root_.Finset X) (r : _root_.Nat) : Tensor B :=
    ⟨fun _ => r, fun x => if ∀ i j : ↥B, x i = x j then 1 else 0⟩
  let adjoinTrivial {B C : _root_.Finset X} (included : B ⊆ C) (T : Tensor B) : Tensor C :=
    let dims (j : ↥C) := if h : j.val ∈ B then T.1 ⟨j.val, h⟩ else 1
    ⟨dims, fun x =>
      T.2 (fun j : ↥B =>
        _root_.Fin.cast (_root_.dite_eq_left j.property : dims ⟨j.val, included j.property⟩ = T.1 j)
          (x ⟨j.val, included j.property⟩))⟩
  let isSpectralPoint (B : _root_.Finset X) (F : Tensor B → _root_.NNReal) :=
    F (zero B) = 0 ∧ F (one B) = 1 ∧
    (∀ U T : Tensor B, F (directSum U T) = F U + F T) ∧
    (∀ U T : Tensor B, F (tensorProduct U T) = F U * F T) ∧
    (∀ U T : Tensor B, restricts U T → F T ≤ F U)
  let isSpectralSpace (H : (B : _root_.Finset X) → Tensor B → _root_.Real) :=
    let width (B : _root_.Finset X) := H B (diagonal B 2) / _root_.Real.log 2
    (∀ (B C : _root_.Finset X) (included : B ⊆ C) (T : Tensor B), nonzero T →
      H C (adjoinTrivial included T) = H B T) ∧
    (∀ (x : X) (T : Tensor {x}), nonzero T → H {x} T = 0) ∧
    (∀ x y : X, _root_.Dist.dist x y = width {x, y}) ∧
    (∀ B : _root_.Finset X, 0 < _root_.Metric.diam (↑B : _root_.Set X) →
      0 < width B ∧ ∃ F : Tensor B → _root_.NNReal, isSpectralPoint B F ∧
        ∀ T : Tensor B, nonzero T → H B T = width B * _root_.Real.log (F T : _root_.Real))
  (∃ H, isSpectralSpace H) →
  ∀ U : _root_.Set V, _root_.IsOpen U → _root_.Set.Nonempty U →
    (∃ f : ↥U → X, _root_.Isometry f) →
    ∃ ip : _root_.InnerProductSpace _root_.Real V, ip.toNormedSpace = normedSpace := by
  intro V _ _ X _ k _ hrank
  dsimp only
  intro hs U hU hUn hIso
  apply h V X k hrank _ U hU hUn hIso
  obtain ⟨H,hH⟩ := hs
  refine ⟨H, ?_⟩
  letI : DecidableEq X := Classical.decEq X
  have hdiag (B : Finset X) : ENOSpectral.diag (k:=k) ↥B 2 =
      (⟨fun _ => 2, fun x => if ∀ i j : ↥B, x i = x j then 1 else 0⟩ :
        ENOSpectral.T (k:=k) B) := by
    unfold ENOSpectral.diag
    congr 1
    funext x
    by_cases hh : ∀ i j : ↥B, x i = x j <;> simp [hh]
  refine ⟨hH.1,hH.2.1,?_,?_⟩
  · intro x y
    unfold ENOSpectral.width
    rw [hdiag]
    exact hH.2.2.1 x y
  · intro B hB
    obtain ⟨hw,F,hF,hlog⟩ := hH.2.2.2 B hB
    unfold ENOSpectral.width
    rw [hdiag]
    exact ⟨hw,F,hF,hlog⟩




end ENOFinish



theorem EuclideanNormObstruction : (
∀ (V : Type*) [_root_.NormedAddCommGroup V] [normedSpace : _root_.NormedSpace _root_.Real V]
    (X : Type*) [_root_.MetricSpace X] (k : Type*) [_root_.Field k],
  _root_.Module.finrank _root_.Real V = 2 →
  letI : _root_.DecidableEq X := _root_.Classical.decEq X
  let Tensor (B : _root_.Finset X) :=
    Σ dims : (↥B → _root_.Nat), ((j : ↥B) → _root_.Fin (dims j)) → k
  let nonzero {B : _root_.Finset X} (T : Tensor B) := T.2 ≠ 0
  let restricts {B : _root_.Finset X} (U T : Tensor B) :=
    ∃ maps : (j : ↥B) → _root_.Matrix (_root_.Fin (T.1 j)) (_root_.Fin (U.1 j)) k,
      ∀ y : (j : ↥B) → _root_.Fin (T.1 j),
        T.2 y = _root_.Finset.sum _root_.Finset.univ (fun x : (j : ↥B) → _root_.Fin (U.1 j) =>
          U.2 x * _root_.Finset.prod _root_.Finset.univ (fun j : ↥B => maps j (y j) (x j)))
  let zero (B : _root_.Finset X) : Tensor B := ⟨fun _ => 0, fun _ => 0⟩
  let one (B : _root_.Finset X) : Tensor B := ⟨fun _ => 1, fun _ => 1⟩
  let directSum {B : _root_.Finset X} (U T : Tensor B) : Tensor B :=
    ⟨fun j => U.1 j + T.1 j, fun x =>
      if h : ∀ j : ↥B, (x j).val < U.1 j then
        U.2 (fun j => _root_.Fin.castLT (x j) (h j))
      else if h : ∀ j : ↥B, U.1 j ≤ (x j).val then
        T.2 (fun j => _root_.Fin.subNat (U.1 j)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x j)) (h j))
      else 0⟩
  let tensorProduct {B : _root_.Finset X} (U T : Tensor B) : Tensor B :=
    ⟨fun j => U.1 j * T.1 j, fun x =>
      U.2 (fun j => (_root_.Equiv.symm _root_.finProdFinEquiv (x j)).1) *
      T.2 (fun j => (_root_.Equiv.symm _root_.finProdFinEquiv (x j)).2)⟩
  let diagonal (B : _root_.Finset X) (r : _root_.Nat) : Tensor B :=
    ⟨fun _ => r, fun x => if ∀ i j : ↥B, x i = x j then 1 else 0⟩
  let adjoinTrivial {B C : _root_.Finset X} (included : B ⊆ C) (T : Tensor B) : Tensor C :=
    let dims (j : ↥C) := if h : j.val ∈ B then T.1 ⟨j.val, h⟩ else 1
    ⟨dims, fun x =>
      T.2 (fun j : ↥B =>
        _root_.Fin.cast (_root_.dite_eq_left j.property : dims ⟨j.val, included j.property⟩ = T.1 j)
          (x ⟨j.val, included j.property⟩))⟩
  let isSpectralPoint (B : _root_.Finset X) (F : Tensor B → _root_.NNReal) :=
    F (zero B) = 0 ∧ F (one B) = 1 ∧
    (∀ U T : Tensor B, F (directSum U T) = F U + F T) ∧
    (∀ U T : Tensor B, F (tensorProduct U T) = F U * F T) ∧
    (∀ U T : Tensor B, restricts U T → F T ≤ F U)
  let isSpectralSpace (H : (B : _root_.Finset X) → Tensor B → _root_.Real) :=
    let width (B : _root_.Finset X) := H B (diagonal B 2) / _root_.Real.log 2
    (∀ (B C : _root_.Finset X) (included : B ⊆ C) (T : Tensor B), nonzero T →
      H C (adjoinTrivial included T) = H B T) ∧
    (∀ (x : X) (T : Tensor {x}), nonzero T → H {x} T = 0) ∧
    (∀ x y : X, _root_.Dist.dist x y = width {x, y}) ∧
    (∀ B : _root_.Finset X, 0 < _root_.Metric.diam (↑B : _root_.Set X) →
      0 < width B ∧ ∃ F : Tensor B → _root_.NNReal, isSpectralPoint B F ∧
        ∀ T : Tensor B, nonzero T → H B T = width B * _root_.Real.log (F T : _root_.Real))
  (∃ H, isSpectralSpace H) →
  ∀ U : _root_.Set V, _root_.IsOpen U → _root_.Set.Nonempty U →
    (∃ f : ↥U → X, _root_.Isometry f) →
    ∃ ip : _root_.InnerProductSpace _root_.Real V, ip.toNormedSpace = normedSpace
) :=
(by
  apply ENOFinish.exact_bridge
  intro V _ _ X _ k _ hrank ⟨H,hH⟩ U hU hUn ⟨f,hf⟩
  have hr : 0 < Module.finrank ℝ V := by omega
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos hr
  apply ENOFinish.finish hrank
  intro x y df dg hx hy hdf hdg t u ht hu
  exact ENOFitNet.smooth_bound H hH (ENOFoldNetwork.placed H hH) U hU hUn f hf hx hy hdf hdg t u ht hu
)
