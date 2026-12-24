import Mathlib.Topology.MetricSpace.Isometry
import Proofs.DirectSumsOnASubset
import Proofs.SpectralSubsetWidths
import Proofs.EneExactValueAndDistanceTest

set_option maxHeartbeats 2000000

/- Original manuscript §4.3 pp17–18, Sources/paper.tex lines 1275–1295,
equation (4.6). The actual local restriction matrices have 0/1 entries
enforcing unchanged leg coordinates, and identifying the transferred
coordinate with both wire endpoints. For each target tuple the unique
nonzero input in the wire-and-source tensor contraction has exactly its
decoded source coordinates and matching wire coordinate. The checked
spectral normalization bounds its value by the wire cost; reversal and
finite telescope give (4.6). We transport the exact spectral point across
an injective section of the metric separation quotient, prove compatibility
on all finite supports, and prove representative independence including
empty placements. For the metric clause, zero diameter finite nonempty
support is a singleton. The scaled spectral-point pseudo-metric clause
instead uses the earlier proved width/zero-width bounds; no unwarranted
zero-width axiom is imposed on arbitrary pseudometric families. Positive
and zero width normalized sums are checked separately. The reviewed nested
Lean definitions use different definitionally nonidentical classical
decidable/Fintype instances from the common helper vocabulary. Explicit
subsingleton equalities and dependent congruence transport the exact
reviewed definitions, with no statement alteration. No source defect found.
Actual author-cited OpenAI inspiration only: openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, lean/LICENSE blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64 (Apache-2.0):
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean
blob 7982d21b9c5d3a14d17ac613a61b0957db43401b, especially via_wire,
move_leg_left, move_one, real_on_comap; actual local split, reversal and
representative transport strategy; Price/Defs.lean blob
a626b6a3b82fd36b311228d1ad9aeb48b78b5acc, explicit FlexPrice and
soft normalization. Source files independently inspected and hashes checked
by native teams; no OpenAI declarations or assumptions imported or copied.
Only pinned Mathlib and checked native SpectralSubsetWidths (and its own
verified direct-sum predecessor) supply proofs. -/
noncomputable section
namespace SIMBase
open SpectralWidthBase Classical
universe u v
variable {k : Type u} [Field k]
local instance (I : Type v) : DecidableEq I := Classical.decEq I
abbrev Values (S : Type v) := (B : Finset S) → Tensor (k:=k) ↥B → Real
def adjoinTrivial (I S : Type v) (X : Tensor (k:=k) I)
    (pick : S → Option I) (site : I → S) (h : ∀ i, pick (site i) = some i) : Tensor (k:=k) S :=
  let dim (s : S) : Nat := Option.elim (pick s) 1 X.1
  ⟨dim, fun a => X.2 (fun i => Fin.cast (congrArg (fun o => Option.elim o 1 X.1) (h i)) (a (site i)))⟩
def includeSubset (S : Type v) (B C : Finset S) (hBC : B ⊆ C) (X : Tensor (k:=k) ↥B) : Tensor (k:=k) ↥C :=
  adjoinTrivial ↥B ↥C X
    (fun j => if h : j.val ∈ B then some ⟨j.val,h⟩ else none)
    (fun j => ⟨j.val,hBC j.property⟩) (fun j => dite_eq_left j.property)
def includeAmbient (S : Type v) (B : Finset S) (X : Tensor (k:=k) ↥B) : Tensor (k:=k) S :=
  adjoinTrivial ↥B S X (fun j => if h : j ∈ B then some ⟨j,h⟩ else none)
    Subtype.val (fun j => dite_eq_left j.property)
def diagonal (I : Type v) (r : Nat) : Tensor (k:=k) I :=
  ⟨fun _ => r, fun a => @ite k (∀ i j : I, a i = a j) (Classical.propDecidable _) 1 0⟩
def width (S : Type v) (H : Values (k:=k) S) (B : Finset S) : Real :=
  H B (diagonal ↥B 2) / Real.log 2
def pair (S : Type v) (x y : S) : Finset S := insert x (insert y ∅)
def grouped (S : Type v) (n : Nat) (T : Tensor (k:=k) (Fin n))
    (p : Fin n → S) (B : Finset S) (hp : ∀ i, p i ∈ B) : Tensor (k:=k) ↥B :=
  let Coord (j : ↥B) := (i : {i : Fin n // p i = j.val}) → Fin (T.1 i.val)
  letI (j : ↥B) : Fintype (Coord j) := inferInstanceAs
    (Fintype ((i : {i : Fin n // p i = j.val}) → Fin (T.1 i.val)))
  ⟨fun j => Fintype.card (Coord j), fun a =>
      T.2 (fun i => let j : ↥B := ⟨p i,hp i⟩
        (Fintype.equivFin (Coord j)).symm (a j) ⟨i,rfl⟩)⟩
def placement (S : Type v) (H : Values (k:=k) S) (n : Nat)
    (T : Tensor (k:=k) (Fin n)) (p : Fin n → S) : Real :=
  let B := Finset.image p (Finset.univ : Finset (Fin n))
  H B (grouped S n T p B (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
def isSpace (S : Type v) (m : PseudoMetricSpace S) (H : Values (k:=k) S) : Prop :=
  letI : PseudoMetricSpace S := m
  (∀ (B C : Finset S) (hBC : B ⊆ C) (X : Tensor (k:=k) ↥B), X.2 ≠ 0 →
    H C (includeSubset S B C hBC X) = H B X) ∧
  (∀ B : Finset S, 0 < Metric.diam (↑B : Set S) →
    0 < width S H B ∧
      ∃ F : Quot (equivalent (k:=k) ↥B) → NNReal, isSpectral ↥B F ∧
        ∀ X : Tensor (k:=k) ↥B, X.2 ≠ 0 →
          H B X = width S H B * Real.log (F (tensorClass ↥B X) : Real)) ∧
  (∀ x y : S, Dist.dist x y = width S H (pair S x y)) ∧
  (∀ (x : S) (X : Tensor (k:=k) ↥({x} : Finset S)), X.2 ≠ 0 → H {x} X = 0)
def zeroWidth (S : Type v) (m : PseudoMetricSpace S) (H : Values (k:=k) S) : Prop :=
  letI : PseudoMetricSpace S := m
  ∀ B : Finset S, B.Nonempty → Metric.diam (↑B : Set S) = 0 →
    ∀ X : Tensor (k:=k) ↥B, X.2 ≠ 0 → H B X = 0
end SIMBase

namespace SIMGrouping
open SpectralWidthBase SIMBase Classical
universe u v
variable {k : Type u} [Field k]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

abbrev FiberCoord {S : Type v} {n : Nat} (T : Tensor (k:=k) (Fin n))
    (p : Fin n → S) (s : S) :=
  (i : {i : Fin n // p i = s}) → Fin (T.1 i.val)

theorem grouped_nonzero {S : Type v} {n : Nat} (T : Tensor (k:=k) (Fin n))
    (hT : T.2 ≠ 0) (p : Fin n → S) (B : Finset S) (hp : ∀ i, p i ∈ B) :
    (grouped S n T p B hp).2 ≠ 0 := by
  intro h
  apply hT
  funext x
  let a : (j : ↥B) → Fin ((grouped S n T p B hp).1 j) :=
    fun j => Fintype.equivFin (FiberCoord T p j.val) (fun i => x i.val)
  have ha := congrFun h a
  change T.2 (fun i => (Fintype.equivFin (FiberCoord T p (p i))).symm
      (Fintype.equivFin (FiberCoord T p (p i)) (fun j => x j.val)) ⟨i,rfl⟩) = 0 at ha
  simpa using ha

theorem grouped_dim_out {S : Type v} {n : Nat} (T : Tensor (k:=k) (Fin n))
    (p : Fin n → S) (B C : Finset S) (hp : ∀ i, p i ∈ B) (hc : ∀ i, p i∈C)
    (j : ↥C) (hj : j.val ∉ B) : (grouped S n T p C hc).1 j = 1 := by
  letI : IsEmpty {i : Fin n // p i = j.val} := ⟨fun i => hj (i.property ▸ hp i.val)⟩
  change Fintype.card (FiberCoord T p j.val) = 1
  simp [FiberCoord, Fintype.card_pi]

theorem grouping_dims {S : Type v} {n : Nat} (T : Tensor (k:=k) (Fin n))
    (p : Fin n → S) (B C : Finset S) (hBC : B⊆C) (hp : ∀ i, p i ∈ B) :
    (includeSubset S B C hBC (grouped S n T p B hp)).1 =
      (grouped S n T p C (fun i => hBC (hp i))).1 := by
  funext j
  by_cases hj : j.val∈B
  · simp [includeSubset,adjoinTrivial,hj,grouped]
  · simp only [includeSubset,adjoinTrivial,hj,dite_false,Option.elim_none]
    exact (grouped_dim_out T p B C hp _ j hj).symm

theorem grouping_equiv {S : Type v} {n : Nat} (T : Tensor (k:=k) (Fin n))
    (p : Fin n → S) (B C : Finset S) (hBC : B⊆C) (hp : ∀ i, p i ∈ B) :
    equivalent ↥C (includeSubset S B C hBC (grouped S n T p B hp))
      (grouped S n T p C (fun i => hBC (hp i))) := by
  let U := includeSubset S B C hBC (grouped S n T p B hp)
  let V := grouped S n T p C (fun i => hBC (hp i))
  have hd : U.1 = V.1 := grouping_dims T p B C hBC hp
  apply SWDiagonal.reindex_equivalent U V (fun j => finCongr (congrFun hd j))
  intro x
  unfold U V
  change T.2 _ = T.2 _
  apply congrArg T.2
  funext i
  simp only [grouped,includeSubset,adjoinTrivial]
  congr 1

theorem value_equiv {S : Type v} (m : PseudoMetricSpace S) (H : Values (k:=k) S)
    (hH : isSpace S m H) (hz : zeroWidth S m H) (C : Finset S) (hC : C.Nonempty)
    (U V : Tensor (k:=k) ↥C) (hU : U.2 ≠ 0) (hV : V.2 ≠ 0)
    (he : equivalent ↥C U V) : H C U = H C V := by
  letI : PseudoMetricSpace S := m
  by_cases hd : 0 < Metric.diam (↑C : Set S)
  · obtain ⟨hw,F,hF,hval⟩ := hH.2.1 C hd
    rw [hval U hU, hval V hV, show tensorClass ↥C U = tensorClass ↥C V from Quot.sound he]
  · have hd0 : Metric.diam (↑C : Set S) = 0 := le_antisymm (le_of_not_gt hd) Metric.diam_nonneg
    rw [hz C hC hd0 U hU, hz C hC hd0 V hV]

theorem extend_value {S : Type v} (m : PseudoMetricSpace S) (H : Values (k:=k) S)
    (hH : isSpace S m H) (hz : zeroWidth S m H)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n → S) (B C : Finset S) (hBC : B⊆C) (hC : C.Nonempty) (hp : ∀ i, p i∈B) :
    H C (grouped S n T p C (fun i => hBC (hp i))) = H B (grouped S n T p B hp) := by
  let U := includeSubset S B C hBC (grouped S n T p B hp)
  let V := grouped S n T p C (fun i => hBC (hp i))
  have hnV : V.2 ≠ 0 := grouped_nonzero T hT p C _
  have he : equivalent ↥C U V := grouping_equiv T p B C hBC hp
  have hnU : U.2 ≠ 0 := by
    intro hu
    apply hnV
    obtain ⟨maps,hm⟩ := he.1
    funext y
    rw [hm]; simp [hu]
  change H C V = H B _
  rw [← value_equiv m H hH hz C hC U V hnU hnV he]
  exact hH.1 B C hBC _ (grouped_nonzero T hT p B hp)

theorem placement_value {S : Type v} (m : PseudoMetricSpace S) (H : Values (k:=k) S)
    (hH : isSpace S m H) (hz : zeroWidth S m H)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n → S) (C : Finset S) (hC : C.Nonempty) (hp : ∀ i, p i ∈ C) :
    placement S H n T p = H C (grouped S n T p C hp) := by
  unfold placement
  symm
  exact extend_value m H hH hz T hT p _ C
    (fun j hj => by obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hj; exact hp i) hC _

def siteEquiv {S S' : Type v} (e : S → S') (he : Function.Injective e) (B : Finset S) :
    ↥B ≃ ↥(B.image e) :=
  Equiv.ofBijective (fun j : ↥B => ⟨e j.val, Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (he (congrArg Subtype.val h)), by
      intro c
      obtain ⟨b,hb,hbc⟩ := Finset.mem_image.mp c.property
      exact ⟨⟨b,hb⟩, Subtype.ext hbc⟩⟩

theorem siteEquiv_val {S S' : Type v} (e : S→S') (he : Function.Injective e) (B : Finset S)
    (j : ↥B) : (siteEquiv e he B j).val = e j.val := rfl

def pullback {I K : Type v} (e : I ≃ K) (V : Tensor (k:=k) K) : Tensor (k:=k) I :=
  ⟨fun i => V.1 (e i), fun x => V.2 (fun j => Fin.cast (congrArg V.1 (e.apply_symm_apply j)) (x (e.symm j)))⟩

def fiberEquiv {S S' : Type v} {n : Nat} (T : Tensor (k:=k) (Fin n))
    (p : Fin n→S) (e : S→S') (he : Function.Injective e) (s : S) :
    FiberCoord T p s ≃ FiberCoord T (e ∘ p) (e s) where
  toFun x i := x ⟨i.val, he i.property⟩
  invFun x i := x ⟨i.val, congrArg e i.property⟩
  left_inv x := by funext i; rfl
  right_inv x := by funext i; rfl

theorem grouping_relabel {S S' : Type v} {n : Nat} (T : Tensor (k:=k) (Fin n))
    (p : Fin n→S) (B : Finset S) (hp : ∀ i, p i∈B) (e : S→S') (he : Function.Injective e) :
    equivalent ↥B (grouped S n T p B hp)
      (pullback (siteEquiv e he B) (grouped S' n T (e ∘ p) (B.image e)
        (fun i => Finset.mem_image.mpr ⟨p i,hp i,rfl⟩))) := by
  let E := siteEquiv e he B
  let U := grouped S n T p B hp
  let V := grouped S' n T (e ∘ p) (B.image e) (fun i => Finset.mem_image.mpr ⟨p i,hp i,rfl⟩)
  let l (j : ↥B) : Fin (U.1 j) ≃ Fin ((pullback E V).1 j) :=
    (Fintype.equivFin (FiberCoord T p j.val)).symm.trans
      ((fiberEquiv T p e he j.val).trans (Fintype.equivFin _))
  apply SWDiagonal.reindex_equivalent U (pullback E V) l
  intro x
  change T.2 _ = T.2 _
  apply congrArg T.2
  funext i
  have hj : E ⟨p i,hp i⟩ = (⟨e (p i),Finset.mem_image.mpr ⟨p i,hp i,rfl⟩⟩ : ↥(B.image e)) := rfl
  have hcoord : ∀ j : ↥B,
      Fin.cast (congrArg V.1 (E.apply_symm_apply (E j))) (l (E.symm (E j)) (x (E.symm (E j)))) = l j (x j) := by
    intro j
    apply Fin.ext
    change (l (E.symm (E j)) (x (E.symm (E j)))).val = (l j (x j)).val
    exact congrArg (fun j => (l j (x j)).val) (E.symm_apply_apply j)
  have hcoordi := hcoord ⟨p i,hp i⟩
  change ((Fintype.equivFin (FiberCoord T (e∘p) ((E ⟨p i,hp i⟩)).val)).symm
      (Fin.cast _ (l (E.symm (E ⟨p i,hp i⟩)) (x (E.symm (E ⟨p i,hp i⟩)))))) ⟨i,rfl⟩ = _
  erw [hcoordi]
  change (Fintype.equivFin (FiberCoord T (e∘p) (e (p i)))).symm
    (Fintype.equivFin (FiberCoord T (e∘p) (e (p i))) (fiberEquiv T p e he (p i)
      ((Fintype.equivFin (FiberCoord T p (p i))).symm (x ⟨p i,hp i⟩)))) ⟨i,rfl⟩ =
    (Fintype.equivFin (FiberCoord T p (p i))).symm (x ⟨p i,hp i⟩) ⟨i,rfl⟩
  rw [Equiv.symm_apply_apply]
  rfl

theorem ambient_include_equiv {S : Type v} [Fintype S]
    (B C : Finset S) (hBC : B⊆C) (X : Tensor (k:=k) ↥B) :
    equivalent S (includeAmbient S C (includeSubset S B C hBC X))
      (includeAmbient S B X) := by
  let U := includeAmbient S C (includeSubset S B C hBC X)
  let V := includeAmbient S B X
  have hd : U.1 = V.1 := by
    funext j
    by_cases hb : j∈B
    · have hc := hBC hb
      simp [U,V,includeAmbient,includeSubset,adjoinTrivial,hb,hc]
    · by_cases hc : j∈C <;> simp [U,V,includeAmbient,includeSubset,adjoinTrivial,hb,hc]
  apply SWDiagonal.reindex_equivalent U V (fun j => finCongr (congrFun hd j))
  intro x
  change X.2 _ = X.2 _
  apply congrArg X.2
  funext i
  apply Fin.ext
  rfl

end SIMGrouping

namespace SIMWire
open SpectralWidthBase
open SIMBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem diag_univ (I : Type v) [Fintype I] [DecidableEq I] (r : Nat) :
    SIMBase.diagonal (k:=k) I r =
      SpectralWidthBase.diagonal (Finset.univ : Finset I) r := by
  classical
  unfold SIMBase.diagonal SpectralWidthBase.diagonal
  have he : (fun j : I => if j ∈ (Finset.univ : Finset I) then r else 1) = (fun _ => r) := by
    funext j
    simp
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

theorem diag_ne (I : Type v) (r : Nat) (hr : 0 < r) :
    (SIMBase.diagonal (k:=k) I r).2 ≠ 0 := by
  intro h
  have he := congrFun h (fun _ => ⟨0,hr⟩)
  simp [SIMBase.diagonal] at he

theorem diag_log (I : Type v) [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Quot (equivalent (k:=k) I) → NNReal) (hF : isSpectral I F)
    (r : Nat) (hr : 0 < r) :
    Real.log (F (tensorClass I (SIMBase.diagonal (k:=k) I r)) : Real) =
      Real.log (r : Real) / Real.log 2 *
      Real.log (F (tensorClass I (SIMBase.diagonal (k:=k) I 2)) : Real) := by
  classical
  rw [diag_univ,diag_univ]
  apply SWAnalytic.log_sandwich (fun r => F (tensorClass I (SpectralWidthBase.diagonal Finset.univ r)))
  · exact SWDiagonal.diag_F_one F hF _
  · intro a b ha hb
    exact SWDiagonal.diag_F_mono F hF _ Finset.univ_nonempty hb
  · intro a b ha hb
    exact SWDiagonal.diag_F_mul F hF _ _ _
  · exact hr

set_option maxHeartbeats 350000 in
theorem diagonal_value {S : Type v} (m : PseudoMetricSpace S)
    (H : SIMBase.Values (k:=k) S) (hS : isSpace S m H) (hz : zeroWidth S m H)
    (B : Finset S) (hB : B.Nonempty) (r : Nat) (hr : 0 < r) :
    H B (SIMBase.diagonal ↥B r) = SIMBase.width S H B * Real.log (r : Real) := by
  letI : PseudoMetricSpace S := m
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  by_cases hd : 0 < Metric.diam (↑B : Set S)
  · obtain ⟨hw,F,hF,hval⟩ := hS.2.1 B hd
    have h2 : H B (SIMBase.diagonal ↥B 2) =
        SIMBase.width S H B * Real.log 2 := by
      unfold SIMBase.width
      exact (div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:Real)<2)).ne').symm
    have he := hval (SIMBase.diagonal ↥B 2) (diag_ne _ 2 (by decide))
    have hf2 : Real.log (F (tensorClass ↥B (SIMBase.diagonal ↥B 2)) : Real) = Real.log 2 := by
      have hh : SIMBase.width S H B * Real.log (F (tensorClass ↥B (SIMBase.diagonal ↥B 2)) : Real) = SIMBase.width S H B * Real.log 2 := he.symm.trans h2
      exact (mul_left_cancel₀ hw.ne' hh)
    have hlog := diag_log (k:=k) ↥B F hF r hr
    rw [hval _ (diag_ne _ r hr), hlog, hf2,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:Real)<2)).ne']
  · have hd0 : Metric.diam (↑B : Set S) = 0 :=
      le_antisymm (le_of_not_gt hd) Metric.diam_nonneg
    rw [hz B hB hd0 _ (diag_ne _ r hr)]
    unfold SIMBase.width
    rw [hz B hB hd0 _ (diag_ne _ 2 (by decide)),zero_div,zero_mul]

theorem wire_value {S : Type v} (m : PseudoMetricSpace S) (H : SIMBase.Values (k:=k) S)
    (hS : isSpace S m H) (hz : zeroWidth S m H) (x y : S)
    (B : Finset S) (h : SIMBase.pair S x y ⊆ B) (r : Nat) (hr : 0 < r) :
    letI : PseudoMetricSpace S := m
    H B (includeSubset S (SIMBase.pair S x y) B h (SIMBase.diagonal _ r)) =
      dist x y * Real.log (r : Real) := by
  letI : PseudoMetricSpace S := m
  have hB : (SIMBase.pair S x y).Nonempty := ⟨x,by simp [SIMBase.pair]⟩
  rw [hS.1 _ _ h _ (diag_ne _ r hr), diagonal_value m H hS hz _ hB r hr, ← hS.2.2.1 x y]

theorem restriction_bound {S : Type v} (m : PseudoMetricSpace S) (H : SIMBase.Values (k:=k) S)
    (hS : isSpace S m H) (hz : zeroWidth S m H) (B : Finset S) (hB : B.Nonempty)
    (U W V : Tensor (k:=k) ↥B) (hU : U.2 ≠ 0) (hW : W.2 ≠ 0) (hV : V.2 ≠ 0)
    (ht : restricts ↥B (tensorProduct ↥B U W) V) :
    H B V ≤ H B U + H B W := by
  letI : PseudoMetricSpace S := m
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  by_cases hd : 0 < Metric.diam (↑B : Set S)
  · obtain ⟨hw,F,hF,hval⟩ := hS.2.1 B hd
    have pV := SWDiagonal.positive_nonzero F hF V hV
    have pU := SWDiagonal.positive_nonzero F hF U hU
    have pW := SWDiagonal.positive_nonzero F hF W hW
    have h1 := hF.2.2.2.2 _ _ ht
    rw [hF.2.2.2.1 U W] at h1
    have hh : (F (tensorClass ↥B V) : Real) ≤
        (F (tensorClass ↥B U) : Real) * (F (tensorClass ↥B W) : Real) := by exact_mod_cast h1
    have hvp : 0 < (F (tensorClass ↥B V) : Real) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one pV)
    have hup : 0 < (F (tensorClass ↥B U) : Real) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one pU)
    have hwp : 0 < (F (tensorClass ↥B W) : Real) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one pW)
    have hh' := Real.log_le_log hvp hh
    rw [Real.log_mul hup.ne' hwp.ne'] at hh'
    rw [hval V hV,hval U hU,hval W hW,← mul_add]
    exact mul_le_mul_of_nonneg_left hh' hw.le
  · have hd0 : Metric.diam (↑B : Set S) = 0 :=
      le_antisymm (le_of_not_gt hd) Metric.diam_nonneg
    rw [hz B hB hd0 V hV,hz B hB hd0 U hU,hz B hB hd0 W hW,zero_add]
end SIMWire
namespace SIMWire
open SpectralWidthBase SIMBase
universe u v
variable {k : Type u} [Field k]
local instance (I : Type v) : DecidableEq I := Classical.decEq I
theorem grouped_ne {S : Type v} (n : Nat) (T : Tensor (k:=k) (Fin n))
    (hT : T.2 ≠ 0) (p : Fin n → S) (B : Finset S) (hp : ∀ i, p i ∈ B) :
    (grouped S n T p B hp).2 ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  let a : ∀ j : ↥B, Fin ((grouped S n T p B hp).1 j) :=
    fun j => Fintype.equivFin ((i : {i : Fin n // p i = j.val}) → Fin (T.1 i.val))
      (fun i => x i.val)
  intro h
  have hh := congrFun h a
  change T.2 (fun i => _) = 0 at hh
  have he : (fun i => (Fintype.equivFin ((l : {l : Fin n // p l = p i}) → Fin (T.1 l.val))).symm
      (a ⟨p i,hp i⟩) ⟨i,rfl⟩) = x := by
    funext i
    simp [a]
  rw [he] at hh
  exact hx hh
end SIMWire

namespace SIMQuotient
open SpectralWidthBase
open scoped BigOperators
universe u v
variable {k : Type u} [Field k]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

def sectionOf (S : Type v) [PseudoMetricSpace S] : SeparationQuotient S → S :=
  fun q => Classical.choose (SeparationQuotient.surjective_mk q)

theorem section_mk (S : Type v) [PseudoMetricSpace S] (q : SeparationQuotient S) :
    SeparationQuotient.mk (sectionOf S q) = q :=
  Classical.choose_spec (SeparationQuotient.surjective_mk q)

theorem section_inj (S : Type v) [PseudoMetricSpace S] : Function.Injective (sectionOf S) := by
  intro x y h
  simpa only [section_mk] using congrArg SeparationQuotient.mk h

theorem section_dist (S : Type v) [PseudoMetricSpace S] (x y : SeparationQuotient S) :
    dist (sectionOf S x) (sectionOf S y) = dist x y := by
  rw [← SeparationQuotient.dist_mk, section_mk, section_mk]

theorem section_zero (S : Type v) [PseudoMetricSpace S] (x : S) :
    dist (sectionOf S (SeparationQuotient.mk x)) x = 0 := by
  rw [← SeparationQuotient.dist_mk, section_mk, dist_self]

theorem representative_independent {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S)
    (motion : ∀ (n : Nat) (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 →
      ∀ p q : Fin n → S, |SIMBase.placement S H n T p - SIMBase.placement S H n T q| ≤
      ∑ i, dist (p i) (q i) * Real.log (T.1 i : Real))
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (p q : Fin n → S)
    (he : ∀ i, SeparationQuotient.mk (p i) = SeparationQuotient.mk (q i)) :
    SIMBase.placement S H n T p = SIMBase.placement S H n T q := by
  have h := motion n T hT p q
  have hz (i : Fin n) : dist (p i) (q i) = 0 := by
    rw [← SeparationQuotient.dist_mk, he, dist_self]
  simp only [hz, zero_mul, Finset.sum_const_zero] at h
  have hh := abs_le.mp h
  linarith

def liftSet {S : Type v} [PseudoMetricSpace S] (B : Finset (SeparationQuotient S)) : Finset S :=
  B.map ⟨sectionOf S, section_inj S⟩

def liftEquiv {S : Type v} [PseudoMetricSpace S] (B : Finset (SeparationQuotient S)) :
    ↥B ≃ ↥(liftSet B) := by
  refine Equiv.ofBijective (fun i => ⟨sectionOf S i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩) ?_
  constructor
  · intro i j h
    exact Subtype.ext (section_inj S (congrArg Subtype.val h))
  · intro j
    obtain ⟨i, hi, hj⟩ := Finset.mem_map.mp j.property
    exact ⟨⟨i,hi⟩, Subtype.ext hj⟩

def reindex {I J : Type v} (e : I ≃ J) (X : Tensor (k:=k) I) : Tensor (k:=k) J :=
  ⟨fun j => X.1 (e.symm j), fun a => X.2 (fun i => Fin.cast (congrArg X.1 (e.symm_apply_apply i)) (a (e i)))⟩

theorem reindex_nonzero {I J : Type v} (e : I ≃ J) (X : Tensor (k:=k) I)
    (hX : X.2 ≠ 0) : (reindex e X).2 ≠ 0 := by
  intro hz
  apply hX
  funext a
  have h := congrFun hz (fun j => a (e.symm j))
  change X.2 (fun i => Fin.cast (congrArg X.1 (e.symm_apply_apply i)) (a (e.symm (e i)))) = 0 at h
  have he : (fun i => Fin.cast (congrArg X.1 (e.symm_apply_apply i)) (a (e.symm (e i)))) = a := by
    funext i
    apply Fin.ext
    simp only [Fin.val_cast]
    exact congrArg (fun j => (a j).val) (e.symm_apply_apply i)
  rw [he] at h
  exact h

def quotientValues {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S) :
    SIMBase.Values (k:=k) (SeparationQuotient S) :=
  fun B X => H (liftSet B) (reindex (liftEquiv B) X)

theorem sum_nonzero {I : Type v} [Fintype I] (X Y : Tensor (k:=k) I) (hX : X.2 ≠ 0) :
    (directSum I X Y).2 ≠ 0 := by
  intro hz
  apply hX
  funext x
  let a : ∀ i, Fin (X.1 i + Y.1 i) := fun i => Fin.castAdd (Y.1 i) (x i)
  have h := congrFun hz a
  have he : ∀ i, (a i).val < X.1 i := fun i => (x i).isLt
  change (if h : ∀ i, (a i).val < X.1 i then _ else _) = 0 at h
  rw [dif_pos he] at h
  exact h

theorem normalized_sums {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S)
    (hH : SIMBase.isSpace S inferInstance H) (hzero : SIMBase.zeroWidth S inferInstance H)
    (B : Finset S) (hB : B.Nonempty) (X Y : Tensor (k:=k) ↥B)
    (hX : X.2 ≠ 0) (hY : Y.2 ≠ 0) :
    let w := SIMBase.width S H B
    let sumValue := H B (directSum ↥B X Y)
    (w = 0 → sumValue = max (H B X) (H B Y)) ∧
    (0 < w → Real.exp (sumValue / w) = Real.exp (H B X / w) + Real.exp (H B Y / w)) := by
  dsimp only
  have hXY := sum_nonzero X Y hX
  have hn := Metric.diam_nonneg (s := (↑B : Set S))
  by_cases hp : 0 < Metric.diam (↑B : Set S)
  · obtain ⟨hw,F,hF,hval⟩ := hH.2.1 B hp
    constructor
    · intro h; linarith
    · intro _
      letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
      have exp_eval (Z : Tensor (k:=k) ↥B) (hZ : Z.2 ≠ 0) :
          Real.exp (H B Z / SIMBase.width S H B) = (F (tensorClass ↥B Z) : Real) := by
        rw [hval Z hZ, mul_div_cancel_left₀ _ hw.ne']
        apply Real.exp_log
        exact_mod_cast lt_of_lt_of_le zero_lt_one (SWDiagonal.positive_nonzero F hF Z hZ)
      rw [exp_eval _ hXY, exp_eval _ hX, exp_eval _ hY, hF.2.2.1]
      rfl
  · have hd : Metric.diam (↑B : Set S) = 0 := le_antisymm (le_of_not_gt hp) hn
    have a := hzero B hB hd X hX
    have b := hzero B hB hd Y hY
    have c := hzero B hB hd (directSum ↥B X Y) hXY
    have d : (SIMBase.diagonal (k:=k) ↥B 2).2 ≠ 0 := by
      intro he
      have h := congrFun he (fun _ => (0 : Fin 2))
      simp [SIMBase.diagonal] at h
      exact one_ne_zero (α := k) h
    have hw : SIMBase.width S H B = 0 := by simp [SIMBase.width, hzero B hB hd _ d]
    simp [a,b,c,hw]

end SIMQuotient

namespace SIMScaled
open SpectralWidthBase
open Classical
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem ambient_equiv (B : Finset J) (X : Tensor (k:=k) ↥B) :
    equivalent J (SIMBase.includeAmbient J B X) (embed B X) := by
  let U := SIMBase.includeAmbient J B X
  let V := embed B X
  have hd (j : J) : U.1 j = V.1 j := by
    by_cases h : j ∈ B <;> simp [U,V,SIMBase.includeAmbient,SIMBase.adjoinTrivial,embed,h]
  refine SWDiagonal.reindex_equivalent U V (fun j => finCongr (hd j)) ?_
  intro x
  change X.2 _ = X.2 _
  congr 1

theorem diag_equiv (B : Finset J) (r : ℕ) :
    equivalent J (embed B (SIMBase.diagonal ↥B r : Tensor (k:=k) ↥B)) (diagonal B r) := by
  let U := embed B (SIMBase.diagonal ↥B r : Tensor (k:=k) ↥B)
  let V := diagonal (k:=k) B r
  have hd (j : J) : U.1 j = V.1 j := by
    simp [U,V,embed,SIMBase.diagonal,diagonal]
  refine SWDiagonal.reindex_equivalent U V (fun j => finCongr (hd j)) ?_
  intro x
  unfold V U diagonal embed SIMBase.diagonal
  dsimp only
  have he : (∀ i j : ↥B, (finCongr (hd i.val) (x i.val)).val = (finCongr (hd j.val) (x j.val)).val) ↔
    (∀ i j : ↥B, Fin.cast (dite_eq_left i.property) (x i.val) =
       Fin.cast (dite_eq_left j.property) (x j.val)) := by
    constructor <;> intro h i j
    · apply Fin.ext
      exact h i j
    · exact congrArg Fin.val (h i j)
  by_cases h : ∀ i j : ↥B, (finCongr (hd i.val) (x i.val)).val = (finCongr (hd j.val) (x j.val)).val
  · exact (if_pos h).trans (if_pos (he.mp h)).symm
  · exact (if_neg h).trans (if_neg (fun hn => h (he.mpr hn))).symm

theorem subset_equiv (B C : Finset J) (hBC : B ⊆ C) (X : Tensor (k:=k) ↥B) :
    equivalent J (embed C (SIMBase.includeSubset J B C hBC X)) (embed B X) := by
  let U := embed C (SIMBase.includeSubset J B C hBC X)
  let V := embed B X
  have hd (j : J) : U.1 j = V.1 j := by
    by_cases h : j ∈ B
    · simp [U,V,embed,SIMBase.includeSubset,SIMBase.adjoinTrivial,h,hBC h]
    · by_cases hc : j ∈ C <;> simp [U,V,embed,SIMBase.includeSubset,SIMBase.adjoinTrivial,h,hc]
  refine SWDiagonal.reindex_equivalent U V (fun j => finCongr (hd j)) ?_
  intro x
  change X.2 _ = X.2 _
  congr 1

end SIMScaled
namespace SIMScaled
open SpectralWidthBase Classical
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem log_ambient (F : Quot (equivalent (k:=k) J) → NNReal) (B : Finset J) (X : Tensor (k:=k) ↥B) :
    Real.log (F (tensorClass J (SIMBase.includeAmbient J B X)) : ℝ) = logValue F (embed B X) := by
  unfold logValue
  exact congrArg (fun t => Real.log (F t : ℝ)) (Quot.sound (ambient_equiv B X))

theorem width_eq (F : Quot (equivalent (k:=k) J) → NNReal) (c : ℝ) (B : Finset J) :
    SIMBase.width J (fun B X => c * Real.log (F (tensorClass J (SIMBase.includeAmbient J B X)) : ℝ)) B =
       c * width F B := by
  unfold SIMBase.width width
  dsimp only
  rw [log_ambient]
  have h := congrArg (fun t => Real.log (F t : ℝ)) (Quot.sound (diag_equiv (k:=k) B 2))
  change logValue F _ = logValue F _ at h
  rw [h]
  ring

theorem metric_zero_width (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F)
    (m : PseudoMetricSpace J) (c : ℝ) (hc : 0 < c)
    (hd : letI := m; ∀ x y : J, dist x y = c * distance F x y)
    (B : Finset J) (hB : B.Nonempty) :
    letI := m
    (0 < Metric.diam (↑B : Set J) → 0 < width F B) ∧
      (Metric.diam (↑B : Set J) = 0 → width F B = 0) := by
  letI := m
  letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
  have hge : 1 ≤ F (tensorClass J (diagonal B 2)) := SWTree.diag_ge_one F hF B
  have hw : 0 ≤ width F B := SWAnalytic.width_nonneg _ hge
  constructor
  · intro hdiam
    have hbound : Metric.diam (↑B : Set J) ≤ c * width F B := by
      apply Metric.diam_le_of_forall_dist_le (mul_nonneg hc.le hw)
      intro x hx y hy
      rw [hd]
      apply mul_le_mul_of_nonneg_left _ hc.le
      unfold distance width logValue
      apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      apply Real.log_le_log
      · exact_mod_cast lt_of_lt_of_le zero_lt_one (SWTree.diag_ge_one F hF {x,y})
      · exact_mod_cast SWDiagonal.diag_F_subset F hF {x,y} B (by simp) (by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl; exact hx; exact hy) 2
    nlinarith
  · intro hdiam
    have hpair (x y : ↥B) : distance F x.val y.val = 0 := by
      have hh := Metric.dist_le_diam_of_mem B.finite_toSet.isBounded x.property y.property
      rw [hdiam, hd] at hh
      have hnon := dist_nonneg (x:=x.val) (y:=y.val)
      rw [hd] at hnon
      exact (mul_eq_zero.mp (le_antisymm hh hnon)).resolve_left hc.ne'
    obtain ⟨T,_,hT⟩ := (SimpleGraph.connected_top (V:=↥B)).exists_isTree_le
    have hb := SWTree.connected_width F hF B T hT.connected
    have hsum : Finset.sum (@SimpleGraph.edgeFinset _ T (Fintype.ofFinite _))
          (Sym2.lift ⟨fun x y => distance F x.val y.val,
            fun x y => congrArg (width F) (Finset.insert_comm x.val y.val ∅)⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      induction e using Sym2.ind with
      | mk x y => exact hpair x y
    rw [hsum] at hb
    exact le_antisymm hb hw
end SIMScaled
namespace SIMScaled
open SpectralWidthBase Classical
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem finish (hJ : 2 ≤ Fintype.card J) (F : Quot (equivalent (k:=k) J) → NNReal)
    (hF : isSpectral J F) (c : ℝ) (hc : 0 < c) :
    let L : SIMBase.Values (k:=k) J := fun B X => Real.log (F (tensorClass J (SIMBase.includeAmbient J B X)) : ℝ)
    let H : SIMBase.Values (k:=k) J := fun B X => c * L B X
    (∀ B : Finset J, B.Nonempty → SIMBase.width J H B = c * SIMBase.width J L B) ∧
      ∃ m : PseudoMetricSpace J, letI := m
        (∀ x y : J, dist x y = c * SIMBase.width J L (SIMBase.pair J x y)) ∧
        SIMBase.isSpace J m H ∧ SIMBase.zeroWidth J m H := by
  dsimp only
  have hl (B : Finset J) : SIMBase.width J (fun B X => Real.log (F (tensorClass J (SIMBase.includeAmbient J B X)) : ℝ)) B = width F B := by
    simpa only [one_mul] using width_eq F 1 B
  refine ⟨fun B _ => by rw [width_eq, hl], ?_⟩
  obtain ⟨hvals,m₀,hd₀,_⟩ := SWEndpoint.finish hJ F hF
  let m : PseudoMetricSpace J := {
    dist := fun x y => c * @dist J m₀.toDist x y
    dist_self := by intro x; letI := m₀; simp
    dist_comm := by intro x y; letI := m₀; rw [dist_comm x y]
    dist_triangle := by
      intro x y z
      letI := m₀
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le }
  letI := m
  have hd (x y : J) : dist x y = c * distance F x y := by
    change c * @dist J m₀.toDist x y = _
    rw [hd₀]
  have hz (B : Finset J) (hB : B.Nonempty) (hdiam : Metric.diam (↑B : Set J) = 0)
      (X : Tensor (k:=k) ↥B) (hX : X.2 ≠ 0) :
      c * Real.log (F (tensorClass J (SIMBase.includeAmbient J B X)) : ℝ) = 0 := by
    letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
    have hw := (metric_zero_width F hF m c hc hd B hB).2 hdiam
    rw [log_ambient, (hvals B hB).2.1 hw X (fun h => hX ((SWDiagonal.zero_iff X).1 h)), mul_zero]
  refine ⟨m, fun x y => by rw [hl]; exact hd x y, ?_, ?_⟩
  · unfold SIMBase.isSpace
    refine ⟨?_,?_,?_,?_⟩
    · intro B C hBC X hX
      dsimp only
      rw [log_ambient, log_ambient]
      exact congrArg (fun t => c * Real.log (F t : ℝ)) (Quot.sound (subset_equiv B C hBC X))
    · intro B hdiam
      have hB : B.Nonempty := by
        by_contra! hn
        rw [hn] at hdiam
        simpa using hdiam
      letI : Nonempty ↥B := ⟨⟨hB.choose,hB.choose_spec⟩⟩
      have hw := (metric_zero_width F hF m c hc hd B hB).1 hdiam
      rw [width_eq]
      refine ⟨mul_pos hc hw, ?_⟩
      obtain ⟨G,hG,he⟩ := (hvals B hB).2.2 hw.ne'
      refine ⟨G,hG,?_⟩
      intro X hX
      dsimp only
      rw [log_ambient, he X (fun h => hX ((SWDiagonal.zero_iff X).1 h)), Real.log_exp]
      field_simp
    · intro x y
      rw [width_eq]
      exact hd x y
    · intro x X hX
      exact hz {x} (by simp) (by simp) X hX
  · exact hz
end SIMScaled

namespace SIMTransferA
open SpectralWidthBase SIMBase SIMGrouping Classical
universe u v
variable {k : Type u} [Field k] {S : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I
variable {n : Nat} (T : Tensor (k:=k) (Fin n)) (p q : Fin n → S)
variable (B : Finset S) (hp : ∀ j, p j∈B) (hq : ∀ j, q j∈B)
variable (i : Fin n) (hpair : pair S (p i) (q i) ⊆ B)
abbrev P := grouped S n T p B hp
abbrev Q := grouped S n T q B hq
abbrev W := includeSubset S (pair S (p i) (q i)) B hpair (diagonal _ (T.1 i) : Tensor (k:=k) _)
abbrev U := tensorProduct ↥B (P T p B hp) (W T p q B i hpair)

def decode {p : Fin n → S} {B : Finset S} (hp : ∀ j,p j∈B)
    (x : ∀ b : ↥B, Fin ((P T p B hp).1 b)) (j : Fin n) : Fin (T.1 j) :=
  (Fintype.equivFin (FiberCoord T p (p j))).symm (x ⟨p j,hp j⟩) ⟨j,rfl⟩
def encode {p : Fin n → S} {B : Finset S} (hp : ∀ j,p j∈B)
    (x : ∀ j : Fin n, Fin (T.1 j)) (b : ↥B) : Fin ((P T p B hp).1 b) :=
  Fintype.equivFin (FiberCoord T p b.val) (fun j => x j.val)
theorem decode_encode {p : Fin n → S} {B : Finset S} (hp : ∀ j,p j∈B)
    (x : ∀ j : Fin n, Fin (T.1 j)) : decode T hp (encode T hp x) = x := by
  funext j
  simp [decode,encode]
theorem encode_decode {p : Fin n → S} {B : Finset S} (hp : ∀ j,p j∈B)
    (x : ∀ b : ↥B, Fin ((P T p B hp).1 b)) : encode T hp (decode T hp x) = x := by
  funext b
  apply (Fintype.equivFin (FiberCoord T p b.val)).symm.injective
  simp only [encode,Equiv.symm_apply_apply]
  funext j
  obtain ⟨j,hj⟩ := j
  have hb : b = ⟨p j,hp j⟩ := Subtype.ext hj.symm
  subst b
  rfl

theorem wdim (b : ↥B) (hb : b.val ∈ pair S (p i) (q i)) :
    (W T p q B i hpair).1 b = T.1 i := by
  simp [W,includeSubset,adjoinTrivial,hb,SIMBase.diagonal]
theorem wdim_out (b : ↥B) (hb : b.val ∉ pair S (p i) (q i)) :
    (W T p q B i hpair).1 b = 1 := by
  simp [W,includeSubset,adjoinTrivial,hb]
def wireRead (b : ↥B) (hb : b.val∈pair S (p i) (q i))
    (x : Fin ((W T p q B i hpair).1 b)) : Fin (T.1 i) :=
  Fin.cast (wdim T p q B i hpair b hb) x

def wireEncode (z : Fin (T.1 i)) (b : ↥B) :
    Fin ((W T p q B i hpair).1 b) :=
  if hb : b.val∈pair S (p i) (q i) then
    Fin.cast (wdim T p q B i hpair b hb).symm z
  else Fin.cast (wdim_out T p q B i hpair b hb).symm 0

theorem wire_read_encode (z : Fin (T.1 i)) (b : ↥B)
    (hb : b.val ∈ pair S (p i) (q i)) :
    wireRead T p q B i hpair b hb (wireEncode T p q B i hpair z b) = z := by
  simp [wireRead,wireEncode,hb]

theorem wire_formula (w : ∀ b : ↥B, Fin ((W T p q B i hpair).1 b)) :
    (W T p q B i hpair).2 w =
      if ∀ a b : ↥(pair S (p i) (q i)),
        wireRead T p q B i hpair ⟨a.val,hpair a.property⟩ a.property (w ⟨a.val,hpair a.property⟩) =
        wireRead T p q B i hpair ⟨b.val,hpair b.property⟩ b.property (w ⟨b.val,hpair b.property⟩)
      then 1 else 0 := by
  unfold W includeSubset adjoinTrivial SIMBase.diagonal
  simp only
  congr 1

theorem wire_encode_value (z : Fin (T.1 i)) :
    (W T p q B i hpair).2 (wireEncode T p q B i hpair z) = 1 := by
  rw [wire_formula]
  apply if_pos
  intro a b
  rw [wire_read_encode,wire_read_encode]

def localRead {p : Fin n → S} {B : Finset S} (hp : ∀ j,p j∈B)
    (b : ↥B) (x : Fin ((P T p B hp).1 b)) (j : Fin n) (hj : p j=b.val) :
    Fin (T.1 j) :=
  (Fintype.equivFin (FiberCoord T p b.val)).symm x ⟨j,hj⟩

theorem localRead_eq {p : Fin n → S} {B : Finset S} (hp : ∀ j,p j∈B)
    (b : ↥B) (x : ∀ a : ↥B, Fin ((P T p B hp).1 a)) (j : Fin n)
    (hj : p j=b.val) :
    localRead T hp b (x b) j hj = decode T hp x j := by
  have hb : b = ⟨p j,hp j⟩ := Subtype.ext hj.symm
  subst b
  rfl

def ok (b : ↥B) (y : Fin ((Q T q B hq).1 b))
    (x : Fin ((U T p q B hp i hpair).1 b)) : Prop :=
  let px := (finProdFinEquiv.symm x).1
  let wx := (finProdFinEquiv.symm x).2
  (∀ j : Fin n, j ≠ i → ∀ hj : p j = b.val, ∀ hj' : q j = b.val,
      localRead T hp b px j hj = localRead T hq b y j hj') ∧
  (∀ hj : p i = b.val, ∀ hb : b.val∈pair S (p i) (q i),
      localRead T hp b px i hj = wireRead T p q B i hpair b hb wx) ∧
  (∀ hj : q i = b.val, ∀ hb : b.val∈pair S (p i) (q i),
      localRead T hq b y i hj = wireRead T p q B i hpair b hb wx)

def map (b : ↥B) : Matrix (Fin ((Q T q B hq).1 b)) (Fin ((U T p q B hp i hpair).1 b)) k :=
  fun y x => if ok T p q B hp hq i hpair b y x then 1 else 0

def witness (y : ∀ b : ↥B, Fin ((Q T q B hq).1 b))
    (b : ↥B) : Fin ((U T p q B hp i hpair).1 b) :=
  finProdFinEquiv (encode T hp (decode T hq y) b,
    wireEncode T p q B i hpair (decode T hq y i) b)

theorem witness_ok (y : ∀ b : ↥B, Fin ((Q T q B hq).1 b)) (b : ↥B) :
    ok T p q B hp hq i hpair b (y b) (witness T p q B hp hq i hpair y b) := by
  unfold ok witness
  simp only [Equiv.symm_apply_apply]
  refine ⟨?_,?_,?_⟩
  · intro j hj hjp hjq
    rw [localRead_eq,localRead_eq,decode_encode]
  · intro hj hb
    rw [localRead_eq,decode_encode,wire_read_encode]
  · intro hj hb
    rw [localRead_eq,wire_read_encode]

theorem witness_value (y : ∀ b : ↥B, Fin ((Q T q B hq).1 b)) :
    (U T p q B hp i hpair).2 (witness T p q B hp hq i hpair y) = (Q T q B hq).2 y := by
  change T.2 (decode T hp (fun b => (finProdFinEquiv.symm
    (witness T p q B hp hq i hpair y b)).1)) *
    (W T p q B i hpair).2 (fun b => (finProdFinEquiv.symm
      (witness T p q B hp hq i hpair y b)).2) = T.2 (decode T hq y)
  simp only [witness,Equiv.symm_apply_apply]
  rw [decode_encode,wire_encode_value,mul_one]

theorem unique_wire (y : ∀ b : ↥B, Fin ((Q T q B hq).1 b))
    (x : ∀ b : ↥B, Fin ((U T p q B hp i hpair).1 b))
    (h : ∀ b, ok T p q B hp hq i hpair b (y b) (x b))
    (hw : (W T p q B i hpair).2 (fun b => (finProdFinEquiv.symm (x b)).2) ≠ 0)
    (hm : ∀ j : Fin n, j ≠ i → p j=q j) :
    x = witness T p q B hp hq i hpair y := by
  let a : ∀ b : ↥B, Fin ((P T p B hp).1 b) := fun b => (finProdFinEquiv.symm (x b)).1
  let w : ∀ b : ↥B, Fin ((W T p q B i hpair).1 b) := fun b => (finProdFinEquiv.symm (x b)).2
  have hpM : p i ∈ pair S (p i) (q i) := by simp [pair]
  have hqM : q i ∈ pair S (p i) (q i) := by simp [pair]
  have hwEq : ∀ s t : ↥(pair S (p i) (q i)),
      wireRead T p q B i hpair ⟨s.val,hpair s.property⟩ s.property (w ⟨s.val,hpair s.property⟩) =
      wireRead T p q B i hpair ⟨t.val,hpair t.property⟩ t.property (w ⟨t.val,hpair t.property⟩) := by
    by_contra hn
    apply hw
    rw [wire_formula,if_neg hn]
  have targetWire : wireRead T p q B i hpair ⟨q i,hq i⟩ hqM (w ⟨q i,hq i⟩) = decode T hq y i := by
    have hq' := (h ⟨q i,hq i⟩).2.2 rfl hqM
    rw [localRead_eq] at hq'
    exact hq'.symm
  have sourceWire : wireRead T p q B i hpair ⟨p i,hp i⟩ hpM (w ⟨p i,hp i⟩) = decode T hq y i :=
    (hwEq ⟨p i,hpM⟩ ⟨q i,hqM⟩).trans targetWire
  have ha : decode T hp a = decode T hq y := by
    funext j
    by_cases hji : j=i
    · subst j
      have hz := (h ⟨p i,hp i⟩).2.1 rfl hpM
      change decode T hp a i = wireRead T p q B i hpair ⟨p i,hp i⟩ hpM (w ⟨p i,hp i⟩) at hz
      exact hz.trans sourceWire
    · have hz := (h ⟨p j,hp j⟩).1 j hji rfl (hm j hji).symm
      change localRead T hp ⟨p j,hp j⟩ (a ⟨p j,hp j⟩) j rfl =
        localRead T hq ⟨p j,hp j⟩ (y ⟨p j,hp j⟩) j (hm j hji).symm at hz
      rw [localRead_eq,localRead_eq] at hz
      exact hz
  have ha' : a = encode T hp (decode T hq y) := by
    rw [← ha, encode_decode]
  have hw' : w = wireEncode T p q B i hpair (decode T hq y i) := by
    funext b
    by_cases hb : b.val∈pair S (p i) (q i)
    · apply Fin.ext
      have hr := (hwEq ⟨b.val,hb⟩ ⟨q i,hqM⟩).trans targetWire
      have hval := congrArg Fin.val hr
      change (w b).val = _ at hval
      simpa [wireEncode,hb] using hval
    · apply (finCongr (wdim_out T p q B i hpair b hb)).injective
      apply Subsingleton.elim
  funext b
  apply finProdFinEquiv.symm.injective
  rw [witness,Equiv.symm_apply_apply]
  exact Prod.ext (congrFun ha' b) (congrFun hw' b)

theorem transfer (hm : ∀ j : Fin n, j ≠ i → p j=q j) :
    restricts ↥B (U T p q B hp i hpair) (Q T q B hq) := by
  classical
  refine ⟨map T p q B hp hq i hpair, ?_⟩
  intro y
  have hprod : ∏ b : ↥B, map T p q B hp hq i hpair b (y b)
      (witness T p q B hp hq i hpair y b) = 1 := by
    apply Finset.prod_eq_one
    intro b _
    simp [map,witness_ok]
  rw [Finset.sum_eq_single (witness T p q B hp hq i hpair y)]
  · rw [hprod,mul_one,witness_value]
  · intro x _ hx
    by_cases hg : ∀ b, ok T p q B hp hq i hpair b (y b) (x b)
    · have hw : (W T p q B i hpair).2 (fun b => (finProdFinEquiv.symm (x b)).2) = 0 := by
        by_contra hn
        exact hx (unique_wire T p q B hp hq i hpair y x hg hn hm)
      change (P T p B hp).2 _ * (W T p q B i hpair).2 _ * _ = 0
      rw [hw,mul_zero,zero_mul]
    · push_neg at hg
      obtain ⟨b,hb⟩ := hg
      have hz : map T p q B hp hq i hpair b (y b) (x b) = 0 := by simp [map,hb]
      rw [Finset.prod_eq_zero (Finset.mem_univ b) hz,mul_zero]
  · simp

end SIMTransferA

namespace SIMQuotientSpace
open SpectralWidthBase SIMQuotient
open scoped BigOperators
universe u v
variable {k : Type u} [Field k]

def coord {I J : Type v} (e : I ≃ J) (d : I → Nat) :
    (∀ i, Fin (d i)) ≃ (∀ j, Fin (d (e.symm j))) :=
  { toFun := fun x j => x (e.symm j)
    invFun := fun y i => Fin.cast (congrArg d (e.symm_apply_apply i)) (y (e i))
    left_inv := by
      intro x
      funext i
      apply Fin.ext
      exact congrArg (fun j => (x j).val) (e.symm_apply_apply i)
    right_inv := by
      intro y
      funext j
      apply Fin.ext
      exact congrArg (fun j => (y j).val) (e.apply_symm_apply j) }

theorem reindex_eval {I J : Type v} (e : I ≃ J) (X : Tensor (k:=k) I)
    (x : ∀ i, Fin (X.1 i)) : (reindex e X).2 (coord e X.1 x) = X.2 x :=
  congrArg X.2 ((coord e X.1).left_inv x)

theorem restrict_transport {I J : Type v} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (U V : Tensor (k:=k) I) (h : restricts I U V) :
    restricts J (reindex e U) (reindex e V) := by
  obtain ⟨maps,hm⟩ := h
  refine ⟨fun j => maps (e.symm j), ?_⟩
  intro y
  obtain ⟨a,rfl⟩ := (coord e V.1).surjective y
  rw [reindex_eval, hm a]
  apply Fintype.sum_equiv (coord e U.1)
  intro x
  rw [reindex_eval]
  congr 1
  apply Fintype.prod_equiv e
  intro i
  change maps i (a i) (x i) =
    maps (e.symm (e i)) (a (e.symm (e i))) (x (e.symm (e i)))
  rw [e.symm_apply_apply]

def spectralPull {I J : Type v} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (F : Quot (equivalent (k:=k) J) → NNReal) :
    Quot (equivalent (k:=k) I) → NNReal :=
  Quot.lift (fun X => F (tensorClass J (reindex e X))) (by
    intro U V h
    exact congrArg F (Quot.sound ⟨restrict_transport e U V h.1, restrict_transport e V U h.2⟩))

theorem reindex_zero {I J : Type v} (e : I ≃ J) :
    reindex e (zero (k:=k) I) = zero J := rfl

theorem reindex_one {I J : Type v} (e : I ≃ J) :
    reindex e (one (k:=k) I) = one J := rfl

theorem reindex_diagonal {I J : Type v} (e : I ≃ J) (r : Nat) :
    reindex e (SIMBase.diagonal (k:=k) I r) = SIMBase.diagonal J r := by
  classical
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext y
    change (if ∀ i j, y (e i) = y (e j) then (1 : k) else 0) = _
    change _ = (if ∀ i j, y i = y j then (1 : k) else 0)
    have h : (∀ i j, y (e i) = y (e j)) ↔ ∀ i j, y i = y j := by
      constructor
      · intro h i j
        obtain ⟨i,rfl⟩ := e.surjective i
        obtain ⟨j,rfl⟩ := e.surjective j
        exact h i j
      · intro h i j; exact h _ _
    simp only [h]

theorem lift_diam {S : Type v} [PseudoMetricSpace S] (B : Finset (SeparationQuotient S)) :
    Metric.diam (↑(liftSet B) : Set S) = Metric.diam (↑B : Set (SeparationQuotient S)) := by
  have he : Isometry (sectionOf S) := Isometry.of_dist_eq (section_dist S)
  rw [show (↑(liftSet B) : Set S) = sectionOf S '' (↑B : Set (SeparationQuotient S)) by
    ext x
    simp [liftSet, Finset.mem_map]]
  exact he.diam_image _

theorem lift_width {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S)
    (B : Finset (SeparationQuotient S)) :
    SIMBase.width _ (quotientValues H) B = SIMBase.width _ H (liftSet B) := by
  unfold SIMBase.width quotientValues
  rw [reindex_diagonal]

theorem lift_nonempty {S : Type v} [PseudoMetricSpace S] {B : Finset (SeparationQuotient S)}
    (hB : B.Nonempty) : (liftSet B).Nonempty := by
  obtain ⟨i,hi⟩ := hB
  exact ⟨sectionOf S i, Finset.mem_map.mpr ⟨i,hi,rfl⟩⟩

theorem quotient_zeroWidth {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S)
    (hz : SIMBase.zeroWidth S inferInstance H) :
    SIMBase.zeroWidth _ inferInstance (quotientValues H) := by
  intro B hB hd X hX
  exact hz (liftSet B) (lift_nonempty hB) ((lift_diam B).trans hd) _ (reindex_nonzero _ X hX)

theorem reindex_sum {I J : Type v} [Fintype I] [Fintype J] (e : I ≃ J)
    (U V : Tensor (k:=k) I) :
    reindex e (directSum I U V) = directSum J (reindex e U) (reindex e V) := by
  classical
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext y
    obtain ⟨x,rfl⟩ := (coord e (directSum I U V).1).surjective y
    rw [reindex_eval]
    change (∀ i, Fin (U.1 i + V.1 i)) at x
    have h₁ : (∀ i, (x i).val < U.1 i) ↔
        (∀ j, (x (e.symm j)).val < U.1 (e.symm j)) := by
          constructor
          · intro h j; exact h (e.symm j)
          · intro h i
            have he := congrArg (fun j => (x j).val) (e.symm_apply_apply i)
            have hh := h (e i)
            rw [he, e.symm_apply_apply] at hh
            exact hh
    have h₂ : (∀ i, U.1 i ≤ (x i).val) ↔
        (∀ j, U.1 (e.symm j) ≤ (x (e.symm j)).val) := by
          constructor
          · intro h j; exact h (e.symm j)
          · intro h i
            have he := congrArg (fun j => (x j).val) (e.symm_apply_apply i)
            have hh := h (e i)
            rw [he, e.symm_apply_apply] at hh
            exact hh
    by_cases hl : ∀ i, (x i).val < U.1 i
    · have hr := h₁.mp hl
      change (if h : ∀ i, (x i).val < U.1 i then _ else _) =
        (if h : ∀ j, (x (e.symm j)).val < U.1 (e.symm j) then _ else _)
      rw [dif_pos hl, dif_pos hr]
      apply congrArg U.2
      funext i
      apply Fin.ext
      exact congrArg (fun j => (x j).val) (e.symm_apply_apply i).symm
    · have hr := fun h => hl (h₁.mpr h)
      change (if h : ∀ i, (x i).val < U.1 i then _ else _) =
        (if h : ∀ j, (x (e.symm j)).val < U.1 (e.symm j) then _ else _)
      rw [dif_neg hl, dif_neg hr]
      change _ = (if h : ∀ j, U.1 (e.symm j) ≤ (x (e.symm j)).val then
        V.2 (fun i => Fin.cast (congrArg V.1 (e.symm_apply_apply i))
          (Fin.subNat (U.1 (e.symm (e i)))
            (Fin.cast (Nat.add_comm _ _) (x (e.symm (e i)))) (h (e i)))) else 0)
      by_cases hl₂ : ∀ i, U.1 i ≤ (x i).val
      · with_unfolding_all rw [dif_pos hl₂, dif_pos (h₂.mp hl₂)]
        apply congrArg V.2
        funext i
        apply Fin.ext
        change (x i).val - U.1 i = (x (e.symm (e i))).val - U.1 (e.symm (e i))
        have he := congrArg (fun j => (x j).val) (e.symm_apply_apply i)
        rw [he, e.symm_apply_apply]
      · with_unfolding_all rw [dif_neg hl₂, dif_neg (fun h => hl₂ (h₂.mpr h))]


theorem reindex_prod {I J : Type v} (e : I ≃ J) (U V : Tensor (k:=k) I) :
    reindex e (tensorProduct I U V) = tensorProduct J (reindex e U) (reindex e V) := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext y
    obtain ⟨x,rfl⟩ := (coord e (tensorProduct I U V).1).surjective y
    rw [reindex_eval]
    dsimp only [tensorProduct, reindex, coord, Equiv.coe_fn_mk]
    congr 1
    · apply congrArg U.2
      funext i
      apply Fin.ext
      exact congrArg (fun j => (finProdFinEquiv.symm (x j)).1.val) (e.symm_apply_apply i).symm
    · apply congrArg V.2
      funext i
      apply Fin.ext
      exact congrArg (fun j => (finProdFinEquiv.symm (x j)).2.val) (e.symm_apply_apply i).symm

theorem spectralPull_spectral {I J : Type v} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (F : Quot (equivalent (k:=k) J) → NNReal) (hF : isSpectral J F) :
    isSpectral I (spectralPull e F) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact hF.1
  · exact hF.2.1
  · intro U V
    change F (tensorClass J (reindex e (directSum I U V))) = _
    rw [reindex_sum]
    exact hF.2.2.1 _ _
  · intro U V
    change F (tensorClass J (reindex e (tensorProduct I U V))) = _
    rw [reindex_prod]
    exact hF.2.2.2.1 _ _
  · intro U V h
    exact hF.2.2.2.2 _ _ (restrict_transport e U V h)

local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem quotient_positive {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S)
    (hH : SIMBase.isSpace S inferInstance H) (B : Finset (SeparationQuotient S))
    (hp : 0 < Metric.diam (↑B : Set (SeparationQuotient S))) :
    0 < SIMBase.width _ (quotientValues H) B ∧
      ∃ F : Quot (equivalent (k:=k) ↥B) → NNReal, isSpectral ↥B F ∧
      ∀ X : Tensor (k:=k) ↥B, X.2 ≠ 0 → quotientValues H B X =
        SIMBase.width _ (quotientValues H) B * Real.log (F (tensorClass ↥B X) : Real) := by
  have hd : 0 < Metric.diam (↑(liftSet B) : Set S) := by rw [lift_diam]; exact hp
  obtain ⟨hw,F,hF,hval⟩ := hH.2.1 (liftSet B) hd
  constructor
  · rw [lift_width]; exact hw
  · refine ⟨@spectralPull k _ _ _ _ _ _ _ (liftEquiv B) F, ?_, ?_⟩
    · exact @spectralPull_spectral k _ _ _ _ _ _ _ (liftEquiv B) F hF
    · intro X hX
      rw [lift_width]
      change H (liftSet B) (reindex (liftEquiv B) X) = _
      exact hval _ (reindex_nonzero _ X hX)

theorem quotient_pair {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S)
    (hH : SIMBase.isSpace S inferInstance H) (x y : SeparationQuotient S) :
    dist x y = SIMBase.width _ (quotientValues H) (SIMBase.pair _ x y) := by
  rw [lift_width, ← section_dist S]
  have h : liftSet (SIMBase.pair _ x y) = SIMBase.pair _ (sectionOf S x) (sectionOf S y) := by
    simp [liftSet, SIMBase.pair]
  rw [h]
  exact hH.2.2.1 _ _

theorem quotient_singleton {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S)
    (hz : SIMBase.zeroWidth S inferInstance H) (x : SeparationQuotient S)
    (X : Tensor (k:=k) ↥({x} : Finset (SeparationQuotient S))) (hX : X.2 ≠ 0) :
    quotientValues H {x} X = 0 := by
  apply quotient_zeroWidth H hz _ (Finset.singleton_nonempty x) _ X hX
  simp


theorem lift_subset {S : Type v} [PseudoMetricSpace S] {B C : Finset (SeparationQuotient S)}
    (h : B ⊆ C) : liftSet B ⊆ liftSet C := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_map.mpr ⟨j,h hj,rfl⟩

theorem lift_mem {S : Type v} [PseudoMetricSpace S] (B : Finset (SeparationQuotient S))
    (q : SeparationQuotient S) : sectionOf S q ∈ liftSet B ↔ q ∈ B := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
    have : j = q := section_inj S he
    simpa only [this] using hj
  · intro h
    exact Finset.mem_map.mpr ⟨q,h,rfl⟩

theorem tensor_ext {I : Type v} (U V : Tensor (k:=k) I) (hd : ∀ i, U.1 i = V.1 i)
    (hv : ∀ a, U.2 a = V.2 (fun i => Fin.cast (hd i) (a i))) : U = V := by
  obtain ⟨d,u⟩ := U
  obtain ⟨e,v⟩ := V
  have h : d = e := funext hd
  subst e
  have hfun : u = v := by
    funext a
    exact hv a
  subst v
  rfl

theorem liftEquiv_val {S : Type v} [PseudoMetricSpace S] (B : Finset (SeparationQuotient S))
    (q : ↥B) : (liftEquiv B q).val = sectionOf S q := rfl

theorem include_dim {S : Type v} [PseudoMetricSpace S] (B C : Finset (SeparationQuotient S))
    (h : B ⊆ C) (X : Tensor (k:=k) ↥B) (j : ↥(liftSet C)) :
    (reindex (liftEquiv C) (SIMBase.includeSubset _ B C h X)).1 j =
    (SIMBase.includeSubset _ (liftSet B) (liftSet C) (lift_subset h) (reindex (liftEquiv B) X)).1 j := by
  obtain ⟨q,rfl⟩ := (liftEquiv C).surjective j
  have hq : (liftEquiv C q).val ∈ liftSet B ↔ q.val ∈ B := lift_mem B q
  change (SIMBase.includeSubset _ B C h X).1 ((liftEquiv C).symm (liftEquiv C q)) = _
  rw [Equiv.symm_apply_apply]
  unfold SIMBase.includeSubset SIMBase.adjoinTrivial
  dsimp only
  by_cases hb : q.val ∈ B
  · rw [dif_pos hb, dif_pos (hq.mpr hb)]
    change X.1 ⟨q.val,hb⟩ = X.1 ((liftEquiv B).symm ⟨(liftEquiv C q).val,hq.mpr hb⟩)
    have he : (⟨(liftEquiv C q).val,hq.mpr hb⟩ : ↥(liftSet B)) = liftEquiv B ⟨q.val,hb⟩ := Subtype.ext rfl
    rw [he, Equiv.symm_apply_apply]
  · rw [dif_neg hb, dif_neg (fun h' => hb (hq.mp h'))]
    rfl

theorem include_transport {S : Type v} [PseudoMetricSpace S] (B C : Finset (SeparationQuotient S))
    (h : B ⊆ C) (X : Tensor (k:=k) ↥B) :
    reindex (liftEquiv C) (SIMBase.includeSubset _ B C h X) =
    SIMBase.includeSubset _ (liftSet B) (liftSet C) (lift_subset h) (reindex (liftEquiv B) X) := by
  apply tensor_ext _ _ (include_dim B C h X)
  intro a
  unfold reindex SIMBase.includeSubset SIMBase.adjoinTrivial
  dsimp only
  apply congrArg X.2
  funext i
  apply Fin.ext
  have he : liftEquiv C (⟨i.val,h i.property⟩ : ↥C) =
      (⟨(liftEquiv B i).val, lift_subset h (liftEquiv B i).property⟩ : ↥(liftSet C)) :=
    Subtype.ext rfl
  exact congrArg (fun j => (a j).val) he

theorem quotient_isSpace {S : Type v} [PseudoMetricSpace S] (H : SIMBase.Values (k:=k) S)
    (hH : SIMBase.isSpace S inferInstance H) (hz : SIMBase.zeroWidth S inferInstance H) :
    SIMBase.isSpace _ inferInstance (quotientValues H) := by
  refine ⟨?_,?_,quotient_pair H hH,quotient_singleton H hz⟩
  · intro B C h X hX
    unfold quotientValues
    rw [include_transport B C h X]
    exact hH.1 _ _ (lift_subset h) _ (reindex_nonzero _ X hX)
  · exact quotient_positive H hH

end SIMQuotientSpace


namespace SIMQuotientPlacement
open SpectralWidthBase SIMBase SIMGrouping SIMQuotient Classical
open scoped BigOperators
universe u v
variable {k : Type u} [Field k]
local instance (I : Type v) : DecidableEq I := Classical.decEq I
variable {S : Type v} [PseudoMetricSpace S]
abbrev Q := SeparationQuotient S

theorem lift_image {n : ℕ} (p : Fin n → Q (S:=S)) :
    liftSet (Finset.image p Finset.univ) = Finset.image (sectionOf S ∘ p) Finset.univ := by
  ext s
  simp only [liftSet, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨x,⟨i,rfl⟩, h⟩
    exact ⟨i,h⟩
  · rintro ⟨i,hi⟩
    exact ⟨p i,⟨i,rfl⟩,hi⟩

theorem lift_val (B : Finset (Q (S:=S))) (j : ↥B) :
    (liftEquiv B j).val = sectionOf S j.val := rfl

theorem grouped_reindex {n : ℕ} (T : Tensor (k:=k) (Fin n)) (p : Fin n → Q (S:=S))
    (B : Finset (Q (S:=S))) (hp : ∀ i, p i ∈ B) :
    equivalent ↥(liftSet B) (reindex (liftEquiv B) (grouped _ n T p B hp))
      (grouped S n T (sectionOf S ∘ p) (liftSet B)
        (fun i => Finset.mem_map.mpr ⟨p i,hp i,rfl⟩)) := by
  let E := liftEquiv B
  let U := grouped _ n T p B hp
  let V := grouped S n T (sectionOf S ∘ p) (liftSet B)
        (fun i => Finset.mem_map.mpr ⟨p i,hp i,rfl⟩)
  have hs (j : ↥(liftSet B)) : sectionOf S (E.symm j).val = j.val :=
    congrArg Subtype.val (E.apply_symm_apply j)
  let e (j : ↥(liftSet B)) : FiberCoord T p (E.symm j).val ≃ FiberCoord T (sectionOf S ∘ p) j.val := {
    toFun := fun x i => x ⟨i.val, section_inj S (i.property.trans (hs j).symm)⟩
    invFun := fun x i => x ⟨i.val, (congrArg (sectionOf S) i.property).trans (hs j)⟩
    left_inv := fun x => by funext i; rfl
    right_inv := fun x => by funext i; rfl }
  let l (j : ↥(liftSet B)) : Fin ((reindex E U).1 j) ≃ Fin (V.1 j) :=
    (Fintype.equivFin (FiberCoord T p (E.symm j).val)).symm.trans
      ((e j).trans (Fintype.equivFin (FiberCoord T (sectionOf S ∘ p) j.val)))
  refine SWDiagonal.reindex_equivalent (reindex E U) V l ?_
  intro x
  change T.2 _ = T.2 _
  apply congrArg T.2
  funext i
  let j : ↥B := ⟨p i,hp i⟩
  have hj : E.symm (E j) = j := E.symm_apply_apply j
  change (Fintype.equivFin (FiberCoord T (sectionOf S ∘ p) (sectionOf S (p i)))).symm
     ((Fintype.equivFin (FiberCoord T (sectionOf S ∘ p) (sectionOf S (p i))))
       (e (E j) ((Fintype.equivFin (FiberCoord T p (E.symm (E j)).val)).symm (x (E j))))) ⟨i,rfl⟩ =
    (Fintype.equivFin (FiberCoord T p (p i))).symm (Fin.cast (congrArg U.1 hj) (x (E j))) ⟨i,rfl⟩
  erw [Equiv.symm_apply_apply]
  change (Fintype.equivFin (FiberCoord T p (E.symm (E j)).val)).symm (x (E j)) ⟨i,_⟩ = _
  have hcoh (j' : ↥B) (h : j' = j) (a : Fin (U.1 j')) :
      ((Fintype.equivFin (FiberCoord T p j'.val)).symm a) ⟨i,congrArg Subtype.val h.symm⟩ =
      (Fintype.equivFin (FiberCoord T p (p i))).symm (Fin.cast (congrArg U.1 h) a) ⟨i,rfl⟩ := by
    subst j'
    rfl
  exact hcoh _ hj _
end SIMQuotientPlacement
namespace SIMQuotientPlacement
open SpectralWidthBase SIMBase SIMGrouping SIMQuotient Classical
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {S : Type v} [PseudoMetricSpace S]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem empty_reindex (n : ℕ) (T : Tensor (k:=k) (Fin n))
    (p : Fin n → SeparationQuotient S) (B : Finset (SeparationQuotient S))
    (hp : ∀ i, p i ∈ B) (hB : ¬ B.Nonempty) :
    reindex (liftEquiv B) (grouped _ n T p B hp) =
      grouped S n T (sectionOf S ∘ p) (liftSet B) (fun i => Finset.mem_map.mpr ⟨p i,hp i,rfl⟩) := by
  have hI : IsEmpty ↥B := ⟨fun i => hB ⟨i.val,i.property⟩⟩
  have hJ : IsEmpty ↥(liftSet B) := ⟨fun j => hI.false ((liftEquiv B).symm j)⟩
  have hn : IsEmpty (Fin n) := ⟨fun i => hB ⟨p i,hp i⟩⟩
  let U := reindex (liftEquiv B) (grouped _ n T p B hp)
  let V := grouped S n T (sectionOf S ∘ p) (liftSet B) (fun i => Finset.mem_map.mpr ⟨p i,hp i,rfl⟩)
  have hd : U.1 = V.1 := funext fun j => hJ.elim j
  -- transport using a common empty coordinate function
  have hc : ∀ (a : ∀ j, Fin (U.1 j)) (b : ∀ j, Fin (V.1 j)), U.2 a = V.2 b := by
    intro a b
    change T.2 _ = T.2 _
    apply congrArg T.2
    funext i
    exact hn.elim i
  have aux (U V : Tensor (k:=k) ↥(liftSet B)) (hd : U.1 = V.1)
      (hc : ∀ a b, U.2 a = V.2 b) : U = V := by
    rcases U with ⟨ud,u⟩
    rcases V with ⟨vd,v⟩
    dsimp at hd hc ⊢
    subst vd
    exact congrArg (Sigma.mk ud) (funext fun a => hc a a)
  exact aux U V hd hc

theorem lifted_value (H : Values (k:=k) S) (hH : isSpace S inferInstance H)
    (hz : zeroWidth S inferInstance H) (n : ℕ) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p : Fin n → SeparationQuotient S) (B : Finset (SeparationQuotient S)) (hp : ∀ i, p i ∈ B) :
    quotientValues H B (grouped _ n T p B hp) =
      H (liftSet B) (grouped S n T (sectionOf S ∘ p) (liftSet B) (fun i => Finset.mem_map.mpr ⟨p i,hp i,rfl⟩)) := by
  unfold quotientValues
  by_cases hB : B.Nonempty
  · apply value_equiv inferInstance H hH hz
    · obtain ⟨j,hj⟩ := hB
      exact ⟨sectionOf S j,Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩
    · exact reindex_nonzero _ _ (grouped_nonzero T hT p B hp)
    · exact grouped_nonzero T hT _ _ _
    · exact grouped_reindex T p B hp
  · rw [empty_reindex n T p B hp hB]

theorem grouped_support (H : Values (k:=k) S) (n : ℕ) (T : Tensor (k:=k) (Fin n))
    (p : Fin n → SeparationQuotient S) (B : Finset S)
    (hB : B = Finset.image (sectionOf S ∘ p) Finset.univ)
    (hp : ∀ i, (sectionOf S ∘ p) i ∈ B) :
    H B (grouped S n T (sectionOf S ∘ p) B hp) =
      placement S H n T (sectionOf S ∘ p) := by
  subst B
  rfl

theorem transfer (H : Values (k:=k) S) (hH : isSpace S inferInstance H)
    (hz : zeroWidth S inferInstance H)
    (motion : ∀ (n : ℕ) (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 →
      ∀ p q : Fin n → S, |placement S H n T p - placement S H n T q| ≤
      ∑ i, dist (p i) (q i) * Real.log (T.1 i : Real))
    (n : ℕ) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (p : Fin n → S) :
    placement (SeparationQuotient S) (quotientValues H) n T (fun i => SeparationQuotient.mk (p i)) =
      placement S H n T p := by
  let q : Fin n → SeparationQuotient S := fun i => SeparationQuotient.mk (p i)
  let B := Finset.image q Finset.univ
  have hp (i : Fin n) : q i ∈ B := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  change quotientValues H B (grouped _ n T q B hp) = _
  rw [lifted_value H hH hz n T hT q B hp]
  refine (grouped_support H n T q (liftSet B) (lift_image q) _).trans ?_
  apply representative_independent H motion n T hT
  intro i
  exact section_mk S (q i)
end SIMQuotientPlacement
namespace SIMQuotientPlacement
open SpectralWidthBase SIMBase Classical
universe u v
variable {k : Type u} [Field k] {S : Type v} [MetricSpace S]
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem metric_zero (H : Values (k:=k) S) (hH : isSpace S (inferInstance : PseudoMetricSpace S) H) :
    zeroWidth S (inferInstance : PseudoMetricSpace S) H := by
  intro B hB hd X hX
  obtain ⟨x,hx⟩ := hB
  have he : B = {x} := by
    ext y
    constructor
    · intro hy
      have h := Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hy hx
      rw [hd] at h
      exact Finset.mem_singleton.mpr (dist_eq_zero.mp (le_antisymm h dist_nonneg))
    · intro hy
      rw [Finset.mem_singleton.mp hy]
      exact hx
  subst B
  exact hH.2.2.2 x X hX
end SIMQuotientPlacement
namespace SIMMain
open SpectralWidthBase SIMBase Classical
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {S : Type v}
local instance (I : Type v) : DecidableEq I := Classical.decEq I

theorem directed (m : PseudoMetricSpace S) (H : Values (k:=k) S)
    (hH : isSpace S m H) (hz : zeroWidth S m H)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p q : Fin n → S) (i : Fin n) (hm : ∀ j, j ≠ i → p j = q j) :
    letI := m
    placement S H n T q ≤ placement S H n T p + dist (p i) (q i) * Real.log (T.1 i : Real) := by
  letI := m
  let B := (Finset.image p Finset.univ) ∪ Finset.image q Finset.univ
  have hp : ∀ j, p j ∈ B := fun j => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hq : ∀ j, q j ∈ B := fun j => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hB : B.Nonempty := ⟨p i,hp i⟩
  have hpair : pair S (p i) (q i) ⊆ B := by
    intro j hj
    simp [pair] at hj
    rcases hj with rfl|rfl
    · exact hp _
    · exact hq _
  have hr : 0 < T.1 i := by
    by_contra! h
    apply hT
    funext x
    exact False.elim (Nat.not_lt_zero _ (show (x i).val < 0 by simpa [Nat.eq_zero_of_le_zero h] using (x i).isLt))
  let U := SIMTransferA.P T p B hp
  let V := SIMTransferA.Q T q B hq
  let W := SIMTransferA.W T p q B i hpair
  have hw : W.2 ≠ 0 := by
    intro hz
    have hh := SIMTransferA.wire_encode_value T p q B i hpair ⟨0,hr⟩
    change W.2 _ = 1 at hh
    rw [hz] at hh
    simp at hh
  have hbound := SIMWire.restriction_bound m H hH hz B hB U W V
    (SIMGrouping.grouped_nonzero T hT p B hp) hw (SIMGrouping.grouped_nonzero T hT q B hq)
    (SIMTransferA.transfer T p q B hp hq i hpair hm)
  rw [SIMGrouping.placement_value m H hH hz T hT p B hB hp,
    SIMGrouping.placement_value m H hH hz T hT q B hB hq]
  change H B V ≤ H B U + _
  rw [← SIMWire.wire_value m H hH hz (p i) (q i) B hpair (T.1 i) hr]
  exact hbound

theorem single (m : PseudoMetricSpace S) (H : Values (k:=k) S)
    (hH : isSpace S m H) (hz : zeroWidth S m H)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (p q : Fin n → S) (i : Fin n) (hm : ∀ j, j ≠ i → p j = q j) :
    letI := m
    |placement S H n T p - placement S H n T q| ≤ dist (p i) (q i) * Real.log (T.1 i : Real) := by
  letI := m
  have h1 := directed m H hH hz T hT p q i hm
  have h2 := directed m H hH hz T hT q p i (fun j hj => (hm j hj).symm)
  change placement S H n T q ≤ placement S H n T p + dist (p i) (q i) * Real.log (T.1 i : Real) at h1
  change placement S H n T p ≤ placement S H n T q + dist (q i) (p i) * Real.log (T.1 i : Real) at h2
  rw [dist_comm (q i) (p i)] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem motion (m : PseudoMetricSpace S) (H : Values (k:=k) S)
    (hH : isSpace S m H) (hz : zeroWidth S m H)
    (n : Nat) (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (p q : Fin n → S) :
    letI := m
    |placement S H n T p - placement S H n T q| ≤
       ∑ i, dist (p i) (q i) * Real.log (T.1 i : Real) := by
  letI := m
  let f (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then q i else p i
  have h (s : Finset (Fin n)) : |placement S H n T p - placement S H n T (f s)| ≤
      ∑ i ∈ s, dist (p i) (q i) * Real.log (T.1 i : Real) := by
    induction s using Finset.induction_on with
    | empty =>
      have hf : f ∅ = p := by funext j; simp [f]
      simp [hf]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hm (j : Fin n) (hj : j ≠ i) : f s j = f (insert i s) j := by
        simp [f,Finset.mem_insert,hj]
      have hstep := single m H hH hz T hT (f s) (f (insert i s)) i hm
      change |placement S H n T (f s) - placement S H n T (f (insert i s))| ≤
        dist (f s i) (f (insert i s) i) * Real.log (T.1 i : Real) at hstep
      have hfi : f s i = p i := by simp [f,hi]
      have hfj : f (insert i s) i = q i := by simp [f]
      rw [hfi,hfj] at hstep
      have ht := abs_sub_le (placement S H n T p) (placement S H n T (f s))
        (placement S H n T (f (insert i s)))
      linarith
  have hf : f Finset.univ = q := by funext j; simp [f]
  simpa only [hf] using h Finset.univ

def motionAndQuotient (S : Type v) (m : PseudoMetricSpace S) (H : Values (k:=k) S) : Prop :=
    letI := m
    let Q := SeparationQuotient S
    (∀ (n : Nat) (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 →
      ∀ p q : Fin n → S, |placement S H n T p - placement S H n T q| ≤
        ∑ i, dist (p i) (q i) * Real.log (T.1 i:Real)) ∧
    ∃ Hq : Values (k:=k) Q, isSpace Q inferInstance Hq ∧
      (∀ (n : Nat) (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 →
        ∀ p : Fin n → S, placement Q Hq n T (fun i => SeparationQuotient.mk (p i)) = placement S H n T p) ∧
      ∀ (B : Finset Q), B.Nonempty → ∀ X Y : Tensor (k:=k) ↥B, X.2 ≠ 0 → Y.2 ≠ 0 →
        let w := SIMBase.width Q Hq B
        let sumValue := Hq B (directSum ↥B X Y)
        (w=0 → sumValue = max (Hq B X) (Hq B Y)) ∧
        (0<w → Real.exp (sumValue/w) = Real.exp (Hq B X/w)+Real.exp (Hq B Y/w))

theorem finish (m : PseudoMetricSpace S) (H : Values (k:=k) S)
    (hH : isSpace S m H) (hz : zeroWidth S m H) :
    letI := m
    let Q := SeparationQuotient S
    (∀ (n : Nat) (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 →
      ∀ p q : Fin n → S, |placement S H n T p - placement S H n T q| ≤
        ∑ i, dist (p i) (q i) * Real.log (T.1 i:Real)) ∧
    ∃ Hq : Values (k:=k) Q, isSpace Q inferInstance Hq ∧
      (∀ (n : Nat) (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 →
        ∀ p : Fin n → S, placement Q Hq n T (fun i => SeparationQuotient.mk (p i)) = placement S H n T p) ∧
      ∀ (B : Finset Q), B.Nonempty → ∀ X Y : Tensor (k:=k) ↥B, X.2 ≠ 0 → Y.2 ≠ 0 →
        let w := SIMBase.width Q Hq B
        let sumValue := Hq B (directSum ↥B X Y)
        (w=0 → sumValue = max (Hq B X) (Hq B Y)) ∧
        (0<w → Real.exp (sumValue/w) = Real.exp (Hq B X/w)+Real.exp (Hq B Y/w)) := by
  letI := m
  intro Q
  have hm := motion m H hH hz
  refine ⟨hm, SIMQuotient.quotientValues H, ?_, ?_, ?_⟩
  · exact SIMQuotientSpace.quotient_isSpace H hH hz
  · exact SIMQuotientPlacement.transfer H hH hz hm
  · exact SIMQuotient.normalized_sums _ (SIMQuotientSpace.quotient_isSpace H hH hz)
      (SIMQuotientSpace.quotient_zeroWidth H hz)
universe w z
theorem dep_apply_heq {α : Type w} {β γ : α → Type z} (h : β = γ)
    (f : ∀ a, β a) (g : ∀ a, γ a) (hg : HEq f g) (a : α) : HEq (f a) (g a) := by
  subst γ
  cases hg
  rfl
theorem fun_apply_heq {α β : Type w} {γ : Sort z} (h : α = β)
    {f : α → γ} {g : β → γ} (hf : HEq f g) {x : α} {y : β} (hx : HEq x y) : f x = g y := by
  subst β
  cases hf
  cases hx
  rfl
theorem spectralDecHEq {k I : Type*} [Field k] [Fintype I] (d d' : DecidableEq I) :
    HEq (@SpectralWidthBase.isSpectral k _ I _ d) (@SpectralWidthBase.isSpectral k _ I _ d') := by
  rw [Subsingleton.elim d d']
theorem exists_hcongr {α β : Sort w} (h : α = β) {p : α→Prop} {q : β→Prop} (hp : HEq p q) :
    (∃ x, p x) ↔ ∃ y, q y := by
  cases h
  cases hp
  rfl

end SIMMain


theorem SpectralIndexMotion : (
∀ (k : Type*) [_root_.Field k],
  letI : ∀ (I : Type _), _root_.DecidableEq I := _root_.Classical.decEq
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
  let Values (S : Type _) := (B : _root_.Finset S) → Tensor ↥B → _root_.Real
  let adjoinTrivial (I S : Type _) (X : Tensor I)
      (pick : S → _root_.Option I) (site : I → S)
      (h : ∀ i, pick (site i) = _root_.Option.some i) : Tensor S :=
    let dim (s : S) : _root_.Nat := _root_.Option.elim (pick s) 1 X.1
    ⟨dim, fun a =>
      X.2 (fun i => _root_.Fin.cast
        (_root_.congrArg (fun o => _root_.Option.elim o 1 X.1) (h i)) (a (site i)))⟩
  let includeSubset (S : Type _) (B C : _root_.Finset S) (hBC : B ⊆ C)
      (X : Tensor ↥B) : Tensor ↥C :=
    adjoinTrivial ↥B ↥C X
      (fun j => if h : j.val ∈ B then _root_.Option.some ⟨j.val, h⟩ else _root_.Option.none)
      (fun j => ⟨j.val, hBC j.property⟩)
      (fun j => _root_.dite_eq_left j.property)
  let includeAmbient (S : Type _) (B : _root_.Finset S) (X : Tensor ↥B) : Tensor S :=
    adjoinTrivial ↥B S X
      (fun j => if h : j ∈ B then _root_.Option.some ⟨j, h⟩ else _root_.Option.none)
      _root_.Subtype.val (fun j => _root_.dite_eq_left j.property)
  let diagonal (I : Type _) (r : _root_.Nat) : Tensor I :=
    ⟨fun _ => r, fun a =>
      @_root_.ite k (∀ i j : I, a i = a j) (_root_.Classical.propDecidable _) 1 0⟩
  let width (S : Type _) (H : Values S) (B : _root_.Finset S) : _root_.Real :=
    H B (diagonal ↥B 2) / _root_.Real.log 2
  let pair (S : Type _) (x y : S) : _root_.Finset S :=
    _root_.Insert.insert x (_root_.Insert.insert y ∅)
  let grouped (S : Type _) (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → S) (B : _root_.Finset S) (hp : ∀ i, p i ∈ B) : Tensor ↥B :=
    let Coord (j : ↥B) := (i : {i : _root_.Fin n // p i = j.val}) → _root_.Fin (T.1 i.val)
    letI (j : ↥B) : _root_.Fintype (Coord j) := inferInstanceAs
      (_root_.Fintype ((i : {i : _root_.Fin n // p i = j.val}) → _root_.Fin (T.1 i.val)))
    ⟨fun j => _root_.Fintype.card (Coord j), fun a =>
      T.2 (fun i =>
        let j : ↥B := ⟨p i, hp i⟩
        (_root_.Fintype.equivFin (Coord j)).symm (a j) ⟨i, _root_.rfl⟩)⟩
  let placement (S : Type _) (H : Values S) (n : _root_.Nat)
      (T : Tensor (_root_.Fin n)) (p : _root_.Fin n → S) : _root_.Real :=
    let B := _root_.Finset.image p (_root_.Finset.univ : _root_.Finset (_root_.Fin n))
    H B (grouped S n T p B
      (fun i => _root_.Finset.mem_image.mpr ⟨i, _root_.Finset.mem_univ i, _root_.rfl⟩))
  let isSpace (S : Type _) (m : _root_.PseudoMetricSpace S) (H : Values S) : Prop :=
    letI : _root_.PseudoMetricSpace S := m
    (∀ (B C : _root_.Finset S) (hBC : B ⊆ C) (X : Tensor ↥B), X.2 ≠ 0 →
      H C (includeSubset S B C hBC X) = H B X) ∧
    (∀ B : _root_.Finset S, 0 < _root_.Metric.diam (↑B : _root_.Set S) →
      0 < width S H B ∧
        ∃ F : _root_.Quot (equivalent ↥B) → _root_.NNReal, isSpectral ↥B F ∧
          ∀ X : Tensor ↥B, X.2 ≠ 0 →
            H B X = width S H B * _root_.Real.log (F (tensorClass ↥B X) : _root_.Real)) ∧
    (∀ x y : S, _root_.Dist.dist x y = width S H (pair S x y)) ∧
    (∀ (x : S) (X : Tensor ↥({x} : _root_.Finset S)), X.2 ≠ 0 → H {x} X = 0)
  let motionAndQuotient (S : Type _) (m : _root_.PseudoMetricSpace S) (H : Values S) : Prop :=
    letI : _root_.PseudoMetricSpace S := m
    let Q := _root_.SeparationQuotient S
    (∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)), T.2 ≠ 0 →
      ∀ p q : _root_.Fin n → S,
        _root_.abs (placement S H n T p - placement S H n T q) ≤
          _root_.Finset.sum _root_.Finset.univ (fun i : _root_.Fin n =>
            _root_.Dist.dist (p i) (q i) * _root_.Real.log (T.1 i : _root_.Real))) ∧
    ∃ Hq : Values Q, isSpace Q (inferInstance : _root_.PseudoMetricSpace Q) Hq ∧
      (∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)), T.2 ≠ 0 →
        ∀ p : _root_.Fin n → S,
          placement Q Hq n T (fun i => _root_.SeparationQuotient.mk (p i)) =
            placement S H n T p) ∧
      ∀ (B : _root_.Finset Q), _root_.Finset.Nonempty B →
        ∀ X Y : Tensor ↥B, X.2 ≠ 0 → Y.2 ≠ 0 →
          let w := width Q Hq B
          let sumValue := Hq B (directSum ↥B X Y)
          (w = 0 → sumValue = _root_.Max.max (Hq B X) (Hq B Y)) ∧
          (0 < w →
            _root_.Real.exp (sumValue / w) =
              _root_.Real.exp (Hq B X / w) + _root_.Real.exp (Hq B Y / w))
  (∀ (S : Type _) [m : _root_.MetricSpace S] (H : Values S),
    isSpace S m.toPseudoMetricSpace H → motionAndQuotient S m.toPseudoMetricSpace H) ∧
  (∀ (J : Type _) [_root_.Fintype J], 2 ≤ _root_.Fintype.card J →
    ∀ F : _root_.Quot (equivalent J) → _root_.NNReal, isSpectral J F →
    ∀ c : _root_.Real, 0 < c →
      let L : Values J := fun B X =>
        _root_.Real.log (F (tensorClass J (includeAmbient J B X)) : _root_.Real)
      let H : Values J := fun B X => c * L B X
      (∀ B : _root_.Finset J, _root_.Finset.Nonempty B →
        width J H B = c * width J L B) ∧
      ∃ m : _root_.PseudoMetricSpace J,
        letI : _root_.PseudoMetricSpace J := m
        (∀ x y : J, _root_.Dist.dist x y = c * width J L (pair J x y)) ∧
        isSpace J m H ∧ motionAndQuotient J m H)
) :=
(by
  intro k _ Tensor restricts equivalent tensorClass zero one directSum tensorProduct isSpectral Values adjoinTrivial includeSubset includeAmbient diagonal width pair grouped placement isSpace motionAndQuotient
  have e1 : directSum = @SpectralWidthBase.directSum k _ := by rfl
  have e2 : equivalent = @SpectralWidthBase.equivalent k _ := by rfl
  have e3 : isSpectral = @SpectralWidthBase.isSpectral k _ := by rfl
  have e4 : includeSubset = SIMBase.includeSubset (k:=k) := by rfl
  have e5 : diagonal = SIMBase.diagonal (k:=k) := by rfl
  have e6 : width = SIMBase.width (k:=k) := by rfl
  have e7 : pair = SIMBase.pair := by rfl
  have e8 : grouped = SIMBase.grouped (k:=k) := by
    funext S n T p B hp
    dsimp only [grouped,SIMBase.grouped]
    congr!
    rename_i hd a a' ha i hi
    exact SIMMain.dep_apply_heq (congrArg (fun d : ↥B → Nat => fun j => Fin (d j)) hd) a a' ha _
  have e9 : placement = SIMBase.placement (k:=k) := by
    funext S H n T p
    dsimp only [placement,SIMBase.placement]
    rw [e8]
  have e10 : isSpace = SIMBase.isSpace (k:=k) := by
    funext S m H
    dsimp only [isSpace,SIMBase.isSpace]
    have e11 : tensorClass = @SpectralWidthBase.tensorClass k _ := by rfl
    rw [e4,e6,e7,e3,e11]
    congr!
    apply SIMMain.exists_hcongr
    · congr!
    · congr!
      all_goals
        try apply iff_of_eq
        apply SIMMain.fun_apply_heq
        all_goals first | assumption | exact SIMMain.spectralDecHEq _ _ | congr!
  have e12 : motionAndQuotient = SIMMain.motionAndQuotient (k:=k) := by
    funext S m H
    dsimp only [motionAndQuotient,SIMMain.motionAndQuotient]
    rw [e9,e10,e6,e1]
  rw [e10,e12]
  constructor
  · intro S m H hH
    exact SIMMain.finish m.toPseudoMetricSpace H hH (SIMQuotientPlacement.metric_zero H hH)
  · intro J _ hJ F hF c hc L H
    obtain ⟨hscale,m,hd,hs,hz⟩ := SIMScaled.finish hJ F hF c hc
    exact ⟨hscale,m,hd,hs,SIMMain.finish m H hs hz⟩
)
