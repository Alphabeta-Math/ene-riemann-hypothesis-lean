import Mathlib
import Personal.IntegerSplitDefinitions

/-!
Functional checks for the successive-difference fan definition, §13.2.
The original binary half labels can be recovered from their final cell
outputs at every common holding site. These are local definition-interface
checks, not proofs of a numbered manuscript result or of a pricing theorem.
-/

namespace EnePaper.FiniteRead.IntegerSplit

open scoped BigOperators

 theorem sum_first_half {R : Type} [AddCommGroup R] (input : R)
    (choice : Nat → R) (a cells : Nat) (ha : 0 < a) :
    ∑ j ∈ Finset.range a, successiveDifference input choice a cells j = choice 0 := by
  classical
  let f (j : Nat) : R := if j = 0 then 0 else if j = a then choice 0 else choice j
  have terms : ∀ j ∈ Finset.range a,
      successiveDifference input choice a cells j = f (j + 1) - f j := by
    intro j hj
    have hja : j < a := Finset.mem_range.mp hj
    have hne : j ≠ a := Nat.ne_of_lt hja
    simp [successiveDifference, hja, f, hne]
  rw [Finset.sum_congr rfl terms, Finset.sum_range_sub]
  simp [f, Nat.ne_of_gt ha]

 theorem sum_second_half {R : Type} [AddCommGroup R] (input : R)
    (choice : Nat → R) (a cells : Nat) (_ha : 0 < a) (hac : a < cells) :
    ∑ j ∈ Finset.range (cells - a),
      successiveDifference input choice a cells (a + j) = input - choice 0 := by
  classical
  let count := cells - a
  have hcount : 0 < count := Nat.sub_pos_of_lt hac
  let f (j : Nat) : R :=
    if j = 0 then 0 else if j = count then input - choice 0 else choice (a + j - 1)
  have terms : ∀ j ∈ Finset.range count,
      successiveDifference input choice a cells (a + j) = f (j + 1) - f j := by
    intro j hj
    have hjc : j < count := Finset.mem_range.mp hj
    have hn : ¬a + j < a := by omega
    have hjne : j ≠ count := Nat.ne_of_lt hjc
    have htop : a + j + 1 = cells ↔ j + 1 = count := by omega
    simp [successiveDifference, hn, f, hjne, htop]
  rw [Finset.sum_congr rfl terms, Finset.sum_range_sub]
  simp [f, Nat.ne_of_gt hcount]

 theorem has_finite_sum {E I R : Type} [AddCommMonoid R] (V : View E)
    (s : Finset I) (P : Plane) (x : I → E → R)
    (h : ∀ i ∈ s, V.Has P (x i)) :
    V.Has P (fun e => ∑ i ∈ s, x i e) := by
  intro e e' he
  apply Finset.sum_congr rfl
  intro i hi
  exact h i hi e e' he

 theorem has_first_half {E R : Type} [AddCommGroup R] (V : View E)
    (P : Plane) (input : E → R) (choice : Nat → E → R)
    (a cells : Nat) (ha : 0 < a)
    (h : ∀ j ∈ Finset.range a, V.Has P (fun e =>
      successiveDifference (input e) (fun i => choice i e) a cells j)) :
    V.Has P (choice 0) := by
  have hs := has_finite_sum V (Finset.range a) P
    (fun j e => successiveDifference (input e) (fun i => choice i e) a cells j) h
  intro e e' he
  rw [← sum_first_half (input e) (fun i => choice i e) a cells ha,
    ← sum_first_half (input e') (fun i => choice i e') a cells ha]
  exact hs e e' he

 theorem has_second_half {E R : Type} [AddCommGroup R] (V : View E)
    (P : Plane) (input : E → R) (choice : Nat → E → R)
    (a cells : Nat) (ha : 0 < a) (hac : a < cells)
    (h : ∀ j ∈ Finset.range (cells - a), V.Has P (fun e =>
      successiveDifference (input e) (fun i => choice i e) a cells (a + j))) :
    V.Has P (fun e => input e - choice 0 e) := by
  have hs := has_finite_sum V (Finset.range (cells - a)) P
    (fun j e => successiveDifference (input e) (fun i => choice i e) a cells (a + j)) h
  intro e e' he
  change input e - choice 0 e = input e' - choice 0 e'
  rw [← sum_second_half (input e) (fun i => choice i e) a cells ha hac,
    ← sum_second_half (input e') (fun i => choice i e') a cells ha hac]
  exact hs e e' he

 theorem view_eq_of_rel {E : Type} (V W : View E)
    (h : ∀ P e e', V.rel P e e' ↔ W.rel P e e') : V = W := by
  have hr : V.rel = W.rel := funext fun P => funext fun e => funext fun e' =>
    propext (h P e e')
  cases V
  cases W
  cases hr
  rfl

 theorem redundant_copies {E A : Type} (V : View E) (sites : Finset Plane)
    (x : E → A) (h : ∀ P ∈ sites, V.Has P x) :
    V.combine (View.copies sites x) = V := by
  apply view_eq_of_rel
  intro P e e'
  constructor
  · exact fun hr => hr.1
  · intro hr
    exact ⟨hr, fun hs => h P hs e e' hr⟩

end EnePaper.FiniteRead.IntegerSplit
