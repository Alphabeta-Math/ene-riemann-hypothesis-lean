import Mathlib
import Personal.IntegerHalfRetention
import Personal.HighDigitRecurrenceDefinitions

/-!
Structural retention checks for the recorded integer fan. At every site
common to all outputs of a semicircle, its original binary half is already
a local function of those outputs. Restoring such explicit copies changes
neither the View nor any tensor it realizes. No pricing or numbered paper
result is supplied by these definition-interface checks.
-/

namespace EnePaper.HighDigitRecurrence

open EnePaper.FiniteRead

 theorem view_has_output {E : Type} {cells initialVariables : Nat}
    (s : Trace cells initialVariables) (V : View E)
    (old : E → Fin initialVariables → Int) (i : Fin s.steps.length)
    (c : Fin cells) (P : Plane) (hp : P ∈ (s.steps[i.val]'i.isLt).spec.holdings c) :
    (view s V old).Has P (realize s old (fanOutput (s.steps[i.val]'i.isLt) c)) := by
  intro a b h
  exact h.1.2 i c hp

 theorem realize_output {E : Type} {cells initialVariables : Nat}
    (s : Trace cells initialVariables) (old : E → Fin initialVariables → Int)
    (step : FanStep cells) (c : Fin cells) (a : Assignments E s) :
    realize s old (fanOutput step c) a =
      IntegerSplit.successiveDifference (realize s old step.input a)
        (fun j => valuation s old a (step.start + j)) step.spec.antipodal cells c.val := by
  simp only [realize, fanOutput, IntegerSplit.successiveDifference]
  split_ifs <;> simp only [map_sub, map_zero, MvPolynomial.eval_X]

 theorem view_has_positive_half {E : Type} {cells initialVariables : Nat}
    (s : Trace cells initialVariables) (V : View E)
    (old : E → Fin initialVariables → Int) (i : Fin s.steps.length)
    (P : Plane)
    (hp : ∀ c : Fin cells, c.val < (s.steps[i.val]'i.isLt).spec.antipodal →
      P ∈ (s.steps[i.val]'i.isLt).spec.holdings c) :
    (view s V old).Has P
      (realize s old (MvPolynomial.X (s.steps[i.val]'i.isLt).start)) := by
  let step := s.steps[i.val]'i.isLt
  have h := IntegerSplit.has_first_half (view s V old) P
    (realize s old step.input)
    (fun j a => valuation s old a (step.start + j))
    step.spec.antipodal cells step.spec.antipodalPositive (by
      intro j hj
      have hja : j < step.spec.antipodal := Finset.mem_range.mp hj
      have hjc : j < cells := lt_trans hja step.spec.antipodalInside
      intro a b hab
      have hout := view_has_output s V old i ⟨j, hjc⟩ P (hp ⟨j, hjc⟩ hja) a b hab
      simpa only [realize_output] using hout)
  intro a b hab
  simpa only [realize, map_sub, MvPolynomial.eval_X, Nat.add_zero] using h a b hab

 theorem view_has_negative_half {E : Type} {cells initialVariables : Nat}
    (s : Trace cells initialVariables) (V : View E)
    (old : E → Fin initialVariables → Int) (i : Fin s.steps.length)
    (P : Plane)
    (hp : ∀ c : Fin cells, (s.steps[i.val]'i.isLt).spec.antipodal ≤ c.val →
      P ∈ (s.steps[i.val]'i.isLt).spec.holdings c) :
    (view s V old).Has P
      (realize s old ((s.steps[i.val]'i.isLt).input -
        MvPolynomial.X (s.steps[i.val]'i.isLt).start)) := by
  let step := s.steps[i.val]'i.isLt
  have h := IntegerSplit.has_second_half (view s V old) P
    (realize s old step.input)
    (fun j a => valuation s old a (step.start + j))
    step.spec.antipodal cells step.spec.antipodalPositive step.spec.antipodalInside (by
      intro j hj
      have hjc : step.spec.antipodal + j < cells := by
        have h := Finset.mem_range.mp hj
        omega
      intro a b hab
      have hout := view_has_output s V old i ⟨step.spec.antipodal + j, hjc⟩ P
        (hp ⟨step.spec.antipodal + j, hjc⟩ (Nat.le_add_right _ _)) a b hab
      simpa only [realize_output] using hout)
  intro a b hab
  simpa only [realize, map_sub, MvPolynomial.eval_X, Nat.add_zero] using h a b hab

 theorem positive_half_copies_redundant {E : Type} {cells initialVariables : Nat}
    (s : Trace cells initialVariables) (V : View E)
    (old : E → Fin initialVariables → Int) (i : Fin s.steps.length)
    (sites : Finset Plane)
    (hp : ∀ P ∈ sites, ∀ c : Fin cells,
      c.val < (s.steps[i.val]'i.isLt).spec.antipodal →
        P ∈ (s.steps[i.val]'i.isLt).spec.holdings c) :
    (view s V old).combine (View.copies sites
      (realize s old (MvPolynomial.X (s.steps[i.val]'i.isLt).start))) =
      view s V old := by
  apply IntegerSplit.redundant_copies
  intro P hP
  exact view_has_positive_half s V old i P (hp P hP)

 theorem negative_half_copies_redundant {E : Type} {cells initialVariables : Nat}
    (s : Trace cells initialVariables) (V : View E)
    (old : E → Fin initialVariables → Int) (i : Fin s.steps.length)
    (sites : Finset Plane)
    (hp : ∀ P ∈ sites, ∀ c : Fin cells,
      (s.steps[i.val]'i.isLt).spec.antipodal ≤ c.val →
        P ∈ (s.steps[i.val]'i.isLt).spec.holdings c) :
    (view s V old).combine (View.copies sites
      (realize s old ((s.steps[i.val]'i.isLt).input -
        MvPolynomial.X (s.steps[i.val]'i.isLt).start))) = view s V old := by
  apply IntegerSplit.redundant_copies
  intro P hP
  exact view_has_negative_half s V old i P (hp P hP)

end EnePaper.HighDigitRecurrence
