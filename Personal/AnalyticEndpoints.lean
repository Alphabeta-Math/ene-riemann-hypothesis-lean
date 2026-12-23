import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
Exact reviewed endpoint ZetaNonvanishingOnOne, personally formalized from
mathlib's stronger nonvanishing theorem. Only the pinned mathlib is imported.
This module is independently checked; native project registration is separate.
-/

namespace EnePaper.Personal

theorem nonvanishingOnOne :
    ∀ s : _root_.Complex, _root_.Complex.re s = 1 → s ≠ 1 → _root_.riemannZeta s ≠ 0 := by
  intro s hs _
  exact riemannZeta_ne_zero_of_one_le_re hs.ge

end EnePaper.Personal

#print axioms EnePaper.Personal.nonvanishingOnOne
