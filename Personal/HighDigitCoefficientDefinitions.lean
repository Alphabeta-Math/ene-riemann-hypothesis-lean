import Mathlib
import Personal.HighDigitInputDefinitions

/-!
Source coefficient indices and window letters for §§15.3,15.6,15.7 of
hexagon:2612.02867v1. These are new local definitions, not external proof code.

An index records the marker Y degree as well as all color counts. Its marker
degree is bounded by its number of scaled slots, including when its actual
coefficient is zero. This records the source's nonnegative-weight domain;
it does not assert that a separately defined circuit computes only these
indices. That correspondence and the full recurrence remain obligations.
-/

noncomputable section
namespace EnePaper.HighDigitCoefficients

abbrev Color (scales : Nat) := Fin (scales + 1)
abbrev Count (scales : Nat) := Color scales → Nat

def degree {scales : Nat} (eta : Count scales) : Nat :=
  Finset.sum Finset.univ eta

def scaledDegree {scales : Nat} (eta : Count scales) : Nat :=
  Finset.sum Finset.univ (fun i : Fin scales => eta i.succ)

abbrev Position (k scales : Nat) :=
  {p : Count scales × Nat // degree p.1 ≤ 2 * k - 1 ∧ p.2 ≤ scaledDegree p.1}

def weight {k scales : Nat} (p : Position k scales) : Int :=
  (scaledDegree p.val.1 : Int) - (p.val.2 : Int)

def binomial {scales : Nat} (eta rho : Count scales) : Nat :=
  Finset.prod Finset.univ (fun c => Nat.choose (eta c) (rho c))

abbrev Subcount {scales : Nat} (eta : Count scales) :=
  (c : Color scales) → Fin (eta c + 1)

def subcountValue {scales : Nat} {eta : Count scales} (rho : Subcount eta) : Count scales :=
  fun c => (rho c).val

def remainder {scales : Nat} {eta : Count scales} (rho : Subcount eta) : Count scales :=
  fun c => eta c - (rho c).val

/-- Color zero is b and has no pad. Each scale color has L_d-Y*A_d,
where L_d=gamma*b+A_d uses the source pad indexed by that window and scale. -/
def windowLetter {scales : Nat} (q r₀ : Nat) (b : Int)
    (pad : Fin scales → Int) (c : Color scales) : Polynomial Int :=
  Fin.cases (Polynomial.C b)
    (fun i => Polynomial.C ((q : Int) ^ r₀ * b + pad i) -
      Polynomial.X * Polynomial.C (pad i)) c

def negativeMonomial {scales : Nat} (q r₀ : Nat) (b : Int)
    (pad : Fin scales → Int) (rho : Count scales) : Polynomial Int :=
  Finset.prod Finset.univ (fun c => (-windowLetter q r₀ b pad c) ^ rho c)

/-- Connect the window letters to the actual bit and pad assignments,
rather than to unspecified additional alphabets or copies. -/
def assignedWindowLetter {E : Type} {entries lanes digits q m : Nat} {xi : Real}
    {alphabet : HighDigitInputs.Job entries lanes → Fin 3 → Finset Int}
    (r₀ : Nat) (input : HighDigitInputs.Job entries lanes → E → Int)
    (a : HighDigitInputs.Assignments E entries lanes digits q m xi alphabet)
    (b : HighDigitInputs.Bit entries lanes digits)
    (window : Fin (HighDigitInputs.windowCount q m xi))
    (c : Color (HighDigitInputs.scaleCount m xi)) : Polynomial Int :=
  windowLetter q r₀ (HighDigitInputs.bitValue input a.1 b)
    (fun scale => HighDigitInputs.padValue a (b, window, scale)) c

end EnePaper.HighDigitCoefficients
