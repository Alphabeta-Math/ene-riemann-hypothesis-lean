import Mathlib
import Personal.HighDigitAssemblyDefinitions

/-!
Canonical source-signal coordinates and the complete retained assignment
space for one packet of §15.4, hexagon:2612.02867v1. New local definitions.

This binds the builder's bit and pad symbols to the actual decoded integer
bits and independent source pad assignments, rather than arbitrary extra
alphabets. The initial seed plan, packet geometry and quantitative fan policy
still require their exact selected source binding and independent review.
No resource, tag, cancellation or certificate-soundness result is assumed.
-/

noncomputable section
namespace EnePaper.HighDigitPacket

open EnePaper.FiniteRead
open EnePaper.HighDigitRecurrence

abbrev BitKey (digits : Nat) := Bool × Fin digits

abbrev SourceVariable (digits q m : Nat) (xi : Real) :=
  Fin 2 ⊕ (BitKey digits ⊕
    (BitKey digits × Fin (HighDigitInputs.windowCount q m xi) ×
      Fin (HighDigitInputs.scaleCount m xi)))

def sourceVariable {digits q m : Nat} {xi : Real}
    (v : SourceVariable digits q m xi) : Scalar :=
  MvPolynomial.X ((Fintype.equivFin (SourceVariable digits q m xi)) v).val

def sourceValue {E : Type} {entries lanes digits q m : Nat} {xi : Real}
    {alphabet : HighDigitInputs.Job entries lanes → Fin 3 → Finset Int}
    (input : HighDigitInputs.Job entries lanes → E → Int)
    (w y : E → Int) (job : HighDigitInputs.Job entries lanes)
    (a : HighDigitInputs.Assignments E entries lanes digits q m xi alphabet)
    (v : SourceVariable digits q m xi) : Int :=
  match v with
  | .inl i => if i.val = 0 then w a.1.1 else y a.1.1
  | .inr (.inl b) => HighDigitInputs.bitValue input a.1 (job, b)
  | .inr (.inr (b, window, scale)) =>
      HighDigitInputs.padValue a ((job, b), window, scale)

def oldValues {E : Type} {entries lanes digits q m : Nat} {xi : Real}
    {alphabet : HighDigitInputs.Job entries lanes → Fin 3 → Finset Int}
    (input : HighDigitInputs.Job entries lanes → E → Int)
    (w y : E → Int) (job : HighDigitInputs.Job entries lanes) :
    HighDigitInputs.Assignments E entries lanes digits q m xi alphabet →
      Fin (Fintype.card (SourceVariable digits q m xi)) → Int :=
  fun a i => sourceValue input w y job a
    ((Fintype.equivFin (SourceVariable digits q m xi)).symm i)

def program {cells : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (ends : Finset (Fin cells))
    (q m r₀ j digits : Nat) (xi : Real) : StateM (Trace cells (Fintype.card (SourceVariable digits q m xi))) Scalar :=
  let Bit := BitKey digits
  let bitLabel : Fin (Fintype.card Bit) → Bit := (Fintype.equivFin Bit).symm
  let w : Scalar := sourceVariable (digits := digits) (q := q) (m := m) (xi := xi) (.inl 0)
  let y : Scalar := sourceVariable (digits := digits) (q := q) (m := m) (xi := xi) (.inl 1)
  let bit (b : Fin (Fintype.card Bit)) : Scalar :=
    sourceVariable (digits := digits) (q := q) (m := m) (xi := xi) (.inr (.inl (bitLabel b)))
  let coefficient (b : Fin (Fintype.card Bit)) : Int :=
    let key := bitLabel b
    if key.1 then -(2 ^ key.2.val : Int) else 2 ^ key.2.val
  let pad (b : Fin (Fintype.card Bit))
      (window : Fin (HighDigitInputs.windowCount q m xi))
      (scale : Fin (HighDigitInputs.scaleCount m xi)) : Scalar :=
    sourceVariable (digits := digits) (q := q) (m := m) (xi := xi)
      (.inr (.inr (bitLabel b, window, scale)))
  HighDigitAssembly.packet policy time ends q m r₀ j xi w y
    (Fintype.card Bit) bit coefficient pad

def run {cells : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (ends : Finset (Fin cells))
    (q m r₀ j digits : Nat) (xi : Real) : Scalar × Trace cells (Fintype.card (SourceVariable digits q m xi)) :=
  (program policy time ends q m r₀ j digits xi).run
    {}

/-- The concrete final context: original seed labels, once-localized entries,
source bit/pad copies, and every split variable/copy of the generated program. -/
def view {E : Type} {entries lanes digits q m cells : Nat} {xi : Real}
    {alphabet : HighDigitInputs.Job entries lanes → Fin 3 → Finset Int}
    (V : View E) (input : HighDigitInputs.Job entries lanes → E → Int)
    (w y : E → Int) (job : HighDigitInputs.Job entries lanes)
    (holdings : HighDigitInputs.Job entries lanes → Fin 4 → Finset Plane)
    (r₀ j : Nat) (M₀ : Real) (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (ends : Finset (Fin cells)) :
    View (HighDigitRecurrence.Assignments
      (HighDigitInputs.Assignments E entries lanes digits q m xi alphabet)
      (run policy time ends q m r₀ j digits xi).2) :=
  let base := HighDigitInputs.paddedView V input holdings r₀ M₀
  HighDigitRecurrence.view (run policy time ends q m r₀ j digits xi).2 base
    (oldValues input w y job)

def replacement {E : Type} {entries lanes digits q m cells : Nat} {xi : Real}
    {alphabet : HighDigitInputs.Job entries lanes → Fin 3 → Finset Int}
    (input : HighDigitInputs.Job entries lanes → E → Int)
    (w y : E → Int) (job : HighDigitInputs.Job entries lanes)
    (r₀ j : Nat) (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (ends : Finset (Fin cells)) :
    HighDigitRecurrence.Assignments
      (HighDigitInputs.Assignments E entries lanes digits q m xi alphabet)
      (run policy time ends q m r₀ j digits xi).2 → Int :=
  HighDigitRecurrence.realize (run policy time ends q m r₀ j digits xi).2
    (oldValues input w y job) (run policy time ends q m r₀ j digits xi).1

end EnePaper.HighDigitPacket
