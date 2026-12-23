import Mathlib
import Personal.FiniteReadDefinitions

/-!
Definition adapters for the actual label systems and integer-leg lists of
the source seed circuit (§13.4), as represented in the existing translations.
New local definitions. The original source-selected circuit must be supplied;
this file does not assert that arbitrary labels are that circuit. Equality of
the corresponding tensor evaluations under relabeling and removal of unused
local basis labels remains a checked correspondence obligation.
-/

noncomputable section
namespace EnePaper.SeedViewBridge

open EnePaper.FiniteRead

def toPlane (P : FixedContext.Point) : Plane :=
  WithLp.toLp 2 (fun i => if i.val = 0 then P.1 else P.2)

def ofFiniteLabels {E I : Type} [Fintype I] (position : I → Plane)
    (alphabet : I → Type) (coordinate : ∀ i, E → alphabet i) : View E :=
  (View.join fun i => View.copies {position i} (coordinate i)).center

def ofIntegerLegs {E : Type} (legs : List (FixedContext.Point × (E → Int))) : View E :=
  ofFiniteLabels (fun i : Fin legs.length => toPlane (legs[i.val]'i.isLt).1)
    (fun _ => Int) (fun i => (legs[i.val]'i.isLt).2)

def ofLabelSystem {E : Type} (S : Finset FixedContext.Point)
    (dimensions : ↥S → Nat) (coordinate : ∀ s : ↥S, E → Fin (dimensions s)) : View E :=
  ofFiniteLabels (fun s : ↥S => toPlane s.val) (fun s => Fin (dimensions s)) coordinate

end EnePaper.SeedViewBridge
