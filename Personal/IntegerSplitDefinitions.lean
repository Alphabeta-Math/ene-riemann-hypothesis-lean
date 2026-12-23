import Mathlib
import Personal.FiniteReadDefinitions

/-!
Fresh independent integer split labels, as in §13.2 and the actual circuit
calls of §15.6 of hexagon:2612.02867v1. This file is new local definition work;
the underlying View representation is attributed in FiniteReadDefinitions.

Every fresh index has its own full finite alphabet independently of the old
assignment. Index zero selects the first antipodal binary split; remaining
indices are the interior partial sums on the two semicircles. Outputs are
successive differences, with each half-signal as its final partial sum.
This distinguishes an integer fan split from an additive lift of residue
shares. No fan existence, confinement, width, or price assertion is assumed.
The source-specific sequence of §15.6 calls is not defined by this file.
-/

noncomputable section
namespace EnePaper.FiniteRead.IntegerSplit

abbrev Labels (E : Type) (fresh : Nat) (alphabet : Fin fresh → Finset Int) :=
  E × ((i : Fin fresh) → {z : Int // z ∈ alphabet i})

/-- The source fan with cells numbered from an antipodal boundary, and the
opposite boundary at `antipodal`. Actual uses require 0<antipodal<cells. -/
def successiveDifference {R : Type} [AddGroup R] (input : R) (choice : Nat → R)
    (antipodal cells cell : Nat) : R :=
  let half := choice 0
  if cell < antipodal then
    (if cell + 1 = antipodal then half else choice (cell + 1)) -
      (if cell = 0 then 0 else choice cell)
  else
    (if cell + 1 = cells then input - half else choice cell) -
      (if cell = antipodal then 0 else choice (cell - 1))

def output {E : Type} {fresh : Nat} {alphabet : Fin fresh → Finset Int}
    (input : E → Int) (a : Labels E fresh alphabet) (antipodal : Nat)
    (c : Fin (fresh + 1)) : Int :=
  successiveDifference (input a.1)
    (fun i => if h : i < fresh then (a.2 ⟨i, h⟩).val else 0)
    antipodal (fresh + 1) c.val

def read {E : Type} {fresh : Nat} {alphabet : Fin fresh → Finset Int}
    (V : View E) (input : E → Int) (antipodal : Nat)
    (holdings : Fin (fresh + 1) → Finset Plane) :
    View (Labels E fresh alphabet) :=
  ((V.comap Prod.fst).combine
    (View.join fun c => View.copies (holdings c) (fun a => output input a antipodal c))).center

def residueOutput {E : Type} {fresh : Nat} {alphabet : Fin fresh → Finset Int}
    (q N : Nat) (input : E → Int) (antipodal : Nat) (c : Fin (fresh + 1)) :
    Labels E fresh alphabet → ZMod (q ^ N) :=
  fun a => (output input a antipodal c : ZMod (q ^ N))

end EnePaper.FiniteRead.IntegerSplit
