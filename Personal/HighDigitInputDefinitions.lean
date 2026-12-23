import Mathlib
import Personal.IntegerSplitDefinitions

/-!
Concrete input definitions from §15.1 of hexagon:2612.02867v1.
These are new local definitions, not adapted external proof code.

First-factor entries are localized once per entry and lane by fresh integer
choices. The piece on I_x is decoded into positive/negative binary digits.
Pads are fresh independent members of Fin q indexed by entry, lane, bit,
window and scale. The same index is reused whenever it recurs. The low
signal is gamma*b+A, and its decoded residue, not an arbitrary residue
share lift, is copied to V*D.

The initial seed view, actual fan holdings, quantitative bounds, test tags,
and correspondence with the source-selected seed plan are still obligations.
No statement in this file asserts that arbitrary inputs instantiate them.
-/

noncomputable section
namespace EnePaper.HighDigitInputs

open EnePaper.FiniteRead

abbrev Job (entries lanes : Nat) := Fin entries × Fin lanes

abbrev LocalAssignments (E : Type) (entries lanes : Nat)
    (alphabet : Job entries lanes → Fin 3 → Finset Int) :=
  E × ((j : Job entries lanes) → (i : Fin 3) → {z : Int // z ∈ alphabet j i})

def localPiece {E : Type} {entries lanes : Nat}
    {alphabet : Job entries lanes → Fin 3 → Finset Int}
    (input : Job entries lanes → E → Int)
    (a : LocalAssignments E entries lanes alphabet)
    (j : Job entries lanes) (c : Fin 4) : Int :=
  IntegerSplit.output (input j) (a.1, a.2 j) 2 c

/-- Cell zero is the open I_x sector of the four-ray fan, with the
remaining cells ordered around its two boundary rays and antipodes. -/
def localized {E : Type} {entries lanes : Nat}
    {alphabet : Job entries lanes → Fin 3 → Finset Int}
    (input : Job entries lanes → E → Int)
    (a : LocalAssignments E entries lanes alphabet) (j : Job entries lanes) : Int :=
  localPiece input a j 0

def localizationView {E : Type} {entries lanes : Nat}
    {alphabet : Job entries lanes → Fin 3 → Finset Int}
    (V : View E) (input : Job entries lanes → E → Int)
    (holdings : Job entries lanes → Fin 4 → Finset Plane) :
    View (LocalAssignments E entries lanes alphabet) :=
  ((V.comap Prod.fst).combine
    (View.join fun j => View.join fun c =>
      View.copies (holdings j c) (fun a => localPiece input a j c))).center

abbrev Bit (entries lanes digits : Nat) := Job entries lanes × Bool × Fin digits

/-- The Bool is true for a negative-part bit and false for a positive-part bit. -/
def bitValue {E : Type} {entries lanes digits : Nat}
    {alphabet : Job entries lanes → Fin 3 → Finset Int}
    (input : Job entries lanes → E → Int)
    (a : LocalAssignments E entries lanes alphabet) (b : Bit entries lanes digits) : Int :=
  let value := localized input a b.1
  let magnitude := if b.2.1 then (-value).toNat else value.toNat
  if Nat.testBit magnitude b.2.2.val then 1 else 0

def bitCoefficient {entries lanes digits : Nat} (b : Bit entries lanes digits) : Int :=
  if b.2.1 then -(2 ^ b.2.2.val : Int) else 2 ^ b.2.2.val

def scaleCount (m : Nat) (xi : Real) : Nat :=
  sInf {n : Nat | Real.rpow (m : Real) xi ≤ Real.rpow (m : Real) (-xi) * 2 ^ n}

def slotCount (m : Nat) (xi : Real) : Nat := 2 * m * scaleCount m xi

def minimumSpeed (q m : Nat) (xi : Real) : Real :=
  1 / (100 * (q : Real) * (slotCount m xi : Real))

def windowCount (q m : Nat) (xi : Real) : Nat :=
  sInf {n : Nat | 32 < (2 : Real) ^ n * minimumSpeed q m xi}

abbrev Pad (entries lanes digits q m : Nat) (xi : Real) :=
  Bit entries lanes digits × Fin (windowCount q m xi) × Fin (scaleCount m xi)

def windowSpeed {entries lanes digits q m : Nat} {xi : Real}
    (a : Pad entries lanes digits q m xi) : Real :=
  (2 : Real) ^ a.2.1.val * minimumSpeed q m xi

def dyadicScale {entries lanes digits q m : Nat} {xi : Real}
    (a : Pad entries lanes digits q m xi) : Real :=
  Real.rpow (m : Real) (-xi) * (2 : Real) ^ a.2.2.val

abbrev Assignments (E : Type) (entries lanes digits q m : Nat) (xi : Real)
    (alphabet : Job entries lanes → Fin 3 → Finset Int) :=
  LocalAssignments E entries lanes alphabet × (Pad entries lanes digits q m xi → Fin q)

def padValue {E : Type} {entries lanes digits q m : Nat} {xi : Real}
    {alphabet : Job entries lanes → Fin 3 → Finset Int}
    (a : Assignments E entries lanes digits q m xi alphabet)
    (id : Pad entries lanes digits q m xi) : Int := (a.2 id).val

def lowSignal {E : Type} {entries lanes digits q m : Nat} {xi : Real}
    {alphabet : Job entries lanes → Fin 3 → Finset Int}
    (r₀ : Nat) (input : Job entries lanes → E → Int)
    (a : Assignments E entries lanes digits q m xi alphabet)
    (id : Pad entries lanes digits q m xi) : Int :=
  (q : Int) ^ r₀ * bitValue input a.1 id.1 + padValue a id

def lowDestination (m : Nat) (M₀ : Real) (D : Plane) : Plane :=
  ((m : Real) * M₀) ^ (40 : Nat) • D

def sourceDestination : Plane :=
  WithLp.toLp 2 (fun i => if i.val = 0 then 1 else 0)

def lowBand {entries lanes digits q m : Nat} {xi : Real}
    (id : Pad entries lanes digits q m xi) : Real × Real :=
  let s := dyadicScale id * windowSpeed id / 8
  (s, (q : Real) * s)

def paddedView {E : Type} {entries lanes digits q m : Nat} {xi : Real}
    {alphabet : Job entries lanes → Fin 3 → Finset Int}
    (V : View E) (input : Job entries lanes → E → Int)
    (holdings : Job entries lanes → Fin 4 → Finset Plane)
    (r₀ : Nat) (M₀ : Real) :
    View (Assignments E entries lanes digits q m xi alphabet) :=
  let localV := localizationView V input holdings
  ((localV.comap Prod.fst).combine
    (View.join fun id : Pad entries lanes digits q m xi =>
      (View.copies (holdings id.1.1 0) (fun a => padValue a id)).combine
        (View.copies {lowDestination m M₀ sourceDestination}
          (fun a => (lowSignal r₀ input a id : ZMod q))))).center

end EnePaper.HighDigitInputs
