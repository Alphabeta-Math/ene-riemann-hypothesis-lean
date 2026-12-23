import Mathlib
import Personal.HighDigitFanPolicyDefinitions
import Personal.IntegerSplitDefinitions

/-!
The concrete simultaneous-fan construction of hexagon:2612.02867v1,
Lemma 13.3 and its proof (paper.tex 4656–4776), with the owner-approved
nonnegative input log-width convention. This defines the shared source
exponent through the uniform specification of that fan construction itself.
It does not select the exponent from a later circuit's desired conclusion.

No existence, pricing, width, confinement or specification theorem is assumed.
Proving existence of an exponent satisfying exponentSpec for large fixed q is
an upstream obligation of Lemma 13.3's construction proof. The Hilbert choice
below is a definition, not that proof. External imports are pinned Mathlib;
local dependencies contain attributed definitions only, as in INSPIRATION.md.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

noncomputable section
namespace EnePaper.SourceFanConstruction

open EnePaper.FiniteRead
local instance (p : Prop) : Decidable p := Classical.propDecidable p

structure Geometry where
  cells : Nat
  atLeastTwo : 2 ≤ cells
  antipodal : Nat
  positive : 0 < antipodal
  inside : antipodal < cells
  ray : Fin (cells + 1) → Real
  increasing : StrictMono ray
  fullTurn : ray (Fin.last cells) = ray 0 + 2 * Real.pi
  opposite : ray ⟨antipodal, by omega⟩ = ray 0 + Real.pi

def Geometry.openCell (g : Geometry) (c : Fin g.cells) : Set Plane :=
  {P | 0 < HighDigitGeometry.orient (g.ray c.castSucc) P ∧
    HighDigitGeometry.orient (g.ray c.succ) P < 0}

def Q (g : Geometry) (h D₀ epsilon : Real) : Real :=
  (2 + h) * (g.cells : Real) * D₀ / epsilon

def slack (A : Real) (g : Geometry) (h D₀ epsilon : Real) : Real :=
  8 * A * Real.log (Q g h D₀ epsilon)

def firstSize (q : Nat) (A : Real) (g : Geometry) (h D₀ epsilon : Real) : Nat :=
  q ^ HighDigitFanPolicy.exponent q h (slack A g h D₀ epsilon)

def halfHeight (q : Nat) (A : Real) (g : Geometry) (h D₀ epsilon : Real) : Real :=
  Real.log ((firstSize q A g h D₀ epsilon : Real) + Real.exp h)

def alphabet (q : Nat) (A : Real) (g : Geometry) (h D₀ epsilon : Real)
    (i : Fin (g.cells - 1)) : Finset Int :=
  HighDigitFanPolicy.alphabet q
    (HighDigitFanPolicy.exponent q h (slack A g h D₀ epsilon))
    (HighDigitFanPolicy.exponent q (halfHeight q A g h D₀ epsilon)
      (slack A g h D₀ epsilon)) i.val

def supplementary (A : Real) (g : Geometry) (h D₀ epsilon : Real)
    (c : Fin g.cells) : Finset Plane :=
  let x := Q g h D₀ epsilon
  HighDigitFanPolicy.holding (g.ray 0) g.antipodal
    (fun c => g.ray c.castSucc) (fun c => g.ray c.succ) ∅
    (Real.rpow x A) (Real.rpow x (4 * A)) D₀ c

def binarySites (A : Real) (g : Geometry) (h D₀ epsilon : Real)
    (negative : Bool) : Finset Plane :=
  let x := Q g h D₀ epsilon
  insert 0 ((HighDigitFanPolicy.binaryWall (Real.rpow x A)
    (Real.rpow x (4 * A))).image
      (HighDigitFanPolicy.rotate (g.ray 0 + (if negative then 3 else 1) * Real.pi / 2)))

abbrev Assignments (E : Type) (q : Nat) (A : Real) (g : Geometry)
    (h D₀ epsilon : Real) :=
  E × ((i : Fin (g.cells - 1)) → {z : Int // z ∈ alphabet q A g h D₀ epsilon i})

def choice {E : Type} {q : Nat} {A : Real} {g : Geometry} {h D₀ epsilon : Real}
    (a : Assignments E q A g h D₀ epsilon) (i : Nat) : Int :=
  if hi : i < g.cells - 1 then (a.2 ⟨i, hi⟩).val else 0

def output {E : Type} {q : Nat} {A : Real} {g : Geometry} {h D₀ epsilon : Real}
    (x : E → Int) (a : Assignments E q A g h D₀ epsilon) (c : Fin g.cells) : Int :=
  IntegerSplit.successiveDifference (x a.1) (choice a) g.antipodal g.cells c.val

def read {E : Type} (q : Nat) (A : Real) (g : Geometry) (h D₀ epsilon : Real)
    (V : View E) (U : Finset Plane) (x : E → Int) :
    View (Assignments E q A g h D₀ epsilon) :=
  let half : Assignments E q A g h D₀ epsilon → Int := fun a => choice a 0
  let keep : View (Assignments E q A g h D₀ epsilon) :=
    (V.comap Prod.fst).combine
      ((View.copies (U ∪ binarySites A g h D₀ epsilon false) half).combine
        (View.copies (U ∪ binarySites A g h D₀ epsilon true) (fun a => x a.1 - half a)))
  (keep.combine (View.join fun c =>
    View.copies (U ∪ supplementary A g h D₀ epsilon c) (fun a => output x a c))).center

/-- An arbitrary additional tensor may be controlled by the complete old
central assignment, as permitted in §10. This is a definition, not soundness. -/
def controlledCost {k E : Type} [CommRing k] [Fintype E]
    (value : FixedContext.Values k) (W : View E) (S : Finset Plane)
    (dim : ↥S → Nat) (extra : E → ((s : ↥S) → Fin (dim s)) → k) : EReal :=
  let V := W.center
  let I := ↥V.sites
  let L (s : I) := V.LocalAlphabet s.val
  letI (s : I) : Fintype (L s) := Fintype.ofFinite _
  let size : I ⊕ ↥S → Nat := Sum.elim (fun s => Fintype.card (L s)) dim
  let T : FixedContext.Tensor k (I ⊕ ↥S) :=
    ⟨size, fun a => Finset.sum Finset.univ (fun e : E =>
      if ∀ s : I, (Fintype.equivFin (L s)).symm (a (.inl s)) =
          Quotient.mk (V.localSetoid s.val) e
      then extra e (fun s => a (.inr s)) else 0)⟩
  FixedContext.placedValue value
    (Sum.elim (fun s : I => (s.val 0, s.val 1)) (fun s : ↥S => (s.val 0, s.val 1))) T

def contextInterval {k : Type} [CommRing k]
    (value : FixedContext.Values k) (q : Nat) (A : Real) (g : Geometry)
    (h D₀ epsilon nominal : Real) (U : Finset Plane) : Prop :=
  ∀ (E : Type) [Fintype E] [Nonempty E] (V : View E) (x : E → Int),
    (∀ e, |(x e : Real)| ≤ Real.exp h) →
    (∀ P ∈ U, V.center.Holds P x) →
    ∀ (S : Finset Plane) (dim : ↥S → Nat)
      (extra : E → ((s : ↥S) → Fin (dim s)) → k),
      (∃ e a, extra e a ≠ 0) →
      letI : Fintype (Assignments E q A g h D₀ epsilon) := Fintype.ofFinite _
      controlledCost value (read q A g h D₀ epsilon V U x) S dim
        (fun a => extra a.1) - controlledCost value V S dim extra ∈
          Set.Icc (nominal : EReal) ((nominal + epsilon : Real) : EReal)

/-- The full source fan specification, independently of any later seed circuit. -/
def exponentSpec (q : Nat) (hq : Nat.Prime q) (A : Real) : Prop :=
  1 ≤ A ∧ ∃ (Cwidth Cradius : Real) (Cpoints : Nat),
    0 ≤ Cwidth ∧ 0 ≤ Cradius ∧
    ∀ (g : Geometry) (h D₀ epsilon : Real),
      0 ≤ h → 1 ≤ D₀ → 0 < epsilon → epsilon ≤ 1 →
      (∀ c, (supplementary A g h D₀ epsilon c).card ≤ Cpoints ∧
        (∀ P ∈ supplementary A g h D₀ epsilon c,
          ‖P‖ ≤ Real.rpow (Q g h D₀ epsilon) Cradius) ∧
        ∀ P ∉ g.openCell c, D₀ * ‖P‖ ≤ support (supplementary A g h D₀ epsilon c) P) ∧
      (∀ (E : Type) (x : E → Int),
        (∀ e, |(x e : Real)| ≤ Real.exp h) →
        ∀ (a : Assignments E q A g h D₀ epsilon) (c : Fin g.cells),
          |(output x a c : Real)| ≤ Real.exp (h + Cwidth * Real.log (Q g h D₀ epsilon))) ∧
      ∀ U : Finset Plane, (0 : Plane) ∈ U →
        ∃ nominal : Real,
          contextInterval FixedContext.H q A g h D₀ epsilon nominal U ∧
          contextInterval (FixedContext.J q hq) q A g h D₀ epsilon nominal U

noncomputable def exponent (q : Nat) (hq : Nat.Prime q) : Real :=
  @Classical.epsilon Real ⟨1⟩ (exponentSpec q hq)

end EnePaper.SourceFanConstruction
