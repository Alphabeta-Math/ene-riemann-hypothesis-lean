import Mathlib
import Personal.HighDigitInputDefinitions

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

/-!
Explicit source clock geometry from §§13.4 and 15.1 of hexagon:2612.02867v1.
New local definitions. Parameter positivity, admissible packet selection,
asymptotic order, fan-wall estimates and the source-selected seed binding are
not assumed by this file and still require their actual suppliers.
-/

noncomputable section
namespace EnePaper.HighDigitGeometry

open EnePaper.FiniteRead
local instance (p : Prop) : Decidable p := Classical.propDecidable p

structure Parameters where
  m : Nat
  N : Nat
  j : Nat
  Rstar : Real
  Cf : Real

def Parameters.R (p : Parameters) : Real := p.Rstar * ((p.N - p.j : Nat) : Real) ^ (4 : Nat)
def Parameters.B (p : Parameters) : Real := Real.rpow p.R p.Cf
def Parameters.M₀ (p : Parameters) : Real := p.B ^ (210 : Nat)
def Parameters.U (p : Parameters) : Real := p.B ^ (130 : Nat)
def Parameters.g (p : Parameters) : Real := p.B ^ (-200 : Int)
def Parameters.binWidth (p : Parameters) : Real := p.B ^ (-250 : Int)
@[irreducible] def Parameters.binCount (p : Parameters) : Nat := Nat.ceil (2 * p.U / p.binWidth)
def Parameters.endpoint (p : Parameters) (i : Nat) : Real :=
  -p.U + (i : Real) * (2 * p.U / p.binCount)
def Parameters.bin (p : Parameters) (i : Fin p.binCount) : Set Real :=
  Set.Icc (p.endpoint i.val) (p.endpoint (i.val + 1))

structure Packet where
  parameters : Parameters
  ix : Fin parameters.binCount
  iy : Fin parameters.binCount
  iw : Fin parameters.binCount
  phase : Real

def Packet.a (p : Packet) : Real := p.parameters.endpoint (p.ix.val + 1)
def Packet.gap (p : Packet) : Real := p.parameters.endpoint p.iy.val - p.a
def Packet.u (p : Packet) : Real := (p.parameters.m : Real) * p.parameters.M₀
def Packet.Z₀ (p : Packet) : Real := p.u ^ (60 : Nat)
def Packet.ell (p : Packet) (P : Plane) : Real := (P 1 - p.a * P 0) / p.gap
def Packet.H₀ (p : Packet) (P : Plane) : Real := 10 * max (p.ell P) 0
def Packet.clock (p : Packet) (P : Plane) : Real :=
  max (-10) (min 10 (P 0 / max (p.ell P) (‖P‖ / (100 * p.parameters.M₀))))
def Packet.arcPairs (p : Packet) : Nat := Nat.ceil (Real.pi * p.u ^ (30 : Nat))
def Packet.baseAngle (p : Packet) (i : Nat) : Real :=
  p.phase + (i : Real) / (p.arcPairs : Real) * Real.pi
def Packet.liftRay (p : Packet) (theta : Real) : Real :=
  theta - (2 * Real.pi) * (Int.floor ((theta - p.phase) / (2 * Real.pi)) : Real)
def Packet.cuts (p : Packet) : Finset Real :=
  insert (p.liftRay (Real.arctan (p.parameters.endpoint p.iw.val)))
    (insert (p.liftRay (Real.arctan (p.parameters.endpoint (p.iw.val + 1))))
      (Finset.image p.baseAngle (Finset.range (2 * p.arcPairs + 1))))
def Packet.cells (p : Packet) : Nat := p.cuts.card - 1
def Packet.angle (p : Packet) : Fin p.cuts.card → Real := p.cuts.orderEmbOfFin rfl
def Packet.leftBoundary (p : Packet) (c : Fin p.cells) : Fin p.cuts.card :=
  ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.sub_le _ _)⟩
def Packet.rightBoundary (p : Packet) (c : Fin p.cells) : Fin p.cuts.card :=
  ⟨c.val + 1, by have hc := c.isLt; change c.val < p.cuts.card - 1 at hc; omega⟩
def Packet.antipodalIndex (p : Packet) : Nat :=
  (p.cuts.filter (fun theta => theta < p.phase + Real.pi)).card
def orient (theta : Real) (P : Plane) : Real := Real.cos theta * P 1 - Real.sin theta * P 0
def Packet.closedCell (p : Packet) (c : Fin p.cells) : Set Plane :=
  {P | 0 ≤ orient (p.angle (p.leftBoundary c)) P ∧
    orient (p.angle (p.rightBoundary c)) P ≤ 0}
def Packet.openCell (p : Packet) (c : Fin p.cells) : Set Plane :=
  {P | 0 < orient (p.angle (p.leftBoundary c)) P ∧
    orient (p.angle (p.rightBoundary c)) P < 0}
def Packet.sampleAngle (p : Packet) (c : Fin p.cells) : Real :=
  (p.angle (p.leftBoundary c) + p.angle (p.rightBoundary c)) / 2
/-- A concrete permitted choice of the source's arbitrary unit sample. -/
def Packet.sample (p : Packet) (c : Fin p.cells) : Plane :=
  WithLp.toLp 2 (fun i => if i.val = 0 then Real.cos (p.sampleAngle c) else Real.sin (p.sampleAngle c))
def Packet.time (p : Packet) (c : Fin p.cells) : Real := p.clock (p.sample c)
def Packet.ends (p : Packet) : Finset (Fin p.cells) :=
  Finset.univ.filter fun c => ∀ P ∈ p.closedCell c, P ≠ 0 →
    0 < P 0 ∧ P 1 / P 0 ∈ p.parameters.bin p.iw

end EnePaper.HighDigitGeometry
