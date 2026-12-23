import Mathlib
import Personal.HighDigitRecurrenceDefinitions
import Personal.HighDigitGeometryDefinitions

/-!
Explicit q-power representative alphabets and finite wall vertices from the
proof of Lemma 13.3, hexagon:2612.02867v1, paper.tex 4673–4776.
New local definitions. This is not an assumed fan existence or pricing result.
The required choices of heights, slack, M and Mprime, their error/width bounds
and source standing geometry remain proof and source-binding obligations.
-/

noncomputable section
namespace EnePaper.HighDigitFanPolicy

open EnePaper.FiniteRead
open EnePaper.HighDigitRecurrence

def point (s r : Real) : Plane := WithLp.toLp 2 ![s, r]
def rotate (theta : Real) (P : Plane) : Plane :=
  point (Real.cos theta * P 0 - Real.sin theta * P 1)
    (Real.sin theta * P 0 + Real.cos theta * P 1)

def normal (theta : Real) : Plane :=
  let denominator := max |Real.sin theta| |Real.cos theta|
  point (-Real.sin theta / denominator) (Real.cos theta / denominator)

def square (D₀ : Real) : Finset Plane :=
  Finset.univ.image (fun sign : Bool × Bool =>
    point (if sign.1 then D₀ else -D₀) (if sign.2 then D₀ else -D₀))

/-- The endpoints and intervening corners of the three-sided square path.
`upper=true` gives R; `upper=false` gives L with the negative normal. -/
def sweep (M D₀ theta : Real) (upper : Bool) : Finset Plane := by
  classical
  let corners : Finset Real := {-Real.pi / 4, Real.pi / 4}
  let included := corners.filter (fun a => if upper then theta ≤ a else a ≤ theta)
  let endpoint := if upper then Real.pi / 2 else -Real.pi / 2
  let vertices := insert theta (insert endpoint included)
  exact insert 0 (vertices.biUnion fun a =>
    (square D₀).image (fun b => (if upper then M else -M) • normal a + b))

def binaryWall (M Mprime : Real) : Finset Plane :=
  {point (-Mprime) (20 * M), point (-Mprime) (-20 * M)}

/-- `left` and `right` are the actual consecutive global ray angles, with
the first ray at phase and the antipodal ray at phase+pi. -/
def holding {cells : Nat} (phase : Real) (antipodal : Nat)
    (left right : Fin cells → Real) (base : Finset Plane)
    (M Mprime D₀ : Real) (c : Fin cells) : Finset Plane := by
  classical
  let firstHalf := c.val < antipodal
  let middle := phase + (if firstHalf then 1 else 3) * Real.pi / 2
  let firstCell := if firstHalf then c.val = 0 else c.val = antipodal
  let lastCell := if firstHalf then c.val + 1 = antipodal else c.val + 1 = cells
  let leftWall := if firstCell then {0} else sweep M D₀ (left c - middle) false
  let rightWall := if lastCell then {0} else sweep M D₀ (right c - middle) true
  exact insert 0 (base ∪ ((binaryWall M Mprime ∪ leftWall ∪ rightWall).image (rotate middle)))

def exponent (q : Nat) (height slack : Real) : Nat :=
  Nat.ceil ((height + slack) / Real.log (q : Real))

def alphabet (q halfExponent interiorExponent index : Nat) : Finset Int :=
  Finset.Ico 0 ((q : Int) ^ (if index = 0 then halfExponent else interiorExponent))

def localizationAlphabet (q entries lanes : Nat)
    (halfExponent interiorExponent : HighDigitInputs.Job entries lanes → Nat) :
    HighDigitInputs.Job entries lanes → Fin 3 → Finset Int :=
  fun job i => alphabet q (halfExponent job) (interiorExponent job) i.val

def sourceSpec (q : Nat) (hq : Nat.Prime q) (p : HighDigitGeometry.Packet)
    (antipodalPositive : 0 < p.antipodalIndex)
    (antipodalInside : p.antipodalIndex < p.cells)
    (base : Finset Plane) (height halfHeight slack M Mprime : Real) : FanSpec p.cells where
  cellsAtLeastTwo := by omega
  antipodal := p.antipodalIndex
  antipodalPositive := antipodalPositive
  antipodalInside := antipodalInside
  alphabet := fun i => alphabet q (exponent q height slack) (exponent q halfHeight slack) i.val
  nonempty := by
    intro i
    apply Finset.nonempty_Ico.mpr
    apply pow_pos
    exact_mod_cast hq.pos
  holdings := holding p.phase p.antipodalIndex
    (fun c => p.angle (p.leftBoundary c)) (fun c => p.angle (p.rightBoundary c))
    base M Mprime p.Z₀
  containsOrigin := by intro c; exact Finset.mem_insert_self _ _

end EnePaper.HighDigitFanPolicy
