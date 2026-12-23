import Mathlib
import Personal.HighDigitGeometryDefinitions

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

/-!
The full unit-sample choice permitted by §15.1 of hexagon:2612.02867v1.
This new local definition supplements the midpoint convenience definition;
it does not restrict source endpoints to that particular sample.
No clock bound, source construction or paper theorem is assumed.
-/

noncomputable section
namespace EnePaper.HighDigitGeometry

structure UnitSampleData (Cell : Type) (region : Cell → Set FiniteRead.Plane) where
  direction : Cell → FiniteRead.Plane
  unit (c : Cell) : ‖direction c‖ = 1
  inCell (c : Cell) : direction c ∈ region c

abbrev UnitSamples (p : Packet) := UnitSampleData (Fin p.cells) p.closedCell

def UnitSamples.time {p : Packet} (sample : UnitSamples p) (c : Fin p.cells) : Real :=
  p.clock (sample.direction c)

end EnePaper.HighDigitGeometry
