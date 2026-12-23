import Personal.SourceSeedFactory
/-! Definitional comparison of the two factories' common angular geometry. -/
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
namespace EnePaper.SourcePath

theorem seed_geometry_projection (q : Nat) (hq : Nat.Prime q) (n : Nat)
    (B A : Real) (k : Nat) (low : Bool) :
    let live := (liveSeed q hq n B A k low).inputs
    let fewer := fewerSeed q hq n B A k low
    live.2.2 = fewer.2.2 := by
  rfl

#print axioms seed_geometry_projection

end EnePaper.SourcePath
