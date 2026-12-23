import Personal.SourceSeedFactory
import Personal.RegisteredSeedContextDefinitions
import Personal.SourceFanConstructionDefinitions
import Personal.SeedViewBridgeDefinitions

/-! Exact initial/final retained views of the registered source seed factory.
Extra tensors may depend on every original seed label, but not on the fresh
split choices. This defines an interval predicate, not an interval theorem. -/
noncomputable section
namespace EnePaper.SourceSeedPrice

open SourcePath (Point Plan Env Word Perm)

abbrev Labels (q : Nat) (hq : Nat.Prime q) (n : Nat) (B A : Real) (k : Nat) (low : Bool) :=
  RegisteredSeedContext.center q hq n low
    (SourcePath.liveSeed q hq n B A k low).1.1

def centerFintype {q n : Nat} (hq : Nat.Prime q) (low : Bool) (moduli : List Nat) :
    Fintype (RegisteredSeedContext.center q hq n low moduli) :=
  RegisteredSeedContext.centerFintype q hq n low moduli

abbrev OldLabels (q : Nat) (hq : Nat.Prime q) (n : Nat) (low : Bool) :=
  RegisteredSeedContext.center q hq n low []

def oldLabels {q n : Nat} {hq : Nat.Prime q} {B A : Real} {k : Nat} {low : Bool}
    (a : Labels q hq n B A k low) : OldLabels q hq n low :=
  (a.1, a.2.1, a.2.2.1, fun d => Fin.elim0 d)

def viewOfLegs (q : Nat) (hq : Nat.Prime q) (n : Nat) (B A : Real) (k : Nat) (low : Bool)
    (legs : List (SourcePath.Leg q n)) : FiniteRead.View (Labels q hq n B A k low) :=
  let program : SourcePath.Seed q n := SourcePath.liveSeed q hq n B A k low
  let env : Labels q hq n B A k low → Env q n :=
    RegisteredSeedContext.environment q hq n low program.1.1
  SeedViewBridge.ofIntegerLegs (E := Labels q hq n B A k low)
    (legs.map (fun leg => (leg.1, fun a => leg.2 (env a))))

def initialView (q : Nat) (hq : Nat.Prime q) (n : Nat) (B A : Real) (k : Nat) (low : Bool) :
    FiniteRead.View (Labels q hq n B A k low) :=
  viewOfLegs q hq n B A k low (RegisteredSeedContext.initialLegs q hq n B A k low)

def finalView (q : Nat) (hq : Nat.Prime q) (n : Nat) (B A : Real) (k : Nat) (low : Bool) :
    FiniteRead.View (Labels q hq n B A k low) :=
  viewOfLegs q hq n B A k low (SourcePath.liveSeed q hq n B A k low).1.2

/-- Same source nominal increase in every controlled old-seed context.
All fresh labels already occur at the central point in both views. -/
def priceInterval {coeff : Type} [CommRing coeff] (value : FixedContext.Values coeff)
    (q : Nat) (hq : Nat.Prime q) (n : Nat) (B A : Real) (k : Nat) (low : Bool)
    (nominal perLaneError : Real) : Prop :=
  let program : SourcePath.Seed q n := SourcePath.liveSeed q hq n B A k low
  letI : Fintype (Labels q hq n B A k low) := centerFintype (q := q) (n := n) hq low program.1.1
  ∀ (sites : Finset FiniteRead.Plane) (dim : ↥sites → Nat)
    (extra : OldLabels q hq n low → ((s : ↥sites) → Fin (dim s)) → coeff),
    (∃ a c, extra a c ≠ 0) →
    SourceFanConstruction.controlledCost (k := coeff) (E := Labels q hq n B A k low) value (finalView q hq n B A k low)
      sites dim (fun a => extra (oldLabels (q := q) (n := n) (hq := hq) (B := B) (A := A) (k := k) (low := low) a)) -
    SourceFanConstruction.controlledCost (k := coeff) (E := Labels q hq n B A k low) value (initialView q hq n B A k low)
      sites dim (fun a => extra (oldLabels (q := q) (n := n) (hq := hq) (B := B) (A := A) (k := k) (low := low) a)) ∈
        Set.Icc (nominal : EReal) ((nominal + (n : Real) * perLaneError : Real) : EReal)

#print axioms initialView
#print axioms finalView
#print axioms priceInterval
end EnePaper.SourceSeedPrice
