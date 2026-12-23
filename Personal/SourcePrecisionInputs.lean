import Personal.SourceLaneProducer
/-! Definition-only inputs for §15.7. The data below preserve the order of the
precision choices. The split-count choice uses the emitted calls of the source traversal. -/

noncomputable section
namespace EnePaper.SourcePath

def slotSpec (q : Nat) (xi Ck : Real) : Prop :=
  0 < Ck ∧ ∃ m₀ : Nat, ∀ e : Nat,
    let m := q ^ e
    max 2 m₀ ≤ m →
      (HighDigitInputs.slotCount m xi : Real) ≤ Ck * (m : Real) * Real.log (m : Real)

def slotMultiplier (q : Nat) (xi : Real) : Real :=
  @Classical.epsilon Real ⟨1⟩ (slotSpec q xi)

/-- Fixed upstream parameters, uniform over the high-digit range before the
precision choices. The candidate itself supplies the main-call tolerance.
This predicate is used only to define the choice, and no endpoint assumes it. -/
def splitSpec {q : Nat} (hq : Nat.Prime q) (xi Rstar Cf Cs : Real) : Prop :=
  0 < Cs ∧ ∃ m₀ : Nat, ∀ e N j r₀ n : Nat,
    let m := q ^ e
    max 2 m₀ ≤ m → m ≤ j → j < N → N ≤ 2 * j → N ≤ m ^ 2 → 0 < n →
    ∀ (phase : Nat → Real) (fraction : Nat → Nat → Set.Icc (0 : Real) 1),
      let program := runFromLive (n := n) hq m r₀ j N xi Rstar Cf Cs phase fraction
      (program.run.mainSplits : Real) ≤ Real.exp (Cs * Real.log (m : Real) ^ (2 : Nat))

def splitMultiplier {q : Nat} (hq : Nat.Prime q) (xi Rstar Cf : Real) : Real :=
  @Classical.epsilon Real ⟨1⟩ (splitSpec hq xi Rstar Cf)

def admitsCr (q : Nat) (Ck Cstar Cr : Real) : Prop :=
  Cstar * Ck + 1 < Cr * Real.log (q : Real)

def admitsCN (Ck Cr CN : Real) : Prop :=
  4 * Ck * (Cr + 1) < CN

def precisionOrder (q : Nat) (Ck Cstar : Real) (body : Real → Real → Prop) : Prop :=
  ∀ Cr, admitsCr q Ck Cstar Cr → ∀ CN, admitsCN Ck Cr CN → body Cr CN

def runAtPrecision {q n : Nat} (hq : Nat.Prime q) (m j : Nat)
    (xi Rstar Cf Cs Cr CN : Real) (phase : Nat → Real)
    (fraction : Nat → Nat → Set.Icc (0 : Real) 1) : LaneProgram q n :=
  let r₀ := Nat.ceil (Cr * Real.log (m : Real) ^ (3 : Nat))
  let N := (Int.ceil (CN * (m : Real) * Real.log (m : Real) ^ (4 : Nat))).toNat
  runFromLive hq m r₀ j N xi Rstar Cf Cs phase fraction

def PathStep.logScalar (step : PathStep) : Real :=
  match step with
  | .scale c => Real.log (max 1 (c.natAbs : Real))
  | _ => 0

def PathStep.actualArity : PathStep → Option Nat
  | .sum arity _ => some arity
  | .emptySum => some 0
  | _ => none

def PathStep.lookupFan {q n : Nat} (run : Run q n) : PathStep → Option (Emission q n)
  | .fan offset _ => run.findFan offset
  | _ => none

#print axioms slotMultiplier
#print axioms splitSpec
#print axioms splitMultiplier
#print axioms precisionOrder
#print axioms runAtPrecision
#print axioms LaneProgram.terminalPaths
#print axioms LaneProgram.splitInputPaths
#print axioms PathStep.lookupFan

end EnePaper.SourcePath
