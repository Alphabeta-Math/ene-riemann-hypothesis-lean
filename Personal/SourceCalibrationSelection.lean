import Personal.SourceGroupedPaths
import Personal.SourcePrecisionInputs
/-!
Root's concrete source-constant selection for §15.7. Resource predicates are
on the actual constructed lane program and its generated paths. No arbitrary
bookkeeping producer, path list or desired bit identity selects the constants.
All existence/specification and source-erasure obligations remain unproved.
This draft is not a paper endpoint or an assumed proof supplier.
-/
noncomputable section
namespace EnePaper.SourcePathCalibration

open SourcePath
open SourceGroupedPaths (Step resourcePaths edgeCount)

def logM (m : Nat) : Real := Real.log (m : Real)

abbrev slotSpec := SourcePath.slotSpec
abbrev slotMultiplier := SourcePath.slotMultiplier

/-- The actual declared envelope used by emit to size later alphabets,
not just an upper bound on the evaluated integer outputs. -/
def storedFanMagnitude (q : Nat) (A : Real) (cells : Nat) (h D epsilon : Real) : Real :=
  let Q := (2 + h) * (cells : Real) * D / epsilon
  let slack := 8 * A * Real.log Q
  let first := SourcePath.modulus q (Real.exp h) slack
  let half := Real.exp h + (first : Real)
  let interior := SourcePath.modulus q half slack
  (interior : Real) + half

def fanFactorSpec (q : Nat) (hq : Nat.Prime q) (factor : Real) : Prop :=
  0 ≤ factor ∧ ∀ (cells : Nat) (h D epsilon : Real),
    2 ≤ cells → 0 ≤ h → 1 ≤ D → 0 < epsilon → epsilon ≤ 1 →
      storedFanMagnitude q (SourceFanConstruction.exponent q hq) cells h D epsilon ≤
        Real.exp (h + factor * Real.log ((2 + h) * (cells : Real) * D / epsilon))

/-- A fixed conservative candidate for the two q-power ceiling rounds.
Its uniform stored-envelope specification is an explicit proof obligation. -/
def fanFactor (q : Nat) (hq : Nat.Prime q) : Real :=
  16 * max 0 (SourceFanConstruction.exponent q hq) + 4 * (q : Real) + 10

structure Parameters where
  Cs : Real
  Cstar : Real

def Parameters.tolerance (p : Parameters) (m : Nat) : Real :=
  Real.exp (-(p.Cs + 1) * logM m ^ 2)

/-- Terminal q shifts are outside the internal resource paths. Pure sums
are grouped by the actual constructors; their original additive-node count
is retained in the overhead. All main fan roots are covered, including
outputs later dropped by a projection. -/
def scalarLogWeight : Step → Real
  | .operation (.scale z) => Real.log (max 1 (z.natAbs : Real))
  | _ => 0

/-- Every fan edge uses its actual emission's cell count and wall, with the
source provisional width m^4. No alphabet length is used as a split count. -/
def stepOverhead {q n : Nat} (hq : Nat.Prime q) (p : Parameters) (m : Nat)
    (program : LaneProgram q n) (step : Step) : Real :=
  scalarLogWeight step + match step with
  | .sum terms nodes _ => Real.log (max 1 ((terms + nodes : Nat) : Real))
  | .operation (.scale _) => Real.log 2
  | .operation (.letter _) => Real.log ((q : Real) + 4)
  | .operation (.fan offset _) =>
      match program.run.findFan offset with
      | none => (m : Real) ^ 4
      | some event =>
          max 0 (fanFactor q hq) * Real.log
            ((2 + (m : Real) ^ 4) * (event.ref.cells : Real) * event.wall /
              p.tolerance m)
  | _ => 0

/-- The bit positions use exactly the post-localization magnitude stored
by prepare. Anchor and packet seed magnitudes are paid in addition, since a
single dependency path can carry an anchor and an external bit coefficient. -/
def localizedOverhead {q n : Nat} (program : LaneProgram q n) : Real :=
  (program.seedMagnitudes.map (fun data =>
    let magnitude := data.2
    let positions := 1 + Nat.log 2 (Nat.ceil magnitude)
    Real.log (max 1 magnitude) +
      Real.log (max 1 ((2 : Real) ^ positions)))).foldl max 0

def originalSeedMagnitudes {q n : Nat} (program : LaneProgram q n) : List Real :=
  (program.underlyingSeed.2.1.flatMap (fun packet =>
    let (_, _, _, iw, x, _, y, _, w, _) := packet
    [x.2.1, y.2.1, (w iw).2.1])) ++
  (program.packets.flatMap (fun packet =>
    [packet.seedAnchorMagnitude, packet.seedPacketMagnitude]))

def seedOverhead {q n : Nat} (program : LaneProgram q n) : Real :=
  localizedOverhead program +
    ((originalSeedMagnitudes program).map (fun magnitude =>
      Real.log (max 1 magnitude))).foldl max 0

/-- The source charges the final sum across restored packets separately
from the internal correction paths and terminal q-power scalings. -/
def terminalOverhead {q n : Nat} (program : LaneProgram q n) : Real :=
  Real.log (max 1 ((1 + program.packets.length : Nat) : Real))

def referencesRealSplits {q n : Nat} (program : LaneProgram q n) : Prop :=
  ∀ path ∈ resourcePaths program, ∀ offset cell,
    Step.operation (.fan offset cell) ∈ path →
      ∃ event ∈ program.run.emissions,
        event.ref.offset = offset ∧ cell < event.ref.cells

/-- These are resource properties to be proved about one fixed, fully
constructed source program. They are not extra assumptions of its endpoints. -/
def spec (q : Nat) (hq : Nat.Prime q) (xi Rstar Cf : Real) (p : Parameters) : Prop :=
  0 < p.Cs ∧ 0 < p.Cstar ∧ fanFactorSpec q hq (fanFactor q hq) ∧
  ∃ (Cpath Cweight Cseed : Real) (seedPower m₀ : Nat),
    0 < Cpath ∧ 0 < Cweight ∧ 0 ≤ Cseed ∧
    ∀ (e N j r₀ n : Nat), let m := q ^ e
      max 2 m₀ ≤ m → m ≤ j → N ≤ 2 * j → j < N → N ≤ m ^ 2 → 0 < n →
      ∀ (phase : Nat → Real) (fraction : Nat → Nat → Set.Icc (0 : Real) 1),
        let program := runFromLive (q := q) (n := n) hq m r₀ j N xi Rstar Cf p.Cs phase fraction
        (program.run.mainSplits : Real) ≤ Real.exp (p.Cs * logM m ^ 2) ∧
        SourceGroupedPaths.complete program ∧ referencesRealSplits program ∧
        0 ≤ seedOverhead program ∧ 0 ≤ terminalOverhead program ∧
        seedOverhead program + terminalOverhead program ≤ Cseed * logM m ^ seedPower ∧
        ∀ path ∈ resourcePaths program,
          (edgeCount path : Real) ≤ Cpath * (HighDigitInputs.slotCount m xi : Real) ∧
          (path.map scalarLogWeight).sum ≤
            Cweight * (HighDigitInputs.slotCount m xi : Real) *
              Real.log (2 * (HighDigitInputs.slotCount m xi : Real)) ∧
          (path.map (stepOverhead hq p m program)).sum ≤
            p.Cstar * (HighDigitInputs.slotCount m xi : Real) * logM m ^ 2

/-- The scalar split constant is the same concrete upstream choice used
by the producer. Only the later path-overhead constant remains to be chosen. -/
def starSpec (q : Nat) (hq : Nat.Prime q) (xi Rstar Cf Cstar : Real) : Prop :=
  spec q hq xi Rstar Cf ⟨SourcePath.splitMultiplier hq xi Rstar Cf, Cstar⟩

def starMultiplier (q : Nat) (hq : Nat.Prime q) (xi Rstar Cf : Real) : Real :=
  @Classical.epsilon Real ⟨1⟩ (starSpec q hq xi Rstar Cf)

/-- Existence/specification remain proof obligations. C_s is definitionally
the one upstream split-count choice, independent of later bit identities. -/
def selected (q : Nat) (hq : Nat.Prime q) (xi Rstar Cf : Real) : Parameters :=
  ⟨SourcePath.splitMultiplier hq xi Rstar Cf, starMultiplier q hq xi Rstar Cf⟩

theorem selected_split_constant (q : Nat) (hq : Nat.Prime q) (xi Rstar Cf : Real) :
    (selected q hq xi Rstar Cf).Cs = SourcePath.splitMultiplier hq xi Rstar Cf := rfl

def Parameters.admitsCr (p : Parameters) (q : Nat) (xi Cr : Real) : Prop :=
  p.Cstar * slotMultiplier q xi + 1 < Cr * Real.log (q : Real)

def admitsCN (q : Nat) (xi Cr CN : Real) : Prop :=
  4 * slotMultiplier q xi * (Cr + 1) < CN

def Parameters.precisionOrder (p : Parameters) (q : Nat) (xi : Real)
    (body : Real → Real → Prop) : Prop :=
  ∀ Cr : Real, p.admitsCr q xi Cr →
    ∀ CN : Real, admitsCN q xi Cr CN → body Cr CN

#print axioms selected
#print axioms SourceGroupedPaths.resourcePaths
#print axioms referencesRealSplits
#print axioms stepOverhead
end EnePaper.SourcePathCalibration
