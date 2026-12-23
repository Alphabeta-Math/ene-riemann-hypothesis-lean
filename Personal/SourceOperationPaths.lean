import Personal.SourceSeedFactory
/-! Unnormalized integer operations for §§15.4, 15.6–15.7.
Constructor paths are occurrences. Only the plan's emission log counts fan calls. -/

noncomputable section
namespace EnePaper.SourcePath

structure BitOrigin where
  side : Bool
  entry : Nat
  signPart : Fin 2
  position : Nat
deriving DecidableEq

inductive AtomOrigin where
  | seedX (side : Bool) (entry : Nat)
  | anchor (packet : Nat)
  | seedW (packet : Nat)
  | bit (b : BitOrigin)
  | pad (b : BitOrigin) (window scale fresh : Nat)
  | low (b : BitOrigin) (window scale : Nat) (gamma : Int) (fresh : Nat)

inductive Stage where
  | localization (side : Bool) (entry : Nat)
  | anchor
  | rightBit (i : Nat)
  | fast (i window start : Nat)
  | inverse (i window start : Nat)
  | convolution (i window start : Nat)
  | endCell (i : Nat)
  | markerSum (i : Nat)

structure Index where
  packet : Nat
  stage : Stage
  /-- Counts in the source color order, including the bit color. -/
  counts : List Nat
  /-- The scaled degree of the stored input to this call. -/
  baseScaled : Nat
  countDegree : Nat
  marker : Nat
  cell : Option Nat := none
  jump : Option (List Nat × List Nat) := none
  stored : Option (List Nat) := none

structure FanRef where
  /-- First fresh coordinate of the actual emitted split in the joint plan. -/
  offset : Nat
  interiorOffset : Nat
  cells : Nat
  antipodal : Nat
  outputMagnitude : Real

def zeroSignal {q n : Nat} : Signal q n := (0, 1, fun _ _ _ => 0)

def scaleSignal {q n : Nat} (c : Int) (x : Signal q n) : Signal q n :=
  (0, 1 + (c.natAbs : Real) * x.2.1, fun env lane e => c * x.2.2 env lane e)

def fanSignal {q n : Nat} (f : FanRef) (c : Nat) (x : Signal q n) : Signal q n :=
  (x.1, f.outputMagnitude, fun env lane e =>
    FiniteRead.IntegerSplit.successiveDifference (x.2.2 env lane e)
      (fun t => if t = 0 then env.2.2.2 (f.offset + e) lane
        else env.2.2.2 (f.interiorOffset + (t - 1) * (x.1 + 1) + e) lane)
      f.antipodal f.cells c)

/-- Products point toward the incoming coefficient and carry a single atomic
bit, low signal, or pad. Sums retain the actual operands including zeros.
A fan retains its input and the address of the real call. -/
inductive Expr (q n : Nat) where
  | zero
  | atom (origin : AtomOrigin) (value : Signal q n)
  | scale (coefficient : Int) (input : Expr q n)
  | sum (inputs : List (Expr q n))
  | letterProduct (testOnLeft : Bool) (letter : AtomOrigin) (value : Signal q n)
      (input : Expr q n)
  | fan (ref : FanRef) (cell : Nat) (input : Expr q n)
  | atIndex (index : Index) (input : Expr q n)
  | permute (input : Expr q n)

mutual
  def Expr.erase {q n : Nat} : Expr q n → Signal q n
    | .zero => zeroSignal
    | .atom _ value => value
    | .scale coefficient input => scaleSignal coefficient input.erase
    | .sum inputs => sumSignals 0 (eraseList inputs)
    | .letterProduct left _ value input =>
      if left then multiply value input.erase else multiply input.erase value
    | .fan ref c input => fanSignal ref c input.erase
    | .atIndex _ input => input.erase
    | .permute input => SourcePath.permute false input.erase

  def Expr.eraseList {q n : Nat} : List (Expr q n) → List (Signal q n)
    | [] => []
    | input :: inputs => input.erase :: eraseList inputs
end

inductive PathStep where
  | zero
  | atom (origin : AtomOrigin)
  | scale (coefficient : Int)
  | sum (arity operand : Nat)
  | emptySum
  | letter (origin : AtomOrigin)
  | fan (offset cell : Nat)
  | atIndex (index : Index)
  | permute

mutual
  def Expr.paths {q n : Nat} : Expr q n → List (List PathStep)
    | .zero => [[.zero]]
    | .atom a _ => [[.atom a]]
    | .scale coefficient input => input.paths.map (PathStep.scale coefficient :: ·)
    | .sum [] => [[.emptySum]]
    | .sum (input :: inputs) => sumPaths (inputs.length + 1) 0 (input :: inputs)
    | .letterProduct _ a _ input => input.paths.map (PathStep.letter a :: ·)
    | .fan ref c input => input.paths.map (PathStep.fan ref.offset c :: ·)
    | .atIndex index input => input.paths.map (PathStep.atIndex index :: ·)
    | .permute input => input.paths.map (PathStep.permute :: ·)

  def Expr.sumPaths {q n : Nat} (arity operand : Nat) :
      List (Expr q n) → List (List PathStep)
    | [] => []
    | input :: inputs =>
      input.paths.map (PathStep.sum arity operand :: ·) ++ sumPaths arity (operand + 1) inputs
end

structure Emission (q n : Nat) where
  ref : FanRef
  index : Index
  tolerance : Real
  wall : Real
  cuts : List Real
  oldHolding : Finset Point
  outputHoldings : List (Finset Point)
  moduli : List Nat
  input : Expr q n

structure Run (q n : Nat) where
  plan : Plan q n
  emissions : List (Emission q n) := []

def Stage.isMain : Stage → Bool
  | .localization _ _ => false
  | _ => true

def Run.mainSplits {q n : Nat} (run : Run q n) : Nat :=
  (run.emissions.filter (fun e => e.index.stage.isMain)).length

def Run.findFan {q n : Nat} (run : Run q n) (offset : Nat) : Option (Emission q n) :=
  run.emissions.find? (fun e => e.ref.offset == offset)

section
local instance (I : Type) : DecidableEq I := Classical.decEq I
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- One call to the inline Fewer fan with its actual moduli and retained copies. -/
def emit {q n : Nat} (run : Run q n) (index : Index) (holding : Finset Point)
    (input : Expr q n) (start : Real) (cutAngles : List Real)
    (wall exponent epsilon : Real) : Run q n × (Nat → Expr q n) × List (Finset Point) :=
  let x := input.erase
  let cells := cutAngles.length - 1
  let antipodal := (cutAngles.filter (fun theta => theta < start + Real.pi)).length
  let h := Real.log x.2.1
  let Q := (2 + h) * (cells : Real) * wall / epsilon
  let wallSize := Real.rpow Q exponent
  let far := Real.rpow Q (4 * exponent)
  let slack := 8 * exponent * Real.log Q
  let base := holding.image SeedViewBridge.toPlane
  let binarySites (axis : Real) : Finset Point :=
    holding ∪ (((HighDigitFanPolicy.binaryWall wallSize far).image
      (HighDigitFanPolicy.rotate axis)).image (fun P => (P 0, P 1)))
  let first := binary run.plan x slack
    (binarySites (start + Real.pi / 2))
    (binarySites (start + 3 * Real.pi / 2))
  let commonHalfBound := first.2.2.2.1
  let L := modulus q commonHalfBound slack
  let ref : FanRef := ⟨run.plan.1.length, first.1.1.length, cells, antipodal,
    (L : Real) + commonHalfBound⟩
  let out (c : Nat) : Expr q n := .fan ref c input
  let sites (c : Fin cells) : Finset Point :=
    (HighDigitFanPolicy.holding start antipodal
      (fun c => cutAngles[c.val]'(Nat.lt_of_lt_of_le c.isLt (Nat.sub_le _ _)))
      (fun c => cutAngles[c.val + 1]'(Nat.add_lt_of_lt_sub c.isLt))
      base wallSize far wall c).image (fun P => (P 0, P 1))
  let copies := (List.ofFn (fun c : Fin cells => signalCopies (sites c) (out c.val).erase)).flatten
  let moduli := List.replicate ((cells - 2) * (x.1 + 1)) L
  let next : Plan q n := (first.1.1 ++ moduli, first.1.2 ++ copies)
  let outputHoldings := List.ofFn sites
  let event : Emission q n := ⟨ref, index, epsilon, wall, cutAngles, holding,
    outputHoldings, List.replicate (x.1 + 1) (modulus q x.2.1 slack) ++ moduli, input⟩
  (⟨next, run.emissions ++ [event]⟩, out, outputHoldings)

end

theorem eraseScale {q n : Nat} (z : Int) (x : Expr q n) :
    (Expr.scale z x).erase = scaleSignal z x.erase := by rw [Expr.erase]

theorem eraseFan {q n : Nat} (ref : FanRef) (c : Nat) (x : Expr q n) :
    (Expr.fan ref c x).erase = fanSignal ref c x.erase := by rw [Expr.erase]

theorem eraseList_eq {q n : Nat} (xs : List (Expr q n)) :
    Expr.eraseList xs = xs.map Expr.erase := by
  induction xs with
  | nil => rw [Expr.eraseList, List.map_nil]
  | cons x xs ih => rw [Expr.eraseList, List.map_cons, ih]

theorem eraseSum {q n : Nat} (xs : List (Expr q n)) :
    (Expr.sum xs).erase = sumSignals 0 (xs.map Expr.erase) := by
  rw [Expr.erase, eraseList_eq]

end EnePaper.SourcePath
