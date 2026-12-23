import Personal.SourceLaneProducer
/- Accounting for the published n-ary linear combinations, rather than the
binary accumulator spine used to implement them. Grouping allocates no fan
or fresh label. Sum-node counts are retained to cover the producer's additive
magnitude sentinels. Metadata annotations remain explicit and cost no edge.
Functional grouping and coverage proofs remain separate obligations. -/
noncomputable section
namespace EnePaper.SourceGroupedPaths
open SourcePath

inductive Step where
  | operation (step : PathStep)
  | sum (terms additiveNodes operand : Nat)
  | exhausted

mutual
  def additiveTerms {q n : Nat} : Expr q n → List (Expr q n) × Nat
    | .sum inputs =>
        let result := additiveList inputs
        (result.1, result.2 + 1)
    | input => ([input], 0)

  def additiveList {q n : Nat} : List (Expr q n) → List (Expr q n) × Nat
    | [] => ([], 0)
    | input :: inputs =>
        let first := additiveTerms input
        let rest := additiveList inputs
        (first.1 ++ rest.1, first.2 + rest.2)
end

/-- Explicit exhaustion is retained, never silently discarded. The resource
specification requires that it does not occur at the selected structural fuel. -/
def pathsFuel {q n : Nat} : Nat → Expr q n → List (List Step)
  | 0, _ => [[.exhausted]]
  | fuel + 1, .zero => [[.operation .zero]]
  | fuel + 1, .atom origin _ => [[.operation (.atom origin)]]
  | fuel + 1, .scale z input =>
      (pathsFuel fuel input).map (Step.operation (.scale z) :: ·)
  | fuel + 1, .sum inputs =>
      let result := additiveList inputs
      if result.1.isEmpty then [[.sum 0 (result.2 + 1) 0]] else
      result.1.zipIdx |>.flatMap (fun (input, operand) =>
        (pathsFuel fuel input).map (Step.sum result.1.length (result.2 + 1) operand :: ·))
  | fuel + 1, .letterProduct _ origin _ input =>
      (pathsFuel fuel input).map (Step.operation (.letter origin) :: ·)
  | fuel + 1, .fan ref cell input =>
      (pathsFuel fuel input).map (Step.operation (.fan ref.offset cell) :: ·)
  | fuel + 1, .atIndex index input =>
      (pathsFuel fuel input).map (Step.operation (.atIndex index) :: ·)
  | fuel + 1, .permute input =>
      (pathsFuel fuel input).map (Step.operation .permute :: ·)

def paths {q n : Nat} (input : Expr q n) : List (List Step) :=
  pathsFuel (sizeOf input + 1) input

/-- Include all main split inputs/outputs, even if a later projection drops
that output. Terminal roots retain the external bit coefficients and sums. -/
def roots {q n : Nat} (program : LaneProgram q n) : List (Expr q n) :=
  program.packets.map PacketResult.weightedCorrection ++
    (program.run.emissions.filter (fun event => event.index.stage.isMain)).flatMap
      (fun event => (List.range event.ref.cells).map
        (fun cell => Expr.fan event.ref cell event.input))

def resourcePaths {q n : Nat} (program : LaneProgram q n) : List (List Step) :=
  (roots program).flatMap paths

def edgeCount (path : List Step) : Nat :=
  (path.filter (fun step => match step with
    | .operation (.atIndex _) => false
    | _ => true)).length

def complete {q n : Nat} (program : LaneProgram q n) : Prop :=
  ∀ path ∈ resourcePaths program, Step.exhausted ∉ path

#print axioms additiveTerms
#print axioms paths
#print axioms resourcePaths
end EnePaper.SourceGroupedPaths
