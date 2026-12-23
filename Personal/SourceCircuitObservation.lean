import Personal.SourceCoefficientRecords

/-! Observations of the canonical integer producer for Hexagon 2612.02867v1,
§§15.3–15.7. The angular clock and ordered factorization retain the article's
attribution to OpenAI §§19–20. The inherited finite-read View attribution is
documented in `Personal.FiniteReadDefinitions` and `INSPIRATION.md`
(OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
Only local producer code and its fold projection pattern are used here. -/

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable section
namespace EnePaper.SourcePath.CircuitObservation

open HighDigitInputs (slotCount)
local instance (I : Type) : DecidableEq I := Classical.decEq I
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- The exact return triple of the main fan, including its continuation. -/
abbrev FanResult (q n : Nat) := Run q n × (Nat → Expr q n) × List (Finset Point)

structure FanCall (q n : Nat) where
  parameters : Input q n
  grid : Grid
  incoming : Run q n
  index : Index
  input : Expr q n
  result : FanResult q n

/-- A finite view of the actual outputs; the total function in `result` is
the continuation, and its out-of-cell entries are outside this view. -/
def FanCall.outputAt {q n : Nat} (call : FanCall q n)
    (cell : Fin call.result.2.2.length) : Expr q n × Finset Point :=
  (call.result.2.1 cell.val, call.result.2.2.get cell)

/-- All argument values to mainFan, captured at its invocation. That function
forwards the origin holding, grid start and cuts, and the input wall,
exponent and tolerance to emit. -/
def observeFan {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (input : Expr q n) : FanCall q n :=
  let out := mainFan p g run index input
  ⟨p, g, run, index, input, out⟩

theorem observeFan_result {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (input : Expr q n) :
    (observeFan p g run index input).result = mainFan p g run index input := rfl

theorem observeFan_emit {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (input : Expr q n) :
    (observeFan p g run index input).result =
      emit run index {origin} input g.start g.cuts p.wall p.exponent p.tolerance := rfl

/-- The actual event extends the incoming emission list and carries the same
input and holdings as its call record. -/
theorem observeFan_appends {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (input : Expr q n) :
    let call := observeFan p g run index input
    ∃ event : Emission q n,
      call.result.1.emissions = call.incoming.emissions ++ [event] ∧
      event.index = call.index ∧ event.input = call.input ∧
      event.outputHoldings = call.result.2.2 := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem observeFan_output_count {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (input : Expr q n) :
    (observeFan p g run index input).result.2.2.length = g.cuts.length - 1 := by
  simp only [observeFan_emit, emit, List.length_ofFn]

/-- A restricted view of a shared row. The cell number is obtained from
`cells` at the supplied position; the marker is bounded by `markerCap`.
The index describes the row before substituting the selected cell and marker. -/
structure Row (q n m : Nat) (xi : Real) where
  index : Index
  counts : Count m xi
  cells : List Nat
  markerCap : Nat
  value : Fin cells.length → Fin (markerCap + 1) → Expr q n

private def row {q n m : Nat} {xi : Real} (index : Index) (counts : Count m xi)
    (cells : List Nat) (cap : Nat) (value : Vector q n) : Row q n m xi :=
  ⟨index, counts, cells, cap, fun c r => value (cells.get c) r.val⟩

def Row.indexAt {q n m : Nat} {xi : Real} (r : Row q n m xi)
    (cell : Fin r.cells.length) (marker : Fin (r.markerCap + 1)) : Index :=
  { r.index with cell := some (r.cells.get cell), marker := marker.val }

/-- The marker input to the total is separate from the marker of the term.
The product expression retains all successive letter products in order. -/
structure FastTerm (q n m : Nat) (xi : Real) where
  index : Index
  jump : Count m xi
  pads : Count m xi
  lower : Count m xi
  lowerMarker : Nat
  sourceCells : List Nat
  sourceTotal : Expr q n
  factors : List (Letter q n)
  coefficient : Int
  product : Expr q n
  value : Expr q n

private def fastScalar {q n : Nat} (p : Input q n) (g : Grid) (bit : Letter q n)
    (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (table : Table q n p.m p.xi) (eta : Count p.m p.xi) (index : Index) (r : Nat) :
    Expr q n × List (FastTerm q n p.m p.xi) :=
  let terms := ((subcounts eta).filter (fun rho => 0 < countDegree rho)).flatMap fun rho =>
    ((subcounts rho).filter (fun e => e none = 0 ∧ countDegree e ≤ r ∧
      r - countDegree e ≤ index.baseScaled + markedDegree (diff eta rho))).map fun e =>
        let eDeg := countDegree e
        let sign : Int := (-1) ^ (countDegree rho - eDeg)
        let coefficient := sign * binomial eta rho * binomial rho e
        let factors := (Finset.univ : Finset (Option (Scale p.m p.xi))).toList.flatMap
          (fun color => match color with
            | none => List.replicate (rho none) bit
            | some d => List.replicate (rho (some d) - e (some d)) (letters d).1 ++
                List.replicate (e (some d)) (letters d).2)
        let lower := diff eta rho
        let lowerMarker := r - eDeg
        let sourceTotal := total g (table lower) lowerMarker
        let product := factors.foldl (fun a b => Expr.letterProduct false b.origin b.value a)
          sourceTotal
        let termIndex := { index with marker := r, jump := some (countList rho, countList e) }
        let value := Expr.atIndex termIndex (.scale coefficient product)
        ⟨termIndex, rho, e, lower, lowerMarker, g.cells, sourceTotal, factors, coefficient, product, value⟩
  (.sum (terms.map FastTerm.value), terms)

structure SplitCall (q n m : Nat) (xi : Real) where
  fan : FanCall q n
  terms : List (FastTerm q n m xi)

abbrev TableResult (q n m : Nat) (xi : Real) := Run q n × Table q n m xi

private def observeSplit {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (cap : Nat) (input : Nat → Expr q n × List (FastTerm q n p.m p.xi)) :
    (Run q n × Vector q n) × List (SplitCall q n p.m p.xi) :=
  (List.range (cap + 1)).foldl (fun state r =>
    let scalar := input r
    let call := observeFan p g state.1.1 { index with marker := r } scalar.1
    ((call.result.1, fun d s => if s = r then call.result.2.1 d else state.1.2 d s),
      state.2 ++ [⟨call, scalar.2⟩])) ((run, emptyVector), [])

private theorem observeSplit_erase {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (cap : Nat) (input : Nat → Expr q n × List (FastTerm q n p.m p.xi)) :
    (observeSplit p g run index cap input).1 =
      SourcePath.split p g run index cap (fun r => (input r).1) := by
  unfold observeSplit SourcePath.split
  symm
  apply List.foldl_hom Prod.fst (init := ((run, emptyVector), []))
  intro state r
  rfl

structure FastWork (q n m : Nat) (xi : Real) where
  splits : List (SplitCall q n m xi)
  beforeProjection : Row q n m xi
  projected : Row q n m xi

structure FastRow (q n m : Nat) (xi : Real) where
  stored : Row q n m xi
  /-- The zero-degree row is the call's one-cell input. -/
  work : Option (FastWork q n m xi)

def fastTable {q n : Nat} (p : Input q n) (g : Grid) (i : Nat) (bit : Letter q n)
    (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (c base : Nat)
    (input : Nat → Expr q n) (target : Count p.m p.xi) :
    TableResult q n p.m p.xi × List (FastRow q n p.m p.xi) :=
  (subcounts target).foldl (fun state eta =>
    let index : Index := ⟨g.packet, .fast i w.val c, countList eta, base, countDegree eta,
      0, none, none, none⟩
    if countDegree eta = 0 then
      let stored := oneCell c input
      ((state.1.1, fun sigma => if sigma = eta then stored else state.1.2 sigma),
        state.2 ++ [⟨row index eta [c] base stored, none⟩])
    else
      let cap := base + markedDegree eta
      let X := observeSplit p g state.1.1 index cap (fastScalar p g bit letters state.1.2 eta index)
      let F := project g c (p.windowLeft w) (countDegree eta) true X.1.2
      let stored d r := Expr.atIndex { index with marker := r, cell := some d } (.scale (-1) (F d r))
      let work : FastWork q n p.m p.xi :=
        ⟨X.2, row index eta g.cells cap X.1.2, row index eta g.cells cap F⟩
      ((X.1.1, fun sigma => if sigma = eta then stored else state.1.2 sigma),
        state.2 ++ [⟨row index eta g.cells cap stored, some work⟩]))
    ((run, fun _ => emptyVector), [])

theorem fastTable_erase {q n : Nat} (p : Input q n) (g : Grid) (i : Nat) (bit : Letter q n)
    (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (c base : Nat)
    (input : Nat → Expr q n) (target : Count p.m p.xi) :
    (fastTable p g i bit letters run w c base input target).1 =
      SourcePath.fastTable p g i bit letters run w c base input target := by
  unfold fastTable SourcePath.fastTable
  symm
  apply List.foldl_hom Prod.fst (init := ((run, fun _ => emptyVector), []))
  intro state eta
  split
  · rfl
  · simp only [observeSplit_erase, fastScalar, List.map_flatMap, List.map_map,
      Function.comp_def]
    rfl

structure InverseJump (q n m : Nat) (xi : Real) where
  jump : Count m xi
  startCell : Nat
  lower : Count m xi
  inputBase : Nat
  fastRows : List (FastRow q n m xi)
  weighted : Row q n m xi

structure InverseWork (q n m : Nat) (xi : Real) where
  /-- Execution order; the canonical summands are consed in reverse order. -/
  jumps : List (InverseJump q n m xi)
  beforeProjection : Row q n m xi
  projected : Row q n m xi

structure InverseRow (q n m : Nat) (xi : Real) where
  stored : Row q n m xi
  /-- The zero-degree row is the call's one-cell input. -/
  work : Option (InverseWork q n m xi)

private def inverseJumps {q n : Nat} (p : Input q n) (g : Grid) (i : Nat)
    (bit : Letter q n) (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (base : Nat) (table : Table q n p.m p.xi)
    (eta : Count p.m p.xi) (index : Index) :
    (Run q n × List (Vector q n)) × List (InverseJump q n p.m p.xi) :=
  let jumps := ((subcounts eta).filter (fun rho => 0 < countDegree rho)).flatMap
    (fun rho => g.cells.map (fun src => (rho, src)))
  jumps.foldl (fun state (rho, src) =>
    let lower := diff eta rho
    let inputBase := base + markedDegree lower
    let f := fastTable p g i bit letters state.1.1 w src inputBase (table lower src) rho
    let termIndex := { index with jump := some (countList rho, []) }
    let weighted d r := Expr.atIndex { termIndex with marker := r, cell := some d }
      (.scale (binomial eta rho) (f.1.2 rho d r))
    let observation := row termIndex eta g.cells (base + markedDegree eta) weighted
    ((f.1.1, weighted :: state.1.2),
      state.2 ++ [⟨rho, src, lower, inputBase, f.2, observation⟩])) ((run, []), [])

private theorem inverseJumps_erase {q n : Nat} (p : Input q n) (g : Grid) (i : Nat)
    (bit : Letter q n) (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (base : Nat) (table : Table q n p.m p.xi)
    (eta : Count p.m p.xi) (index : Index) :
    (inverseJumps p g i bit letters run w base table eta index).1 =
      (((subcounts eta).filter (fun rho => 0 < countDegree rho)).flatMap
        (fun rho => g.cells.map (fun src => (rho, src)))).foldl
        (fun (state : Run q n × List (Vector q n)) (rho, src) =>
          let lower := diff eta rho
          let f := SourcePath.fastTable p g i bit letters state.1 w src (base + markedDegree lower)
            (table lower src) rho
          (f.1, (fun d r => Expr.atIndex
            { index with marker := r, cell := some d, jump := some (countList rho, []) }
            (.scale (binomial eta rho) (f.2 rho d r))) :: state.2)) (run, []) := by
  unfold inverseJumps
  symm
  apply List.foldl_hom Prod.fst (init := ((run, []), []))
  rintro state ⟨rho, src⟩
  simp only [fastTable_erase]

def inverseTable {q n : Nat} (p : Input q n) (g : Grid) (i : Nat) (bit : Letter q n)
    (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (c base : Nat)
    (input : Nat → Expr q n) (target : Count p.m p.xi) :
    TableResult q n p.m p.xi × List (InverseRow q n p.m p.xi) :=
  (subcounts target).foldl (fun state eta =>
    let index : Index := ⟨g.packet, .inverse i w.val c, countList eta, base, countDegree eta,
      0, none, none, none⟩
    if countDegree eta = 0 then
      let stored := oneCell c input
      ((state.1.1, fun sigma => if sigma = eta then stored else state.1.2 sigma),
        state.2 ++ [⟨row index eta [c] base stored, none⟩])
    else
      let cap := base + markedDegree eta
      let calls := inverseJumps p g i bit letters state.1.1 w base state.1.2 eta index
      let sum := sumVector calls.1.2
      let W := project g c (2 * p.windowLeft w) (countDegree eta) false sum
      let stored d r := Expr.atIndex { index with marker := r, cell := some d } (.scale (-1) (W d r))
      let work : InverseWork q n p.m p.xi :=
        ⟨calls.2, row index eta g.cells cap sum, row index eta g.cells cap W⟩
      ((calls.1.1, fun sigma => if sigma = eta then stored else state.1.2 sigma),
        state.2 ++ [⟨row index eta g.cells cap stored, some work⟩]))
    ((run, fun _ => emptyVector), [])

theorem inverseTable_erase {q n : Nat} (p : Input q n) (g : Grid) (i : Nat) (bit : Letter q n)
    (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (c base : Nat)
    (input : Nat → Expr q n) (target : Count p.m p.xi) :
    (inverseTable p g i bit letters run w c base input target).1 =
      SourcePath.inverseTable p g i bit letters run w c base input target := by
  unfold inverseTable SourcePath.inverseTable
  symm
  apply List.foldl_hom Prod.fst (init := ((run, fun _ => emptyVector), []))
  intro state eta
  split
  · rfl
  · simp only [inverseJumps_erase]

structure ConvolutionRow (q n m : Nat) (xi : Real) where
  inverseCount : Count m xi
  contribution : Row q n m xi
  accumulated : Row q n m xi

structure ConvolutionCall (q n m : Nat) (xi : Real) where
  stored : Count m xi
  startCell : Nat
  inverseRows : List (InverseRow q n m xi)
  rows : List (ConvolutionRow q n m xi)

def composeWindow {q n : Nat} (p : Input q n) (g : Grid) (i : Nat)
    (bit : Letter q n) (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (input : Table q n p.m p.xi) :
    TableResult q n p.m p.xi × List (ConvolutionCall q n p.m p.xi) :=
  let alpha := p.alpha i
  let counts := subcounts alpha
  let calls := counts.flatMap (fun sigma => g.cells.map (fun src => (sigma, src)))
  calls.foldl (fun state (sigma, src) =>
    let table := inverseTable p g i bit letters state.1.1 w src (markedDegree sigma)
      (input sigma src) (diff alpha sigma)
    let index (eta : Count p.m p.xi) : Index :=
      ⟨g.packet, .convolution i w.val src, countList eta, markedDegree sigma,
        countDegree eta, 0, none, none, some (countList sigma)⟩
    let contribution eta d r := Expr.atIndex { index eta with marker := r, cell := some d }
      (.scale (binomial eta sigma) (table.1.2 (diff eta sigma) d r))
    let accumulated eta := sumVector [state.1.2 eta, contribution eta]
    let updated eta := if ∀ c, sigma c ≤ eta c then accumulated eta else state.1.2 eta
    let rows := (counts.filter (fun eta => ∀ c, sigma c ≤ eta c)).map fun eta =>
      let cap := markedDegree eta
      ⟨diff eta sigma, row (index eta) eta g.cells cap (contribution eta),
        row (index eta) eta g.cells cap (accumulated eta)⟩
    ((table.1.1, updated), state.2 ++ [⟨sigma, src, table.2, rows⟩]))
    ((run, fun _ => emptyVector), [])

theorem composeWindow_erase {q n : Nat} (p : Input q n) (g : Grid) (i : Nat)
    (bit : Letter q n) (letters : Scale p.m p.xi → Letter q n × Letter q n)
    (run : Run q n) (w : Window q p.m p.xi) (input : Table q n p.m p.xi) :
    (composeWindow p g i bit letters run w input).1 =
      SourcePath.composeWindow p g i bit letters run w input := by
  unfold composeWindow SourcePath.composeWindow
  symm
  apply List.foldl_hom Prod.fst (init := ((run, fun _ => emptyVector), []))
  rintro state ⟨sigma, src⟩
  simp only [inverseTable_erase]

/-- A bounded view of the table passed from this window to the next stage.
Individual convolution prefixes are in `calls`. -/
structure WindowCall (q n m : Nat) (xi : Real) where
  window : Window q m xi
  calls : List (ConvolutionCall q n m xi)
  counts : List (Count m xi)
  cells : List Nat
  resultAt : (eta : Fin counts.length) → Fin cells.length →
    Fin (markedDegree (counts.get eta) + 1) → Expr q n

private def windowStep {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (b : BitIndex) (bit : Letter q n) (i : Nat)
    (state : TableResult q n p.m p.xi × List (WindowCall q n p.m p.xi)) (w : Window q p.m p.xi) :
    TableResult q n p.m p.xi × List (WindowCall q n p.m p.xi) :=
  let out := composeWindow p g i bit (windowLetters p prep entry b bit w) state.1.1 w state.1.2
  let counts := subcounts (p.alpha i)
  let snapshot : WindowCall q n p.m p.xi :=
    ⟨w, out.2, counts, g.cells, fun eta d r => out.1.2 (counts.get eta) (g.cells.get d) r.val⟩
  (out.1, state.2 ++ [snapshot])

private theorem windowFold_erase {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (b : BitIndex) (bit : Letter q n) (i : Nat)
    (windows : List (Window q p.m p.xi))
    (state : TableResult q n p.m p.xi × List (WindowCall q n p.m p.xi)) :
    (windows.foldl (windowStep p g prep entry b bit i) state).1 =
      windows.foldl (fun acc w =>
        SourcePath.composeWindow p g i bit (windowLetters p prep entry b bit w) acc.1 w acc.2)
        state.1 := by
  symm
  apply List.foldl_hom Prod.fst (g₁ := windowStep p g prep entry b bit i)
  intro acc w
  simp only [windowStep, composeWindow_erase]

private def rightBitSplit {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (correction : Int) (input : Nat → Expr q n) :
    (Run q n × Vector q n) × List (SplitCall q n p.m p.xi) :=
  if correction = 0 then ((run, emptyVector), []) else
    observeSplit p g run index 0 (fun r => (input r, []))

private theorem rightBitSplit_erase {q n : Nat} (p : Input q n) (g : Grid) (run : Run q n)
    (index : Index) (correction : Int) (input : Nat → Expr q n) :
    (rightBitSplit p g run index correction input).1 =
      if correction = 0 then (run, emptyVector) else SourcePath.split p g run index 0 input
    := by
  by_cases h : correction = 0 <;> simp only [rightBitSplit, h, ite_true, ite_false, observeSplit_erase]

structure ComputeWork (q n m : Nat) (xi : Real) where
  rightBitFans : List (SplitCall q n m xi)
  initial : Row q n m xi
  windows : List (WindowCall q n m xi)
  /-- The actual summands of the terminal expression, in marker then cell order.
  Each expression contains the canonical end-cell index. -/
  residues : List (Expr q n)

abbrev ComputeResult (q n m : Nat) (xi : Real) :=
  Run q n × Table q n m xi × Expr q n

def compute {q n : Nat} (p : Input q n) (g : Grid) (prep : Prepared q n p.m p.xi)
    (entry : Entry) (b : BitIndex) (run : Run q n) (anchor : Nat → Expr q n) (i : Nat) :
    ComputeResult q n p.m p.xi × ComputeWork q n p.m p.xi :=
  let k := slotCount p.m p.xi
  let bit : Letter q n := ⟨.bit (bitOrigin entry b), bitFrom (prep.localized entry).value.erase b⟩
  let alpha := p.alpha i
  let a := HighDigitAssembly.bitCoefficient k i
  let input : Vector q n := fun d r => if r = 0 then anchor d else .zero
  let correction := (1 + (-1 : Int) ^ i) * a
  let zeroCount : Count p.m p.xi := fun _ => 0
  let index : Index := ⟨g.packet, .rightBit i, countList zeroCount, 0, 0, 0, none, none, none⟩
  let bitFan := rightBitSplit p g run index correction
    (fun _ => .letterProduct true bit.origin bit.value (total g input 0))
  let Hi : Vector q n := fun d r => .atIndex { index with marker := r, cell := some d }
    (.sum [.scale (-a) (input d r), .scale correction (bitFan.1.2 d r)])
  let initial : Table q n p.m p.xi := fun eta => if countDegree eta = 0 then Hi else emptyVector
  let windows := List.ofFn (fun w : Window q p.m p.xi => w)
  let result := windows.reverse.foldl (windowStep p g prep entry b bit i)
    ((bitFan.1.1, initial), [])
  let residues := (Finset.Icc p.m k).toList.flatMap (fun r =>
    g.endCells.map (fun d =>
      Expr.atIndex ⟨g.packet, .endCell i, countList alpha, 0, countDegree alpha,
        r, some d, none, none⟩ (result.1.2 alpha d r)))
  let terminal := Expr.atIndex ⟨g.packet, .markerSum i, countList alpha, 0, countDegree alpha,
    0, none, none, none⟩ (.sum residues)
  ((result.1.1, result.1.2, terminal),
    ⟨bitFan.2, row index zeroCount g.cells 0 Hi, result.2, residues⟩)

theorem compute_erase {q n : Nat} (p : Input q n) (g : Grid) (prep : Prepared q n p.m p.xi)
    (entry : Entry) (b : BitIndex) (run : Run q n) (anchor : Nat → Expr q n) (i : Nat) :
    (compute p g prep entry b run anchor i).1 = SourcePath.compute p g prep entry b run anchor i := by
  simp only [compute, SourcePath.compute, windowFold_erase, rightBitSplit_erase]

structure ComputeCall (q n m : Nat) (xi : Real) where
  key : CoefficientRecords.CallKey
  grid : Grid
  target : Count m xi
  incoming : Run q n
  result : ComputeResult q n m xi
  work : ComputeWork q n m xi

structure PacketCall (q n m : Nat) (xi : Real) where
  anchor : FanCall q n
  computes : List (ComputeCall q n m xi)

structure Recorded (q n m : Nat) (xi : Real) where
  erase : LaneProgram q n
  packets : List (PacketCall q n m xi)

private abbrev ComputeAcc (q n m : Nat) (xi : Real) :=
  (Run q n × List (Expr q n)) × List (ComputeCall q n m xi)

private abbrev PacketAcc (q n m : Nat) (xi : Real) :=
  (Run q n × List (PacketResult q n)) × List (PacketCall q n m xi)

private def degreeStep {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (b : BitIndex)
    (anchor : Nat → Expr q n) (state : ComputeAcc q n p.m p.xi) (i : Nat) :
    ComputeAcc q n p.m p.xi :=
  let out := compute p g prep entry b state.1.1 anchor i
  let call : ComputeCall q n p.m p.xi :=
    ⟨⟨g.packet, entry, b, i⟩, g, p.alpha i, state.1.1, out.1, out.2⟩
  ((out.1.1, state.1.2 ++ [out.1.2.2]), state.2 ++ [call])

private def bitStep {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (anchor : Nat → Expr q n)
    (state : ComputeAcc q n p.m p.xi) (b : BitIndex) : ComputeAcc q n p.m p.xi :=
  let k := slotCount p.m p.xi
  let terms := (Finset.Icc k (2 * k - 1)).toList.foldl
    (degreeStep p g prep entry b anchor) ((state.1.1, []), state.2)
  ((terms.1.1, state.1.2 ++ [.scale (bitCoefficient b) (.sum terms.1.2)]), terms.2)

private def packetStep {q n : Nat} (p : Input q n) (seed : SeedInputs q n)
    (prep : Prepared q n p.m p.xi) (state : PacketAcc q n p.m p.xi)
    (id : Fin seed.2.1.length) : PacketAcc q n p.m p.xi :=
  let (_, packets, edge, sector) := seed
  let packet := packets.get id
  let (side, ix, iy, iw, _, _, y, _, ws, _) := packet
  let entry := packetEntry packet
  let g := mkGrid p edge sector id.val ix iy iw
  let anchor := observeFan p g state.1.1 ⟨id.val, .anchor, [], 0, 0, 0, none, none, none⟩
    (.atom (.anchor id.val) y)
  let terms := (bitIndices (prep.localized entry).value.erase).foldl
    (bitStep p g prep entry anchor.result.2.1) ((anchor.result.1, []), [])
  let k := slotCount p.m p.xi
  let correction : Expr q n := .sum terms.1.2
  let w : Expr q n := .atom (.seedW id.val) (ws iw)
  let replacement : Expr q n := .sum [.scale ((q : Int) ^ p.j) w,
    .scale (-((q : Int) ^ (p.j - k * p.r₀))) correction]
  let restored := if side then Expr.permute replacement else .scale (-1) replacement
  let result : PacketResult q n :=
    ⟨id.val, entry, g, y.2.1, (ws iw).2.1, correction, replacement, restored⟩
  ((terms.1.1, state.1.2 ++ [result]), state.2 ++ [⟨anchor, terms.2⟩])

/-- Preparation uses the canonical localization and pad plan. Observation
starts at the main-fan entry points in the packet traversal. -/
def build {q n : Nat} (p : Input q n) (seed : SeedInputs q n) : Recorded q n p.m p.xi :=
  let prep := prepare p seed
  let result := (List.ofFn (fun id : Fin seed.2.1.length => id)).foldl
    (packetStep p seed prep) ((prep.run, []), [])
  ⟨⟨seed.1, result.1.1, result.1.2, .sum (result.1.2.map PacketResult.restored),
    prep.residueCopies, prep.seedMagnitudes, seed⟩, result.2⟩

private theorem degreeFold_erase {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (bit : BitIndex)
    (anchor : Nat → Expr q n) (degrees : List Nat) (state : ComputeAcc q n p.m p.xi) :
    (degrees.foldl (degreeStep p g prep entry bit anchor) state).1 =
      degrees.foldl (fun s i =>
        let out := SourcePath.compute p g prep entry bit s.1 anchor i
        (out.1, s.2 ++ [out.2.2])) state.1 := by
  symm
  apply List.foldl_hom Prod.fst (g₁ := degreeStep p g prep entry bit anchor)
  intro s i
  simp only [degreeStep, compute_erase]

private theorem bitFold_erase {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (anchor : Nat → Expr q n)
    (bits : List BitIndex) (state : ComputeAcc q n p.m p.xi) :
    (bits.foldl (bitStep p g prep entry anchor) state).1 =
      bits.foldl (fun s bit =>
        let k := slotCount p.m p.xi
        let terms := (Finset.Icc k (2 * k - 1)).toList.foldl (fun s i =>
          let out := SourcePath.compute p g prep entry bit s.1 anchor i
          (out.1, s.2 ++ [out.2.2])) (s.1, [])
        (terms.1, s.2 ++ [.scale (bitCoefficient bit) (.sum terms.2)])) state.1 := by
  symm
  apply List.foldl_hom Prod.fst (g₁ := bitStep p g prep entry anchor)
  intro s bit
  simp only [bitStep, degreeFold_erase]

private theorem packetFold_erase {q n : Nat} (p : Input q n) (seed : SeedInputs q n)
    (prep : Prepared q n p.m p.xi) (ids : List (Fin seed.2.1.length))
    (state : PacketAcc q n p.m p.xi) :
    (ids.foldl (packetStep p seed prep) state).1 =
      ids.foldl (fun s id =>
        let (_, packets, edge, sector) := seed
        let packet := packets.get id
        let (side, ix, iy, iw, _, _, y, _, ws, _) := packet
        let entry := packetEntry packet
        let g := mkGrid p edge sector id.val ix iy iw
        let anchor := mainFan p g s.1 ⟨id.val, .anchor, [], 0, 0, 0, none, none, none⟩
          (.atom (.anchor id.val) y)
        let k := slotCount p.m p.xi
        let (next, corrections) := (bitIndices (prep.localized entry).value.erase).foldl
          (fun (s : Run q n × List (Expr q n)) b =>
            let (next, terms) := (Finset.Icc k (2 * k - 1)).toList.foldl
              (fun (s : Run q n × List (Expr q n)) i =>
                let coefficient := SourcePath.compute p g prep entry b s.1 anchor.2.1 i
                (coefficient.1, s.2 ++ [coefficient.2.2])) (s.1, [])
            (next, s.2 ++ [.scale (bitCoefficient b) (.sum terms)])) (anchor.1, [])
        let correction : Expr q n := .sum corrections
        let w : Expr q n := .atom (.seedW id.val) (ws iw)
        let replacement : Expr q n := .sum [.scale ((q : Int) ^ p.j) w,
          .scale (-((q : Int) ^ (p.j - k * p.r₀))) correction]
        let restored := if side then Expr.permute replacement else .scale (-1) replacement
        (next, s.2 ++ [⟨id.val, entry, g, y.2.1, (ws iw).2.1, correction, replacement, restored⟩]))
      state.1 := by
  symm
  apply List.foldl_hom Prod.fst (g₁ := packetStep p seed prep)
  intro s id
  rcases seed with ⟨plan, packets, edge, sector⟩
  rcases h : packets.get id with ⟨side, ix, iy, iw, x, hx, y, hy, ws, hws⟩
  simp only [packetStep, h, observeFan_result, bitFold_erase]

/-- Projection of the whole `LaneProgram`, including its joint plan and
emissions, original seed, packet outputs, restored sum and destination legs. -/
theorem build_erase {q n : Nat} (p : Input q n) (seed : SeedInputs q n) :
    (build p seed).erase = SourcePath.build p seed := by
  simp only [build, SourcePath.build, packetFold_erase]

def runFromLive {q n : Nat} (hq : Nat.Prime q) (m r₀ j N : Nat) (xi Rstar Cf Cs : Real)
    (phase : Nat → Real) (fraction : Nat → Nat → Set.Icc (0 : Real) 1) :
    Recorded q n m xi :=
  let B := Real.rpow (Rstar * ((N - j : Nat) : Real) ^ (4 : Nat)) Cf
  let p : Input q n := ⟨m, xi, r₀, j, B, SourceFanConstruction.exponent q hq, Cs, phase, fraction⟩
  build p (highSeed q hq n B).inputs

theorem runFromLive_erase {q n : Nat} (hq : Nat.Prime q) (m r₀ j N : Nat)
    (xi Rstar Cf Cs : Real) (phase : Nat → Real)
    (fraction : Nat → Nat → Set.Icc (0 : Real) 1) :
    (runFromLive (n := n) hq m r₀ j N xi Rstar Cf Cs phase fraction).erase =
      SourcePath.runFromLive hq m r₀ j N xi Rstar Cf Cs phase fraction := by
  exact build_erase _ _


/-- Actual main fan calls in traversal order. Each element carries the
incoming plan with all available labels and legs, and the full outgoing plan. -/
def Recorded.mainFans {q n m : Nat} {xi : Real} (recorded : Recorded q n m xi) :
    List (FanCall q n) :=
  recorded.packets.flatMap fun packet =>
    packet.anchor :: (packet.computes.flatMap fun call =>
      call.work.rightBitFans.map SplitCall.fan ++ (call.work.windows.flatMap fun window =>
        window.calls.flatMap fun convolution =>
          convolution.inverseRows.flatMap fun inverse =>
            inverse.work.toList.flatMap fun work =>
              work.jumps.flatMap fun jump =>
                jump.fastRows.flatMap fun fast =>
                  fast.work.toList.flatMap fun work => work.splits.map SplitCall.fan))

#print axioms observeFan_result
#print axioms observeFan_emit
#print axioms observeFan_appends
#print axioms observeFan_output_count
#print axioms observeSplit_erase
#print axioms fastTable_erase
#print axioms inverseJumps_erase
#print axioms inverseTable_erase
#print axioms composeWindow_erase
#print axioms windowFold_erase
#print axioms rightBitSplit_erase
#print axioms compute_erase
#print axioms degreeFold_erase
#print axioms bitFold_erase
#print axioms packetFold_erase
#print axioms build_erase
#print axioms runFromLive_erase

end EnePaper.SourcePath.CircuitObservation
