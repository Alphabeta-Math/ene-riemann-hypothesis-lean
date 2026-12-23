import Personal.PackedKeyDictionaryDefinitions
import Mathlib.Data.Rat.Defs

/- Antoine-Auguste Le Blanc, paper.tex §A.5, especially 7313–7410,
7176–7187 and 7502–7614. Partial explicit report and task-origin records.
The types and binary record framing are local representation choices;
the source does not specify a complete codec or compiler. No theorem of
the paper, source-generation coverage or resource bound is asserted.
No OpenAI files were consulted. -/
namespace PackedPlanOrigin
open PackedSourceInterface
open PackedKeyDictionaryDefinitions
set_option autoImplicit false

-- Each announced slice consists of its count and total, not lane data.
structure SliceReport where
  count : Nat
  total : Nat
  deriving DecidableEq, Repr

structure BaseReport where
  lanes : Nat
  loadSum : Nat
  squaredLoadSum : Nat
  groupSize : Nat
  deriving DecidableEq, Repr

structure CandidateBaseReport where
  base : BaseReport
  slices : List SliceReport
  groupTotalsSquaredSum : Nat
  deriving DecidableEq, Repr

def mean (r : BaseReport) : Rat := (r.loadSum : Rat) / r.lanes
def exceptional (x : Rat) (r : CandidateBaseReport) : Bool :=
  r.slices.any (fun s => decide ((s.total : Rat) > s.count * (mean r.base + x)))

-- Exact cleared-denominator expression from Reports and tasks.
def centeredNumerator (r : CandidateBaseReport) : Int :=
  (r.base.lanes : Int) * r.groupTotalsSquaredSum -
    (r.base.groupSize : Int) * (r.base.loadSum : Int)^2

def centeredTotal (r : CandidateBaseReport) : Rat :=
  (centeredNumerator r : Rat) / r.base.lanes

-- Finite affine change in the *new-to-old* direction, as in Repacking.
-- The particular field of order H_hi and shear list are still supplied.
structure Transform (G L : Type) [Mul G] [Add G] [Zero G] where
  A : G
  B : G
  nonzero : A ≠ 0
  shear : G → L
  -- The linearity of this map and the specified common finite shear list
  -- remain external source-construction obligations.

def transformPosition {G L : Type} [Mul G] [Add G] [Zero G] [Add L]
    (t : Transform G L) (g : G) (l : L) : G × L :=
  (t.A*g+t.B, l+t.shear g)

def shearAdditive {G L : Type} [Mul G] [Add G] [Zero G] [Add L]
    (t : Transform G L) : Prop :=
  ∀ g h, t.shear (g+h) = t.shear g + t.shear h

structure CandidateReport (G L : Type) [Mul G] [Add G] [Zero G] where
  transform : Transform G L
  baseStats : List CandidateBaseReport

-- Local scans evaluate every announced statistic from the initial or
-- earlier checked load array. Lists are actual lane indices and grouped
-- indices; deriving these lists from the global slot algorithm is separate.
def observeBase {G L : Type} (load : G × L → Nat)
    (lanes : List (G × L)) (groupSize : Nat) : BaseReport :=
  ⟨lanes.length,(lanes.map load).sum,
    (lanes.map (fun lane => (load lane)^2)).sum,groupSize⟩

def observeCandidate {G L : Type} [Mul G] [Add G] [Zero G] [Add L]
    (load : G × L → Nat) (lanes : List (G × L)) (groupSize : Nat)
    (t : Transform G L) (slices groups : List (List (G × L))) : CandidateBaseReport :=
  let atNew := fun gl : G × L => load (transformPosition t gl.1 gl.2)
  ⟨observeBase load lanes groupSize,
    slices.map (fun sl => ⟨sl.length,(sl.map atNew).sum⟩),
    (groups.map (fun gr => (gr.map atNew).sum^2)).sum⟩

-- The announced statistics stand for the full ordered list of bases.
-- Both source Markov bounds use factor four slack.
def passing {G L : Type} [Mul G] [Add G] [Zero G]
    (x D R M2sq : Rat) (Hhi n : Nat) (c : CandidateReport G L) : Bool :=
  let ex := (c.baseStats.filter (exceptional x)).length
  let centered := (c.baseStats.map centeredTotal).sum
  decide ((ex : Rat) * Hhi ≤ 4 * D^2 * R^2 * c.baseStats.length) &&
    decide (centered ≤ 8 * n * M2sq)

def chooseTransform {G L : Type} [Mul G] [Add G] [Zero G]
    (x D R M2sq : Rat) (Hhi n : Nat) (reports : List (CandidateReport G L)) :
    Option (CandidateReport G L) :=
  reports.find? (passing x D R M2sq Hhi n)

structure SubstitutionReport where
  populationCounts : List Nat
  energyOne : Rat
  energyTwo : Rat
  highCorrectedWidth : Nat
  lowCorrectedWidth : Nat
  histogramExponents : List Int
  digitLevels : List Nat
  arcBundleWidths : List Nat
  deriving DecidableEq, Repr

-- First placement in a tie is a permitted fixed rule, not a quoted rule.
def placement (reports : List SubstitutionReport) : Bool :=
  decide ((reports.map SubstitutionReport.energyTwo).sum <
    (reports.map SubstitutionReport.energyOne).sum)

-- Position IDs store phase/base/high index, not individual low lane IDs.
structure Position where
  phase : Nat
  base : Nat
  high : Nat
  deriving DecidableEq, Repr

structure PortId where
  pos : Position
  port : Nat
  deriving DecidableEq, Repr

-- Source bundle or least port of a port set. Explicit fixed lexicographic
-- port order is a representation choice.
def address (p : PortId) : Nat × Nat × Nat × Nat :=
  (p.pos.phase,p.pos.base,p.pos.high,p.port)

def leastPort (ps : List PortId) : Option PortId :=
  ps.foldl (fun best p => match best with
    | none => some p
    | some q => if p.pos.phase < q.pos.phase ||
        (p.pos.phase == q.pos.phase && (p.pos.base < q.pos.base ||
          (p.pos.base == q.pos.base && (p.pos.high < q.pos.high ||
            (p.pos.high == q.pos.high && p.port < q.port))))) then some p else some q) none

inductive Occurrence where
  | bundle (source : PortId)
  | portSet (ports : List PortId)
  deriving DecidableEq, Repr

def owner : Occurrence → Option PortId
  | .bundle p => some p
  | .portSet ps => leastPort ps

-- New low index l maps to old l + displacement (binary vector addition).
-- Payload arrays are kept in source order; destination lanes use this
-- translation when accessing them. Ancestors retain their ordered IDs.
structure CosetRoute where
  source : Position
  destination : Position
  displacement : Nat
  ancestors : List Position
  deriving DecidableEq, Repr

def translatedLane (r : CosetRoute) (l : Nat) : Nat := Nat.xor l r.displacement

-- Source specifies a fixed padded array per contributing coset pair.
-- This local array representation retains component widths; sender equality
-- checks *all* bits, even those outside the exposed payload.
structure PaddedPart where
  payload : List Bool
  paddedWidth : Nat

def padded (p : PaddedPart) : List Bool :=
  p.payload ++ List.replicate (p.paddedWidth-p.payload.length) false

def message (parts : List PaddedPart) : List Bool := parts.flatMap padded

structure PhaseRecord (G L : Type) [Mul G] [Add G] [Zero G] where
  candidateReports : List (CandidateReport G L)
  substitutions : List SubstitutionReport
  occurrences : List Occurrence
  routes : List CosetRoute

def selectedTransform {G L : Type} [Mul G] [Add G] [Zero G]
    (x D R M2sq : Rat) (Hhi n : Nat) (phase : PhaseRecord G L) :
    Option (CandidateReport G L) :=
  chooseTransform x D R M2sq Hhi n phase.candidateReports

def selectedPlacement {G L : Type} [Mul G] [Add G] [Zero G]
    (phase : PhaseRecord G L) : Bool := placement phase.substitutions

-- Exact original-edge coset translation under the registered block shift.
-- Q is the cardinality of a low coset; the power-of-two split and
-- subsequent transformed/merged arc records are separate invariants.
def originalRoute {H : Nat} (b : Block H) (Q : Nat)
    (e : Fin (linkCount b)) (high : Nat) : CosetRoute :=
  let shift := (b.2.2.2.2.1 e).toNat
  let src : Position := ⟨0,(endAt b (e,false)).1.val,high⟩
  let dst : Position := ⟨0,(endAt b (e,true)).1.val,Nat.xor high (shift/Q)⟩
  ⟨src,dst,shift%Q,[src]⟩

-- Access actual Plan wire bits rather than a different assignment.
def wireBits {H U : Nat} {b : Block H} (p : Plan (U := U) b) (short : Nat)
    (path : Paths p short) (w : Fin (wiresOf p)) : List Bool :=
  List.ofFn (path.1 w)

def senderEquality {H U : Nat} {b : Block H} (p : Plan (U := U) b) (short : Nat)
    (path : Paths p short) (w : Fin (wiresOf p)) (parts : List PaddedPart) : Prop :=
  (∀ part ∈ parts, part.payload.length ≤ part.paddedWidth) ∧
    wireBits p short path w = message parts

theorem sameSenderBits {H U : Nat} {b : Block H} (p : Plan (U := U) b) (short : Nat)
    (path₁ path₂ : Paths p short) (w : Fin (wiresOf p)) (parts : List PaddedPart)
    (h₁ : senderEquality p short path₁ w parts)
    (h₂ : senderEquality p short path₂ w parts) :
    wireBits p short path₁ w = wireBits p short path₂ w :=
  h₁.2.trans h₂.2.symm

-- A phase-task attachment identifies routed arrays by actual wire and end.
structure WireRecord {H U : Nat} {b : Block H} (p : Plan (U := U) b) where
  route : CosetRoute
  wire : Fin (wiresOf p)
  parts : List PaddedPart
  sender : Fin (tasksOf p)
  receiver : Fin (tasksOf p)

def routedWire {H U : Nat} {b : Block H} (p : Plan (U := U) b) (short : Nat)
    (path : Paths p short) (r : WireRecord p) : Prop :=
  Sum.inr (r.wire,false) ∈ (taskOf p r.sender).2.2.2 ∧
  Sum.inr (r.wire,true) ∈ (taskOf p r.receiver).2.2.2 ∧
  r.sender ≠ r.receiver ∧ senderEquality p short path r.wire r.parts

-- Task attachments inherit the actual registered code, ordered arguments,
-- header and cap. This local record does not imply that a planner emits it.
def actualTask {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (t : Fin (tasksOf p)) := taskOf p t

structure TaskPosition {H U : Nat} {b : Block H} (p : Plan (U := U) b) where
  position : Position
  task : Fin (tasksOf p)

def attachedRoute {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (positions : List (TaskPosition p)) (r : WireRecord p) : Prop :=
  (∃ pos ∈ positions, pos.position = r.route.source ∧ pos.task = r.sender) ∧
  (∃ pos ∈ positions, pos.position = r.route.destination ∧ pos.task = r.receiver)

-- Ordinal addresses in the existing paid input, with explicit slice bounds.
structure InputSlice where
  start : Nat
  width : Nat
  deriving DecidableEq, Repr

def inputSlice (input : List Bool) (s : InputSlice) : List Bool :=
  (input.drop s.start).take s.width

def keyField (input : List Bool) (role width paddedWidth : Nat) (s : InputSlice) : Field :=
  ⟨role,width,paddedWidth,fromBits (inputSlice input s)⟩

-- Exact registered plan connectivity criterion.
def wellConnected {H U : Nat} {b : Block H} (p : Plan (U := U) b) : Prop :=
  let owns (t : Fin (tasksOf p)) (port : Token (U := U) b (wiresOf p)) :=
    port ∈ (p.2.2.2 t).2.2.2
  (∀ t, List.Nodup (taskOf p t).2.2.2) ∧
  (∀ port, ∃! t, owns t port) ∧
  (∀ e t, owns t (Sum.inr (e,false)) → ¬ owns t (Sum.inr (e,true))) ∧
  (∀ (u v : OpenPort b) (j : Fin U) t,
    u.val.1 = v.val.1 → owns t (Sum.inl (u,j)) → owns t (Sum.inl (v,j)))

def argLength {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (Q : Nat) (arg : Token (U := U) b (wiresOf p)) : Nat :=
  match arg with
  | .inl _ => Q
  | .inr (e,_) => lengthOf p e

def argumentStart {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (Q short : Nat) (t : Fin (tasksOf p)) (i : Nat) : Nat :=
  (taskOf p t).2.1.length * short +
    (((taskOf p t).2.2.2.take i).map (argLength p Q)).sum

-- Read the actual source table evaluator on the original base-record,
-- lane and ordered row pins. This is the registered Compression tableRun.
def originalTable {H : Nat} (b : Block H) (code : Code) (wide cap : Nat)
    (v : Fin (baseSize b)) (lane : Nat)
    (pins : PackedSourceInterface.Bits (valence b v)) : Nat :=
  let base := b.2.2.2.2.2 v
  let words := base.map (fun bit => if bit then 1 else 0)
  (run wide 0 cap 0 (fun _ => 0) code
    [words.length :: words, [lane], bits pins] (fun _ => false)).1

def rowTable {H : Nat} (b : Block H) (code : Code) (wide cap : Nat)
    (v : Fin (baseSize b)) (lane : Nat) : List Nat :=
  (List.range (2^(valence b v))).map
    (fun row => originalTable b code wide cap v lane (fun pin => row.testBit pin.val))

-- A source initial bundle uses consecutive old lanes, in source order;
-- its pin slices refer to original pin order. Displacement is represented
-- in the grammar separately rather than applied twice to row tables.
def initialLeaf {H : Nat} (b : Block H) (code : Code) (wide cap : Nat)
    (v : Fin (baseSize b)) (start w displacement : Nat)
    (slices : List (List Slice)) (uniform : Bool) : Leaf :=
  ⟨0,w,displacement,uniform,slices,
    (List.range (if uniform then 1 else w)).map
      (fun lane => rowTable b code wide cap v (start+lane))⟩

structure InitialLeafOrigin {H : Nat} (b : Block H) where
  base : Fin (baseSize b)
  start : Nat
  bundleWidth : Nat
  displacement : Nat
  slices : List (List Slice)
  uniform : Bool

def leafFromOrigin {H : Nat} {b : Block H} (code : Code) (wide cap : Nat)
    (r : InitialLeafOrigin b) : Leaf :=
  initialLeaf b code wide cap r.base r.start r.bundleWidth
    r.displacement r.slices r.uniform

-- Each original row table is supplied by the registered evaluator.
-- This does not generate the template/correction leaves or prove that
-- the argument slices are the canonically translated original pins.
def originalLeafLink {H : Nat} {b : Block H} (code : Code) (wide cap : Nat)
    (nodes : List Node) (nodeIndex : Fin nodes.length)
    (r : InitialLeafOrigin b) : Prop :=
  let node := nodes.get nodeIndex
  r.start + r.bundleWidth ≤ H ∧
    node.op = 0 ∧ node.leaf = leafFromOrigin code wide cap r

-- This condition is checked against original tables, not inferred from
-- a repeat flag. Pin placement into field slices and compositional node
-- generation remain separate source obligations.
def uniformTable {H : Nat} (b : Block H) (code : Code) (wide cap : Nat)
    (v : Fin (baseSize b)) (start w : Nat) : Prop :=
  ∀ lane : Fin w, rowTable b code wide cap v (start+lane.val) =
    rowTable b code wide cap v start

def leafLink {H : Nat} {b : Block H} (code : Code) (wide cap : Nat)
    (nodes : List Node) (nodeIndex : Fin nodes.length)
    (r : InitialLeafOrigin b) : Prop :=
  originalLeafLink code wide cap nodes nodeIndex r ∧
    (r.uniform = true → uniformTable b code wide cap r.base r.start r.bundleWidth)

-- Final task record obtains header, code, order, and input *from the Plan*.
-- Key field placements must have in-range inputs and cut padding zero;
-- no claim that the source allocator produces these addresses.
structure FieldOrigin where
  role : Nat
  width : Nat
  paddedWidth : Nat
  location : InputSlice
  deriving DecidableEq, Repr

def fieldFromInput (input : List Bool) (f : FieldOrigin) : Field :=
  keyField input f.role f.width f.paddedWidth f.location

def fieldLink (input : List Bool) (f : FieldOrigin) : Prop :=
  f.role < 3 ∧ f.width ≤ f.paddedWidth ∧
  f.location.width = f.paddedWidth ∧
  f.location.start + f.location.width ≤ input.length ∧
  (inputSlice input f.location).drop f.width =
    List.replicate (f.paddedWidth-f.width) false

-- Bind a non-internal field to one particular ordered argument of taskOf.
-- Role 2 is an open interval; roles 0 and 1 are shared active/cut messages.
def argumentFieldLink {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (Q short : Nat) (t : Fin (tasksOf p)) (f : FieldOrigin) : Prop :=
  ∃ i : Fin (taskOf p t).2.2.2.length,
    let arg := (taskOf p t).2.2.2.get i
    let start := argumentStart p Q short t i.val
    (match arg with | .inl _ => f.role = 2 | .inr _ => f.role < 2) ∧
    start ≤ f.location.start ∧
    f.location.start + f.location.width ≤ start + argLength p Q arg

def finalKey (input : List Bool) (fields : List (FieldOrigin ⊕ Nat))
    (nodes : List Node) (digit : Nat) : Key :=
  ⟨fields.map (fun f => match f with
      | .inl ext => fieldFromInput input ext
      | .inr width => ⟨3,width,width,0⟩), nodes, digit⟩

-- Every recorded external field is tied to an actual paid argument.
-- Internal fields are left for the grammar's own summation, not input.
def finalFieldsLinked {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p))
    (fields : List (FieldOrigin ⊕ Nat)) : Prop :=
  ∀ f, Sum.inl f ∈ fields →
    argumentFieldLink p Q short t f ∧ fieldLink (paidInput p short x path t) f

def taskKey {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p))
    (fields : List (FieldOrigin ⊕ Nat)) (nodes : List Node) (digit : Nat) : Key :=
  finalKey (paidInput p short x path t) fields nodes digit

-- Source phase attachment for the actual task: each received or sent
-- record is an actual Plan wire with an ordered source route. The source
-- does not provide a completed field/phase-to-instruction compiler.
def phaseWireLinks {H U : Nat} {G L : Type} [Mul G] [Add G] [Zero G]
    {b : Block H} (p : Plan (U := U) b) (short : Nat) (path : Paths p short)
    (phase : PhaseRecord G L) (positions : List (TaskPosition p))
    (records : List (WireRecord p)) : Prop :=
  wellConnected p ∧
    phase.routes = records.map WireRecord.route ∧
    ∀ r ∈ records, attachedRoute p positions r ∧ routedWire p short path r

-- The exact registered format for a task header with an explicit payload.
-- The public report-to-payload and compiler-to-code maps are not provided
-- by this relation; the code is only the code already stored in taskOf.
def headerLink {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (Q short : Nat) (t : Fin (tasksOf p)) (payload : CellList) : Prop :=
  (taskOf p t).2.1 =
    taskHeader short payload ((taskOf p t).2.2.2.map (argLength p Q))

-- A partial source origin record in the actual plan, with concrete
-- phase attachments, original leaves, ordered arguments and parsed key.
-- This is a typed relation on recorded data, not a claim of existence,
-- source-generation coverage, or compiler correctness.
def recordedTaskOrigin {H U Q : Nat} {G L : Type} [Mul G] [Add G] [Zero G]
    {b : Block H} (p : Plan (U := U) b) (short : Nat)
    (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p))
    (phase : PhaseRecord G L) (positions : List (TaskPosition p))
    (records : List (WireRecord p)) (payload : CellList)
    (fields : List (FieldOrigin ⊕ Nat)) (nodes : List Node) (digit : Nat)
    (evaluator : Code) (wide cap : Nat)
    (leaves : List (Fin nodes.length × InitialLeafOrigin b)) : Prop :=
  phaseWireLinks p short path phase positions records ∧
    (∃ pos ∈ positions, pos.task = t) ∧
    (∀ occ ∈ phase.occurrences, (owner occ).isSome = true) ∧
    headerLink p Q short t payload ∧
    finalFieldsLinked p short x path t fields ∧
    (∀ leaf ∈ leaves, leafLink evaluator wide cap nodes leaf.1 leaf.2) ∧
    let k := taskKey p short x path t fields nodes digit
    parse (serialize k) = some k

-- Actual paid input, existing grammar codec, existing dictionary sign.
def taskKeySign {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p))
    (fields : List (FieldOrigin ⊕ Nat)) (nodes : List Node) (digit : Nat) : Int :=
  sign (dictionary (serialize (taskKey p short x path t fields nodes digit))).val

theorem taskKeySign_checked {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p))
    (fields : List (FieldOrigin ⊕ Nat)) (nodes : List Node) (digit : Nat)
    (h : let k := taskKey p short x path t fields nodes digit
         parse (serialize k) = some k) :
    taskKeySign p short x path t fields nodes digit =
      let k := taskKey p short x path t fields nodes digit
      if (contraction k).natAbs.testBit k.digit then
        if contraction k < 0 then -1 else 1 else 0 := by
  exact valid_signedDigit _ _ h

#print axioms sameSenderBits
#print axioms taskKeySign_checked

end PackedPlanOrigin
