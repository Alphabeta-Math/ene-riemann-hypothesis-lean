import Personal.PackedPhaseCompiler
import Personal.PackedVerifierMachine

/- Le Blanc CC BY 4.0 paper.tex §§A.5–A.6, specifically 7502–7615.
Independent local executable partial compiler. Inspired by openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2, lean/LICENSE Apache-2.0:
VPVNP/RAMTapePublicExprCompiler.compile (816b257cb68cdc64f4392c3fa6e581094362b2f2)
fixed syntax/register lowering; CompressorBlockProgram.initial/shrink/refresh
(548a4c271843d9e02612ddcab641d3a56569f93f), chronological visits;
CompressorRecordsBundleRAM.visit/readAddress (aec1960245ca2100fed896f1dcb3b35559b5282d),
CompressorRecordsBundleKeys.numericKey (1115b82d7b8ac0e2a444f3c9856fa0006145d1d5),
CompressorRecordsShrink.row (e15c541abdc86e62410936a1a42f914aa4327d9c),
SlotPacking.PackingData.placement (03294a0ebabc7504711d23d87039fb0f3885eb73);
BorderVNP/RoutingISAEvaluator.assemble (5e40b28f94a600dfde64f3e065837cb38acdb8f9).
No imported OpenAI definitions or proofs. This implements actual fixed-base scan
and sender-record check fragments; not yet a compiler for all source phases. -/
namespace PackedUniformCompiler
open PackedSourceInterface PackedPhaseCompiler PackedTaskCodeBinding
set_option autoImplicit false

inductive Expr where
  | constant (n : Nat)
  | cell (arg index : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  deriving Repr, Inhabited

def eval (input : List CellList) : Expr → Nat
  | .constant n => n
  | .cell a i => ((input[a]?.getD [])[i]?).getD 0
  | .add a b => eval input a + eval input b
  | .sub a b => eval input a - eval input b
  | .mul a b => eval input a * eval input b

-- Static input width directory determines integer bounds. No read of lane data.
def maximum (widths : List (List Nat)) : Expr → Nat
  | .constant n => n
  | .cell a i => 2^((widths[a]?.getD [])[i]?.getD 0)-1
  | .add a b => maximum widths a + maximum widths b
  | .sub a _ => maximum widths a
  | .mul a b => maximum widths a * maximum widths b

def fits (w : Nat) (widths : List (List Nat)) : Expr → Bool
  | .constant n => n < 2^w
  | .cell a i => a < widths.length && i < widths[a]!.length &&
      widths[a]![i]! ≤ w
  | .add a b => fits w widths a && fits w widths b &&
      maximum widths (.add a b) < 2^w
  | .sub a b => fits w widths a && fits w widths b
  | .mul a b => fits w widths a && fits w widths b &&
      maximum widths (.mul a b) < 2^w

-- result at r; recursive temporaries start above r. Multiplication is
-- expanded to fixed shift/add operations because this ISA has no mul.
def multCode (w r : Nat) : Code :=
  [ins 3 (r+2) 0, ins 3 (r+3) 1] ++
  (List.range w).flatMap (fun i =>
    [ins 3 (r+4) i, ins 12 (r+5) (r+1) (r+4),
     ins 7 (r+5) (r+5) (r+3),
     ins 11 (r+6) r (r+4),
     -- turn bit into all-ones mask
     ins 3 (r+7) 0, ins 6 (r+5) (r+7) (r+5),
     ins 7 (r+6) (r+6) (r+5), ins 5 (r+2) (r+2) (r+6)]) ++
  [ins 4 r (r+2)]

def lower (w r : Nat) : Expr → Code
  | .constant n => [ins 3 r n]
  | .cell a i => [ins 3 r a, ins 3 (r+1) i, ins 17 r r (r+1)]
  | .add a b => lower w r a ++ lower w (r+1) b ++ [ins 5 r r (r+1)]
  | .sub a b => lower w r a ++ lower w (r+1) b ++
      -- Underflow flag from the original operands. Convert its negation
      -- to an all-ones/zero bitmask; do not expose modular wraparound.
      [ins 13 (r+2) r (r+1), ins 6 r r (r+1),
       ins 3 (r+3) 1, ins 6 (r+2) (r+3) (r+2),
       ins 3 (r+3) 0, ins 6 (r+2) (r+3) (r+2),
       ins 7 r r (r+2)]
  | .mul a b => lower w r a ++ lower w (r+1) b ++ multCode w r

def sum (xs : List Expr) : Expr := xs.foldl Expr.add (.constant 0)
def square (e : Expr) : Expr := .mul e e

-- A fixed field of old width bits, in source order. Sender and receiver
-- are routed separately; neither receives a free host-created width.
structure WidthField where
  arg : Nat
  start : Nat
  bits : Nat
  deriving Repr

def decodeWidth (f : WidthField) : Expr :=
  sum ((List.range f.bits).map fun i =>
    .mul (.constant (2^i)) (.cell f.arg (f.start+i)))

structure BaseScan where
  high : Nat
  low : Nat
  poly : Nat
  R : Nat
  t : Nat -- publicly selected group size; public procedure checks it
  m : Nat
  fields : List (List WidthField)
  shears : List (List Nat)
  deriving Repr

def loads (s : BaseScan) : List Expr :=
  s.fields.map fun fs => .add (.constant s.m) (sum (fs.map decodeWidth))

-- The base totals and every transformed slice and group are computed from
-- identical original paid lanes; report words are not used as arithmetic inputs.
def candidateStats (s : BaseScan) (a : Affine) : List Expr :=
  let ls := loads s
  let change := fun gl =>
    let j := image s.high s.poly a gl
    (ls[j.1*s.low+j.2]?).getD (.constant 0)
  let gs := groups s.high s.low s.t
  let total := sum ls
  let sq := sum (gs.map fun g => square (sum (g.map change)))
  ((slices s.high s.low s.R).map fun sl => sum (sl.map change)) ++
    -- Both sides of the cleared-denominator centered identity.
    [sq, .mul (.constant (s.high*s.low)) sq,
      .mul (.constant s.t) (square total)]

def reportExprs (s : BaseScan) : List Expr :=
  let ls := loads s
  [sum ls, sum (ls.map square)] ++
    (candidates s.high s.poly s.shears).flatMap (candidateStats s)

def scanOK (s : BaseScan) : Bool :=
  powTwo s.high && powTwo s.low && powTwo s.R &&
  s.R ≤ s.high && s.t > 0 && s.R % s.t == 0 &&
  s.fields.length == s.high*s.low &&
  !s.shears.isEmpty &&
  s.shears.all (fun cs => cs.length == s.high.log2 && cs.all (· < s.low)) &&
  ((List.range s.high).drop 1).all (validMultiplier s.high s.poly)

structure Comparison where
  left : Expr
  right : Expr
  deriving Repr, Inhabited

def holds (input : List CellList) (c : Comparison) : Bool :=
  eval input c.left == eval input c.right

def compileComparison (w r reject : Nat) (c : Comparison) : Code :=
  lower w r c.left ++ lower w (r+1) c.right ++
    [ins 14 r r (r+1), ins 19 reject r]

-- Full candidate record: physical count, base total, squared base total,
-- group size, pairs of (slice count, slice total), group-square total,
-- signed centered numerator. Repeated base data are checked on every record.
def scanRecordWords (s : BaseScan) : Nat := 7+2*s.R

def scanWords (s : BaseScan) : Nat :=
  (candidates s.high s.poly s.shears).length * scanRecordWords s

def scanChecks (s : BaseScan) (offset : Nat) : List Comparison :=
  let ls := loads s
  (candidates s.high s.poly s.shears).zipIdx.flatMap (fun (a,i) =>
    let p := offset+i*scanRecordWords s
    let xs := candidateStats s a
    [⟨.constant (s.high*s.low), .cell 0 p⟩,
     ⟨sum ls, .cell 0 (p+1)⟩,
     ⟨sum (ls.map square), .cell 0 (p+2)⟩,
     ⟨.constant s.t, .cell 0 (p+3)⟩] ++
    ((slices s.high s.low s.R).zipIdx.flatMap fun (sl,j) =>
      [⟨.constant sl.length, .cell 0 (p+4+2*j)⟩,
       ⟨xs[j]!, .cell 0 (p+5+2*j)⟩]) ++
    [⟨xs[s.R]!, .cell 0 (p+4+2*s.R)⟩,
     ⟨.constant 0, .cell 0 (p+5+2*s.R)⟩,
     ⟨.sub xs[s.R+1]! xs[s.R+2]!, .cell 0 (p+6+2*s.R)⟩])

-- Padded sender copies. The public routing procedure chooses the offsets;
-- each transmitted bit is checked, including zeros beyond the active portion.
structure CopyRow where
  arg : Nat
  start : Nat
  active : List KeyBit
  padded : Nat
  deriving Repr

def bitExpr : KeyBit → Expr
  | .literal b => .constant (if b then 1 else 0)
  | .input a i => .cell a i

-- KeyBit.input is a reference to an original unit-width cell, not
-- a nonzero test on an arbitrary word. The option lookups distinguish
-- missing arguments/indices from real declared widths.
def validBit (widths : List (List Nat)) : KeyBit → Bool
  | .literal _ => true
  | .input a i => ((widths[a]?).bind fun xs => xs[i]?) == some 1

theorem validBitExample :
    validBit [[16,16],[1,1]] (.literal true) = true ∧
    validBit [[16,16],[1,1]] (.input 1 1) = true ∧
    validBit [[16,16],[1,1]] (.input 0 0) = false ∧
    validBit [[16,16],[1,1]] (.input 1 2) = false ∧
    validBit [[16,16],[1,1]] (.input 2 0) = false := by decide

def copyChecks (r : CopyRow) : List Comparison :=
  (List.range r.padded).map fun i =>
    ⟨bitExpr (r.active[i]?.getD (.literal false)), .cell r.arg (r.start+i)⟩

def lengthChecks (w : Nat) (lengths : List Nat) : List Comparison :=
  let hdr := taskHeader w [] lengths
  (hdr.zipIdx).map fun (v,i) => ⟨.constant v, .cell 0 i⟩

-- The compiler takes typed scan/copy/key layouts, not caller-supplied code.
-- Header payload is sized explicitly and its report portion verified.
structure Task where
  widths : List (List Nat)
  scan : BaseScan
  reportOffset : Nat
  copies : List CopyRow
  keys : List (List KeyBit)
  deriving Repr

def checks (w : Nat) (t : Task) : List Comparison :=
  let lengths := t.widths.tail.map List.length
  let prelude := taskHeader w
    (List.replicate (t.widths.head!.length - (3+2*lengths.length)) 0) lengths
  ((prelude.take (3+2*lengths.length)).zipIdx.map
    fun (v,i) => ⟨.constant v,.cell 0 i⟩) ++
    scanChecks t.scan t.reportOffset ++ t.copies.flatMap copyChecks

def compile (w keyLimit cap : Nat) (t : Task) : Option Code := do
  let cs := checks w t
  let qs := runtimeLayouts t.keys
  let r := 6+(t.keys.map List.length).sum
  if !scanOK t.scan || t.widths.isEmpty ||
    !(t.widths.head!.all (· == w)) ||
    !(t.widths.tail.all (fun xs => xs.all (· == 1))) ||
    t.reportOffset < 3+2*t.widths.tail.length ||
    t.reportOffset+scanWords t.scan >
      t.widths.head!.length ||
    !t.scan.fields.flatten.all (fun f =>
      f.arg > 0 && f.arg < t.widths.length &&
      f.start+f.bits ≤ t.widths[f.arg]!.length) ||
    !t.copies.all (fun c => c.arg > 0 && c.arg < t.widths.length &&
      c.start+c.padded ≤ t.widths[c.arg]!.length && c.active.length ≤ c.padded &&
      c.active.all (validBit t.widths)) ||
    !cs.all (fun c => fits w t.widths c.left && fits w t.widths c.right) ||
    !(t.keys.flatten.all (validBit t.widths)) ||
    !(qs.all (fun q => q.length ≤ keyLimit && q.start+q.length ≤ 2^w)) then none else
  let body := fun reject => cs.flatMap (compileComparison w r reject) ++ emitRuntimeKeys t.keys
  let prelude := (body 0).length
  let suffix := emitSuffix prelude qs
  let code := body (prelude+suffix.length-1) ++ suffix
  let paid := t.widths.flatten.sum
  if !(code.length < 2^w && code.all (fun (op,a,b,c) =>
    op.val < 2^w && a < 2^w && b < 2^w && c < 2^w)) ||
      paid+code.length+(qs.map QueryLayout.length).sum > cap then none else
  pure code

def bindPlan {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (task : Fin (tasksOf p)) (Q w keyLimit : Nat) (t : Task) : Bool :=
  let (code,header,cap,order) := taskOf p task
  let widths := List.replicate header.length w :: (order.map fun token =>
    List.replicate (match token with
      | .inl _ => Q
      | .inr (e,_) => lengthOf p e) 1)
  widths == t.widths && compile w keyLimit cap t == some code

def config (w keyLimit cap : Nat) (t : Task) : Option PackedVerifierMachine.Config := do
  let code ← compile w keyLimit cap t
  pure ⟨w,cap,keyLimit,t.widths.flatten.sum,code,t.widths⟩

def execute (w keyLimit cap : Nat) (t : Task) (dict : Dictionary)
    (input : List CellList) : Option (Nat × CellList × Nat × Bool) := do
  let c ← config w keyLimit cap t
  if input.map List.length != t.widths.map List.length ||
    !((input.zip t.widths).all fun (cells,ws) =>
      (cells.zip ws).all fun (v,k) => v < 2^k) then none else
  pure (run w keyLimit cap c.inputCost dict c.code input fun _ => false)

-- Explicit trace acceptance relation for the real packet verifier, not a
-- proof of the lowering. The paid tape and machine configuration are linked.
def traceAccept (w keyLimit cap : Nat) (t : Task) (dict : Dictionary)
    (input : List CellList) (width packet logN : Nat)
    (packets : List (List PackedVerifierMachine.Row)) : Bool :=
  match config w keyLimit cap t with
  | none => false
  | some c =>
    if input.map List.length != t.widths.map List.length ||
      !((input.zip t.widths).all fun (cells,ws) =>
        (cells.zip ws).all fun (v,k) => v < 2^k) then false else
    let paid := (input.zip t.widths).flatMap fun (cells,ws) =>
      (cells.zip ws).flatMap fun (v,k) => (List.range k).map (v.testBit)
    PackedVerifierMachine.fixedPacketCheck c dict paid width packet logN packets

-- Same expression code for different private values.
def sampleExpr : Expr := .mul (.cell 0 0) (.cell 0 1)
def sampleCode : Code := lower 8 8 sampleExpr ++ [ins 18 0 8, ins 1 0]
theorem sampleA : (run 8 0 128 16 (fun _ => 0) sampleCode [[2,3]] (fun _ => false)).2.1 = [6] := by decide
theorem sampleB : (run 8 0 128 16 (fun _ => 0) sampleCode [[4,3]] (fun _ => false)).2.1 = [12] := by decide
def signedSample : Code :=
  let body := [ins 3 1 0,ins 3 2 0,ins 17 6 1 2]
  body ++ emitSuffix body.length [⟨6,1⟩]
theorem signedSampleA :
    (run 8 1 30 1 (fun b => if b == [true] then 2 else 1)
      signedSample [[0]] (fun _ => false)).1 = 1 := by decide
theorem signedSampleB :
    (run 8 1 30 1 (fun b => if b == [true] then 2 else 1)
      signedSample [[1]] (fun _ => false)).1 = 2 := by decide
end PackedUniformCompiler

namespace PackedUniformCompiler
open PackedSourceInterface PackedPhaseCompiler PackedTaskCodeBinding
open PackedPlanOrigin PackedKeyDictionaryDefinitions
set_option autoImplicit false

-- Source issuance is independent of success of compilation and independent
-- of the actual lane bits. The registered plan supplies interval and shared
-- message order. Its code is NOT a premise of issuance.
structure IssuedTask {H U : Nat} {b : Block H} (p : Plan (U := U) b) where
  task : Fin (tasksOf p)
  payload : CellList
  phase : Nat
  maxList : Nat
  maxCap : Nat

def issued {H U : Nat} {b : Block H} {p : Plan (U := U) b}
    (Q w : Nat) (t : IssuedTask p) : Prop :=
  let (_,header,cap,order) := taskOf p t.task
  header = taskHeader w t.payload (order.map (argLength p Q)) ∧
  header.length ≤ t.maxList ∧ order.length ≤ t.maxList ∧
  (∀ x ∈ header, x < 2^w) ∧
  taskInputBits p Q w t.task ≤ cap ∧ cap ≤ t.maxCap

def issuedInput {H U Q : Nat} {b : Block H} {p : Plan (U := U) b}
    (w : Nat) (t : IssuedTask p) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p w) : List CellList :=
  (taskOf p t.task).2.1 :: arguments p w x path t.task

-- Separate semantic source decisions and declared reports. These types do
-- not hide successful source execution or compiler existence in issuance.
structure RepackPublic where
  m : Nat
  d : Nat
  high : Nat
  low : Nat
  R : Nat
  poly : Nat
  x : Rat
  D : Rat
  X : Rat
  edges : List Edge
  arcs : List Arc
  shears : List (List Nat)

def repackInput (p : RepackPublic) (before : Bases) : RepackInput :=
  ⟨p.m,p.d,p.high,p.low,p.R,p.poly,p.x,p.D,before,p.edges,p.shears⟩

structure RepackDeclared where
  sizes : List Nat
  reports : List (Affine × List CandidateBaseReport)
  transform : Affine
  exceptional : List Nat

structure RepackOutput where
  trees : List Key
  intersections : List Intersection

def repackStep (p : RepackPublic) (a : RepackDeclared)
    (before : Bases) (digitLevels : List Nat) : Option RepackOutput := do
  let r := repackInput p before
  let result ← repackWithReference r p.X
  if a.sizes != result.sizes || a.transform != result.selected.transform ||
    a.reports != result.scans.map (fun s => (s.transform,s.reports)) ||
    a.exceptional != result.exceptionalBases then none else
  let keys ← gathered r result digitLevels
  let ic ← intersections r result p.arcs
  pure ⟨keys,ic⟩

-- The first transition reads actual original fields, not a freely supplied
-- list of leaves, and uses the original topology.
def initialSource {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short)
    (cosetTask : Fin (baseSize b) → Fin U → Fin (tasksOf p))
    (wireMap : Fin (linkCount b) → Fin U → Fin (wiresOf p))
    (evaluator : Code) (wide cap w : Nat) (uniform : Bool) : Option Bases :=
  originalArrays p short x path cosetTask wireMap evaluator wide cap w uniform

structure ShrinkPublic where
  graph : SlotGraph
  m : Nat
  catalog : List TemplateDirection

structure ShrinkDeclared where
  reports : List SubstitutionReport
  second : Bool
  bundleWidths : List Nat

structure ShrinkOutput where
  demands : List DemandPair
  fields : List SupplyField
  gatheredOldTrees : List Key

-- Ordered old width columns, actually checked against declared placement
-- statistics and corrected widths; old-tree gathering is explicit. The
-- incorporation of template supply leaves and ties is a remaining gap.
def shrinkStep (p : ShrinkPublic) (a : ShrinkDeclared)
    (oldWidths : List (List Nat)) (oldTrees : List (List Key))
    (guesses : List HistogramGuess) (levels : List Nat) : Option ShrinkOutput := do
  let r ← shrinkingDemands p.graph oldWidths
  let sub ← substitute r p.m p.catalog guesses
  if sub.substitutionReports != a.reports || sub.second != a.second ||
    sub.fields.map SupplyField.width != a.bundleWidths then none else
  let trees ← gatherShrink r sub oldTrees levels
  pure ⟨r.demands,sub.fields,trees⟩

structure RestorePublic where
  bases : Nat
  degree : Nat
  high : Nat
  low : Nat
  arcs : List Arc

def restoreStep (p : RestorePublic) (widths : List (List Nat))
    (declared : List Nat) : Option Restoration := do
  let out ← restoreDemands p.bases p.degree p.high p.low p.arcs widths
  if out.concatenations.map (fun c => c.widths.sum) != declared then none else
  pure out

-- These constructor relations record actual finite operations in phase
-- order; they are separate from issued-task status and the code generator.
inductive SourceStep where
  | repack (p : RepackPublic) (announced : RepackDeclared)
      (before : Bases) (levels : List Nat) (out : RepackOutput)
      (checked : repackStep p announced before levels = some out)
  | shrink (p : ShrinkPublic) (announced : ShrinkDeclared)
      (widths : List (List Nat)) (trees : List (List Key))
      (guesses : List HistogramGuess) (levels : List Nat) (out : ShrinkOutput)
      (checked : shrinkStep p announced widths trees guesses levels = some out)
  | restore (p : RestorePublic) (widths : List (List Nat))
      (announced : List Nat) (out : Restoration)
      (checked : restoreStep p widths announced = some out)

def senderRecord (width : Nat) (trees : List Key) : Option (List Bool) :=
  recordBits width trees

def senderRecordChecks {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (w : Nat) (path : Paths p w) (wire : Fin (wiresOf p))
    (width : Nat) (trees : List Key) : Bool :=
  checkWire p w path wire width trees

def finalSign (keyLimit : Nat) (keys : List Key) : Int :=
  if keys.all (fun key => (serialize key).length ≤ keyLimit) then
    (keys.map (fun key => sign (dictionary (serialize key)).val)).prod
  else 0

-- Source arithmetic regression: two different actual old width columns
-- produce different report values in the identical fixed scan template.
def regressionScan : BaseScan :=
  ⟨2,1,3,2,1,0,[[⟨1,0,1⟩],[⟨1,1,1⟩]],[[0]]⟩
theorem reportSumZero :
    eval [[],[0,0]] (reportExprs regressionScan).head! = 0 := by decide
theorem reportSumOne :
    eval [[],[1,0]] (reportExprs regressionScan).head! = 1 := by decide
theorem reportWrong :
    holds [[2,0,0],[1,0]] (scanChecks regressionScan 0)[1]! = false := by decide
end PackedUniformCompiler

namespace PackedUniformCompiler
open PackedSourceInterface PackedPhaseCompiler PackedPlanOrigin PackedTaskCodeBinding
set_option autoImplicit false

def originalArcs {H : Nat} (b : Block H) (Q : Nat) : List Arc :=
  (List.ofFn fun e : Fin (linkCount b) =>
    let a := endAt b (e,false)
    let z := endAt b (e,true)
    let shift := (b.2.2.2.2.1 e).toNat
    ⟨a.1.val,z.1.val,a.2.val,z.2.val,shift/Q,shift%Q⟩)

-- Public coordinates of ownership from the declared repacking choice.
-- This geometry exists even when the announced sums are false.
def announcedGroups (p : RepackPublic) (a : RepackDeclared) :
    List (Nat × List (List (Nat × Nat))) :=
  a.sizes.zipIdx |>.map fun (t,v) =>
    (v,(groups p.high p.low t).map (List.map (image p.high p.poly a.transform)))

def declaredRepackShape (p : RepackPublic) (a : RepackDeclared)
    (bases : Nat) : Bool :=
  a.sizes.length == bases &&
  a.sizes.all (fun t => t > 0 && p.R % t == 0) &&
  (candidates p.high p.poly p.shears).contains a.transform &&
  a.reports.map Prod.fst == candidates p.high p.poly p.shears &&
  a.reports.all (fun (_,rs) => rs.length == bases &&
    rs.all (fun r => r.slices.length == p.R)) &&
  a.exceptional.all (· < bases)

def encWords (xs : List Nat) : List Nat := xs.length :: xs
def encInt (x : Int) : List Nat := [if x < 0 then 1 else 0,x.natAbs]
def encRat (x : Rat) : List Nat := encInt x.num ++ [x.den]
def affineWords (a : Affine) : List Nat := [a.a,a.b] ++ encWords a.columns

def baseWords (r : CandidateBaseReport) : List Nat :=
  [r.base.lanes,r.base.loadSum,r.base.squaredLoadSum,r.base.groupSize] ++
  encWords (r.slices.flatMap fun s => [s.count,s.total]) ++ [r.groupTotalsSquaredSum]

def repackWords (a : RepackDeclared) : List Nat :=
  encWords a.sizes ++ affineWords a.transform ++ encWords a.exceptional ++
    encWords (a.reports.flatMap fun (f,rs) =>
      affineWords f ++ encWords (rs.flatMap baseWords))

def subWords (r : SubstitutionReport) : List Nat :=
  encWords r.populationCounts ++ encRat r.energyOne ++ encRat r.energyTwo ++
  [r.highCorrectedWidth,r.lowCorrectedWidth] ++
  encWords (r.histogramExponents.flatMap encInt) ++ encWords r.digitLevels ++
  encWords r.arcBundleWidths

-- Phase descriptions are public and their complete report payload is
-- encoded before the run. Public allocation remains a separate operation.
inductive DeclaredPhase where
  | repack (p : RepackPublic) (a : RepackDeclared) (bases : Nat)
  | shrink (p : ShrinkPublic) (a : ShrinkDeclared)
  | restore (p : RestorePublic) (widthTotals : List Nat)
  | final (positions : List Position)

def phaseWords : DeclaredPhase → List Nat
  | .repack _ a _ => 0 :: repackWords a
  | .shrink _ a => [1, if a.second then 1 else 0] ++
      encWords a.bundleWidths ++ encWords (a.reports.flatMap subWords)
  | .restore _ ws => 2 :: encWords ws
  | .final ps => 3 :: encWords (ps.flatMap fun p => [p.phase,p.base,p.high])

def publicShape : DeclaredPhase → Bool
  | .repack p a n => declaredRepackShape p a n
  | .shrink p _ => slotGood p.graph
  | .restore p _ => powTwo p.degree && powTwo p.high && powTwo p.low && p.degree ≤ p.high
  | .final ps => ps.Nodup

structure DeclaredRoute where
  route : CosetRoute
  words : Nat
  ownerOccurrence : Occurrence

-- A declared route determines an owner before looking at any paid bits.
def routeOwner (r : DeclaredRoute) : Option PortId := owner r.ownerOccurrence

-- Public fixed directory: no private widths are used to choose the owner,
-- wire length or endpoint. Partial domain: derivation of the complete
-- phase directory from the source slot procedure is still missing.
structure PublicDirectory {H U : Nat} {b : Block H} (p : Plan (U := U) b) where
  positions : List (TaskPosition p)
  routes : List (Fin (wiresOf p) × DeclaredRoute)

def directoryBound {H U : Nat} {b : Block H} {p : Plan (U := U) b}
    (D : PublicDirectory p) (bound : Nat) : Prop :=
  D.positions.length ≤ bound ∧ D.routes.length ≤ bound ∧
  (D.routes.map Prod.fst).Nodup ∧
  ∀ r : Fin (wiresOf p) × DeclaredRoute, r ∈ D.routes →
    r.2.words = lengthOf p r.1 ∧ (routeOwner r.2).isSome = true ∧
    ∃ src ∈ D.positions, ∃ dst ∈ D.positions,
      src.position = r.2.route.source ∧ dst.position = r.2.route.destination ∧
      (Sum.inr (r.1,false) : Token (U := U) b (wiresOf p)) ∈ (taskOf p src.task).2.2.2 ∧
      (Sum.inr (r.1,true) : Token (U := U) b (wiresOf p)) ∈ (taskOf p dst.task).2.2.2

def issuedPhase {H U : Nat} {b : Block H} {p : Plan (U := U) b}
    (Q w : Nat) (D : PublicDirectory p) (phase : DeclaredPhase)
    (i : IssuedTask p) : Prop :=
  publicShape phase = true ∧ issued Q w i ∧
  directoryBound D i.maxList ∧
  i.payload = phaseWords phase ∧
  (∃ pos ∈ D.positions, pos.task = i.task ∧ pos.position.phase = i.phase)

end PackedUniformCompiler

namespace PackedUniformCompiler
open PackedSourceInterface PackedPhaseCompiler PackedPlanOrigin PackedTaskCodeBinding
set_option autoImplicit false

-- Local fixed report header projection: retain all physical fields and
-- signed centered values, including wrong but well-shaped announcements.
def baseScanPayload (base : Nat) (a : RepackDeclared) : Option CellList := do
  let all ← a.reports.mapM fun (_,rs) => rs[base]?
  pure (all.flatMap fun r =>
    [r.base.lanes,r.base.loadSum,r.base.squaredLoadSum,r.base.groupSize] ++
    r.slices.flatMap (fun sl => [sl.count,sl.total]) ++
    [r.groupTotalsSquaredSum] ++ encInt (centeredNumerator r))

-- Public geometry/selection binding, not a claim that the reports are true.
-- Width-field occurrence and source directory *generation* remain open.
def scanMatches (p : RepackPublic) (a : RepackDeclared) (base : Nat) (s : BaseScan) : Bool :=
  scanOK s && s.high == p.high && s.low == p.low && s.poly == p.poly &&
    s.R == p.R && s.m == p.m && s.shears == p.shears &&
    a.sizes[base]? == some s.t

-- Local scan issuance is the repack specialization of the declared phase
-- relation, with its *local* report projection in the paid task header,
-- rather than the separate global phaseWords payload.
def baseScanHeader {H U : Nat} {b : Block H} {p : Plan (U := U) b}
    (Q w base : Nat) (D : PublicDirectory p) (phase : DeclaredPhase)
    (i : IssuedTask p) (t : Task) : Prop :=
  match phase with
  | .repack pub a bases =>
    publicShape phase = true ∧ base < bases ∧ scanMatches pub a base t.scan = true ∧
    issued Q w i ∧ directoryBound D i.maxList ∧
    (∃ pos ∈ D.positions, pos.task = i.task ∧ pos.position.phase = i.phase ∧
      pos.position.base = base) ∧
    t.widths = (List.replicate (taskOf p i.task).2.1.length w ::
      (taskOf p i.task).2.2.2.map (fun token =>
        List.replicate (argLength p Q token) 1)) ∧
    t.reportOffset = 3+2*(taskOf p i.task).2.2.2.length ∧
    i.payload.length = scanWords t.scan ∧ baseScanPayload base a = some i.payload
  | _ => False

-- Independent code check is deliberately not part of issuance, but must
-- hold for the local compiler to realize the registered task program.
def boundBaseScan {H U : Nat} {b : Block H} {p : Plan (U := U) b}
    (Q w keyLimit base : Nat) (D : PublicDirectory p) (phase : DeclaredPhase)
    (i : IssuedTask p) (t : Task) : Prop :=
  baseScanHeader Q w base D phase i t ∧ bindPlan p i.task Q w keyLimit t = true

def subRegression : Expr := .sub (.cell 0 0) (.cell 0 1)
def subRegressionCode : Code := lower 8 8 subRegression ++ [ins 18 0 8, ins 1 0]
theorem subUnderflow : fits 8 [[8,8]] subRegression = true ∧
    eval [[2,3]] subRegression = 0 ∧
    (run 8 0 128 16 (fun _ => 0) subRegressionCode [[2,3]] (fun _ => false)).2.1 = [0] := by decide
theorem subPositive :
    (run 8 0 128 16 (fun _ => 0) subRegressionCode [[5,3]] (fun _ => false)).2.1 = [2] := by decide
theorem subEqual :
    (run 8 0 128 16 (fun _ => 0) subRegressionCode [[3,3]] (fun _ => false)).2.1 = [0] := by decide
theorem subConstant :
    (run 8 0 128 0 (fun _ => 0)
      (lower 8 8 (.sub (.constant 0) (.constant 1)) ++ [ins 18 0 8,ins 1 0])
      [] (fun _ => false)).2.1 = [0] := by decide

def reportFixture (lanes group count : Nat) : RepackDeclared :=
  let a := candidates 2 3 [[0]]
  ⟨[1],a.map (fun f => (f,[⟨⟨lanes,0,0,group⟩,[⟨count,0⟩,⟨count,0⟩],0⟩])),
    ⟨1,0,[0]⟩,[]⟩

def fixturePaid (a : RepackDeclared) : List CellList :=
  [(baseScanPayload 0 a).getD [], [0,0]]

theorem physicalGood :
    (scanChecks regressionScan 0).all (holds (fixturePaid (reportFixture 2 1 1))) = true := by decide
theorem physicalBadLanes :
    (scanChecks regressionScan 0).all (holds (fixturePaid (reportFixture 99 1 1))) = false := by decide
theorem physicalBadGroup :
    (scanChecks regressionScan 0).all (holds (fixturePaid (reportFixture 2 99 1))) = false := by decide
theorem physicalBadCount :
    (scanChecks regressionScan 0).all (holds (fixturePaid (reportFixture 2 1 99))) = false := by decide
theorem physicalDistinct :
    baseScanPayload 0 (reportFixture 2 1 1) ≠ baseScanPayload 0 (reportFixture 99 99 99) := by decide

def regressionPublic : RepackPublic := ⟨0,0,2,1,2,3,0,0,0,[],[],[[0]]⟩
theorem falseShapeStillIssued :
    declaredRepackShape regressionPublic (reportFixture 99 99 99) 1 = true ∧
    scanMatches regressionPublic (reportFixture 99 99 99) 0 regressionScan = true := by decide
theorem mismatchedGroupSelection :
    scanMatches regressionPublic
      { reportFixture 2 1 1 with sizes := [2] } 0 regressionScan = false := by decide

-- Full opcode execution on the same code for two paid tapes, plus each
-- physically false field, stale sums and nonbit input. These are executable
-- regression checks, not general compiler-correctness theorems.
def runtimeRegressionTask : Task :=
  ⟨[List.replicate (5+scanWords regressionScan) 16,[1,1]],
    regressionScan,5,[],[[.input 1 0]]⟩
def runtimeRegressionDict : Dictionary := fun b => if b == [true] then 2 else 1
def runtimeRegressionReport (a b : Nat) : RepackDeclared :=
  let r := fun x y => ⟨⟨2,a+b,a*a+b*b,1⟩,[⟨1,x⟩,⟨1,y⟩],a*a+b*b⟩
  ⟨[1],(candidates 2 3 [[0]]).zipIdx.map (fun (f,i) =>
    (f,[if i == 0 then r a b else r b a])),⟨1,0,[0]⟩,[]⟩
def runtimeRegression (report : RepackDeclared) (bits : CellList) : Option Nat :=
  (execute 16 1 30000 runtimeRegressionTask runtimeRegressionDict
    [taskHeader 16 ((baseScanPayload 0 report).getD []) [2],bits]).map Prod.fst

#guard (compile 16 1 30000 runtimeRegressionTask).isSome
#guard runtimeRegression (runtimeRegressionReport 0 0) [0,0] == some 1
#guard runtimeRegression (runtimeRegressionReport 1 0) [1,0] == some 2
#guard runtimeRegression (runtimeRegressionReport 0 0) [1,0] == some 0
#guard runtimeRegression (runtimeRegressionReport 0 0) [2,0] == none
#guard runtimeRegression (reportFixture 99 1 1) [0,0] == some 0
#guard runtimeRegression (reportFixture 2 99 1) [0,0] == some 0
#guard runtimeRegression (reportFixture 2 1 99) [0,0] == some 0
#guard runtimeRegression (reportFixture 99 99 99) [0,0] == some 0
-- The malformed-header recipe formerly compiled and converted the
-- paid 27-word length marker to true in the dictionary query.
def malformedHeaderKey : Task := {runtimeRegressionTask with keys := [[.input 0 0]]}
def malformedHeaderCopy : Task :=
  {runtimeRegressionTask with copies := [⟨1,1,[.input 0 0],1⟩]}
def regressionInput (a b : Nat) : List CellList :=
  [taskHeader 16 ((baseScanPayload 0 (runtimeRegressionReport a b)).getD []) [2],[a,b]]
#guard (regressionInput 0 0)[0]![0]! == 27
#guard (compile 16 1 30000 malformedHeaderKey).isNone
#guard (execute 16 1 30000 malformedHeaderKey runtimeRegressionDict
    (regressionInput 0 0)).isNone
#guard (compile 16 1 30000 malformedHeaderCopy).isNone
#guard (execute 16 1 30000 malformedHeaderCopy runtimeRegressionDict
    (regressionInput 0 0)).isNone
#guard (compile 16 1 30000 {runtimeRegressionTask with keys := [[.input 1 2]]}).isNone
#guard (compile 16 1 30000 {runtimeRegressionTask with keys := [[.input 2 0]]}).isNone
#guard (compile 16 1 30000
    {runtimeRegressionTask with copies := [⟨1,0,[.input 1 2],1⟩]}).isNone
#guard (compile 16 1 30000
    {runtimeRegressionTask with copies := [⟨1,0,[.input 2 0],1⟩]}).isNone

-- Good references read actual bits; the copy checks every active bit
-- and padding bit in the paid tape, rejecting disagreements.
def validCopyTask : Task :=
  {runtimeRegressionTask with copies := [⟨1,0,[.input 1 0],2⟩]}
#guard (execute 16 1 30000 validCopyTask runtimeRegressionDict
    (regressionInput 1 0)).map Prod.fst == some 2
#guard (execute 16 1 30000 validCopyTask runtimeRegressionDict
    (regressionInput 1 1)).map Prod.fst == some 0
def literalCopyTask : Task :=
  {runtimeRegressionTask with copies := [⟨1,0,[.literal true,.input 1 0],2⟩]}
#guard (execute 16 1 30000 literalCopyTask runtimeRegressionDict
    (regressionInput 1 1)).map Prod.fst == some 2
#guard (execute 16 1 30000 literalCopyTask runtimeRegressionDict
    (regressionInput 1 0)).map Prod.fst == some 0

-- Ordered bits and query boundaries matter in actual dictionary execution.
def orderedKeyTask : Task := {runtimeRegressionTask with
    keys := [[.input 1 1,.input 1 0],[.literal true,.input 1 1]]}
def orderedKeyDict : Dictionary := fun bs =>
  if bs == [false,true] then 2 else if bs == [true,false] then 1 else 0
#guard (execute 16 2 30000 orderedKeyTask orderedKeyDict
    (regressionInput 1 0)).map Prod.fst == some 2
#guard (execute 16 2 30000 orderedKeyTask orderedKeyDict
    (regressionInput 0 1)).map Prod.fst == some 0
#guard (compile 16 1 30000 orderedKeyTask).isNone
def orderedKeyExactCap : Nat :=
  orderedKeyTask.widths.flatten.sum +
    ((compile 16 2 30000 orderedKeyTask).getD []).length +
    (orderedKeyTask.keys.map List.length).sum
#guard (compile 16 2 orderedKeyExactCap orderedKeyTask).isSome
#guard (compile 16 2 (orderedKeyExactCap-1) orderedKeyTask).isNone

#eval (compile 16 1 30000 runtimeRegressionTask).map List.length
#eval runtimeRegression (runtimeRegressionReport 0 0) [0,0]
#eval runtimeRegression (runtimeRegressionReport 1 0) [1,0]
#eval runtimeRegression (reportFixture 99 99 99) [0,0]
#print axioms validBitExample
#print axioms falseShapeStillIssued
#print axioms mismatchedGroupSelection
#print axioms subUnderflow
#print axioms subPositive
#print axioms subEqual
#print axioms subConstant
#print axioms physicalGood
#print axioms physicalBadLanes
#print axioms physicalBadGroup
#print axioms physicalBadCount
#print axioms physicalDistinct
#print axioms sampleA
#print axioms sampleB
#print axioms signedSampleA
#print axioms signedSampleB
#print axioms reportSumZero
#print axioms reportSumOne
#print axioms reportWrong
end PackedUniformCompiler
