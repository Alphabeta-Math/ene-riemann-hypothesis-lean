import Personal.ControllerPublicSettingDomain
import Personal.ShrinkRestoreGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/- Mathematical public domain from Antoine-Auguste Le Blanc, The eñe product
and the Riemann hypothesis, CC BY 4.0, A.5 pp. 6987--7058, 7505--7529,
7624--7640, A.6 7845--7874 and A.9 9151--9197 (archived tex line numbers).
The numeric checks mirror the registered Compression endpoint. No theorem
of resource bounds, compiler correctness, or existence is assumed.
Inspiration only, no copied/imported proof: OpenAI/math
25d68c071b4859f800ddbe07a3d51f37830104d2 Apache-2.0,
CompressorBlockProgram.lean initial/shrink/refresh/block/layout (fixed
stage order), RoutingISAEvaluator.lean route/evaluate/assemble (public
directory and checks before payload), GridDistributed.lean cellFactor
(ordered occurrence contributions, same budgeted factors). -/
namespace EnePaper.GlobalCompressionReportDomain
open PackedSourceInterface PackedPlanOrigin
open scoped BigOperators
set_option autoImplicit false

def lanesSize {H : Nat} (b : Block H) : Nat := H * baseSize b

noncomputable def openBits {H U Q : Nat} (b : Block H) : Nat := by
  classical
  exact (Finset.univ.filter (fun p : Port b => ∀ e, endAt b e ≠ p)).card * U * Q

def messageBits {H U : Nat} {b : Block H} (p : Plan (U:=U) b) : Nat :=
  (List.ofFn (lengthOf p)).sum

def caps {H U : Nat} {b : Block H} (p : Plan (U:=U) b) : Nat :=
  (List.ofFn (fun t : Fin (tasksOf p) => (taskOf p t).2.2.1)).sum

def frame {α : Type} (xs : List α) (f : α → List Nat) : List Nat :=
  xs.length :: xs.flatMap f

def vector (xs : List Nat) : List Nat := frame xs (fun n => [n])

def codeWords (c : Code) : List Nat := frame c (fun (op,a,b,c) => [op.val,a,b,c])

def tokenWords {H U wires : Nat} {b : Block H} (t : Token (U:=U) b wires) :
    List Nat :=
  match t with
  | .inl (p,j) => [0,p.val.1.val,p.val.2.val,j.val]
  | .inr (e,side) => [1,e.val,if side then 1 else 0]

def planWords {H U : Nat} {b : Block H} (p : Plan (U:=U) b) : List Nat :=
  [wiresOf p,tasksOf p] ++ List.ofFn (lengthOf p) ++
  (List.ofFn (fun t : Fin (tasksOf p) => t)).flatMap (fun t =>
    let (code,header,cap,order) := taskOf p t
    codeWords code ++ vector header ++ [cap] ++ frame order tokenWords)

def blockWords {H : Nat} (b : Block H) : List Nat :=
  [baseSize b,linkCount b] ++
  (List.ofFn (fun v : Fin (baseSize b) => v)).flatMap
    (fun v => valence b v :: vector ((b.2.2.2.2.2 v).map (fun bit => if bit then 1 else 0))) ++
  (List.ofFn (fun e : Fin (linkCount b) => e)).flatMap (fun e =>
    let x := endAt b (e,false)
    let y := endAt b (e,true)
    [x.1.val,x.2.val,y.1.val,y.2.val,(b.2.2.2.2.1 e).toNat])

structure Parameters where
  m : Nat
  K : Nat
  C_S : Nat
  N : Nat
  z : Nat
  basicC : Nat
  basicDegree : Nat
  logDegree : Nat
  shortFactor : Nat
  publicFactor : Nat
  deriving Repr

def h (p : Parameters) : Nat := 2^p.m
def V (p : Parameters) : Nat := 2^(h p)
def H (p : Parameters) : Nat := h p ^ p.K
def U (p : Parameters) : Nat := 2^(p.m/20)
def Q (p : Parameters) : Nat := H p / U p
def basic (p : Parameters) : Nat := p.basicC * h p ^ p.basicDegree
def polylog (p : Parameters) : Nat := p.basicC * (p.m+1)^p.logDegree
def short (p : Parameters) : Nat := p.shortFactor * (p.m+1)
def publicWidth (p : Parameters) : Nat := p.publicFactor * h p

def totalSize {n B : Nat} (bs : Fin n → Block B) : Nat :=
  ∑ i, lanesSize (bs i)

noncomputable def Xstar {n B : Nat} (p : Parameters) (bs : Fin n → Block B) : Real :=
  (p.C_S * totalSize bs : Nat) / (2 : Real)^p.N

noncomputable def parameterDomain {n : Nat} (p : Parameters) (bs : Fin n → Block (H p))
    (a cz blockRate : Real) : Prop :=
  0 < a ∧ a < 0.001 ∧ 0 < cz ∧ 0 < p.C_S ∧ 0 < p.K ∧
  1 ≤ p.m ∧ 0 < p.basicC ∧ 0 < p.shortFactor ∧ 0 < p.publicFactor ∧
  U p * Q p = H p ∧ (n : Real) ≤ Real.rpow 2 (blockRate * h p) ∧
  (∀ i, Real.rpow (V p) 0.9 ≤ (baseSize (bs i) : Real)) ∧
  (∀ i v, valence (bs i) v ≤ 4) ∧
  (∀ i, Function.Injective (endAt (bs i))) ∧
  (∀ i, openBits (U:=U p) (Q:=Q p) (bs i) ≤ 4 * lanesSize (bs i)) ∧
  (totalSize bs : Real) ≤ Real.rpow (V p) 1.2 ∧
  1 ≤ p.N ∧ (p.N : Real) ≤ a * Real.logb 2 (h p) ∧
  h p ≤ p.z ∧ (p.z : Real) ≤ cz * Xstar p bs

def fits (w : Nat) (l : List Nat) : Prop :=
  l.length < 2^w ∧ ∀ x ∈ l, x < 2^w

def ports {H U : Nat} {b : Block H} (p : Plan (U:=U) b) (t : Fin (tasksOf p)) : Nat :=
  ((taskOf p t).2.2.2.filter (fun a => match a with | .inl _ => false | .inr _ => true)).length

def taskOK {H U : Nat} {b : Block H} (p : Plan (U:=U) b)
    (Q short basic : Nat) (taskCode : Code) (t : Fin (tasksOf p)) : Prop :=
  let (code,header,cap,args) := taskOf p t
  code = taskCode ∧
  (∃ payload, header = taskHeader short payload (args.map (argLength p Q))) ∧
  legalCode short code ∧ fits short header ∧
  ((codeWords code).length + header.length) * short ≤ basic ∧
  ports p t ≤ basic ∧ taskInputBits p Q short t ≤ cap ∧ cap ≤ H*basic

def localBudget {H : Nat} (b : Block H) (pw tauLength localCap basic : Nat)
    (fixedData : List Nat) : Nat :=
  ((blockWords b).length + fixedData.length + 2)*pw +
    tauLength + localCap + baseSize b*basic/2

def uniformTable {H : Nat} (b : Block H) (code : Code) (wide inputBound : Nat) : Prop :=
  ∀ v (x : Bits (valence b v)) (l l' : Fin H),
    originalTable b code wide inputBound v l.val x =
    originalTable b code wide inputBound v l'.val x

noncomputable def localChecks (p : Parameters) (b : Block (H p))
    (plan : Plan (U:=U p) b) (W tauLength localCap wide inputBound : Nat)
    (fixedData : List Nat) (taskCode inputCode : Code) : Prop :=
  let budget := localBudget b (publicWidth p) tauLength localCap (basic p) fixedData
  budget ≤ baseSize b*basic p ∧
  fits (publicWidth p) (blockWords b) ∧ fits (publicWidth p) fixedData ∧
  tauLength < 2^(publicWidth p) ∧
  budget + (planWords plan).length * publicWidth p ≤ baseSize b*basic p ∧
  wellConnected plan ∧ messageBits plan = W ∧ caps plan ≤ lanesSize b*basic p ∧
  (uniformTable b inputCode wide inputBound →
    (caps plan : Real) ≤
      (openBits (U:=U p) (Q:=Q p) b + (W : Real) + lanesSize b * Real.rpow (h p) (-0.04)) * polylog p) ∧
  ∀ t, taskOK plan (Q p) (short p) (basic p) taskCode t

-- Actual report fields are aggregate sums/maxima, never histories of
-- individual positions. Candidate records are in the fixed affine order.
structure CandidateAggregate where
  exceptionalBases : Nat
  centeredEnergy : Rat
  deriving DecidableEq, Repr

structure PassAggregate where
  population : Nat
  copies : Nat
  energyOne : Rat
  energyTwo : Rat
  correctedHigh : Nat
  correctedLow : Nat
  histogramExponent : Int
  levelExponent : Nat
  totalArcWidths : Nat
  deriving DecidableEq, Repr

def placement (r : PassAggregate) : Bool := r.energyTwo < r.energyOne

structure RoundAggregate where
  baseCount : Nat
  positions : Nat
  loadSum : Nat
  squaredLoadSum : Nat
  maxMean : Rat
  candidates : List CandidateAggregate
  passes : List PassAggregate
  deriving DecidableEq, Repr

def candidateTotals (x : Rat) (cs : List CandidateBaseReport) : CandidateAggregate :=
  ⟨(cs.filter (exceptional x)).length,(cs.map centeredTotal).sum⟩

def roundPrefix (x : Rat) (rs : List BaseReport)
    (cs : List (List CandidateBaseReport)) (ps : List PassAggregate) : RoundAggregate :=
  ⟨rs.length,(rs.map BaseReport.lanes).sum,(rs.map BaseReport.loadSum).sum,
    (rs.map BaseReport.squaredLoadSum).sum,
    rs.foldl (fun m b => max m (mean b)) 0,cs.map (candidateTotals x),ps⟩

def selectAffine (_x D : Rat) (R high : Nat) (r : RoundAggregate) : Option Nat :=
  ((r.candidates.zipIdx).find? (fun (c,_) =>
    decide ((c.exceptionalBases : Rat)*high ≤ 4*D^2*R^2*r.baseCount) &&
    decide (c.centeredEnergy ≤ 8*r.squaredLoadSum))).map Prod.snd

def addCandidate (a b : CandidateAggregate) : CandidateAggregate :=
  ⟨a.exceptionalBases+b.exceptionalBases,a.centeredEnergy+b.centeredEnergy⟩

def addPass (a b : PassAggregate) : PassAggregate :=
  ⟨a.population+b.population,a.copies+b.copies,a.energyOne+b.energyOne,
    a.energyTwo+b.energyTwo,a.correctedHigh+b.correctedHigh,a.correctedLow+b.correctedLow,
    a.histogramExponent+b.histogramExponent,a.levelExponent+b.levelExponent,
    a.totalArcWidths+b.totalArcWidths⟩

def addRound (a b : RoundAggregate) : Option RoundAggregate := do
  if a.candidates.length != b.candidates.length || a.passes.length != b.passes.length then none else
  some ⟨a.baseCount+b.baseCount,a.positions+b.positions,a.loadSum+b.loadSum,
    a.squaredLoadSum+b.squaredLoadSum,max a.maxMean b.maxMean,
    a.candidates.zipWith addCandidate b.candidates,a.passes.zipWith addPass b.passes⟩

-- Source-wide mix and chosen affine test; never impose the global total
-- or squared-load condition separately on each block.  x = X/n is common.
def mixChecks (X D : Rat) (r : RoundAggregate) : Bool :=
  let x := X/r.positions
  decide (0 < X ∧ 0 < r.positions ∧ 1 ≤ D ∧
    (r.loadSum : Rat) ≤ X ∧ r.maxMean ≤ D*x ∧
    (r.squaredLoadSum : Rat) ≤ r.positions*(D*x)^2)

open MultiRoundSourcePlan PackedPhaseCompiler in
def localScanShape (a : PublicRepack) (r : DeclaredScan) : Bool :=
  powTwo a.high && powTwo a.low && powTwo a.R && a.R ≤ a.high && a.R ≥ 2 &&
  publicGraphOK a && decide (a.D ≥ 1) && decide (a.X > 0) &&
  decide ((a.m : Rat) ≤ xMean a) && decide ((a.R : Rat) ≥ a.D^2) &&
  r.bases.length == a.baseCount && r.bases.all (fun b => b.lanes == a.high*a.low) &&
  r.bases.all (fun b => decide (reportedMean b ≤ a.D*xMean a)) &&
  r.candidates.length == (candidates a.high a.poly a.shears).length &&
  smallBias a.high a.low a.R a.shears &&
  a.shears.all (fun c => c.length == a.high.log2 && c.all (· < a.low)) &&
  ((List.range a.high).drop 1).all (validMultiplier a.high a.poly)

-- The report-only common transform is selected by the union aggregate;
-- this routine consumes the chosen INDEX, rather than searching the
-- local block again. xMean a must be set to the common round mean.
open MultiRoundSourcePlan PackedPhaseCompiler in
def forcedRepack (a : PublicRepack) (r : DeclaredScan) (chosen : Nat) : Option IssuedRepack := do
  if !localScanShape a r then none else
  let sz := declaredSizes a r.bases
  if sz != r.bases.map BaseReport.groupSize ||
      !sz.all (fun t => t > 0 && a.R % t == 0) ||
      !r.candidates.all (checkCandidate a r.bases) then none else
  let t ← (candidates a.high a.poly a.shears)[chosen]?
  let reports ← r.candidates[chosen]?
  let ex := (List.range a.baseCount).filter (fun v => exceptional (xMean a) reports[v]!)
  let gs := sz.zipIdx |>.flatMap (fun (tSize,v) =>
    (List.range (a.high/tSize)).map (fun h =>
      (⟨v,h,(List.range tSize).map (fun i => image a.high a.poly t (h*tSize+i,0))⟩ :
      GroupDescriptor)))
  pure ⟨gs,t,ex⟩

open MultiRoundSourcePlan RepackTaskDomain in
def forcedRepackTask (a : PublicRepack) (d : DeclaredScan)
    (short phase recordWidth base cap chosen : Nat) : Option IssuedRepackTask := do
  if short == 0 || base >= a.baseCount || recordWidth == 0 then none else
  let r ← forcedRepack a d chosen
  let h := rawRepackHeader short phase recordWidth a d r base
  let report ← localReport d base
  let payload := h.header.drop (3+2*h.lengths.length) ++ report
  let header := taskHeader short payload h.lengths
  if !header.all (· < 2^short) || header.length*short+h.lengths.sum > cap then none else
  pure ⟨phase,base,short,recordWidth,h.lengths,header,cap⟩

open MultiRoundSourcePlan PhasePlanComposition in
def forcedPhase (short phase recordWidth cap : Nat) (a : PublicRepack)
    (d : DeclaredScan) (reverses : List Nat) (chosen : Nat) : Option IssuedPhase := do
  let r ← forcedRepack a d chosen
  let graph ← graphFromRepack a d r reverses
  let headers ← (List.range a.baseCount).mapM (fun base =>
    forcedRepackTask a d short phase recordWidth base cap chosen)
  pure ⟨r,graph,repackMoveWires phase recordWidth a d r,headers⟩

open MultiRoundSourcePlan RepackTaskDomain in
def forcedRepackAccepts (a : PublicRepack) (d : DeclaredScan) (chosen : Nat)
    (t : IssuedRepackTask) (args : List (List Bool)) : Bool :=
  ((do
    if forcedRepackTask a d t.short t.phase t.recordWidth t.base t.cap chosen != some t ||
       args.map List.length != t.lengths then none else
    let r ← forcedRepack a d chosen
    let cosets ← (args.take a.high).mapM (parseCoset t.recordWidth a.low)
    if !localScan a d t.base cosets.flatten then none else
    let out ← ((repackMoveWires t.phase t.recordWidth a d r).filter
        (fun w => w.source.base == t.base)).mapM
          (fun w => do
            let ls ← cosets[w.source.high]?
            cosetRecord t.recordWidth ls)
    if out == args.drop a.high then some () else none) : Option Unit).isSome

-- Graph and task-directory constructors use exactly the same common
-- second-placement flag, including old table moves.
open ShrinkRestoreGraph PackedPhaseCompiler in
def forcedShrinkPublic (g : SlotGraph) (degree low : Nat) (second : Bool) :
    Option GraphStep := do
  let ls ← shrinkLinks g degree low second
  let ps ← pad g.bases g.tags degree ls
  let links := ls++ps
  let graph ← finish (g.bases*g.tags) (g.rest/low) low degree links
  pure ⟨graph,links⟩

open ShrinkRestoreGraph PackedPhaseCompiler in
def forcedShrinkTasks (short phase cap recordWidth degree low : Nat)
    (g : SlotGraph) (second : Bool) : Option (GraphStep × List TaskDirectory) := do
  let p ← forcedShrinkPublic g degree low second
  let a ← shrinkOwnerRecords phase low recordWidth g
  let b ← shrinkSupplyRecords (phase+1) low recordWidth g p
  let c ← shrinkTableMoves phase low g second
  let c := tableRecords low recordWidth (c.map fun m =>
    {m with destination := {m.destination with phase := phase+2}})
  let rs := a++b++c
  let x ← issueStage short phase cap g.bases rs
  let y ← issueStage short (phase+1) cap g.bases rs
  let z ← issueStage short (phase+2) cap p.graph.bases rs
  pure (p,x++y++z)

structure BlockAggregate where
  rounds : List RoundAggregate
  W : Nat
  deriving DecidableEq, Repr

-- Per-block subtotals retained to allow each local declaration to check
-- its own aggregate. The union report is computed, never independently
-- guessed; decisions and scalar use those union subtotals.
structure GlobalReport where
  blocks : List BlockAggregate
  deriving DecidableEq, Repr

def unionRounds (r : GlobalReport) : Option (List RoundAggregate) := do
  let a ← r.blocks.head?
  (r.blocks.drop 1).foldlM (fun rs b => do
    if rs.length != b.rounds.length then none else
    (rs.zip b.rounds).mapM (fun (x,y) => addRound x y)) a.rounds

def exponent (j₀ : Int) (r : GlobalReport) : Int :=
  j₀ + (r.blocks.flatMap (fun b => b.rounds.flatMap (fun q => q.passes.map
    (fun s => s.histogramExponent + (s.levelExponent : Int))))).sum

noncomputable def globalChecks {n : Nat} (p : Parameters)
    (bs : Fin n → Block (H p)) (j₀ : Int) (r : GlobalReport) : Prop :=
  j₀.natAbs ≤ (V p)^4 ∧ r.blocks.length = n ∧
  (∀ x ∈ r.blocks, x.rounds.length = p.N) ∧ (unionRounds r).isSome = true ∧
  (exponent j₀ r).natAbs ≤ totalSize bs * h p ∧
  ((r.blocks.map BlockAggregate.W).sum : Real) ≤
    Xstar p bs + totalSize bs * Real.rpow (h p) (-0.01) ∧
  ∀ i : Fin n, ∀ q, r.blocks[i.val]? = some q → q.W ≤ lanesSize (bs i)*basic p

structure RoundParameters where
  referenceWidth : Rat
  D : Rat
  R : Nat
  high : Nat
  correction : Rat
  deriving Repr

structure RoundDecision where
  affine : Nat
  secondPlacement : List Bool
  deriving DecidableEq, Repr

-- Round reference widths, margins and candidate order are fixed in the
-- shared parameters; every declared report must pass the global tests.
def decideRound (a : RoundParameters) (r : RoundAggregate) : Option RoundDecision := do
  if !mixChecks a.referenceWidth a.D r ||
    !(r.passes.all (fun q => decide ((q.correctedHigh : Rat) ≤ a.correction*a.referenceWidth ∧
      (q.correctedLow : Rat) ≤ a.correction*a.referenceWidth))) then none else
  let t ← selectAffine (a.referenceWidth/r.positions) a.D a.R a.high r
  pure ⟨t,r.passes.map placement⟩

def globalDecisions (as : List RoundParameters) (r : GlobalReport) :
    Option (List RoundDecision) := do
  let rounds ← unionRounds r
  if as.length != rounds.length then none else
  (as.zip rounds).mapM (fun (a,r) => decideRound a r)

-- Source report relation can check any block independently against xi;
-- the issuer computes the actual declaration digest from its base data.
def blockMatches (r : GlobalReport) (i : Nat) (b : BlockAggregate) : Prop :=
  r.blocks[i]? = some b

-- Every encoded field is length prefixed or fixed width; padding is
-- zeros only. Actual full local report serialization is supplied by the
-- issuer's structured declaration, NOT a list of private positions.
def encInt (i : Int) : Nat := if i < 0 then 2*i.natAbs-1 else 2*i.natAbs
def ratWords (r : Rat) : List Nat := [encInt r.num,r.den]
def candidateWords (x : CandidateAggregate) : List Nat :=
  x.exceptionalBases :: ratWords x.centeredEnergy
def passWords (x : PassAggregate) : List Nat :=
  [x.population,x.copies] ++ ratWords x.energyOne ++ ratWords x.energyTwo ++
    [x.correctedHigh,x.correctedLow,encInt x.histogramExponent,x.levelExponent,x.totalArcWidths]
def roundWords (x : RoundAggregate) : List Nat :=
  [x.baseCount,x.positions,x.loadSum,x.squaredLoadSum] ++ ratWords x.maxMean ++
    frame x.candidates candidateWords ++ frame x.passes passWords
def globalWords (x : GlobalReport) : List Nat :=
  frame x.blocks (fun b => b.W :: frame b.rounds roundWords)

abbrev Selector (w len : Nat) := Fin len → Fin (2^w)

def canonicalWordsMatch {w len : Nat} (sel : Selector w len) (xs : List Nat) : Prop :=
  xs.length ≤ len ∧ xs ++ List.replicate (len-xs.length) 0 =
    List.ofFn (fun i => (sel i).val)

-- Canonical decoder checks each length before traversal, and each
-- rational is reduced (positive denominator, exact re-encoding).
def readWord (l : List Nat) : Option (Nat × List Nat) :=
  match l with | [] => none | a::tail => some (a,tail)

def signedWord (x : Nat) : Int :=
  if x % 2 = 0 then (x/2 : Nat) else -((x/2+1 : Nat) : Int)

def readRat (l : List Nat) : Option (Rat × List Nat) := do
  let (n,r) ← readWord l
  let (d,r) ← readWord r
  if d == 0 then none else
  let q : Rat := (signedWord n : Rat) / d
  if ratWords q != [n,d] then none else some (q,r)

def readMany {A : Type} (read : List Nat → Option (A × List Nat)) :
    Nat → List Nat → Option (List A × List Nat)
  | 0, l => some ([],l)
  | n+1,l => do
    let (a,r) ← read l
    let (as,r) ← readMany read n r
    pure (a::as,r)

def readFrame {A : Type} (read : List Nat → Option (A × List Nat))
    (l : List Nat) : Option (List A × List Nat) := do
  let (n,r) ← readWord l
  if n > r.length then none else readMany read n r

def readCandidate (l : List Nat) : Option (CandidateAggregate × List Nat) := do
  let (n,r) ← readWord l
  let (q,r) ← readRat r
  pure (⟨n,q⟩,r)

def readPass (l : List Nat) : Option (PassAggregate × List Nat) := do
  let (pop,r) ← readWord l
  let (copies,r) ← readWord r
  let (e1,r) ← readRat r
  let (e2,r) ← readRat r
  match r with
  | high::low::he::le::width::tail =>
    some (⟨pop,copies,e1,e2,high,low,signedWord he,le,width⟩,tail)
  | _ => none

def readRound (l : List Nat) : Option (RoundAggregate × List Nat) := do
  match l with
  | b::p::u::q::tail =>
    let (m,r) ← readRat tail
    let (cs,r) ← readFrame readCandidate r
    let (ps,r) ← readFrame readPass r
    pure (⟨b,p,u,q,m,cs,ps⟩,r)
  | _ => none

def readBlock (l : List Nat) : Option (BlockAggregate × List Nat) := do
  let (W,r) ← readWord l
  let (rs,r) ← readFrame readRound r
  pure (⟨rs,W⟩,r)

def decodeGlobal (l : List Nat) : Option GlobalReport := do
  let (bs,r) ← readFrame readBlock l
  let report : GlobalReport := ⟨bs⟩
  if r.all (· == 0) && globalWords report ++ r == l then some report else none

def selectorWords {w len : Nat} (sel : Selector w len) : List Nat :=
  List.ofFn (fun i => (sel i).val)

-- This check depends only on xi and the exterior exponent, not on
-- input pins or success of any task. The primitive decoder is finite.
noncomputable def checkGlobal {n w len : Nat} (p : Parameters)
    (bs : Fin n → Block (H p)) (j₀ : Int) (a : List RoundParameters)
    (sel : Selector w len) : Option (GlobalReport × List RoundDecision) := by
  classical
  exact do
    let report ← decodeGlobal (selectorWords sel)
    if globalChecks p bs j₀ report then
      let choices ← globalDecisions a report
      pure (report, choices)
    else none

abbrev OldExponentIndex (V : Nat) := Fin (2*V^4 + 1)
def oldExponent {V : Nat} (i : OldExponentIndex V) : Int :=
  (i.val : Int) - (V^4 : Nat)

-- Finite selector domain for the actual controller's j0, xi and tau_i.
-- tau_i cells are not position-level choices: only source DECLARATION
-- words, with canonical decoding supplied by the repaired issuer.
abbrev SettingIndex (n V w xiWords : Nat) (tauWords : Fin n → Nat) :=
  OldExponentIndex V × Selector w xiWords × (∀ i, Selector w (tauWords i))

def retained (E : Nat) (j : Int) : Prop :=
  -(30*(E : Int)) ≤ j ∧ j < 20*(E : Int)

-- A.9 choice of N and precision, not the A.6 alternative cutoff.
-- The strict lower margin is essential (the upper one is weak).
noncomputable def controllerPrecision (p : Parameters) (b : Block (H p))
    (E : Nat) (lam : Real) : Prop :=
  0 < lam ∧ p.N = Nat.ceil (Real.logb 2 (256*p.C_S*lanesSize b / lam)) ∧
  p.z = 20*E ∧ lam/512 < Xstar p (fun _ : Fin 1 => b) ∧
  Xstar p (fun _ : Fin 1 => b) ≤ lam/256

noncomputable def retainedGlobal {w len : Nat} (p : Parameters)
    (b : Block (H p)) (j₀ : OldExponentIndex (V p)) (a : List RoundParameters)
    (E : Nat) (sel : Selector w len) : Option (GlobalReport × List RoundDecision) := by
  classical
  exact do
    let (r,c) ← checkGlobal p (fun _ : Fin 1 => b) (oldExponent j₀) a sel
    if retained E (exponent (oldExponent j₀) r) then some (r,c) else none

-- This is the exact contraction for a plan ON THE GIVEN source graph;
-- no path or task execution is required to be accepted beforehand.
-- It is a summand, NOT an independently accepted source-setting domain.
noncomputable def planContraction {H U Q : Nat} {b : Block H}
    (p : Plan (U:=U) b) (short keyLimit : Nat) (dict : Dictionary)
    (x : Interval (U:=U) b → Bits Q) : Int :=
  FixedControllerProgram.unscaledMain p short keyLimit dict x

theorem planContraction_explicit {H U Q : Nat} {b : Block H}
    (p : Plan (U:=U) b) (short keyLimit : Nat) (dict : Dictionary)
    (x : Interval (U:=U) b → Bits Q) :
    planContraction p short keyLimit dict x =
      ∑ path : Paths p short, ∏ t : Fin (tasksOf p), taskFactor p short keyLimit dict x path t := by
  classical
  rfl

theorem messageBits_empty {H U : Nat} {b : Block H}
    (p : Plan (U:=U) b) (he : wiresOf p = 0) : messageBits p = 0 := by
  unfold messageBits
  have hh : (List.ofFn (lengthOf p)).length = 0 := by simp [he]
  simp [List.length_eq_zero_iff.mp hh]

theorem canonicalWords_no_alias {w len : Nat} (sel : Selector w len)
    (xs : List Nat) (hmatch : canonicalWordsMatch sel xs) :
    ∀ i : Fin xs.length, xs.get i < 2^w := by
  intro i
  obtain ⟨hle,he⟩ := hmatch
  have hi : i.val < len := lt_of_lt_of_le i.isLt hle
  have he' := congrArg (fun l : List Nat => l[i.val]?) he
  rw [List.getElem?_append_left i.isLt, List.getElem?_ofFn] at he'
  simp [hi] at he'
  change xs[i.val] < 2^w
  rw [he']
  exact (sel ⟨i.val,hi⟩).isLt

def reportFixture : GlobalReport :=
  ⟨[⟨[⟨2,4,3,9,3/4,[⟨1,2/3⟩],
  [⟨0,0,1,2,0,0,-5,7,4⟩]⟩],4⟩]⟩
#guard decodeGlobal (globalWords reportFixture ++ [0,0]) == some reportFixture
#guard (decodeGlobal (globalWords reportFixture ++ [1])).isNone
#guard (readRat [4,2]).isNone
#guard (readFrame readBlock [100,0]).isNone

#guard exponent (-3) ⟨[⟨[⟨2,4,0,0,0,[],[⟨0,0,1,2,0,0,-5,7,4⟩]⟩],4⟩,
  ⟨[⟨2,4,0,0,0,[],[⟨0,0,3,1,0,0,2,1,5⟩]⟩],5⟩]⟩ == 2
#guard placement (addPass ⟨0,0,1,9,0,0,0,0,0⟩ ⟨0,0,10,0,0,0,0,0,0⟩) == true
#guard !(decide (-(30*(1 : Int)) ≤ (20 : Int) ∧ (20 : Int) < 20*(1 : Int)))
#guard decide (-(30*(1 : Int)) ≤ (-30 : Int) ∧ (-30 : Int) < 20*(1 : Int))

-- Candidate 0 fails a local block's energy test but passes globally.
#guard selectAffine 1 1 2 4 ⟨1,4,4,1,1,[⟨0,9⟩,⟨0,0⟩],[]⟩ == some 1
#guard ((addRound ⟨1,4,4,1,1,[⟨0,9⟩,⟨0,0⟩],[]⟩
  ⟨1,4,4,10,1,[⟨0,1⟩,⟨0,0⟩],[]⟩).map (selectAffine 1 1 2 4)) == some (some 0)
#guard !placement ⟨0,0,1,1,0,0,0,0,0⟩
#print axioms forcedRepack
#print axioms forcedPhase
#print axioms forcedRepackAccepts
#print axioms forcedShrinkTasks
#print axioms planContraction_explicit
#print axioms retainedGlobal
#print axioms controllerPrecision
#print axioms checkGlobal
#print axioms globalDecisions
#print axioms globalChecks
#print axioms localChecks
#print axioms canonicalWords_no_alias
#print axioms messageBits_empty
end EnePaper.GlobalCompressionReportDomain
