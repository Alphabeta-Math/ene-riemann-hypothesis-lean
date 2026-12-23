import Personal.SourceFieldTreeComposition
import Personal.ShrinkRestoreGraph
import Personal.ShrinkRestoreTrees
import Personal.PhasePlanComposition

/- Le Blanc CC BY 4.0, §A.5, Repacking / Reports and tasks.
This module continues the source constructors with actual numbered
graph slots, including all trunk auxiliary and empty padding vertices.
No compiler correctness or paper theorem is asserted. Design references
include actual source from OpenAI/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2 (Lean Apache-2.0, license
verified via raw pinned lean/LICENSE). Exact verified blobs:
SlotGraph 83249abceb571b7792fe0f9d1fcd84db95add586 (LiftedSlots.actualTarget);
CompressorRecordsBundleKeys 1115b82d7b8ac0e2a444f3c9856fa0006145d1d5
(numericKey, oldArcOrder); CompressorRecordsShrink
e15c541abdc86e62410936a1a42f914aa4327d9c (decode, packedNumber, row);
CompressorBlockProgram 548a4c271843d9e02612ddcab641d3a56569f93f
(shrink, refreshPlacement, block, layout).
Used as design inspiration for independently numbered source endpoints,
translated array addresses, stable directory order, and distinct task
phases. No external code/proof imported or copied. Native source
program and resource correspondence remain paper theorem conclusions.
Joint issuer uses the disjoint union report totals (source lines 7180–84,
7331–7376, 7505–7529), preserving one common affine and per-pass flag.
The forced counterparts reproduce the existing local constructors with
only the choice operation replaced; no proof assumptions are added. -/
namespace SourceIssuedRoundDomain
open MultiRoundSourcePlan PackedPhaseCompiler PackedKeyDictionaryDefinitions
open PhasePlanComposition SourceFieldTreeComposition
set_option autoImplicit false

structure ArcCoordinate where
  arc : Nat
  high : Nat
  low : Nat
  deriving DecidableEq, Repr, Inhabited

def orderedIncidences (g : PublicGraph) (v : Nat) : List (Nat × Bool) :=
  [true,false].flatMap fun out =>
    ((List.range g.degree).filterMap fun s =>
      (g.slots.zipIdx.find? fun (e,_) =>
        if out then e.source == v && e.sourceSlot == s
        else e.destination == v && e.destinationSlot == s).map (fun (_,i) => (i,out)))

def sourceCoordinate (g : PublicGraph) (i : Nat) (out : Bool) (h l : Nat) :
    Option ArcCoordinate := do
  let e ← g.edges[i]?
  pure ⟨i,if out then h else h ^^^ e.highXor,if out then l else l ^^^ e.lowXor⟩

def oldRoot (a : PublicRepack) (old : Bases) (e : Endpoint) : Option Field := do
  let lane ← laneAt a old e
  let rs ← canonicalRoots a e.base e.high e.low lane
  let r ← rs.find? (fun p => p.1 == e)
  lane.tree.fields[r.2]?

def BranchPart (a : PublicRepack) (d : DeclaredScan) (r : IssuedRepack)
    (b : Branch) (out : Bool) (h l : Nat) : Option (List Endpoint) :=
  let sh := if out then h else h ^^^ b.highXor
  let sl := if out then l else l ^^^ b.lowXor
  (branchAtHigh d a r b sh).mapM fun c =>
    crossingEndpoint a r c out (if out then sl else sl ^^^ c.displacement)

def edgePart (a : PublicRepack) (d : DeclaredScan) (r : IssuedPhase)
    (edge h l : Nat) : Option (List Endpoint) := do
  let e ← r.graph.edges[edge]?
  let bs := activeBranches d a r.repack
  let as := trunkAddresses (groupCount d a.R) a bs
  let out := (as[edge]?.map TrunkAddress.outgoing).getD true
  let ps ← e.branches.mapM fun b => do
    let br ← bs[b]?
    BranchPart a d r.repack br out h l
  pure ps.flatten

def edgeWidth (a : PublicRepack) (d : DeclaredScan) (r : IssuedPhase) (old : Bases)
    (edge h l : Nat) : Option Nat := do
  let es ← edgePart a d r edge h l
  let fs ← es.mapM (oldRoot a old)
  pure (fs.map Field.width).sum

def fieldAtIncidence (a : PublicRepack) (d : DeclaredScan) (r : IssuedPhase)
    (old : Bases) (value : ArcCoordinate → Nat)
    (i : Nat) (out : Bool) (h l : Nat) : Option Field := do
  let p ← sourceCoordinate r.graph i out h l
  let w ← edgeWidth a d r old i p.high p.low
  let f : Field := ⟨0,w,w,value p⟩
  if goodField f then some f else none

-- Each old constituent is attached at the actual numbered incident
-- root of the generated graph, rather than ordered by its width.
def groupRoots (a : PublicRepack) (d : DeclaredScan) (r : IssuedPhase)
    (as : Assembly) (i : Nat) (out : Bool) (h l : Nat) :
    Option (List Nat) := do
  let p ← sourceCoordinate r.graph i out h l
  let es ← edgePart a d r i p.high p.low
  -- A branch edge carries the source-normalized old list; its receiving
  -- group uses the same crossings in translated destination order.
  let e ← r.graph.edges[i]?
  let aux := trunkAddresses (groupCount d a.R) a (activeBranches d a r.repack)
  let ps ← if i < aux.length then some es else do
    let bs := activeBranches d a r.repack
    let rows ← e.branches.mapM fun j => do
      let b ← bs[j]?
      BranchPart a d r.repack b out h l
    pure rows.flatten
  ps.mapM (rootAt as)

def groupTree (a : PublicRepack) (d : DeclaredScan) (r : IssuedPhase)
    (old : Bases) (value : ArcCoordinate → Nat) (cutValue : FreshWire → Nat)
    (pad v h l level : Nat) : Option Lane := do
  let groups := r.repack.groups.zipIdx |>.filter fun (g,_) =>
    groupBase d a.R g == v && groupHigh d a.R g == h
  let [(_,group)] := groups | none
  let moves ← movedTrees a d old group l
  let as ← gather a moves
  let inc := orderedIncidences r.graph v
  if inc.length != 2*r.graph.degree then none else
  let ac ← inc.foldlM (fun ac (i,out) => do
    let ids ← groupRoots a d r as i out h l
    let f ← fieldAtIncidence a d r old value i out h l
    attachField ac ids f) (⟨as,[],[],[]⟩ : Allocation)
  let cs := (crossings a r.repack).filter Crossing.cut
  let cut := cs.flatMap fun c =>
    (if c.sourceGroup == group then [(c,true)] else []) ++
    (if c.destinationGroup == group then [(c,false)] else [])
  let ac ← cut.foldlM (fun ac (c,out) => do
    let id ← crossingId a r.repack as c out l
    let f ← as.fields[id]?
    let s ← crossingEndpoint a r.repack c true (if out then l else l ^^^ c.displacement)
    attachField ac [id] ⟨1,f.width,pad,cutValue (.cut c.arc c.oldHigh s.low)⟩) ac
  let k ← SourceFieldTreeComposition.finish ac level
  let lane : Lane := ⟨(k.fields.filter (fun f => f.role == 0)).map Field.width,k⟩
  let _ ← activeRootIds lane (2*r.graph.degree)
  pure lane

-- A suffix vertex has exactly one parent segment (largest suffix) and
-- children given by the disjoint ordered sublists of original branches.
-- Empty padding arcs have no branch and an independently identified
-- zero-width field; they do not participate in concatenation.
def auxTies (g : PublicGraph) (inc : List (Nat × Bool)) (fs : List Field) :
    Option (List Tie) := do
  let indices := (List.range inc.length).filter fun j =>
    !g.edges[inc[j]!.1]!.branches.isEmpty
  if indices.isEmpty then pure [] else
  let parents := indices.filter fun j =>
    let bs := g.edges[inc[j]!.1]!.branches
    indices.all fun k => (g.edges[inc[k]!.1]!.branches).all (bs.contains ·)
  let [parent] := parents | none
  let bs := g.edges[inc[parent]!.1]!.branches
  let children := (indices.filter (· != parent)).mergeSort fun x y =>
    bs.idxOf (g.edges[inc[x]!.1]!.branches.head!) ≤
    bs.idxOf (g.edges[inc[y]!.1]!.branches.head!)
  if children.flatMap (fun j => g.edges[inc[j]!.1]!.branches) != bs ||
      (children.map (fun j => fs[j]!.width)).sum != fs[parent]!.width then none else
  pure (children.zipIdx.map fun (j,k) =>
    ⟨⟨j,0,fs[j]!.width⟩,⟨parent,((children.take k).map (fun u => fs[u]!.width)).sum,fs[j]!.width⟩⟩)

def auxiliaryTree (a : PublicRepack) (d : DeclaredScan) (r : IssuedPhase)
    (old : Bases) (value : ArcCoordinate → Nat) (v h l level : Nat) : Option Lane := do
  let inc := orderedIncidences r.graph v
  if inc.length != 2*r.graph.degree then none else
  let fs ← inc.mapM fun (i,out) => fieldAtIncidence a d r old value i out h l
  let ts ← auxTies r.graph inc fs
  let layout := fs.zipIdx |>.map fun (f,i) => (⟨i,0,f.width⟩ : Slice)
  let k : Key := ⟨fs,[⟨1,0,0,layout,ts,[],[],false,0,emptyLeaf⟩],level⟩
  let lane : Lane := ⟨fs.map Field.width,k⟩
  let _ ← activeRootIds lane (2*r.graph.degree)
  pure lane

def repackedArrays (a : PublicRepack) (d : DeclaredScan) (r : IssuedPhase)
    (old : Bases) (value : ArcCoordinate → Nat) (cutValue : FreshWire → Nat)
    (pad : Nat) (level : Nat → Nat → Nat → Nat) : Option Bases := do
  if old.length != a.baseCount || !old.zipIdx.all (fun (ls,i) => RepackTaskDomain.localScan a d i ls) then none else
  (List.range r.graph.bases).mapM fun v =>
    (laneIndices r.graph.high r.graph.low).mapM fun (h,l) =>
      if v < groupCount d a.R then groupTree a d r old value cutValue pad v h l (level v h l)
      else auxiliaryTree a d r old value v h l (level v h l)

-- The initial source is built from the article Block, its original code
-- and the actual active/open input words, before any issued Plan exists.
-- Regularize actual initial Block arcs, without assuming its original
-- graph is loopless or already balanced. Loop identity vertices are
-- numbered after all original bases; every real arc has its ordinary
-- original ID, and empty reverse/triangle arcs have no old pin.
open PackedSourceInterface in
def initialGraph {H : Nat} (b : Block H) (Q w d : Nat) : Option PublicGraph := do
  if !powTwo Q || !powTwo w || !powTwo d || Q%w != 0 || H%Q != 0 then none else
  let os := originalArcs b Q w
  let loops := os.filter (fun e => e.srcBase == e.dstBase)
  let es := os.flatMap fun e =>
    if e.srcBase == e.dstBase then
      let v := baseSize b + ((loops.zipIdx.find? (fun (a,_) => a.edge == e.edge)).map Prod.snd).getD loops.length
      [⟨e.srcBase,v,e.highXor,e.lowXor,[e.edge]⟩,⟨v,e.dstBase,0,0,[e.edge]⟩]
    else [⟨e.srcBase,e.dstBase,e.highXor,e.lowXor,[e.edge]⟩]
  let es := es ++ es.map reverseEmpty
  let n := baseSize b + loops.length
  if !(List.range n).all (fun v => outDegree es v ≤ d && outDegree es v == inDegree es v) then none else
  let (n',pad) := triangles d n es
  let g : PublicGraph := ⟨n',H/Q,Q/w,d,es++pad,numbered (es++pad)⟩
  if ShrinkRestoreGraph.graphOK g then some g else none

open PackedSourceInterface in
def originalRegularLane {H : Nat} (b : Block H) (code : Code) (g : PublicGraph)
    (wide cap Q w v h l : Nat) (value : OriginalField → Nat) : Option Lane := do
  let inc := orderedIncidences g v
  if inc.length != 2*g.degree then none else
  if hv : v < baseSize b then
    let bundle ← originalBundleAt b code wide cap Q w ⟨v,hv⟩ h l value
    let os := originalArcs b Q w
    let (k,order) ← inc.foldlM (fun (k,ids) (i,out) => do
      let e ← g.edges[i]?
      match e.branches with
      | [] =>
        let n := k.fields.length
        let root ← k.nodes.getLast?
        let fs := k.fields ++ [(⟨0,0,0,0⟩ : Field)]
        let node := {root with layout := root.layout ++ [(⟨n,0,0⟩ : Slice)]}
        let k := {k with fields := fs, nodes := k.nodes.dropLast ++ [node]}
        pure (k,ids++[n])
      | [j] =>
        let a ← os[j]?
        let pin := if out then a.srcPin else a.dstPin
        let f ← bundle.fields[pin]?
        if !isActive f || (if out then a.srcBase else a.dstBase) != v then none else
        pure (k,ids++[pin])
      | _ => none) (bundle.tree,([] : List Nat))
    let fs := order ++ (List.range k.fields.length).filter (fun i => !order.contains i)
    let k ← permuteFields k fs
    let lane : Lane := ⟨(k.fields.filter (fun f => f.role == 0)).map Field.width,k⟩
    let _ ← activeRootIds lane (2*g.degree)
    pure lane
  else
    let real := inc.zipIdx |>.filter (fun ((i,_),_) => !g.edges[i]!.branches.isEmpty)
    let ws := inc.map (fun (i,_) => if g.edges[i]!.branches.isEmpty then 0 else w)
    let fs := ws.map (fun w => (⟨0,w,w,0⟩ : Field))
    let layout := ws.zipIdx |>.map fun (w,i) => (⟨i,0,w⟩ : Slice)
    let ts ← match real with
      | [] => some []
      | [(a,i),(c,j)] =>
        if a.2 == c.2 then none else some [(⟨⟨i,0,w⟩,⟨j,0,w⟩⟩ : Tie)]
      | _ => none
    let k : Key := ⟨fs,[⟨1,0,0,layout,ts,[],[],false,0,emptyLeaf⟩],0⟩
    if admissible k then pure ⟨ws,k⟩ else none

open PackedSourceInterface in
def initialArrays {H : Nat} (b : Block H) (code : Code)
    (a : PublicRepack) (wide cap Q w : Nat)
    (value : OriginalField → Nat) : Option Bases := do
  let g ← initialGraph b Q w a.d
  if g.bases != a.baseCount || g.high != a.high || g.low != a.low ||
      graphArcs g != a.arcs then none else
  (List.range g.bases).mapM fun v =>
    (laneIndices g.high g.low).mapM fun (h,l) =>
      originalRegularLane b code g wide cap Q w v h l value

open PackedSourceInterface in
def initialState {H U Q : Nat} (b : Block H) (code : Code)
    (a : PublicRepack) (wide cap w : Nat)
    (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (active : Fin (linkCount b) → Fin U → Nat → Nat)
    (value : OriginalField → Nat) (old : Bases) : Prop :=
  a.high = U ∧ a.low * w = Q ∧
  initialArrays b code a wide cap Q w value = some old ∧
  ∃ bundles, originalArrays b code wide cap U Q w value = some bundles ∧
    sourceValues b x active w bundles value

-- Public aggregates only, with no low occurrence identity.
structure OwnerStats where
  population : Nat
  copies : Nat
  energyOne : Rat
  energyTwo : Rat
  highWidth : Nat
  lowWidth : Nat
  exponent : Int
  deriving DecidableEq, Repr

def aggregateOwners (rs : List PackedPlanOrigin.SubstitutionReport) : OwnerStats :=
  ⟨rs.length,(rs.flatMap PackedPlanOrigin.SubstitutionReport.populationCounts).sum,
   (rs.map PackedPlanOrigin.SubstitutionReport.energyOne).sum,
   (rs.map PackedPlanOrigin.SubstitutionReport.energyTwo).sum,
   (rs.map PackedPlanOrigin.SubstitutionReport.highCorrectedWidth).sum,
   (rs.map PackedPlanOrigin.SubstitutionReport.lowCorrectedWidth).sum,
   (rs.flatMap PackedPlanOrigin.SubstitutionReport.histogramExponents).sum⟩

structure PassDeclaration where
  owners : List OwnerStats
  levelSums : List Nat
  -- Arc-major, high-index order: aggregate lengths across the whole low coset.
  arcLengths : List (List Nat)
  deriving DecidableEq, Repr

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
open MultiRoundSourcePlan PackedPhaseCompiler PackedPlanOrigin in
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

open MultiRoundSourcePlan RepackTaskDomain PackedSourceInterface in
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


open ShrinkRestoreGraph PackedPlanOrigin in
structure IssuedPass where
  phase : Nat
  kind : Nat
  oldGraph : PublicGraph
  nextGraph : GraphStep
  tasks : List TaskDirectory
  slotGraph : Option SlotGraph
  declaration : PassDeclaration
  second : Bool

def passDeclarationOK (bound : Nat) (p : IssuedPass) : Bool :=
  let d := p.declaration
  let g := p.nextGraph.graph
  d.owners.length == p.oldGraph.bases &&
  d.levelSums.length == g.bases &&
  d.levelSums.all (fun j => j ≤ g.high*g.low*(bound-1)) &&
  d.arcLengths.length == g.slots.length &&
  d.arcLengths.all (fun ws => ws.length == g.high)

open ShrinkRestoreGraph PackedPlanOrigin in
def issuePasses (short phase cap recordWidth levelBound : Nat) (p : PublicGraph)
    (a : BlockAdvice) (reports : List PassDeclaration) (choices : List Bool) :
    Option (List IssuedPass × Nat × PublicGraph) := do
  if a.stages.length+1 != reports.length || choices.length != reports.length then none else
  let (g,k,prior) ← ((a.stages.zip reports).zip choices).foldlM (fun (g,k,prior) (((degree,tags),rs),second) => do
    let z ← shrinkGraph g tags
    let (next,tasks) ← forcedShrinkTasks short k cap recordWidth degree g.low z second
    let q : IssuedPass := ⟨k,1,g,next,tasks,some z,rs,second⟩
    if !passDeclarationOK levelBound q then none else
    pure (next.graph,k+3,prior++[q])) (p,phase,([] : List IssuedPass))
  let r ← reports.getLast?
  let (next,tasks) ← issuedRestoreTasks short k cap recordWidth a.degree g a.ports
  let q : IssuedPass := ⟨k,2,g,next,tasks,none,r,false⟩
  if !passDeclarationOK levelBound q then none else
  pure (prior++[q],k+3,next.graph)

open ShrinkRestoreGraph in
structure IssuedRound where
  phase : Nat
  before : PublicRepack
  scan : DeclaredScan
  repack : IssuedPhase
  passes : List IssuedPass
  finalGraph : PublicGraph
  followingPhase : Nat

structure FullRoundReport where
  scan : DeclaredScan
  reverses : List Nat
  blocks : List (List PassDeclaration)

-- The common affine candidate order and global reference width are fixed
-- round parameters. Compute decisions from all block reports, not from
-- any separately announced successful local choices.
structure CommonRound where
  referenceWidth : Rat
  high : Nat
  low : Nat
  R : Nat
  poly : Nat
  D : Rat
  shears : List (List Nat)
  deriving Repr

structure CommonChoice where
  x : Rat
  affine : Nat
  placements : List (List Bool)
  deriving Repr

def commonSecond (rs : List PassDeclaration) : Bool :=
  decide ((rs.flatMap PassDeclaration.owners |>.map OwnerStats.energyTwo).sum <
    (rs.flatMap PassDeclaration.owners |>.map OwnerStats.energyOne).sum)

open PackedPlanOrigin in
def commonChoice (a : CommonRound) (correction : Rat) (rs : List FullRoundReport) :
    Option CommonChoice := do
  let first ← rs.head?
  let bases := rs.flatMap (fun r => r.scan.bases)
  let n : Nat := (bases.map BaseReport.lanes).sum
  let x := a.referenceWidth/n
  let ts := candidates a.high a.poly a.shears
  if n == 0 || !(decide (a.referenceWidth > 0)) ||
    !rs.all (fun r => r.scan.candidates.length == ts.length &&
      r.scan.candidates.all (fun cs => cs.map PackedPlanOrigin.CandidateBaseReport.base == r.scan.bases) &&
      r.blocks.map List.length == first.blocks.map List.length &&
      r.scan.bases.all (fun b => b.lanes == a.high*a.low)) ||
    !(decide (((bases.map BaseReport.loadSum).sum : Rat) ≤ a.referenceWidth ∧
      ((bases.map BaseReport.squaredLoadSum).sum : Rat) ≤ n*(a.D*x)^2)) ||
    !bases.all (fun b => decide (reportedMean b ≤ a.D*x)) then none else
  let scans := ts.zipIdx |>.map fun (t,i) =>
    (⟨t,rs.flatMap (fun r => r.scan.candidates[i]! )⟩ : Scan)
  let (_,affine) ← scans.zipIdx.find? (fun (z,_) =>
    passes x a.D a.R a.high n (((bases.map BaseReport.squaredLoadSum).sum : Rat)/n) z)
  let ps ← first.blocks.zipIdx.mapM fun (b,i) =>
    b.zipIdx.mapM fun (_,j) => do
      let as ← rs.mapM (fun r => r.blocks[i]? >>= (·[j]?))
      let owners := as.flatMap PassDeclaration.owners
      if !(decide ((owners.map OwnerStats.highWidth).sum ≤ correction*a.referenceWidth ∧
        (owners.map OwnerStats.lowWidth).sum ≤ correction*a.referenceWidth)) then none else
      pure (commonSecond as)
  pure ⟨x,affine,ps⟩

def commonParametersMatch (a : PublicRepack) (c : CommonRound) : Bool :=
  a.high == c.high && a.low == c.low && a.R == c.R && a.poly == c.poly &&
  a.D == c.D && a.shears == c.shears

open ShrinkRestoreGraph in
def issueOne (short phase cap recordWidth copies levelBound : Nat) (a : PublicRepack)
    (fixed : BlockAdvice) (r : FullRoundReport) (common : CommonChoice) : Option IssuedRound := do
  if copies != r.blocks.length || common.placements.length != copies then none else
  let p ← forcedPhase short phase recordWidth cap a r.scan r.reverses common.affine
  let (passes,k,g) ← (r.blocks.zip common.placements).foldlM (fun (prior,k,g) (rs,bs) => do
    let (ps,n,g') ← issuePasses short k cap recordWidth levelBound g fixed rs bs
    pure (prior++ps,n,g')) (([] : List IssuedPass),phase+1,p.graph)
  pure ⟨phase,a,r.scan,p,passes,g,k⟩

-- Advice belongs to fixed parameters, not any report. Exactly N-1
-- transformations are consumed, and there is no unused final advice.
open ShrinkRestoreGraph in
def issueRounds (N short phase cap recordWidth copies levelBound : Nat)
    (a : PublicRepack) (fixed : BlockAdvice) (advice : List NextTransformAdvice)
    (rs : List FullRoundReport) (params : List CommonRound) (common : List CommonChoice) : Option (List IssuedRound) := do
  if N == 0 || rs.length != N || advice.length != N-1 || params.length != N || common.length != N then none else
  let (_,_,issued) ← rs.zipIdx.foldlM (fun (before,k,prior) (r,i) => do
    let q ← params[i]?
    let c ← common[i]?
    if !commonParametersMatch before q then none else
    let before := {before with X := c.x*nPositions before}
    let x ← issueOne short k cap recordWidth copies levelBound before fixed r c
    let next := match advice[i]? with
      | some n => nextRepack before x.finalGraph n.polynomial n.shears
      | none => before
    pure (next,x.followingPhase,prior++[x])) (a,phase,([] : List IssuedRound))
  pure issued

def publicExponent (j : Int) (rs : List IssuedRound) : Int :=
  j + ((rs.flatMap IssuedRound.passes).map fun p =>
    (p.declaration.owners.map OwnerStats.exponent).sum +
      Int.ofNat p.declaration.levelSums.sum).sum

def ownerWords (x : OwnerStats) : List Nat :=
  [x.population,x.copies] ++ PackedUniformCompiler.encRat x.energyOne ++
  PackedUniformCompiler.encRat x.energyTwo ++ [x.highWidth,x.lowWidth] ++
  PackedUniformCompiler.encInt x.exponent

open ShrinkRestoreGraph PackedPlanOrigin in
structure PhaseTask where
  phase : Nat
  base : Nat
  reportWords : List Nat
  records : List DirectoryRecord
  header : List Nat
  cap : Nat
  deriving Repr

-- Restore pass ownership is represented in the generated records; shrink
-- report data is included in the paid header, not unchecked private data.
-- Each record's source and destination phase/base identifies its two
-- task ports (even when they refer to the same base).
open ShrinkRestoreGraph PackedPlanOrigin in
def passTasks (short : Nat) (p : IssuedPass) : Option (List PhaseTask) := do
  let owners := p.tasks.map fun t => ((t.header.drop (3+2*t.records.length)).head!,t.base)
  if !owners.Nodup then none else
  p.tasks.mapM fun t => do
    let payload := t.header.drop (3+2*t.records.length)
    let k ← payload.head?
    if k < p.phase || p.phase+2 < k then none else
    let stats ← if k == p.phase+1 then
      (p.declaration.owners[t.base]?).map ownerWords
      else if k == p.phase+2 then do
        let n ← p.declaration.levelSums[t.base]?
        let arcs := (p.nextGraph.graph.slots.zipIdx.filter (fun (e,_) => e.source == t.base)).map Prod.snd
        let widths ← arcs.mapM fun i => p.declaration.arcLengths[i]?
        pure ([n] ++ widths.flatten)
      else some []
    let header := PackedSourceInterface.taskHeader short (payload ++ stats) (t.records.map DirectoryRecord.length)
    if !(header.all (· < 2^short)) ||
       header.length*short+(t.records.map DirectoryRecord.length).sum > t.cap then none else
    pure ⟨k,t.base,stats,t.records,header,t.cap⟩

open ShrinkRestoreGraph in
def phaseArgs (t : PhaseTask) (record : DirectoryRecord → Option (List Bool)) :
    Option (List (List Bool)) := do
  let args ← t.records.mapM record
  if args.map List.length == t.records.map DirectoryRecord.length then some args else none

open ShrinkRestoreGraph in
def phasePaidBits (short : Nat) (t : PhaseTask) (args : List (List Bool)) : List Bool :=
  t.header.flatMap (toBits short) ++ args.flatten

-- Reordered into the actual source slot-graph enumeration, which is
-- not the linear numerical high/low enumeration used by task arrays.
def inSlotOrder (p : PublicGraph) (g : SlotGraph) (old : Bases) : Option Bases := do
  if old.length != p.bases || !old.all (fun r => r.length == p.high*p.low) then none else
  old.mapM fun row => (coords g).mapM fun c => do
    let (h,l) := encodeCoordinate g.d g.tags p.low c
    row[h*p.low+l]?

def graphAsRepack (a : PublicRepack) (g : PublicGraph) : PublicRepack :=
  {a with high:=g.high, low:=g.low, baseCount:=g.bases, d:=g.degree, arcs:=graphArcs g}

def graphFieldWidths (p : PublicGraph) (old : Bases) : Option (List (List Nat)) := do
  if old.length != p.bases || !old.all (fun r => r.length == p.high*p.low) then none else
  p.slots.mapM fun e =>
    (laneIndices p.high p.low).mapM fun (h,l) => do
      let src ← old[e.source]?
      let dst ← old[e.destination]?
      let a ← src[h*p.low+l]?
      let b ← dst[(h ^^^ e.highDisplacement)*p.low+(l ^^^ e.lowDisplacement)]?
      let xs ← activeRootIds a (2*p.degree)
      let ys ← activeRootIds b (2*p.degree)
      let i ← xs[e.sourceSlot]?
      let j ← ys[p.degree+e.destinationSlot]?
      let f ← a.tree.fields[i]?
      let t ← b.tree.fields[j]?
      if f.width == t.width then some f.width else none

open ShrinkRestoreGraph PackedPlanOrigin in
def forcedCheckedShrinkInputs (phase m : Nat) (g : SlotGraph) (old : Bases)
    (advice : FixedAdvice) (catalog : List (TemplateDirection × List TemplateTerm))
    (histograms : List HistogramGuess) (announced : List SubstitutionReport)
    (p0 p' : Rat) (second : Bool) : Option ShrinkInputs := do
  let widths ← slotWidths g old
  let r ← shrinkingDemands g widths
  let os ← selectedOccurrences phase m r advice catalog histograms
  if os.map SelectedOccurrence.report != announced then none else
  let fs ← os.mapM fun o => do
    let ps ← roles r second o.demand
    pure (retainedFields second ps o.template)
  let pieces ← fs.flatten.mapM (splitSupply p0 p')
  let move ← shrinkMovement r old second
  let maps ← exactMapFragments m r second catalog os
  let subdivisions ← commonSupplyPieces p0 p' r second os
  pure ⟨widths,move,maps,pieces.flatten,subdivisions⟩

open ShrinkRestoreGraph PackedPlanOrigin in
def forcedShrinkActual (phase m : Nat) (g : SlotGraph) (degree low : Nat)
    (oldWidths : List (List Nat)) (a : FixedAdvice)
    (catalog : List (TemplateDirection × List TemplateTerm))
    (guesses : List HistogramGuess) (reports : List SubstitutionReport)
    (second : Bool) : Option (GraphStep × List (List Nat)) := do
  let r ← shrinkingDemands g oldWidths
  let os ← selectedOccurrences phase m r a catalog guesses
  if os.map SelectedOccurrence.report != reports then none else
  let p ← forcedShrinkPublic g degree low second
  let ws ← p.links.mapM fun e =>
    (List.range g.rest).mapM (actualLinkWidth g degree second r.colors os e)
  pure (p,ws)

open ShrinkRestoreGraph PackedPlanOrigin ShrinkRestoreTrees in
def forcedShrinkTrees (phase m : Nat) (g : SlotGraph) (old : Bases)
    (degree low : Nat) (advice : FixedAdvice)
    (catalog : List (TemplateDirection × List TemplateTerm))
    (histograms : List HistogramGuess) (reports : List SubstitutionReport)
    (second : Bool) (value level : Values) : Option Bases := do
  let p ← forcedShrinkPublic g degree low second
  let input ← forcedCheckedShrinkInputs phase m g old advice catalog histograms reports
     degree (2^(2*g.d+1)*g.d*g.d : Nat) second
  let r ← shrinkingDemands g input.widths
  let os ← selectedOccurrences phase m r advice catalog histograms
  let ds ← os.mapM (ShrinkRestoreTrees.shrinkData m catalog)
  let fs ← fieldsAt g input.widths
  (List.range p.graph.bases).mapM fun b =>
    (laneIndices p.graph.high p.graph.low).mapM fun (h,l) =>
      shrinkPosition g r p input os ds fs second value level b h l

open ShrinkRestoreGraph PackedPlanOrigin in
def checkedShrinkPass (p : IssuedPass) (m : Nat) (old : Bases)
    (a : FixedAdvice) (catalog : List (TemplateDirection × List TemplateTerm))
    (hist : List HistogramGuess) (reports : List SubstitutionReport) : Option ShrinkInputs := do
  let g ← p.slotGraph
  let ls ← inSlotOrder p.oldGraph g old
  let z ← forcedCheckedShrinkInputs (p.phase+1) m g ls a catalog hist reports
      p.nextGraph.graph.degree (2^(2*g.d+1)*g.d*g.d : Nat) p.second
  let (actual,_) ← forcedShrinkActual (p.phase+1) m g p.nextGraph.graph.degree
      p.oldGraph.low z.widths a catalog hist reports p.second
  if actual.graph.slots != p.nextGraph.graph.slots || actual.links != p.nextGraph.links then none else
  pure z

open ShrinkRestoreGraph in
def checkedRestorePass (p : IssuedPass) (old : Bases) (ports : List (Nat × Nat)) :
    Option (Restoration × List (PortSetOccurrence × WireScheme)) := do
  if p.kind != 2 then none else
  let ws ← graphFieldWidths p.oldGraph old
  restoreOrigin (p.phase+1) p.oldGraph ws ports

structure TaskAddress where
  phase : Nat
  kind : Nat
  base : Nat
  deriving DecidableEq, Repr, Inhabited

structure OpenAddress where
  base : Nat
  pin : Nat
  high : Nat
  deriving DecidableEq, Repr, Inhabited

structure TaskSpec where
  address : TaskAddress
  opens : List OpenAddress
  payload : List Nat
  deriving Repr

inductive WireReason where
  | whole (fromHigh toHigh : Nat) (displacement : Nat)
  | oldWidth (edge targetHigh : Nat) (destOut : Bool) (sourceHigh displacement : Nat) (sourceOut : Bool) (sourceSlot : Nat)
  | phaseRecord (record : ShrinkRestoreGraph.DirectoryRecord)
  | active (arc : Nat)
  | cut (round arc high firstHigh firstDisplacement secondHigh secondDisplacement : Nat)
  deriving Repr, Inhabited

structure WireSpec where
  sender : TaskAddress
  receiver : TaskAddress
  length : Nat
  reason : WireReason
  deriving Repr, Inhabited

structure DomainSpec where
  tasks : List TaskSpec
  wires : List WireSpec
  deriving Repr

def cosetWires (sender receiver phaseFrom phaseTo bases high low width : Nat) :
    List WireSpec :=
  (List.range bases).flatMap fun b =>
    (List.range high).map fun h =>
      ⟨⟨phaseFrom,sender,b⟩,⟨phaseTo,receiver,b⟩,low*width,.whole h h 0⟩

def bareTasks (phase kind bases : Nat) : List TaskSpec :=
  (List.range bases).map fun b => ⟨⟨phase,kind,b⟩,[],[phase,kind,b]⟩

def repackTasks (r : IssuedRound) : List TaskSpec :=
  (r.repack.headers.map fun t =>
    ⟨⟨r.phase,1,t.base⟩,[],t.header.drop (3+2*t.lengths.length)⟩) ++
  bareTasks r.phase 2 r.repack.graph.bases

def repackWires (r : IssuedRound) (width : Nat) : Option (List WireSpec) := do
  let moves := r.repack.moves.map fun w =>
    (⟨⟨r.phase,1,w.source.base⟩,⟨r.phase,2,w.destination.base⟩,
       w.length,.whole w.source.high w.destination.high w.displacement⟩ : WireSpec)
  let rows ← r.repack.graph.edges.zipIdx |>.mapM fun (e,i) =>
    (List.range r.repack.graph.high).mapM fun h => do
      let ps ← edgePart r.before r.scan r.repack i h 0
      pure (ps.flatMap fun p =>
        [(⟨⟨r.phase,1,p.base⟩,⟨r.phase,2,e.source⟩,
          width*r.before.low,.oldWidth i h true p.high p.low p.outgoing p.slot⟩ : WireSpec),
         (⟨⟨r.phase,1,p.base⟩,⟨r.phase,2,e.destination⟩,
          width*r.before.low,.oldWidth i (h ^^^ e.highXor) false p.high (p.low ^^^ e.lowXor) p.outgoing p.slot⟩ : WireSpec)])
  pure (moves ++ rows.flatten.flatten)

open ShrinkRestoreGraph PackedPlanOrigin in
def passDirectory (width : Nat) (p : IssuedPass) : Option (List DirectoryRecord) := do
  match p.slotGraph with
  | some g =>
    let a ← shrinkOwnerRecords p.phase p.oldGraph.low width g
    let b ← shrinkSupplyRecords (p.phase+1) p.oldGraph.low width g p.nextGraph
    let c ← shrinkTableMoves p.phase p.oldGraph.low g (p.second)
    pure (a++b++tableRecords p.oldGraph.low width
      (c.map fun m => {m with destination := {m.destination with phase := p.phase+2}}))
  | none =>
    let a := restoreOwnerRecords p.phase width p.oldGraph
    let b := restoreSupplyRecords (p.phase+1) width p.oldGraph.degree p.oldGraph.low p.nextGraph
    let c := tableRecords p.oldGraph.low width
      ((restoreTableMoves p.phase p.oldGraph).map fun m =>
        {m with destination := {m.destination with phase := p.phase+2}})
    pure (a++b++c)

def passTaskSpecs (short : Nat) (p : IssuedPass) : Option (List TaskSpec) := do
  let ts ← passTasks short p
  pure (ts.map fun t =>
    ⟨⟨t.phase,3,t.base⟩,[],t.header.drop (3+2*t.records.length)⟩)

def passWires (width : Nat) (p : IssuedPass) : Option (List WireSpec) := do
  let rs ← passDirectory width p
  pure (rs.map fun r =>
    ⟨⟨r.source.phase,3,r.source.base⟩,⟨r.destination.phase,3,r.destination.base⟩,
       r.length,.phaseRecord r⟩)

def roundSpec (short width prevKind prevPhase : Nat) (r : IssuedRound) :
    Option (DomainSpec × Nat × Nat) := do
  let ws ← repackWires r width
  let prior := cosetWires prevKind 1 prevPhase r.phase r.before.baseCount
      r.before.high r.before.low width
  let (ts,ws,k,ph,_) ← r.passes.foldlM (fun (ts,ws,k,ph,g) p => do
    let pt ← passTaskSpecs short p
    let pw ← passWires width p
    let copies := cosetWires k 3 ph p.phase g.bases g.high g.low width
    pure (ts++pt,ws++copies++pw,3,p.phase+2,p.nextGraph.graph))
    (repackTasks r,prior++ws,2,r.phase,r.repack.graph)
  pure (⟨ts,ws⟩,k,ph)

open PackedSourceInterface in
noncomputable def initialTasks {H U : Nat} (b : Block H) (phase : Nat) :
    List TaskSpec := by
  classical
  exact (List.finRange (baseSize b)).map fun v =>
    let refs := (List.finRange (valence b v)).flatMap fun pin =>
      if ∀ e, endAt b e ≠ (⟨v,pin⟩ : Port b) then
        (List.range U).map fun h => (⟨v.val,pin.val,h⟩ : OpenAddress)
      else []
    ⟨⟨phase,0,v.val⟩,refs,[phase,0,v.val]⟩

open PackedSourceInterface in
noncomputable def intermediateSpec {H U : Nat} (b : Block H)
    (phase short width : Nat) (rs : List IssuedRound) : Option (DomainSpec × Nat × Nat) := do
  let (out,k,ph) ← rs.foldlM (fun (spec,k,ph) r => do
    let (next,k',ph') ← roundSpec short width k ph r
    pure ((⟨spec.tasks++next.tasks,spec.wires++next.wires⟩ : DomainSpec),k',ph'))
    ((⟨initialTasks (U:=U) b phase ++
      (bareTasks phase 0 ((rs.head?.map (fun r => r.before.baseCount)).getD (baseSize b))).filter
        (fun t => t.address.base ≥ baseSize b),[]⟩ : DomainSpec),0,phase)
  pure (out,k,ph)

def taskWirePorts (s : DomainSpec) (t : TaskAddress) : List (Nat × Bool) :=
  s.wires.zipIdx |>.flatMap fun (w,i) =>
    (if w.sender == t then [(i,false)] else []) ++
    (if w.receiver == t then [(i,true)] else [])

def taskLengths (Q : Nat) (s : DomainSpec) (t : TaskSpec) : List Nat :=
  List.replicate t.opens.length Q ++
    (taskWirePorts s t.address).map (fun (i,_) => s.wires[i]!.length)

def addressWords (a : TaskAddress) : List Nat := [a.phase,a.kind,a.base]

def reasonWords : WireReason → List Nat
  | .whole u v dx => [0,u,v,dx]
  | .oldWidth edge targetHigh destOut sourceHigh dx sourceOut slot =>
    [1,edge,targetHigh,if destOut then 1 else 0,sourceHigh,dx,if sourceOut then 1 else 0,slot]
  | .phaseRecord r =>
    [2] ++ ShrinkRestoreGraph.key r.origin ++
      [r.source.phase,r.source.base,r.source.high,r.destination.phase,r.destination.base,
        r.destination.high,r.displacement]
  | .active arc => [3,arc]
  | .cut phase arc high u du v dv => [4,phase,arc,high,u,du,v,dv]

def fullPayload (s : DomainSpec) (t : TaskSpec) : List Nat :=
  addressWords t.address ++ PackedUniformCompiler.encWords t.payload ++
  PackedUniformCompiler.encWords (t.opens.flatMap fun o => [o.base,o.pin,o.high]) ++
  (taskWirePorts s t.address).flatMap (fun (i,out) =>
    let w := s.wires[i]!
    [i,if out then 1 else 0,w.length] ++ addressWords w.sender ++
      addressWords w.receiver ++ PackedUniformCompiler.encWords (reasonWords w.reason))

def taskPaidHeader (short Q : Nat) (s : DomainSpec) (t : TaskSpec) : List Nat :=
  PackedSourceInterface.taskHeader short (fullPayload s t) (taskLengths Q s t)

def specOK (short Q cap : Nat) (s : DomainSpec) : Bool :=
  short != 0 && (s.tasks.map TaskSpec.address).Nodup &&
  s.wires.all (fun w => s.tasks.any (fun t => t.address == w.sender) &&
    s.tasks.any (fun t => t.address == w.receiver)) &&
  s.tasks.all (fun t =>
    let header := taskPaidHeader short Q s t
    header.all (· < 2^short) && header.length*short+(taskLengths Q s t).sum ≤ cap)

open PackedSourceInterface in
def planLayout {H U : Nat} {b : Block H} (s : DomainSpec)
    (short Q cap : Nat) (p : Plan (U:=U) b) : Prop :=
  specOK short Q cap s = true ∧
  wiresOf p = s.wires.length ∧ tasksOf p = s.tasks.length ∧
  (∀ i : Fin (wiresOf p), ∃ w, s.wires[i.val]? = some w ∧ lengthOf p i = w.length) ∧
  ∀ t : Fin (tasksOf p), ∃ d, s.tasks[t.val]? = some d ∧
    let (_,header,taskCap,args) := taskOf p t
    header = taskPaidHeader short Q s d ∧ taskCap = cap ∧
    args.map (fun arg => match arg with
      | .inl (o,h) => Sum.inl (⟨o.val.1.val,o.val.2.val,h.val⟩ : OpenAddress)
      | .inr (w,out) => Sum.inr (w.val,out)) =
       d.opens.map Sum.inl ++ (taskWirePorts s d.address).map Sum.inr

-- Track cut endpoint occurrences through the actual table placement.
-- The displacement is cumulative source-to-destination XOR; all motions
-- are whole-coset maps, and no private lane is consulted.
structure Descendant where
  base : Nat
  high : Nat
  displacement : Nat
  deriving DecidableEq, Repr, Inhabited

open ShrinkRestoreGraph in
def followPass (width : Nat) (d : Descendant) (p : IssuedPass) : Option Descendant := do
  let rs ← passDirectory width p
  let hits := rs.filter fun r => r.origin.kind == 5 &&
    r.source.base == d.base && r.source.high == d.high
  let [r] := hits | none
  pure ⟨r.destination.base,r.destination.high,d.displacement ^^^ r.displacement⟩

def followPasses (width : Nat) (d : Descendant) (ps : List IssuedPass) :
    Option Descendant :=
  ps.foldlM (followPass width) d

def followRound (width : Nat) (d : Descendant) (r : IssuedRound) : Option Descendant := do
  let [w] := r.repack.moves.filter (fun w => w.source.base == d.base &&
    w.source.high == d.high) | none
  followPasses width ⟨w.destination.base,w.destination.high,d.displacement ^^^ w.displacement⟩ r.passes

structure CutTrace where
  roundPhase : Nat
  arc : Nat
  high : Nat
  first : Descendant
  second : Descendant
  low : Nat
  deriving Repr

def cutTraces (width : Nat) (rs : List IssuedRound) : Option (List CutTrace) := do
  let xs ← rs.zipIdx |>.mapM fun (r,i) => do
    let cuts := (crossings r.before r.repack.repack).filter Crossing.cut
    cuts.mapM fun c => do
      let e ← r.before.arcs[c.arc]?
      let gu ← r.repack.repack.groups[c.sourceGroup]?
      let gv ← r.repack.repack.groups[c.destinationGroup]?
      let (_,dx) ← gu.oldHighParts[c.sourcePart]?
      let (_,dy) ← gv.oldHighParts[c.destinationPart]?
      let first ← followPasses width
        ⟨groupBase r.scan r.before.R gu,groupHigh r.scan r.before.R gu,dx⟩ r.passes
      let second ← followPasses width
        ⟨groupBase r.scan r.before.R gv,groupHigh r.scan r.before.R gv,dy ^^^ e.lowShift⟩ r.passes
      let u ← (rs.drop (i+1)).foldlM (followRound width) first
      let v ← (rs.drop (i+1)).foldlM (followRound width) second
      pure ⟨r.phase,c.arc,c.oldHigh,u,v,r.before.low⟩
  pure xs.flatten

-- Final task per base. Active widths are announced as whole-arc bit
-- lengths; the private final scan checks these declarations. Cut sizes
-- are fixed padded records, with both final descendants determined by
-- the actual plan, even if a cut is now confined to a single base.
open PackedSourceInterface in
noncomputable def fullDirectory {H U : Nat} (b : Block H)
    (phase short width cutPad Q cap : Nat)
    (rs : List IssuedRound) (activeLengths : List Nat) : Option DomainSpec := do
  let last ← rs.getLast?
  let (s,k,ph) ← intermediateSpec (U:=U) b phase short width rs
  let g := last.finalGraph
  if activeLengths.length != g.edges.length then none else
  let ct ← cutTraces width rs
  let tasks := bareTasks (ph+1) 4 g.bases
  let treeWires := cosetWires k 4 ph (ph+1) g.bases g.high g.low width
  let active := (g.edges.zip activeLengths).zipIdx |>.map fun ((e,n),i) =>
    (⟨⟨ph+1,4,e.source⟩,⟨ph+1,4,e.destination⟩,n,.active i⟩ : WireSpec)
  let cuts := ct.map fun c =>
    (⟨⟨ph+1,4,c.first.base⟩,⟨ph+1,4,c.second.base⟩,c.low*cutPad,
      .cut c.roundPhase c.arc c.high c.first.high c.first.displacement c.second.high c.second.displacement⟩ : WireSpec)
  let out : DomainSpec := ⟨s.tasks++tasks,s.wires++treeWires++active++cuts⟩
  if specOK short Q cap out then some out else none

def finalActiveRecord (p : PublicGraph) (old : Bases)
    (value : ArcCoordinate → Nat) (arc : Nat) : Option (List Bool) := do
  let ws ← graphFieldWidths p old
  let widths ← ws[arc]?
  let rows ← (widths.zip (laneIndices p.high p.low)).mapM fun (w,h,l) =>
    let x := value ⟨arc,h,l⟩
    if x < 2^w then some (toBits w x) else none
  pure rows.flatten

def populateFinal (p : PublicGraph) (old : Bases)
    (value : ArcCoordinate → Nat) : Option Bases := do
  let ws ← graphFieldWidths p old
  let _ ← (List.range p.edges.length).mapM (finalActiveRecord p old value)
  (List.range p.bases).mapM fun b =>
    (laneIndices p.high p.low).mapM fun (h,l) => do
      let row ← old[b]?
      let lane ← row[h*p.low+l]?
      let roots ← activeRootIds lane (2*p.degree)
      let inc := orderedIncidences p b
      if inc.length != roots.length then none else
      let pairs ← (roots.zip inc).mapM fun (id,i,out) => do
        let c ← sourceCoordinate p i out h l
        let width ← ws[i]? >>= (·[c.high*p.low+c.low]?)
        let f ← lane.tree.fields[id]?
        if f.width != width then none else
        pure (id,value c)
      let fs := lane.tree.fields.zipIdx |>.map fun (f,i) =>
        match pairs.find? (fun q => q.1 == i) with
        | some (_,v) => {f with value:=v}
        | none => f
      let key := {lane.tree with fields:=fs}
      if admissible key then some {lane with tree:=key} else none

def finalSourceSign (keyLimit : Nat) (p : PublicGraph) (old : Bases)
    (value : ArcCoordinate → Nat) : Option Int := do
  let ks ← populateFinal p old value
  semanticPositionList keyLimit (ks.flatten.map Lane.tree)

-- Same finite source cut variable is used at both endpoint trees and
-- exactly once in the final padded wire, not one variable per copy.
def cutSourceRecord (pad : Nat) (r : IssuedRound) (old : Bases)
    (value : FreshWire → Nat) (arc high : Nat) : Option (List Bool) := do
  let a ← r.before.arcs[arc]?
  let hit := (crossings r.before r.repack.repack).any fun c =>
    c.cut && c.arc == arc && c.oldHigh == high
  if !hit then none else
  let rows ← (List.range r.before.low).mapM fun l => do
    let f ← oldRoot r.before old ⟨a.source,high,l,true,a.outSlot⟩
    let v := value (.cut arc high l)
    if v ≥ 2^f.width then none else
    cutLane pad (toBits f.width v)
  pure rows.flatten

structure Declaration where
  rounds : List FullRoundReport
  activeLengths : List Nat
  initialExponent : Int
  finalExponent : Int
  totalMessageBits : Nat

structure JointDeclaration where
  reports : List Declaration

structure PublicParameters where
  N : Nat
  short : Nat
  phase : Nat
  cap : Nat
  recordWidth : Nat
  cutPad : Nat
  copies : Nat
  levelBound : Nat
  correction : Rat
  common : List CommonRound
  nextTransforms : List ShrinkRestoreGraph.NextTransformAdvice

structure PublicDomain where
  rounds : List IssuedRound
  directory : DomainSpec
  finalExponent : Int
  totalMessageBits : Nat

-- Source mathematical public issuer (not an efficient native compiler).
-- The bound on correction widths is the actual public report check.
-- Neither validity of the private report nor existence of accepted
-- native computation is required here.
open PackedSourceInterface ShrinkRestoreGraph in
noncomputable def issueDomain {H U : Nat} (b : Block H) (Q w : Nat)
    (p : PublicParameters) (a : PublicRepack) (fixed : BlockAdvice)
    (joint : JointDeclaration) (blockIndex : Nat) : Option PublicDomain := do
  let d ← joint.reports[blockIndex]?
  if p.common.length != p.N || !joint.reports.all (fun r => r.rounds.length == p.N) then none else
  let q0 ← p.common.head?
  if !p.common.zipIdx.all (fun (q,i) => q.referenceWidth == q0.referenceWidth/((2^i : Nat) : Rat)) then none else
  let decisions ← p.common.zipIdx |>.mapM fun (q,i) => do
    let rs ← joint.reports.mapM (fun r => r.rounds[i]?)
    commonChoice q p.correction rs
  if p.N == 0 || p.recordWidth == 0 || p.copies == 0 ||
      fixed.stages.isEmpty || fixed.degree != a.d || a.d < 65 ||
      a.m == 0 || p.levelBound == 0 || U*Q != H ||
      a.high != U || a.low*w != Q then none else
  let g ← initialGraph b Q w a.d
  if g.bases != a.baseCount || graphArcs g != a.arcs then none else
  let rs ← issueRounds p.N p.short p.phase p.cap p.recordWidth p.copies
      p.levelBound a fixed p.nextTransforms d.rounds p.common decisions
  let last ← rs.getLast? >>= (fun r => r.passes.getLast?)
  if last.declaration.arcLengths.map List.sum != d.activeLengths then none else
  let spec ← fullDirectory (U:=U) b p.phase p.short p.recordWidth p.cutPad Q p.cap
      rs d.activeLengths
  let j := publicExponent d.initialExponent rs
  let total := (spec.wires.map WireSpec.length).sum
  if j != d.finalExponent || total != d.totalMessageBits then none else
  pure ⟨rs,spec,j,total⟩

-- The all-block issuer binds every public declaration to an actual
-- original block and graph, using the exact same fixed round parameters
-- and joint reports at each block index. No private data are read.
open PackedSourceInterface ShrinkRestoreGraph in
noncomputable def issueJoint {H U n : Nat} (bs : Fin n → Block H) (Q w : Nat)
    (p : PublicParameters) (as : Fin n → PublicRepack) (fixed : BlockAdvice)
    (joint : JointDeclaration) : Option (List PublicDomain) := do
  if joint.reports.length != n || n == 0 then none else
  (List.finRange n).mapM fun i =>
    issueDomain (U:=U) (bs i) Q w p (as i) fixed joint i.val

open PackedSourceInterface ShrinkRestoreGraph in
def issuedPlan {H U : Nat} (b : Block H) (Q w : Nat)
    (p : PublicParameters) (a : PublicRepack) (fixed : BlockAdvice)
    (joint : JointDeclaration) (blockIndex : Nat) (native : Plan (U:=U) b) : Prop :=
  ∃ s, issueDomain (U:=U) b Q w p a fixed joint blockIndex = some s ∧
    planLayout s.directory p.short Q p.cap native

-- One canonical guess encoding for each histogram count vector.
-- The actual ordered selector record remains in the shared supply
-- variables and internal sums of the selected role map; it is not an
-- extra private history choice.
def canonicalHistogram (cs : List Nat) : HistogramGuess :=
  ⟨cs.zipIdx |>.flatMap (fun (count,i) => List.replicate count i),cs⟩

def chosenLevel (p : IssuedPass) (levels : List Nat) (b h l : Nat) : Nat :=
  levels[b*p.nextGraph.graph.high*p.nextGraph.graph.low +
    h*p.nextGraph.graph.low+l]!

def rootWidthAt (p : PublicGraph) (old : Bases) (b h l : Nat)
    (out : Bool) (slot : Nat) : Option Nat := do
  let row ← old[b]?
  let lane ← row[h*p.low+l]?
  let xs ← activeRootIds lane (2*p.degree)
  let id ← xs[if out then slot else p.degree+slot]?
  lane.tree.fields[id]?.map Field.width

def cosetAt (old : Bases) (base high low width : Nat) : Option (List Bool) := do
  let row ← old[base]?
  let ls := (row.drop (high*low)).take low
  if ls.length != low then none else RepackTaskDomain.cosetRecord width ls

def paddedWords (width : Nat) (rs : List (List Nat)) : Option (List Bool) :=
  (rs.mapM (fun xs => cutLane width (encList enc xs))).map List.flatten

def oldWidthRecord (a : PublicRepack) (old : Bases)
    (width base high : Nat) (out : Bool) (slot : Nat) : Option (List Bool) := do
  let ws ← (List.range a.low).mapM fun l => do
    let f ← oldRoot a old ⟨base,high,l,out,slot⟩
    pure [f.width]
  paddedWords width ws

-- Ordered leaf provenance is carried separately from the dense semantic
-- tree. A template row is represented by its fixed catalog descriptor
-- and actual role; no exponentially long table is transmitted.
inductive LeafTag where
  | original
  | template (descriptor : List Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev Provenance := List (List (List LeafTag))

def initialProvenance (old : Bases) : Provenance :=
  old.map (fun row => row.map (fun l =>
    (l.tree.nodes.filter (fun n => n.op == 0)).map (fun _ => LeafTag.original)))

def tagsAt (tags : Provenance) (base high low cardinal : Nat) : Option (List LeafTag) :=
  tags[base]? >>= (·[high*cardinal+low]?)

def compactNodes : List Node → List LeafTag → Option (List (List Bool))
  | [],tags => if tags.isEmpty then some [] else none
  | n::ns,tags =>
    if n.op != 0 then
      (compactNodes ns tags).map (fun rows => (enc 0 ++ encNode n)::rows)
    else match tags with
      | .original::rest =>
        if n.leaf.kind != 0 then none else
        (compactNodes ns rest).map (fun rows => (enc 1 ++ encNode n)::rows)
      | .template desc::rest =>
        if n.leaf.kind != 1 then none else
        let short := {n with leaf := {n.leaf with tables:=[]}}
        (compactNodes ns rest).map (fun rows =>
          (enc 2 ++ encList enc desc ++ encNode short)::rows)
      | [] => none

def compactKey (k : Key) (tags : List LeafTag) : Option (List Bool) := do
  let ns ← compactNodes k.nodes tags
  pure (encList encField k.fields ++ encList id ns ++ enc k.digit)

def compactLane (width : Nat) (l : Lane) (tags : List LeafTag) : Option (List Bool) := do
  let bs ← compactKey l.tree tags
  cutLane width (encList enc l.widths ++ enc bs.length ++ bs)

def compactCoset (old : Bases) (tags : Provenance)
    (base high low width : Nat) : Option (List Bool) := do
  let row ← old[base]?
  let ts ← tags[base]?
  let ls := (row.drop (high*low)).take low
  let ts := (ts.drop (high*low)).take low
  if ls.length != low || ts.length != low then none else
  ((ls.zip ts).mapM (fun (l,t) => compactLane width l t)).map List.flatten

def repackProvenance (r : IssuedRound) (old : Bases) (tags : Provenance) :
    Option Provenance :=
  (List.range r.repack.graph.bases).mapM fun b =>
    (laneIndices r.repack.graph.high r.repack.graph.low).mapM fun (h,l) => do
      if b ≥ groupCount r.scan r.before.R then pure [] else
      let gs := r.repack.repack.groups.zipIdx |>.filter (fun (g,_) =>
        groupBase r.scan r.before.R g == b && groupHigh r.scan r.before.R g == h)
      let [(_,id)] := gs | none
      let moves ← movedTrees r.before r.scan old id l
      let ts ← moves.mapM fun (e,_) => tagsAt tags e.base e.high e.low r.before.low
      pure ts.flatten

-- The semantic oracle evaluates the exact tree. Key size is tested on
-- the compact source descriptor, not on the expansion of role tables.
def compactFinalSign (keyLimit : Nat) (p : PublicGraph) (old : Bases)
    (tags : Provenance) (value : ArcCoordinate → Nat) : Option Int := do
  let ks ← populateFinal p old value
  if ks.length != tags.length then none else
  let rows ← (ks.zip tags).mapM fun (row,ts) => do
    if row.length != ts.length then none else
    (row.zip ts).mapM fun (l,t) => do
      let b ← compactKey l.tree t
      if b.length > keyLimit then none else
      pure (PackedSourceInterface.signedDigitCode (contraction l.tree) l.tree.digit)
  rows.flatten.foldlM PackedSourceInterface.accumulate 1

structure ProducedArray where
  phase : Nat
  kind : Nat
  low : Nat
  trees : Bases
  tags : Provenance

structure PassTrace where
  pass : IssuedPass
  old : Bases
  new : Bases
  oldTags : Provenance
  newTags : Provenance
  -- Source-determined owner occurrence words, generated by actual
  -- selected catalog and histogram below, in occurrence order.
  occurrenceWords : List (List Nat)
  actualDeclaration : PassDeclaration

structure RoundTrace where
  issued : IssuedRound
  old : Bases
  repacked : Bases
  passes : List PassTrace
  final : Bases
  oldTags : Provenance
  repackedTags : Provenance
  finalTags : Provenance

def producerArrays (phase low : Nat) (original : Bases) (rs : List RoundTrace) :
    List ProducedArray :=
  [⟨phase,0,low,original,initialProvenance original⟩] ++ rs.flatMap (fun r =>
    [⟨r.issued.phase,1,r.issued.before.low,r.old,r.oldTags⟩,
      ⟨r.issued.phase,2,r.issued.repack.graph.low,r.repacked,r.repackedTags⟩] ++
      (r.passes.flatMap fun p =>
        [⟨p.pass.phase,3,p.pass.oldGraph.low,p.old,p.oldTags⟩,
          ⟨p.pass.phase+2,3,p.pass.nextGraph.graph.low,p.new,p.newTags⟩]))

def oldTreeRecord (width : Nat) (arrays : List ProducedArray) (w : WireSpec)
    (high : Nat) : Option (List Bool) := do
  let a ← arrays.find? (fun a => a.phase == w.sender.phase && a.kind == w.sender.kind)
  compactCoset a.trees a.tags w.sender.base high a.low width

def ownerWidthRecord (width : Nat) (p : PassTrace)
    (r : ShrinkRestoreGraph.DirectoryRecord) : Option (List Bool) := do
  let g := p.pass.oldGraph
  let arc ← g.slots[r.origin.arc]?
  let out := if r.origin.kind == 4 then true else r.origin.supply == 0
  let slot := if out then arc.sourceSlot else arc.destinationSlot
  let ws ← (List.range g.low).mapM fun l => do
    let w ← rootWidthAt g p.old r.source.base r.source.high l out slot
    pure [w]
  paddedWords width ws

-- Metadata for the selected occurrence is looked up at the shared
-- source anchor. Supply records name both endpoints of the same
-- physical subslot, with exact source-width and translated receiver.
open ShrinkRestoreGraph PackedPlanOrigin in
def shrinkOwnerSupply (width : Nat) (p : PassTrace) (r : DirectoryRecord) :
    Option (List Bool) := do
  let g ← p.pass.slotGraph
  let old ← inSlotOrder p.pass.oldGraph g p.old
  let ws ← slotWidths g old
  let demands ← shrinkingDemands g ws
  let link ← p.pass.nextGraph.links.find? (fun e => e.origin == r.origin)
  let low := p.pass.nextGraph.graph.low
  let rows ← (List.range low).mapM fun l => do
    let receiverLow := l ^^^ r.displacement
    let sourceRemaining := if r.destination.base == link.src then
      r.destination.high*low+receiverLow else
      (r.destination.high ^^^ link.highShift)*low+(receiverLow ^^^ link.lowShift)
    let c := cdCoordinate g link sourceRemaining demands.colors
    let (_,j) ← demands.demands.zipIdx.find? (fun (d,_) =>
      d.cPort.arc == link.origin.arc && d.cPort.lane == c)
    let d ← demands.demands[j]?
    let data ← p.occurrenceWords[j]?
    let id := p.pass.nextGraph.links.idxOf link
    let out := r.destination.base == link.src
    let e ← p.pass.nextGraph.graph.slots[id]?
    let w ← rootWidthAt p.pass.nextGraph.graph p.new
      r.destination.base r.destination.high receiverLow out
      (if out then e.sourceSlot else e.destinationSlot)
    pure ([j,d.aWidth,d.cdWidth,w,link.origin.supply,link.origin.parallel] ++ data)
  paddedWords width rows

open ShrinkRestoreGraph in
def restoreOwnerSupply (width : Nat) (p : PassTrace) (r : DirectoryRecord) :
    Option (List Bool) := do
  let g := p.pass.oldGraph
  let ws ← graphFieldWidths g p.old
  let rr ← restoreDemands g.bases g.degree g.high g.low (graphArcs g) ws
  let link ← p.pass.nextGraph.links.find? (fun e => e.origin == r.origin)
  let i := p.pass.nextGraph.links.idxOf link
  let edge ← p.pass.nextGraph.graph.slots[i]?
  let low := g.low
  let rows ← (List.range low).mapM fun l => do
    let atLow := l ^^^ r.displacement
    let isOut := r.destination.base == link.src
    let sh := if isOut then r.destination.high else r.destination.high ^^^ link.highShift
    let sl := if isOut then atLow else atLow ^^^ link.lowShift
    let w ← rootWidthAt p.pass.nextGraph.graph p.new r.destination.base r.destination.high atLow
      isOut (if isOut then edge.sourceSlot else edge.destinationSlot)
    if link.origin.kind == 1 then do
      let cs ← rr.concatenations[(link.origin.arc*(g.high/g.degree)+sh)*low+sl]?
      pure ([w]++cs.widths)
    else
      let j := (link.origin.arc*(g.high/g.degree)+sh)*low+sl
      let data ← p.occurrenceWords[j]?
      pure ([w,link.origin.supply]++data)
  paddedWords width rows

open ShrinkRestoreGraph in
def passRecord (width : Nat) (p : PassTrace) (r : DirectoryRecord) :
    Option (List Bool) :=
  if r.origin.kind == 5 then
    compactCoset p.old p.oldTags r.source.base r.source.high p.pass.oldGraph.low width
  else if r.origin.kind == 4 || r.origin.kind == 6 then ownerWidthRecord width p r
  else if p.pass.kind == 1 then shrinkOwnerSupply width p r
  else restoreOwnerSupply width p r

-- Wire data generated only after the public directory has already been
-- issued. Shared endpoints refer to the same actual record ordinal.
def sourceWire (params : PublicParameters) (arrays : List ProducedArray)
    (rs : List RoundTrace) (active : ArcCoordinate → Nat)
    (cut : Nat → FreshWire → Nat) (w : WireSpec) : Option (List Bool) := do
  let raw ← match w.reason with
    | .whole h _ _ => oldTreeRecord params.recordWidth arrays w h
    | .oldWidth _ _ _ h _ out s => do
      let r ← rs.find? (fun r => r.issued.phase == w.sender.phase)
      oldWidthRecord r.issued.before r.old params.recordWidth w.sender.base h out s
    | .phaseRecord rec => do
      let p ← (rs.flatMap RoundTrace.passes).find? (fun p =>
        p.pass.phase ≤ rec.source.phase && rec.destination.phase ≤ p.pass.phase+2)
      passRecord params.recordWidth p rec
    | .active i => do
      let r ← rs.getLast?
      finalActiveRecord r.issued.finalGraph r.final active i
    | .cut phase i h _ _ _ _ => do
      let r ← rs.find? (fun r => r.issued.phase == phase)
      cutSourceRecord params.cutPad r.issued r.old (cut phase) i h
  if raw.length == w.length then pure raw else none

-- Fixed mathematical templates before all local reports and choices.
-- Aggregate public report across blocks. Each block contributes its
-- actual local scan totals, corrections and exponent changes; a single
-- outer initial exponent is counted once rather than once per block.
structure RoundTotals where
  lanes : Nat
  loadSum : Nat
  squaredLoadSum : Nat
  highCorrection : Nat
  lowCorrection : Nat
  histogramExponent : Int
  levelExponent : Nat
  deriving DecidableEq, Repr

def roundTotals (r : IssuedRound) : RoundTotals :=
  let stats := r.passes.flatMap (fun p => p.declaration.owners)
  ⟨(r.scan.bases.map PackedPlanOrigin.BaseReport.lanes).sum,
    (r.scan.bases.map PackedPlanOrigin.BaseReport.loadSum).sum,
    (r.scan.bases.map PackedPlanOrigin.BaseReport.squaredLoadSum).sum,
    (stats.map OwnerStats.highWidth).sum,
    (stats.map OwnerStats.lowWidth).sum,
    (stats.map OwnerStats.exponent).sum,
    (r.passes.flatMap (fun p => p.declaration.levelSums)).sum⟩

-- Partial aggregate report only; global W_i, maxima and decision checks
-- require a separate source-global report definition.
structure GlobalReport where
  exponent : Int
  messageBits : List Nat
  roundReports : List (List RoundTotals)
  deriving DecidableEq, Repr

def aggregateReport (j₀ : Int) (blocks : List PublicDomain) : GlobalReport :=
  ⟨j₀ + (blocks.map (fun b => publicExponent 0 b.rounds)).sum,
    blocks.map PublicDomain.totalMessageBits,
    blocks.map (fun b => b.rounds.map roundTotals)⟩

def globalReportMatches (j₀ : Int) (blocks : List PublicDomain) (g : GlobalReport) : Prop :=
  aggregateReport j₀ blocks = g

structure TemplateAdvice where
  parameters : FixedAdvice
  shrinkCatalogs : List (Nat × List (TemplateDirection × List TemplateTerm))
  restoreCatalogs : List (WireScheme × List ShrinkRestoreTrees.RestoreDirection)

def TemplateAdvice.shrink (a : TemplateAdvice) (d : Nat) :
    List (TemplateDirection × List TemplateTerm) :=
  ((a.shrinkCatalogs.find? (fun x => x.1 == d)).map Prod.snd).getD []

def TemplateAdvice.restore (a : TemplateAdvice) (s : WireScheme) :
    List ShrinkRestoreTrees.RestoreDirection :=
  ((a.restoreCatalogs.find? (fun x => x.1 == s)).map Prod.snd).getD []

structure PassChoice where
  histogramCounts : List (List Nat)
  levels : List Nat

structure RoundChoice where
  passes : List PassChoice

-- Finite choices only at the actual issued occurrences. Width checks
-- are performed against the private state. No unused function values
-- or independent copy-specific selector choices multiply the paths.
structure SourceChoices where
  rounds : List RoundChoice
  cutWords : List (List Nat)
  activeWords : List (List Nat)

def occurrenceWords (d : ShrinkRestoreTrees.OccData) : List Nat :=
  [d.scheme.roles,d.copies,d.selectorBits] ++
    PackedUniformCompiler.encWords d.actual ++
    PackedUniformCompiler.encWords d.rounded ++
    PackedUniformCompiler.encWords d.histogram ++
    PackedUniformCompiler.encWords (d.scheme.demand.flatMap fun (u,v) => [u,v]) ++
    PackedUniformCompiler.encWords (d.scheme.supply.flatMap fun (u,v) => [u,v])

-- Degree restoration has one placement rather than two alternatives.
-- Its unique supply energy is recorded in both energy slots. The digit
-- levels are recorded in the per-position declared level array, not
-- twice inside occurrence data.
def takeWords (xs : List Nat) : Option (List Nat × List Nat) := do
  let n ← xs.head?
  let tail := xs.drop 1
  if n > tail.length then none else pure (tail.take n,tail.drop n)

def pairs : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | u::v::rest => (pairs rest).map ((u,v)::·)
  | [_] => none

-- Decode the actual local role descriptor with the fixed advice chosen
-- before public settings. For malformed template descriptors, reject
-- even when the omitted dense table happens to match some other role.
def decodeTemplate (a : TemplateAdvice) (xs : List Nat) :
    Option (ShrinkRestoreTrees.OccData × Nat) := do
  let m ← xs[1]?
  let kind ← xs[2]?
  let degree ← xs[3]?
  let role ← xs[5]?
  let nroles ← xs[6]?
  let copies ← xs[7]?
  let bits ← xs[8]?
  let (actual,tail) ← takeWords (xs.drop 9)
  let (rounded,tail) ← takeWords tail
  let (histogram,tail) ← takeWords tail
  let (dem,tail) ← takeWords tail
  let (sup,tail) ← takeWords tail
  let demand ← pairs dem
  let supply ← pairs sup
  let scheme : WireScheme := ⟨nroles,demand,supply⟩
  if !tail.isEmpty || role ≥ nroles || m == 0 || (kind != 1 && kind != 2) ||
      !((demand++supply).all (fun (u,v) => u < nroles && v < nroles && u != v)) ||
      actual.length != demand.length || rounded.length != demand.length ||
      !((actual.zip rounded).all (fun (b,w) => b ≤ copies*w)) ||
      histogram.sum != copies then none else
  if kind == 1 && scheme != (⟨6,demandEnds,supplyEnds⟩ : WireScheme) then none else
  if kind == 1 && !powTwo degree then none else
  if kind == 2 && (!powTwo degree || degree != nroles || !ShrinkRestoreGraph.portAdviceOK degree supply ||
      !(a.restoreCatalogs.any (fun x => x.1 == scheme))) then none else
  if copies == 0 then
    if bits != 0 || !histogram.isEmpty || actual.sum != 0 || rounded != actual then none
    else pure (⟨scheme,actual,rounded,[],copies,bits,histogram⟩,role)
  else
    let norm := demandNormSq actual
      (if kind == 1 then [1/3,1] else List.replicate actual.length 1)
    if !decide ((copies*m : Nat) ^ 2 ≥ norm ∧ ((copies-1)*m : Nat)^2 < norm) then none else
    let terms ← if kind == 1 then do
      if scheme != (⟨6,demandEnds,supplyEnds⟩ : WireScheme) then none else
      let norm := demandNormSq actual [1/3,1]
      let (dr,ts) ← (a.shrink degree).find? (fun (d,_) =>
        d.rounded.length == 2 && (d.rounded.zip actual).all
          (fun (v,w) => decide (0 ≤ v && (w : Rat)^2 ≤ v^2*norm)))
      if integralRounded m dr.rounded != some rounded || dr.selectorBits != bits then none else
      some ts
    else if kind == 2 then do
      let norm := demandNormSq actual (List.replicate actual.length 1)
      let dr ← (a.restore scheme).find? (fun d =>
        d.rounded.length == actual.length && (d.rounded.zip actual).all
          (fun (v,w) => decide (0 ≤ v && (w : Rat)^2 ≤ v^2*norm)))
      if integralRounded m dr.rounded != some rounded || dr.selectorBits != bits then none else
      some dr.terms
    else none
    if histogram.length != terms.length || terms.length > 2^bits ||
      !terms.all (fun t => ShrinkRestoreTrees.restoreTermOK scheme rounded t) then none else
    pure (⟨scheme,actual,rounded,terms,copies,bits,histogram⟩,role)

def readCompactNode (a : TemplateAdvice) :
    Reader (Node × Option LeafTag) := fun bs => do
  let (tag,bs) ← readNat bs
  if tag == 0 then do
    let (n,tail) ← readNode bs
    if n.op == 0 then none else some ((n,none),tail)
  else if tag == 1 then do
    let (n,tail) ← readNode bs
    if n.op != 0 || n.leaf.kind != 0 then none else some ((n,some .original),tail)
  else if tag == 2 then do
    let (desc,bs) ← readList readNat bs
    let (n,tail) ← readNode bs
    let (d,role) ← decodeTemplate a desc
    if n.op != 0 || n.leaf.kind != 1 || !n.leaf.tables.isEmpty then none else
    let expected := ShrinkRestoreTrees.roleNode d role n.layout
    if {expected with leaf := {expected.leaf with tables:=[]}} != n then none else
    some ((expected,some (.template desc)),tail)
  else none

def parseCompact (a : TemplateAdvice) (bs : List Bool) : Option Key := do
  let (fs,tail) ← readList readField bs
  let (ns,tail) ← readList (readCompactNode a) tail
  let (digit,tail) ← readNat tail
  let key : Key := ⟨fs,ns.map Prod.fst,digit⟩
  let tags := ns.filterMap Prod.snd
  if !tail.isEmpty || !admissible key || compactKey key tags != some bs then none else
  pure key

-- Actual finite compact dictionary. It returns zero for malformed keys;
-- otherwise evaluate the exact mathematical contraction and signed digit.
def compactDictionary (a : TemplateAdvice) : PackedSourceInterface.Dictionary := fun bs =>
  match parseCompact a bs with
  | none => 0
  | some k => PackedSourceInterface.signedDigitCode (contraction k) k.digit

def compactDictionarySign (a : TemplateAdvice) (limit : Nat)
    (p : PublicGraph) (old : Bases) (tags : Provenance)
    (value : ArcCoordinate → Nat) : Option Int := do
  let ks ← populateFinal p old value
  if ks.length != tags.length then none else
  let rows ← (ks.zip tags).mapM fun (row,ts) => do
    if row.length != ts.length then none else
    (row.zip ts).mapM fun (l,t) => do
      let b ← compactKey l.tree t
      if b.length > limit || parseCompact a b != some l.tree then none else
      pure (compactDictionary a b)
  rows.flatten.foldlM PackedSourceInterface.accumulate 1

def restoreReport (m oldDegree degree : Nat) (d : ShrinkRestoreTrees.OccData) :
    PackedPlanOrigin.SubstitutionReport :=
  let ws := (List.range d.scheme.supply.length).map (ShrinkRestoreTrees.edgeWidth d)
  let energy := demandNormSq ws (List.replicate ws.length ((oldDegree : Rat)/degree))
  let chosen := d.terms.zip d.histogram
  let hi := (chosen.filter (fun (t,_) => t.correction == 1)).map Prod.snd
  let lo := (chosen.filter (fun (t,_) => t.correction == 2)).map Prod.snd
  ⟨d.histogram,energy,energy,m*hi.sum,m*lo.sum,
    chosen.flatMap (fun (t,c) => List.replicate c t.exponent),[],ws⟩

-- Exact leaf order follows the same old-tree list and role-list
-- order as the checked dense assembly. No search by equal tables or
-- field values is used.
def templateTag (phase m kind degree occurrence role : Nat)
    (data : ShrinkRestoreTrees.OccData) : LeafTag :=
  .template ([phase,m,kind,degree,occurrence,role] ++ occurrenceWords data)

open ShrinkRestoreGraph PackedPlanOrigin in
def shrinkProvenance (m : Nat) (p : IssuedPass) (g : SlotGraph)
    (input : ShrinkInputs) (r : ShrinkReport) (os : List SelectedOccurrence)
    (ds : List ShrinkRestoreTrees.OccData) (oldTags : Provenance) : Option Provenance :=
  let new := p.nextGraph.graph
  (List.range new.bases).mapM fun b =>
    (laneIndices new.high new.low).mapM fun (h,l) => do
      let pos : NewPosition := ⟨b/g.tags,b%g.tags,h*new.low+l⟩
      let moved := input.movement.filter (fun x => x.destination == pos)
      let older ← moved.mapM fun x =>
        let (oh,ol) := encodeCoordinate g.d g.tags p.oldGraph.low x.source.coord
        tagsAt oldTags x.source.base oh ol p.oldGraph.low
      let rolesFor ← (os.zip ds).zipIdx.mapM fun ((o,d),i) => do
        let rs ← roles r (p.second) o.demand
        let ids := ((roleList rs).zipIdx.filter (fun (x,_) => x == pos)).map Prod.snd
        pure (ids.map (fun role => templateTag p.phase m 1 g.d i role d))
      pure (older.flatten++rolesFor.flatten)

def restoreProvenance (m : Nat) (p : IssuedPass)
    (ds : List ShrinkRestoreTrees.OccData) (oldTags : Provenance) : Option Provenance :=
  let new := p.nextGraph.graph
  let old := p.oldGraph
  (List.range new.bases).mapM fun b =>
    (laneIndices new.high new.low).mapM fun (h,l) => do
      let base := b/old.degree
      let port := b%old.degree
      let tags ← tagsAt oldTags base (h*old.degree+port) l old.low
      let i := (base*(old.high/old.degree)+h)*old.low+l
      let data ← ds[i]?
      pure (tags++[templateTag p.phase m 2 old.degree i port data])

-- Reconstruct public statistics solely from actual private source values.
def actualPassDeclaration (p : IssuedPass)
    (rs : List (Nat × PackedPlanOrigin.SubstitutionReport)) (levels : List Nat)
    (widths : List (List Nat)) : PassDeclaration :=
  let g := p.nextGraph.graph
  ⟨(List.range p.oldGraph.bases).map (fun b =>
     aggregateOwners ((rs.filter (fun z => z.1 == b)).map Prod.snd)),
   (List.range g.bases).map (fun b => ((levels.drop (b*g.high*g.low)).take (g.high*g.low)).sum),
   widths.map (fun row => (List.range g.high).map (fun h => ((row.drop (h*g.low)).take g.low).sum))⟩

open ShrinkRestoreGraph PackedPlanOrigin in
def runPass (m levelBound : Nat) (fixed : BlockAdvice) (a : TemplateAdvice)
    (p : IssuedPass) (old : Bases) (oldTags : Provenance) (choice : PassChoice) : Option PassTrace := do
  let hs := choice.histogramCounts.map canonicalHistogram
  let degree := p.nextGraph.graph.degree
  let g' := p.nextGraph.graph
  if choice.levels.length != g'.bases*g'.high*g'.low || !choice.levels.all (· < levelBound) then none else
  let level := chosenLevel p choice.levels
  if let some g := p.slotGraph then
    let src ← inSlotOrder p.oldGraph g old
    let catalog := a.shrink g.d
    let widths ← slotWidths g src
    let report ← shrinkingDemands g widths
    let os ← selectedOccurrences (p.phase+1) m report a.parameters catalog hs
    let reports := os.map SelectedOccurrence.report
    let input ← checkedShrinkPass p m old a.parameters catalog hs reports
    let data ← os.mapM (ShrinkRestoreTrees.shrinkData m catalog)
    let out ← forcedShrinkTrees (p.phase+1) m g src degree p.oldGraph.low
      a.parameters catalog hs reports p.second (fun _ _ _ => 0) level
    let ws ← graphFieldWidths p.nextGraph.graph out
    let owned := os.map (fun o => (o.owner.pos.base,o.report))
    let actual := actualPassDeclaration p owned choice.levels ws
    if actual != p.declaration then none else
    let tags ← shrinkProvenance m p g input report os data oldTags
    pure ⟨p,old,out,oldTags,tags,data.map occurrenceWords,actual⟩
  else
    let (_,occ) ← checkedRestorePass p old fixed.ports
    if occ.length != hs.length then none else
    let data ← (occ.zip hs).mapM fun ((o,s),h) => do
      if !(a.restoreCatalogs.any (fun x => x.1 == s)) then none else
      ShrinkRestoreTrees.restoreData degree p.oldGraph.degree m fixed.ports a.parameters
        o ⟨a.restore s,h⟩
    let out ← ShrinkRestoreTrees.restoreTreesFixed (p.phase+1) m p.oldGraph old degree
      fixed.ports a.parameters a.restore choice.histogramCounts (fun _ _ _ => 0) level
    let ws ← graphFieldWidths p.nextGraph.graph out
    let owned := (occ.zip data).map (fun ((o,_),d) => (o.base,restoreReport m p.oldGraph.degree degree d))
    let actual := actualPassDeclaration p owned choice.levels ws
    if actual != p.declaration then none else
    let tags ← restoreProvenance m p data oldTags
    pure ⟨p,old,out,oldTags,tags,data.map occurrenceWords,actual⟩

open ShrinkRestoreGraph in
def runRound (levelBound : Nat) (fixed : BlockAdvice) (a : TemplateAdvice) (cutPad : Nat)
    (r : IssuedRound) (old : Bases) (oldTags : Provenance) (choice : RoundChoice)
    (cut : FreshWire → Nat) : Option RoundTrace := do
  if choice.passes.length != r.passes.length then none else
  let repacked ← repackedArrays r.before r.scan r.repack old (fun _=>0) cut cutPad
      (fun _ _ _ => 0)
  let _ ← graphFieldWidths r.repack.graph repacked
  let repackedTags ← repackProvenance r old oldTags
  let (final,finalTags,ps) ← (r.passes.zip choice.passes).foldlM (fun (prior,tags,ps) (p,c) => do
    let t ← runPass r.before.m levelBound fixed a p prior tags c
    pure (t.new,t.newTags,ps++[t])) (repacked,repackedTags,([] : List PassTrace))
  pure ⟨r,old,repacked,ps,final,oldTags,repackedTags,finalTags⟩

def cutValue (ts : List CutTrace) (vs : List (List Nat)) (phase : Nat) : FreshWire → Nat
  | .cut i h l =>
    let j := ((ts.zipIdx.find? (fun (t,_) =>
      t.roundPhase == phase && t.arc == i && t.high == h)).map Prod.snd).getD ts.length
    ((vs[j]?).bind (·[l]?)).getD 0
  | .trunk .. => 0

def activeValue (g : PublicGraph) (vs : List (List Nat)) (p : ArcCoordinate) : Nat :=
  ((vs[p.arc]?).bind (·[p.high*g.low+p.low]?)).getD 0

structure SourceRun where
  traces : List RoundTrace
  wireBits : List (List Bool)
  sign : Int

-- Actual N-round path semantics on a fixed issued mathematical domain.
-- Every full old tree array is forced from the original Block and the
-- finite chosen histogram/level sequence. Wires are generated by the
-- source sender, never supplied as independently successful Plan data.
open ShrinkRestoreGraph in
def runIssued (p : PublicParameters) (fixed : BlockAdvice) (a : TemplateAdvice)
    (s : PublicDomain) (keyLimit : Nat) (original : Bases) (c : SourceChoices) :
    Option SourceRun := do
  if s.rounds.length != p.N || c.rounds.length != s.rounds.length then none else
  let ts ← cutTraces p.recordWidth s.rounds
  if c.cutWords.map List.length != ts.map CutTrace.low then none else
  let cut := cutValue ts c.cutWords
  let (final,finalTags,rs) ← (s.rounds.zip c.rounds).foldlM (fun (prior,tags,rs) (r,ch) => do
    let x ← runRound p.levelBound fixed a p.cutPad r prior tags ch (cut r.phase)
    pure (x.final,x.finalTags,rs++[x])) (original,initialProvenance original,([] : List RoundTrace))
  let actualExponent := (rs.flatMap RoundTrace.passes).map (fun t =>
    (t.actualDeclaration.owners.map OwnerStats.exponent).sum +
    Int.ofNat t.actualDeclaration.levelSums.sum)
  if actualExponent.sum != publicExponent 0 s.rounds then none else
  let first ← s.rounds.head?
  let last ← s.rounds.getLast?
  let g := last.finalGraph
  if c.activeWords.length != g.edges.length ||
      !c.activeWords.all (fun ws => ws.length == g.high*g.low) then none else
  let active := activeValue g c.activeWords
  let arrays := producerArrays p.phase first.before.low original rs
  let wires ← s.directory.wires.mapM (sourceWire p arrays rs active cut)
  let sign ← compactDictionarySign a keyLimit g final finalTags active
  pure ⟨rs,wires,sign⟩

-- Mathematical source execution uses the original typed open intervals
-- and the exact evaluated leaf rows. Initial active words are canonical
-- placeholders: their actual contraction values are summed at the
-- replacement nodes or are later exposed cut/final variables.
open PackedSourceInterface in
noncomputable def initialFromInput {H U Q : Nat} (b : Block H)
    (code : Code) (a : PublicRepack) (wide cap w : Nat)
    (x : Interval (U:=U) b → PackedSourceInterface.Bits Q) : Option Bases :=
  initialArrays b code a wide cap Q w
    (fun f => (inputValue b x (fun _ _ _ => 0) w f).getD 0)

open PackedSourceInterface ShrinkRestoreGraph in
noncomputable def sourceRun {H U Q : Nat} (b : Block H) (code : Code)
    (a : PublicRepack) (p : PublicParameters) (fixed : BlockAdvice)
    (advice : TemplateAdvice) (joint : JointDeclaration) (blockIndex : Nat) (wide leafCap w keyLimit : Nat)
    (x : Interval (U:=U) b → PackedSourceInterface.Bits Q) (c : SourceChoices) :
    Option SourceRun := do
  let s ← issueDomain (U:=U) b Q w p a fixed joint blockIndex
  let original ← initialFromInput b code a wide leafCap w x
  runIssued p fixed advice s keyLimit original c

-- No native execution assumption: this predicate only binds the
-- actual source-generated layout and the true shared wire assignment.
-- The theorem must produce the uniform code/table bank and show the
-- native signed path correspondence and resource bounds.
open PackedSourceInterface ShrinkRestoreGraph in
def sourceOnPlan {H U Q : Nat} (b : Block H) (code : Code)
    (a : PublicRepack) (params : PublicParameters) (fixed : BlockAdvice)
    (advice : TemplateAdvice) (joint : JointDeclaration) (blockIndex : Nat) (wide leafCap w keyLimit : Nat)
    (x : Interval (U:=U) b → PackedSourceInterface.Bits Q)
    (p : Plan (U:=U) b) (path : Paths p params.short)
    (c : SourceChoices) (weight : Int) : Prop :=
  issuedPlan b Q w params a fixed joint blockIndex p ∧
  ∃ t, sourceRun b code a params fixed advice joint blockIndex wide leafCap w keyLimit x c = some t ∧
    t.sign = weight ∧
    ∀ i : Fin (wiresOf p), t.wireBits[i.val]? = some (List.ofFn (path.1 i))

open PackedPlanOrigin in
def commonAffineFixture : Option (Nat × Bool × Bool) := do
  let ra : FullRoundReport := ⟨declaredFixture,[],[]⟩
  let rb : FullRoundReport := {ra with scan := {ra.scan with candidates :=
    (ra.scan.candidates.zipIdx.map (fun (cs,i) =>
      if i == 0 then cs.map (fun c => {c with groupTotalsSquaredSum := 1000}) else cs))}}
  let c ← commonChoice ⟨24,2,1,2,3,1,[[0]]⟩ 1 [ra,rb]
  let localChoice ← issueRepack publicFixture ra.scan
  let forced ← forcedPhase 18 0 512 1000000 publicFixture ra.scan [] c.affine
  pure (c.affine,localChoice.selected != forced.repack.selected,
    (repackedArrays publicFixture ra.scan forced actualFixture (fun _ => 0) (fun _ => 0) 8 (fun _ _ _ => 0)).isSome)
#guard commonAffineFixture == some (1,true,true)

def energyFixture (x y : Rat) : PassDeclaration :=
  ⟨[⟨0,0,x,y,0,0,0⟩],[],[]⟩
#guard !commonSecond [energyFixture 1 3]
#guard commonSecond [energyFixture 1 3, energyFixture 100 2]
#guard !commonSecond [energyFixture 1 3, energyFixture 3 1]
#print axioms commonChoice
#print axioms forcedPhase
#print axioms forcedShrinkTrees
open ShrinkRestoreGraph PackedPlanOrigin ShrinkRestoreTrees in
def forcedSecondPosition : Option (Bool × Nat) := do
  let old := List.replicate shrinkFixture.bases
    (List.replicate (coords shrinkFixture).length (zeroLane 1))
  let ws ← slotWidths shrinkFixture old
  let r ← shrinkingDemands shrinkFixture ws
  let hs := List.replicate r.demands.length (⟨[],[]⟩ : HistogramGuess)
  let os ← selectedOccurrences 0 1 r fixtureAdvice [] hs
  let reports := os.map SelectedOccurrence.report
  let second := commonSecond [energyFixture 1 3,energyFixture 100 2]
  let p ← forcedShrinkPublic shrinkFixture 128 1 second
  let input ← forcedCheckedShrinkInputs 0 1 shrinkFixture old fixtureAdvice [] hs reports 128 8 second
  let ds ← os.mapM (shrinkData 1 [])
  let fs ← fieldsAt shrinkFixture ws
  let lane ← shrinkPosition shrinkFixture r p input os ds fs second
    (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0 0
  pure (second && !placement reports &&
    p.links.any (fun e => e.origin.kind == 0 && e.origin.supply < 4), lane.widths.length)
#guard forcedSecondPosition == some (true,256)

def actualRepackFixture : Option Bases := do
  let r ← issuePhase 18 0 512 1000000 publicFixture declaredFixture []
  repackedArrays publicFixture declaredFixture r actualFixture (fun _ => 0)
    (fun _ => 0) 8 (fun _ _ _ => 0)
#guard actualRepackFixture.isSome

def badReportFixture : Option Bases := do
  let r ← issuePhase 18 0 512 1000000 publicFixture declaredFixture []
  repackedArrays publicFixture declaredFixture r [] (fun _ => 0)
    (fun _ => 0) 8 (fun _ _ _ => 0)
#guard badReportFixture.isNone

-- Actual original Block with a translated loop: source pin fields
-- are retained and the additional identity vertex has both real roots.
open PackedSourceInterface in
def loopBlock : Block 4 :=
  ⟨1,fun _ => 2,1,fun (_,dst) => ⟨0,if dst then 1 else 0⟩,
    fun _ => (1 : BitVec 2),fun _ => []⟩

def loopInitial : Option (PublicGraph × Bases) := do
  let g ← initialGraph loopBlock 2 2 2
  let ls ← (List.range g.bases).mapM fun v =>
    (laneIndices g.high g.low).mapM fun (h,l) =>
      originalRegularLane loopBlock [] g 16 100 2 2 v h l (fun _=>0)
  pure (g,ls)
#guard (loopInitial.map (fun (g,_) => (g.bases,g.degree,g.high,g.low))) == some (2,2,2,1)
#guard (loopInitial.bind (fun (g,ls) => graphFieldWidths g ls)).isSome
#guard (loopInitial.bind (fun (g,ls) => populateFinal g ls (fun _=>99))).isNone
#guard (loopInitial.bind (fun (g,ls) => populateFinal g ls (fun _=>0))).isSome

def wrongPrivate : Option Bases := do
  let r ← issuePhase 18 0 512 1000000 testPublic testReport []
  repackedArrays testPublic testReport r actualFixture (fun _ => 0)
    (fun _=>0) 8 (fun _ _ _ => 0)
#guard (issuePhase 18 0 512 1000000 testPublic testReport []).isSome
#guard wrongPrivate.isNone
#guard (canonicalHistogram [2,0,1]).selector == [0,0,2]

def emptyAdvice : TemplateAdvice := ⟨fixtureAdvice,[],[]⟩
def demoAdvice : TemplateAdvice :=
  ⟨fixtureAdvice,[(1,[(⟨[1,1],0,[termChoice validTerm]⟩,[validTerm])])],[]⟩
def demoOccurrence : ShrinkRestoreTrees.OccData :=
  ⟨⟨6,demandEnds,supplyEnds⟩,[1,1],[1,1],[validTerm],2,0,[2]⟩
def compactRoleFixture : Option (Key × List Bool) := do
  let d := demoOccurrence
  let widths := (ShrinkRestoreTrees.dpins d 2 ++ ShrinkRestoreTrees.spins d 2).map Prod.snd
  let fs := widths.map (fun w => (⟨0,w,w,0⟩ : Field))
  let layout := fs.zipIdx |>.map (fun (f,i) => (⟨i,0,f.width⟩ : Slice))
  let k : Key := ⟨fs,[ShrinkRestoreTrees.roleNode d 2 layout],0⟩
  let b ← compactKey k [templateTag 0 1 1 1 0 2 d]
  pure (k,b)
#guard (compactRoleFixture.bind (fun (k,b) =>
    (parseCompact demoAdvice b).map (· == k))) == some true
#guard (compactRoleFixture.bind (fun (_,b) => parseCompact demoAdvice (b++[false]))).isNone
#guard (compactRoleFixture.bind (fun (_,b) => parseCompact emptyAdvice b)).isNone
#guard (compactDictionary emptyAdvice [false]).val == 0

-- Reject malformed restore role descriptors even when no template copy
-- is needed; a zero demand does not waive source-scheme membership.
def malformedRestore : ShrinkRestoreTrees.OccData :=
  ⟨⟨1,[],[]⟩,[],[],[],0,0,[]⟩
def malformedDescriptor := [0,1,2,0,0,0] ++ occurrenceWords malformedRestore
#guard (decodeTemplate emptyAdvice malformedDescriptor).isNone
def malformedCompact : Option (List Bool) :=
  compactKey ⟨[],[ShrinkRestoreTrees.roleNode malformedRestore 0 []],0⟩ [.template malformedDescriptor]
#guard (malformedCompact.map (fun b => (compactDictionary emptyAdvice b).val)) == some 0
def zeroRestoreData : ShrinkRestoreTrees.OccData :=
  ⟨⟨2,[],ShrinkRestoreGraph.properAdvice⟩,[],[],[],0,0,[]⟩
def zeroRestoreAdvice : TemplateAdvice := ⟨fixtureAdvice,[],[(zeroRestoreData.scheme,[])]⟩
#guard (decodeTemplate zeroRestoreAdvice ([0,1,2,0,0,0] ++ occurrenceWords zeroRestoreData)).isNone
#guard (decodeTemplate zeroRestoreAdvice ([0,1,2,3,0,0] ++ occurrenceWords zeroRestoreData)).isNone
#guard (decodeTemplate zeroRestoreAdvice ([0,1,2,2,0,2] ++ occurrenceWords zeroRestoreData)).isNone
#guard (decodeTemplate emptyAdvice ([0,1,2,2,0,0] ++ occurrenceWords zeroRestoreData)).isNone
#guard (decodeTemplate zeroRestoreAdvice ([0,1,2,2,0,0] ++ occurrenceWords zeroRestoreData)).isSome

open ShrinkRestoreGraph in
def minimalRestoreTraceWith (badReport badLevel : Bool) : Option PassTrace := do
  let g ← ShrinkRestoreGraph.finish 2 2 1 2
    (properLinks.map fun e => {e with highShift := e.highShift%2,lowShift:=0})
  let oldLane := ShrinkRestoreTrees.zeroLane 2
  let oldLane := {oldLane with tree := {oldLane.tree with
    nodes := oldLane.tree.nodes.map (fun n => {n with leaf := {n.leaf with kind:=0}})}}
  let old := List.replicate 2 (List.replicate 2 oldLane)
  let (next,tasks) ← issuedRestoreTasks 32 0 1000000000 10000 128 g properAdvice
  let (_,occ) ← restoreOrigin 1 g
    (List.replicate g.edges.length (List.replicate 2 0)) properAdvice
  let ds ← occ.mapM (fun (o,_) =>
    ShrinkRestoreTrees.restoreData 128 2 1 properAdvice fixtureAdvice o ⟨[],⟨[],[]⟩⟩)
  let rs := (occ.zip ds).map (fun ((o,_),d) => (o.base,restoreReport 1 2 128 d))
  let advice : TemplateAdvice := ⟨fixtureAdvice,[],occ.map (fun (_,s) => (s,[]))⟩
  let p : IssuedPass := ⟨0,2,g,next,tasks,none,⟨[],[],[]⟩,false⟩
  let levels := List.replicate 4 0
  let d := actualPassDeclaration p rs levels (List.replicate next.graph.slots.length [0])
  let report := if badReport then {d with owners:=d.owners.map (fun o => {o with copies:=o.copies+1})} else d
  let issued := {p with declaration:=report}
  let _ ← passTasks 32 issued
  runPass 1 1 ⟨[],128,properAdvice⟩ advice issued old (initialProvenance old)
    ⟨List.replicate occ.length [],if badLevel then [1,0,0,0] else levels⟩

def minimalRestoreTrace := minimalRestoreTraceWith false false
#guard (minimalRestoreTraceWith false true).isNone
#guard (minimalRestoreTraceWith true false).isNone

-- Check full restoration and its compact codec together, so the
-- expensive four-position dense expansion is performed only once.
def minimalRestoreCompact : Option (Nat × Nat × Nat × Bool) := do
  let p ← minimalRestoreTrace
  let lane ← p.new[0]? >>= (·[0]?)
  let tags ← p.newTags[0]? >>= (·[0]?)
  let b ← compactKey lane.tree tags
  let ws ← graphFieldWidths p.pass.oldGraph p.old
  let (_,occ) ← ShrinkRestoreGraph.restoreOrigin 1 p.pass.oldGraph ws ShrinkRestoreGraph.properAdvice
  let advice : TemplateAdvice := ⟨fixtureAdvice,[],occ.map (fun (_,s) => (s,[]))⟩
  pure (p.new.length,p.new[0]!.length,tags.length,parseCompact advice b == some lane.tree)
/-- info: some (4, 1, 2, true) -/
#guard_msgs in
#eval minimalRestoreCompact
#print axioms initialGraph
#print axioms originalRegularLane
#print axioms issueDomain
#print axioms issueJoint
#print axioms issuedPlan
#print axioms sourceWire
#print axioms runPass
#print axioms sourceRun
#print axioms sourceOnPlan
#print axioms compactDictionary
#print axioms compactDictionarySign
#print axioms repackedArrays
#print axioms issueRounds
#print axioms initialState
#print axioms passTasks
#print axioms checkedShrinkPass
#print axioms planLayout
#print axioms intermediateSpec
#print axioms cutTraces
#print axioms fullDirectory
#print axioms populateFinal
#print axioms finalSourceSign
#print axioms decodeTemplate
#print axioms actualPassDeclaration
#print axioms publicExponent
end SourceIssuedRoundDomain
