import Personal.MultiRoundSourcePlan
import Personal.PackedUniformCompiler
import Personal.RepackTaskDomain

/- Le Blanc, CC BY 4.0, §A.5 Repacking and Reports and tasks.
Partial public topology and ordered records.
Consulted OpenAI/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2
Apache-2.0: SlotGraph.lean (83249abceb571b7792fe0f9d1fcd84db95add586),
CompressorBlockProgram.lean (548a4c271843d9e02612ddcab641d3a56569f93f),
RoutingISAEvaluator.lean (5e40b28f94a600dfde64f3e065837cb38acdb8f9).
Independent numbered end slots, staged descriptor passes, public routing
before owned evaluation. No imported/adapted proofs or theorem credit. -/
namespace PhasePlanComposition
open MultiRoundSourcePlan PackedPhaseCompiler PackedSourceInterface PackedKeyDictionaryDefinitions
set_option autoImplicit false
deriving instance Inhabited for GroupDescriptor

def groupBase (d : DeclaredScan) (R : Nat) (g : GroupDescriptor) : Nat :=
  let ns := d.bases.map (fun b => R/b.groupSize)
  (ns.take g.oldBase).sum + g.newCoset % ns[g.oldBase]!
def groupHigh (d : DeclaredScan) (R : Nat) (g : GroupDescriptor) : Nat :=
  g.newCoset / (R/d.bases[g.oldBase]!.groupSize)
def groupCount (d : DeclaredScan) (R : Nat) : Nat :=
  (d.bases.map (fun b => R/b.groupSize)).sum

structure Branch where
  arc : Nat
  source : Nat
  destination : Nat
  highXor : Nat
  lowXor : Nat
  deriving DecidableEq, Repr, Inhabited

def branchOf (d : DeclaredScan) (a : PublicRepack) (r : IssuedRepack)
    (c : Crossing) : Branch :=
  let s := r.groups[c.sourceGroup]!
  let t := r.groups[c.destinationGroup]!
  ⟨c.arc,groupBase d a.R s,groupBase d a.R t,
    groupHigh d a.R s ^^^ groupHigh d a.R t,c.displacement⟩
def activeBranches (d : DeclaredScan) (a : PublicRepack) (r : IssuedRepack) : List Branch :=
  (((crossings a r).filter (! ·.cut)).map (branchOf d a r)).eraseDups
def branchAtHigh (d : DeclaredScan) (a : PublicRepack) (r : IssuedRepack)
    (b : Branch) (h : Nat) : List Crossing :=
  (crossings a r).filter fun c => !c.cut && branchOf d a r c == b &&
    groupHigh d a.R r.groups[c.sourceGroup]! == h
def branchUniform (d : DeclaredScan) (a : PublicRepack) (r : IssuedRepack) : Bool :=
  (activeBranches d a r).all fun b =>
    (List.range (a.high/a.R)).all fun h => !(branchAtHigh d a r b h).isEmpty

structure EdgeData where
  source : Nat
  destination : Nat
  highXor : Nat
  lowXor : Nat
  branches : List Nat
  deriving DecidableEq, Repr, Inhabited

structure TrunkAddress where
  base : Nat
  arc : Nat
  outgoing : Bool
  suffix : Nat
  deriving DecidableEq, Repr, Inhabited

def trunkBranchIds (bs : List Branch) (base arc : Nat) (out : Bool) : List Nat :=
  bs.zipIdx |>.filterMap fun (b,i) =>
    if b.arc == arc && (if out then b.source else b.destination) == base then some i else none
def trunkAddresses (n : Nat) (a : PublicRepack) (bs : List Branch) : List TrunkAddress :=
  (List.range n).flatMap fun v =>
    (List.range a.arcs.length).flatMap fun e =>
      [true,false].flatMap fun o =>
        (List.range ((trunkBranchIds bs v e o).length-1)).map fun k => ⟨v,e,o,k⟩
def auxId (n : Nat) (as : List TrunkAddress) (t : TrunkAddress) : Nat :=
  n + ((as.zipIdx.find? (fun (x,_) => x == t)).map Prod.snd).getD as.length
def branchEnd (n : Nat) (as : List TrunkAddress) (bs : List Branch)
    (i : Nat) (out : Bool) : Nat :=
  let b := bs[i]!
  let v := if out then b.source else b.destination
  let is := trunkBranchIds bs v b.arc out
  let k := ((is.zipIdx.find? (fun (j,_) => j == i)).map Prod.snd).getD is.length
  if is.length ≤ 1 then v else auxId n as ⟨v,b.arc,out,min k (is.length-2)⟩
def branchEdges (n : Nat) (as : List TrunkAddress) (bs : List Branch) : List EdgeData :=
  bs.zipIdx |>.map fun (b,i) =>
    ⟨branchEnd n as bs i true,branchEnd n as bs i false,b.highXor,b.lowXor,[i]⟩
def suffixEdges (n : Nat) (as : List TrunkAddress) (bs : List Branch) : List EdgeData :=
  as.map fun t =>
    let current := auxId n as t
    let prior := if t.suffix == 0 then t.base else
      auxId n as { t with suffix := t.suffix-1 }
    ⟨if t.outgoing then prior else current,
      if t.outgoing then current else prior,0,0,
      (trunkBranchIds bs t.base t.arc t.outgoing).drop t.suffix⟩
def coreGraph (a : PublicRepack) (d : DeclaredScan) (r : IssuedRepack) :
    Nat × List EdgeData :=
  let bs := activeBranches d a r
  let n := groupCount d a.R
  let as := trunkAddresses n a bs
  (n+as.length,suffixEdges n as bs ++ branchEdges n as bs)
def reverseEmpty (e : EdgeData) : EdgeData :=
  ⟨e.destination,e.source,e.highXor,e.lowXor,[]⟩
def outDegree (es : List EdgeData) (v : Nat) : Nat :=
  (es.filter (fun e => e.source == v)).length
def inDegree (es : List EdgeData) (v : Nat) : Nat :=
  (es.filter (fun e => e.destination == v)).length
def triangles (d n : Nat) (es : List EdgeData) : Nat × List EdgeData :=
  let owners := (List.range n).flatMap fun v => List.replicate (d-outDegree es v) v
  (n+2*owners.length,owners.zipIdx |>.flatMap fun (v,i) =>
    let p := n+2*i
    let q := p+1
    [⟨v,p,0,0,[]⟩,⟨p,q,0,0,[]⟩,⟨q,v,0,0,[]⟩] ++
      (List.replicate (d-1) [⟨p,q,0,0,[]⟩,⟨q,p,0,0,[]⟩]).flatten)
def numbered (es : List EdgeData) : List SourceSlot :=
  es.zipIdx |>.map fun (e,i) =>
    let before := es.take i
    ⟨e.source,e.destination,outDegree before e.source,inDegree before e.destination,
     e.highXor,e.lowXor,if e.branches.isEmpty then none else some i⟩
structure PublicGraph where
  bases : Nat
  high : Nat
  low : Nat
  degree : Nat
  edges : List EdgeData
  slots : List SourceSlot
  deriving Repr

def graphFromRepack (a : PublicRepack) (d : DeclaredScan) (r : IssuedRepack)
    (reverses : List Nat) : Option PublicGraph := do
  if !branchUniform d a r then none else
  let (n,core) := coreGraph a d r
  if !reverses.Nodup then none else
  let rev ← reverses.mapM fun i => (core[i]?).map reverseEmpty
  let es := core++rev
  if !(List.range n).all (fun v => outDegree es v == inDegree es v &&
      outDegree es v ≤ a.d) then none else
  let (n',pad) := triangles a.d n es
  let edges := es ++ pad
  let slots := numbered edges
  if !slots.all (fun s => s.source < n' && s.destination < n' &&
      s.source != s.destination && s.highDisplacement < a.high/a.R &&
      s.lowDisplacement < a.low && s.sourceSlot < a.d && s.destinationSlot < a.d)
    || !(List.range n').all (fun v => (List.range a.d).all fun i =>
      (slots.filter (fun s => s.source == v && s.sourceSlot == i)).length == 1 &&
      (slots.filter (fun s => s.destination == v && s.destinationSlot == i)).length == 1)
    then none else
  pure ⟨n',a.high/a.R,a.low,a.d,edges,slots⟩
def graphArcs (g : PublicGraph) : List Arc :=
  g.slots.map fun s => ⟨s.source,s.destination,s.sourceSlot,s.destinationSlot,
    s.highDisplacement,s.lowDisplacement⟩

structure IssuedPhase where
  repack : IssuedRepack
  graph : PublicGraph
  moves : List MoveWire
  headers : List RepackTaskDomain.IssuedRepackTask
  deriving Repr

def issuePhase (short phase recordWidth cap : Nat) (a : PublicRepack)
    (d : DeclaredScan) (reverses : List Nat) : Option IssuedPhase := do
  let r ← issueRepack a d
  let graph ← graphFromRepack a d r reverses
  let headers ← (List.range a.baseCount).mapM (fun base => RepackTaskDomain.issue a d short phase recordWidth base cap)
  pure ⟨r,graph,repackMoveWires phase recordWidth a d r,headers⟩
def sourceCoset (a : PublicRepack) (old : Bases) (w : MoveWire) : Option (List Lane) :=
  (List.range a.low).mapM fun l =>
    old[w.source.base]? >>= (·[w.source.high*a.low+l]?)
def senderArrays (a : PublicRepack) (old : Bases) (r : IssuedPhase)
    (recordWidth : Nat) : Option (List (List Bool)) :=
  r.moves.mapM fun w => do
    let ks ← sourceCoset a old w
    RepackTaskDomain.cosetRecord recordWidth ks
def receivedTrees (a : PublicRepack) (old : Bases) (issued : IssuedPhase)
    (base high lane : Nat) : Option (List Key) :=
  (issued.moves.filter fun w => w.destination.base == base &&
      w.destination.high == high).mapM fun w => do
    let ks ← sourceCoset a old w
    (ks[lane ^^^ w.displacement]?).map Lane.tree
def gatheredGroups (a : PublicRepack) (d : DeclaredScan) (old : Bases)
    (issued : IssuedPhase) : Option (List (List Key)) :=
  (List.range (groupCount d a.R)).mapM fun v =>
    (laneIndices (a.high/a.R) a.low).mapM fun (h,l) => do
      let ks ← receivedTrees a old issued v h l
      if ks.isEmpty then none else joinTrees ks 0
def paidTaskArgs (a : PublicRepack) (old : Bases) (issued : IssuedPhase)
    (t : RepackTaskDomain.IssuedRepackTask) : Option (List (List Bool)) := do
  let row ← old[t.base]?
  let incoming ← (List.range a.high).mapM fun i =>
    RepackTaskDomain.cosetRecord t.recordWidth ((row.drop (i*a.low)).take a.low)
  let outgoing ← (issued.moves.filter (fun w => w.source.base == t.base)).mapM fun w => do
    let lanes ← sourceCoset a old w
    RepackTaskDomain.cosetRecord t.recordWidth lanes
  pure (incoming++outgoing)

def checkTasks (a : PublicRepack) (d : DeclaredScan) (old : Bases)
    (issued : IssuedPhase) : Bool :=
  issued.headers.all fun t =>
    match paidTaskArgs a old issued t with
    | none => false
    | some args => RepackTaskDomain.accepts a d t args

def privateRepack (a : PublicRepack) (d : DeclaredScan) (old : Bases)
    (issued : IssuedPhase) (width : Nat) (paid : List (List Bool))
    (gathered : List (List Key)) : Prop :=
  privateScan a d old ∧ checkTasks a d old issued = true ∧
  senderArrays a old issued width = some paid ∧
  gatheredGroups a d old issued = some gathered

-- Generic transport kernel for root exposures already assigned to graph
-- incidences by a source constructor. The kernel itself does not establish
-- that assignment; the original-source relation below generates it from
-- Block pins and source-coordinate OriginalField identities.
structure SlotBinding where
  lane : Lane
  outgoing : List (List Nat)
  incoming : List (List Nat)
  deriving DecidableEq, Repr, Inhabited

def activeIds (lane : Lane) : List Nat :=
  ((lane.tree.nodes.getLast!).layout.map Slice.field).eraseDups.filter fun i =>
    lane.tree.fields[i]!.role == 0

-- Whole-field contract: every exposed bit occurs exactly once, including
-- interleaved and permuted one-bit slices of the original bundle.
def wholeExposure (lane : Lane) (id : Nat) : Bool :=
  match lane.tree.fields[id]? with
  | none => false
  | some f =>
    let offsets := ((lane.tree.nodes.getLast!).layout.filter (fun s => s.field == id)).flatMap
      (fun s => (List.range s.width).map (fun j => s.start+j))
    offsets.Nodup && offsets.length == f.width && offsets.all (· < f.width)

def orderedIds (lane : Lane) (ids : List Nat) : Bool :=
  ids == (activeIds lane).filter (ids.contains ·)

def kernelBindingOK (degree : Nat) (s : SlotBinding) : Bool :=
  let ids := (s.outgoing++s.incoming).flatten
  admissible s.lane.tree &&
  s.outgoing.length == degree && s.incoming.length == degree &&
  ids.Nodup && ids.length == (activeIds s.lane).length &&
  ids.all (fun i => (activeIds s.lane).contains i && wholeExposure s.lane i) &&
  (s.outgoing++s.incoming).all (orderedIds s.lane) &&
  s.lane.widths == (activeIds s.lane).map (fun i => s.lane.tree.fields[i]!.width)

def slotWords (s : SlotBinding) (out : Bool) (slot : Nat) : Option (List (Nat × Nat)) := do
  if !kernelBindingOK s.outgoing.length s then none else
  let ids ← (if out then s.outgoing else s.incoming)[slot]?
  ids.mapM fun id => do
    let f ← s.lane.tree.fields[id]?
    pure (f.width,f.value)

-- Restricted initial-source constructor: loop-free original graph already
-- regular, no auxiliary vertices needed. Canonical slot number is rank
-- among original arcs of the same direction at that base. No supplied
-- permutation, original field IDs are pin indices, never classified by
-- mere equality of field values.
def originalNumbered (os : List OriginalArc) : List Arc :=
  os.zipIdx |>.map fun (e,i) =>
    let prior := os.take i
    ⟨e.srcBase,e.dstBase,
      (prior.filter (fun t => t.srcBase == e.srcBase)).length,
      (prior.filter (fun t => t.dstBase == e.dstBase)).length,
      e.highXor,e.lowXor⟩

def originalPortIds (os : List OriginalArc) (v h l : Nat)
    (bundle : OriginalBundle) (out : Bool) (slot : Nat) : Option (List Nat) := do
  let edges := os.filter fun e => (if out then e.srcBase else e.dstBase) == v
  let e ← edges[slot]?
  let pin := if out then e.srcPin else e.dstPin
  let field ← bundle.fields[pin]?
  let expected := if out then OriginalField.active e.edge h l 0 else
    OriginalField.active e.edge (h ^^^ e.highXor) (l ^^^ e.lowXor) e.withinXor
  if field == expected then pure [pin] else none

def originalBindingAt {H : Nat} (b : Block H) (code : Code)
    (wide cap Q w degree : Nat) (v : Fin (baseSize b)) (h l : Nat)
    (value : OriginalField → Nat) : Option SlotBinding := do
  let bundle ← originalBundleAt b code wide cap Q w v h l value
  let os := originalArcs b Q w
  let outgoing ← (List.range degree).mapM (originalPortIds os v.val h l bundle true)
  let incoming ← (List.range degree).mapM (originalPortIds os v.val h l bundle false)
  let lane : Lane := ⟨(bundle.tree.fields.filter (fun f => f.role == 0)).map Field.width,bundle.tree⟩
  let s : SlotBinding := ⟨lane,outgoing,incoming⟩
  if kernelBindingOK degree s then pure s else none

def originalBindings {H : Nat} (b : Block H) (code : Code)
    (wide cap Q w : Nat) (a : PublicRepack)
    (value : OriginalField → Nat) : Option (List (List SlotBinding)) := do
  if Q == 0 || w == 0 || Q%w != 0 || a.high*Q != H ||
      a.low != Q/w || a.baseCount != baseSize b ||
      a.arcs != originalNumbered (originalArcs b Q w) || !publicGraphOK a
    then none else
  (List.finRange (baseSize b)).mapM fun v =>
    (laneIndices a.high a.low).mapM fun (h,l) =>
      originalBindingAt b code wide cap Q w a.d v h l value

-- Source-facing check is equality with generated identities, rather
-- than a partition check. This also checks the complete key tree.
def sourceBindingOK {H : Nat} (b : Block H) (code : Code)
    (wide cap Q w degree : Nat) (v : Fin (baseSize b)) (h l : Nat)
    (value : OriginalField → Nat) (s : SlotBinding) : Bool :=
  originalBindingAt b code wide cap Q w degree v h l value == some s

def oldSlotAt (a : PublicRepack) (ss : List (List SlotBinding))
    (v h l : Nat) : Option SlotBinding :=
  ss[v]? >>= (·[h*a.low+l]?)

def kernelIncidenceCheck (a : PublicRepack) (ss : List (List SlotBinding)) (old : Bases) : Prop :=
  ss.map (List.map SlotBinding.lane) = old ∧
  ss.length = a.baseCount ∧
  (∀ row ∈ ss, row.length = a.high*a.low ∧ ∀ s ∈ row, kernelBindingOK a.d s = true) ∧
  ∀ e ∈ a.arcs, ∀ h < a.high, ∀ l < a.low,
    ∃ s t, oldSlotAt a ss e.source h l = some s ∧
      oldSlotAt a ss e.destination (h ^^^ e.highShift) (l ^^^ e.lowShift) = some t ∧
      slotWords s true e.outSlot = slotWords t false e.inSlot

-- Source-ordered branch contents, including all individual intersection
-- slices. Receiver uses this same sequence, not its own independent sort.
def branchWords (a : PublicRepack) (d : DeclaredScan) (r : IssuedRepack)
    (ss : List (List SlotBinding)) (b : Branch) (h l : Nat) :
    Option (List (Nat × Nat)) := do
  let chunks ← (branchAtHigh d a r b h).mapM fun c => do
    let e ← a.arcs[c.arc]?
    let g ← r.groups[c.sourceGroup]?
    let (_,dx) ← g.oldHighParts[c.sourcePart]?
    let s ← oldSlotAt a ss e.source c.oldHigh (l ^^^ dx)
    slotWords s true e.outSlot
  pure chunks.flatten

def branchBits (a : PublicRepack) (d : DeclaredScan) (r : IssuedRepack)
    (ss : List (List SlotBinding)) (b : Branch) (h l : Nat) : Option (List Bool) :=
  (branchWords a d r ss b h l).map (fun ws => ws.flatMap (fun (w,x) => toBits w x))

-- Per cut field at each old lane, preserve source order and independently
-- zero-pad each field. A concatenated slot is not itself a cut field.
def cutWords (pad : Nat) (ws : List (Nat × Nat)) : Option (List Bool) :=
  (ws.mapM (fun (w,x) => cutLane pad (toBits w x))).map List.flatten

def cutArray (a : PublicRepack) (ss : List (List SlotBinding))
    (arc oldHigh pad : Nat) : Option (List Bool) := do
  let e ← a.arcs[arc]?
  let lanes ← (List.range a.low).mapM fun l => do
    let s ← oldSlotAt a ss e.source oldHigh l
    let ws ← slotWords s true e.outSlot
    cutWords pad ws
  pure lanes.flatten

-- Branch contents at an incoming suffix are read through the same
-- source translation. Empty reverse and triangle arcs have zero width.
def repackEdgeWords (a : PublicRepack) (d : DeclaredScan) (r : IssuedPhase)
    (ss : List (List SlotBinding)) (edge high low : Nat) :
    Option (List (Nat × Nat)) := do
  let e ← r.graph.edges[edge]?
  let bs := activeBranches d a r.repack
  let as := trunkAddresses (groupCount d a.R) a bs
  let incoming := match as[edge]? with
    | some t => !t.outgoing
    | none => false
  let pieces ← e.branches.mapM fun i => do
    let b ← bs[i]?
    branchWords a d r.repack ss b
      (if incoming then high ^^^ b.highXor else high)
      (if incoming then low ^^^ b.lowXor else low)
  pure pieces.flatten

-- High bits are consumed in the source's fixed order: color bits, slot,
-- tag; untouched high and low form the remaining coordinate.
def decodeShift (d tags low h l : Nat) : Coordinate :=
  let c := 2^(2*d+1)
  ⟨h%c,(h/c)%d,(h/(c*d))%tags,(h/(c*d*tags))*low+l⟩

def encodeCoordinate (d tags low : Nat) (c : Coordinate) : Nat × Nat :=
  (c.colors+2^(2*d+1)*(c.slot+d*(c.tag+tags*(c.remaining/low))),
   c.remaining%low)

def shrinkGraph (p : PublicGraph) (tags : Nat) : Option SlotGraph := do
  let block := 2^(2*p.degree+1)*p.degree*tags
  if block == 0 || p.high%block != 0 then none else
  let g : SlotGraph := ⟨p.bases,p.degree,tags,(p.high/block)*p.low,
    p.slots.map fun e =>
      ⟨e.source,e.destination,e.sourceSlot,e.destinationSlot,
       decodeShift p.degree tags p.low e.highDisplacement e.lowDisplacement⟩⟩
  if slotGood g then pure g else none

def repackWidths (a : PublicRepack) (d : DeclaredScan) (s : IssuedPhase)
    (ss : List (List SlotBinding)) (tags : Nat) : Option (SlotGraph × List (List Nat)) := do
  let g ← shrinkGraph s.graph tags
  let cols ← (List.range s.graph.edges.length).mapM fun i =>
    (coords g).mapM fun c => do
      let (h,l) := encodeCoordinate g.d g.tags s.graph.low c
      let ws ← repackEdgeWords a d s ss i h l
      pure (ws.map Prod.fst).sum
  pure (g,cols)

example : encodeCoordinate 2 4 8 (decodeShift 2 4 8 37 5) = (37,5) := by decide
#print axioms repackWidths

-- Concrete selection for the shrink stage, as a function of the *old*
-- source width array, with same report list controlling placement.
structure ShrinkSelection where
  occurrences : List SelectedOccurrence
  fields : List SupplyField
  second : Bool
  deriving Repr

def shrinkSelection (phase m : Nat) (g : SlotGraph) (widths : List (List Nat))
    (a : FixedAdvice) (catalog : List (TemplateDirection × List TemplateTerm))
    (hist : List HistogramGuess) (ann : List PackedPlanOrigin.SubstitutionReport) (p0 p' : Rat) :
    Option ShrinkSelection := do
  let r ← shrinkingDemands g widths
  let occ ← selectedOccurrences phase m r a catalog hist
  let fs ← retainedSupply phase m r a catalog hist ann p0 p'
  pure ⟨occ,fs,PackedPlanOrigin.placement ann⟩

-- Actual source graph and width arrays are now chained into the
-- first shrinking selection; no separately supplied old width list.
def shrinkAfterRepack (phase : Nat) (a : PublicRepack) (d : DeclaredScan)
    (s : IssuedPhase) (ss : List (List SlotBinding)) (tags : Nat)
    (advice : FixedAdvice) (catalog : List (TemplateDirection × List TemplateTerm))
    (hist : List HistogramGuess) (ann : List PackedPlanOrigin.SubstitutionReport)
    (p0 p' : Rat) : Option ShrinkSelection := do
  let (g,ws) ← repackWidths a d s ss tags
  shrinkSelection phase a.m g ws advice catalog hist ann p0 p'

#print axioms shrinkAfterRepack

-- Intermediate state with graph already issued. Contracted values are
-- separate in the old key fields; this is a checked transport stage, not
-- a claimed full new contraction state (auxiliary tables not assembled).
structure RepackTransport where
  graph : SlotGraph
  widths : List (List Nat)
  groups : List (List Key)
  copies : List (List Bool)
  cuts : List (List Bool)

def cutArrays (a : PublicRepack) (r : IssuedPhase)
    (ss : List (List SlotBinding)) (padding : Nat) : Option (List (List Bool)) :=
  ((cutCosets a r.repack).map (fun (e,h,_,_,_) => (e,h))).eraseDups.mapM
    fun (e,h) => cutArray a ss e h padding

def transportKernel (short phase width cutPad cap tags : Nat)
    (a : PublicRepack) (d : DeclaredScan) (reverses : List Nat)
    (old : Bases) (ss : List (List SlotBinding)) (out : RepackTransport) : Prop :=
  ∃ issued, issuePhase short phase width cap a d reverses = some issued ∧
    kernelIncidenceCheck a ss old ∧
    privateRepack a d old issued width out.copies out.groups ∧
    repackWidths a d issued ss tags = some (out.graph,out.widths) ∧
    cutArrays a issued ss cutPad = some out.cuts

-- Source-linked restricted first transport. Unlike transportKernel,
-- this cannot be instantiated by inventing root assignments or relabeling
-- both endpoints: the full old key/field/address arrays are regenerated.
-- No claim is made about arbitrary already repacked/shrunk graphs.
def transportPhase {H : Nat} (b : Block H) (code : Code)
    (wide tableCap Q w short phase width cutPad cap tags : Nat)
    (a : PublicRepack) (d : DeclaredScan) (reverses : List Nat)
    (value : OriginalField → Nat) (out : RepackTransport) : Prop :=
  ∃ ss, originalBindings b code wide tableCap Q w a value = some ss ∧
    transportKernel short phase width cutPad cap tags a d reverses
      (ss.map (List.map SlotBinding.lane)) ss out

#print axioms sourceBindingOK
#print axioms originalBindingAt
#print axioms originalBindings
#print axioms transportPhase

-- Exact chaining of the repack transport into initial shrink selection.
-- The missing composition of auxiliary and substitution trees is not
-- replaced here by arbitrary provided trees.
def checkedFirstShrink (phase m : Nat) (s : RepackTransport)
    (a : FixedAdvice) (catalog : List (TemplateDirection × List TemplateTerm))
    (hist : List HistogramGuess) (ann : List PackedPlanOrigin.SubstitutionReport)
    (p0 p' : Rat) : Option ShrinkSelection :=
  shrinkSelection phase m s.graph s.widths a catalog hist ann p0 p'

#print axioms transportKernel
#print axioms checkedFirstShrink

-- Exact local assembly of already generated children with common
-- subdivision ties and local sum IDs.  It does not yet compute all the
-- child/tag/field IDs from occurrence geometry.
def attachTree (children : List Key) (newFields : List Field) (layout : List Slice)
    (ties : List Tie) (sums : List Nat) (level : Nat) : Option Key := do
  let joined ← joinTrees children 0
  let fs := joined.fields ++ newFields
  let root := attachLocal children.length 0 layout ties sums [] 0
  let out : Key := ⟨fs,joined.nodes.dropLast ++ [root],level⟩
  if admissible out then pure out else none

example : (cutMessage 3 [[false,true],[true]]).isSome = true := by decide
#print axioms kernelIncidenceCheck
#print axioms branchWords
#print axioms cutArray
#print axioms shrinkSelection
#print axioms attachTree

example : (triangles 2 1 []).1 = 5 := by decide
example : (numbered (triangles 2 1 []).2).length = 10 := by decide
example : groupCount testReport 2 = 2 := by decide

def fixtureIssued := issuePhase 16 0 256 100000 testPublic testReport []
#guard fixtureIssued.isSome
#guard (fixtureIssued.map (fun r => r.graph.bases)) == some 2
#guard (fixtureIssued.map (fun r => r.graph.slots.length)) == some 2
#guard (fixtureIssued.map (fun r => r.moves.length)) == some 4
#guard (fixtureIssued.map (checkTasks testPublic testReport (List.replicate 2 (List.replicate 2 RepackTaskDomain.fixtureLane)))) == some true
#guard (fixtureIssued.map (checkTasks testPublic testReport [])) == some false
#guard (issuePhase 16 0 256 1 testPublic testReport []).isNone
theorem issuedDoesNotRequirePrivate :
    ¬ privateScan testPublic testReport [] := by
  intro h
  exact (by decide : ¬ (([] : Bases).length = testPublic.baseCount)) h.1
#print axioms issuedDoesNotRequirePrivate

#print axioms graphFromRepack
#print axioms issuePhase
#print axioms privateRepack
end PhasePlanComposition

namespace PhasePlanComposition.Regression
open PhasePlanComposition MultiRoundSourcePlan PackedPhaseCompiler PackedKeyDictionaryDefinitions PackedSourceInterface

-- Reviewer 1, exact former two-field and partial-slice inputs.
def twoFields : Key :=
  ⟨[⟨0,1,1,1⟩,⟨0,1,1,0⟩],
    [⟨0,0,0,[⟨0,0,1⟩,⟨1,0,1⟩],[],[],[],false,0,
      ⟨0,1,0,true,[[⟨0,0,1⟩,⟨1,0,1⟩]],[[1,1,1,1]]⟩⟩],0⟩
def correct : SlotBinding := ⟨⟨[1,1],twoFields⟩,[[0,1]],[[]]⟩
def reordered : SlotBinding := ⟨correct.lane,[[1,0]],[[]]⟩
example : kernelBindingOK 1 correct = true := by decide
example : kernelBindingOK 1 reordered = false := by decide
example : slotWords reordered true 0 = none := by decide
example : cutArray testPublic [[correct]] 0 0 1 = some [true,false] := by decide
example : cutArray testPublic [[correct]] 0 0 2 = some [true,false,false,false] := by decide

def partialField : Key :=
  ⟨[⟨0,2,2,3⟩],
   [⟨0,0,0,[⟨0,0,1⟩],[],[],[],false,0,
     ⟨0,1,0,true,[[⟨0,0,1⟩]],[[1,1]]⟩⟩],0⟩
def partialBind : SlotBinding := ⟨⟨[2],partialField⟩,[[0]],[[]]⟩
example : admissible partialField = true := by decide
example : kernelBindingOK 1 partialBind = false := by decide
example : slotWords partialBind true 0 = none := by decide

-- Reviewer 2: former unequal-width merged-slot failure.
def mixedSlices : List Slice := [⟨0,0,1⟩,⟨1,0,2⟩]
def mixedKey : Key := ⟨[⟨0,1,1,0⟩,⟨0,2,2,0⟩],
  [⟨0,0,0,mixedSlices,[],[],[],false,0,⟨1,1,0,false,[mixedSlices],[List.replicate 8 1]⟩⟩],0⟩
def mixedMerged : SlotBinding := ⟨⟨[1,2],mixedKey⟩,[[0,1]],[[]]⟩
example : kernelBindingOK 1 mixedMerged = true := by decide
example : cutArray testPublic [[mixedMerged]] 0 0 2 = some [false,false,false,false] := by decide

-- Actual source fixture: two vertices, two directed arcs, pin number
-- deliberately differs from direction at both ends, with translated low
-- address and within-bundle XOR. Values follow original source addresses.
def actualBlock : Block 8 :=
  ⟨2,fun _ => 2,2,fun (e,outFlag) =>
    ⟨if outFlag then ⟨1-e.val,by omega⟩ else e,
     if outFlag then 0 else 1⟩,
    fun e => if e.val == 0 then (3 : BitVec 3) else 0,fun _ => []⟩
def actualPublic : PublicRepack := { testPublic with low := 2, arcs := originalNumbered (originalArcs actualBlock 4 2) }
def sourceValue : OriginalField → Nat
  | .active e _ l _ => (e+l+1)%4
  | _ => 0
def actualBindings : Option (List (List SlotBinding)) :=
  originalBindings actualBlock [] 4 0 4 2 actualPublic sourceValue
def swappedBinding (s : SlotBinding) : SlotBinding :=
  {s with outgoing := s.incoming, incoming := s.outgoing}
example : actualBindings.isSome = true := by decide
example : (actualBindings.map (fun bs => bs.map (List.map SlotBinding.outgoing))) =
  some (List.replicate 2 (List.replicate 4 [[1]])) := by decide
example : (actualBindings.map (fun bs => bs.map (List.map SlotBinding.incoming))) =
  some (List.replicate 2 (List.replicate 4 [[0]])) := by decide
-- Swap both ports of every lane, leaving tree and words unmodified. This
-- can be a generic kernel input, but cannot be the generated source array.
example : (actualBindings.map (fun bs => bs.map (List.map swappedBinding))) ≠
  actualBindings := by decide
example : (do
    let bs ← actualBindings
    let s ← oldSlotAt actualPublic bs 0 0 1
    let t ← oldSlotAt actualPublic bs 1 0 0
    let xs ← slotWords s true 0
    let ys ← slotWords t false 0
    pure (xs,ys)) = some ([(2,2)],[(2,2)]) := by decide
example : (do
    let bs ← actualBindings
    cutArray actualPublic bs 0 0 3) =
    some [true,false,false,false,true,false] := by decide
example : (actualBindings.map (fun bs =>
    sourceBindingOK actualBlock [] 4 0 4 2 1 ⟨0,by decide⟩ 0 0 sourceValue bs[0]![0]!)) =
    some true := by decide
example : (actualBindings.map (fun bs =>
    sourceBindingOK actualBlock [] 4 0 4 2 1 ⟨0,by decide⟩ 0 0 sourceValue
      (swappedBinding bs[0]![0]!))) = some false := by decide
-- Exact former reviewer-2 one-bit/two-bit endpoint swap: the generic
-- partition alone cannot certify either as actual original source.
def mixedNormal : SlotBinding := ⟨mixedMerged.lane,[[0]],[[1]]⟩
def mixedSwap : SlotBinding := ⟨mixedMerged.lane,[[1]],[[0]]⟩
example : kernelBindingOK 1 mixedNormal = true := by decide
example : kernelBindingOK 1 mixedSwap = true := by decide
example : slotWords mixedNormal true 0 = some [(1,0)] := by decide
example : slotWords mixedSwap true 0 = some [(2,0)] := by decide
example : sourceBindingOK actualBlock [] 4 0 4 2 1 ⟨0,by decide⟩ 0 0 sourceValue
    mixedSwap = false := by decide
-- Caller cannot replace the actual graph by an otherwise regular graph
-- with a modified translation.
example : (originalBindings actualBlock [] 4 0 4 2
    {actualPublic with arcs := testPublic.arcs} sourceValue).isNone = true := by decide
end PhasePlanComposition.Regression
#print axioms PhasePlanComposition.wholeExposure
#print axioms PhasePlanComposition.kernelBindingOK
#print axioms PhasePlanComposition.cutWords
#print axioms PhasePlanComposition.originalNumbered
#print axioms PhasePlanComposition.originalPortIds
