import Personal.PhasePlanComposition

/- Le Blanc, CC BY 4.0, §A.5 A step decreasing energy, Returning to a
bounded degree, Repacking, Reports and tasks. Partial source definitions.
Consulted pinned OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0: CompressorBlockProgram block/script (548a4c271843d9e02612ddcab641d3a56569f93f),
CompressorRecordsShrink row/decode (e15c541abdc86e62410936a1a42f914aa4327d9c),
SlotPacking assignedBundle/placement (03294a0ebabc7504711d23d87039fb0f3885eb73),
SlotGraph actualTarget (83249abceb571b7792fe0f9d1fcd84db95add586),
RoutingISAEvaluator route/evaluate (5e40b28f94a600dfde64f3e065837cb38acdb8f9).
Ideas: fixed staged scans, normalized origin addresses, separate end-slot
numbering and public directory before evaluation. No imported proof. -/
namespace ShrinkRestoreGraph
open MultiRoundSourcePlan PhasePlanComposition PackedPhaseCompiler PackedPlanOrigin
set_option autoImplicit false

-- One origin per parallel arc. The CD coordinate is anchored at the
-- source endpoint's residual lane, so both end slots have a common ID.
structure Origin where
  kind : Nat
  arc : Nat
  tag : Nat
  colors : Nat
  slot : Nat
  supply : Nat
  parallel : Nat
  deriving DecidableEq, Repr, Inhabited

structure Link where
  src : Nat
  dst : Nat
  highShift : Nat
  lowShift : Nat
  sourceDelta : Nat
  origin : Origin
  deriving DecidableEq, Repr, Inhabited

def key (o : Origin) : List Nat :=
  [o.kind,o.arc,o.tag,o.colors,o.slot,o.supply,o.parallel]

def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as,b::bs => a < b || (a == b && lexLE as bs)

def sortedLinks (ls : List Link) : List Link :=
  ls.mergeSort fun a b => lexLE (key a.origin) (key b.origin)

-- Exact binary coset domains and regular, consistently numbered graph.
def graphOK (p : PublicGraph) : Bool :=
  powTwo p.high && powTwo p.low && p.slots == numbered p.edges &&
  p.slots.all (fun s => s.source < p.bases && s.destination < p.bases &&
      s.source != s.destination && s.highDisplacement < p.high &&
      s.lowDisplacement < p.low && s.sourceSlot < p.degree &&
      s.destinationSlot < p.degree) &&
  (List.range p.bases).all (fun v => (List.range p.degree).all fun i =>
      (p.slots.filter fun s => s.source == v && s.sourceSlot == i).length == 1 &&
      (p.slots.filter fun s => s.destination == v && s.destinationSlot == i).length == 1)

def finish (n high low degree : Nat) (links : List Link) : Option PublicGraph := do
  let edges := links.zipIdx |>.map fun (e,i) =>
    (⟨e.src,e.dst,e.highShift,e.lowShift,if e.origin.kind == 3 then [] else [i]⟩ : EdgeData)
  let p : PublicGraph := ⟨n,high,low,degree,edges,numbered edges⟩
  if !(links.map Link.origin).Nodup || !graphOK p then none else
  pure p

-- Cyclic tag/port padding, with exact common deficits. A changed
-- degree or unequal next-tag deficiency cannot silently truncate.
def pad (bases tags degree : Nat) (ls : List Link) : Option (List Link) := do
  if tags ≤ 1 then none else
  let n := bases*tags
  let out := fun v => (ls.filter fun e => e.src == v).length
  let inc := fun v => (ls.filter fun e => e.dst == v).length
  if !(List.range n).all (fun v => out v == inc v && out v ≤ degree &&
      out v == inc (v/tags*tags+(v%tags+1)%tags)) then none else
  pure ((List.range n).flatMap fun v =>
    (List.range (degree-out v)).map fun i =>
      ⟨v,v/tags*tags+(v%tags+1)%tags,0,0,0,⟨3,v,0,0,0,0,i⟩⟩)

-- Keep only color/slot/tag coordinates in the public topology scan.
-- Recover true residual shifts at the source anchor using the exact
-- old arc. No scan of low lane indices is needed.
def zeroResidual (g : SlotGraph) : SlotGraph :=
  {g with rest := 1, arcs := g.arcs.map fun a =>
    {a with shift := {a.shift with remaining := 0}}}

def structuralDemands (g : SlotGraph) : Option ShrinkReport :=
  let z := zeroResidual g
  shrinkingDemands z (List.replicate z.arcs.length
    (List.replicate ((2^(2*g.d+1))*g.d*g.tags) 0))

def liftDemand (g : SlotGraph) (cs : List Nat) (d : DemandPair) : DemandPair :=
  let f := d.cPort
  let a := g.arcs[f.arc]!
  let c := {f.lane with remaining := if thick cs f.source then a.shift.remaining else 0}
  {d with cPort := {f with lane := c, source := ⟨a.src,c⟩, destination := ⟨a.dst,move a c⟩}}

def shrinkRatio (g : SlotGraph) (degree : Nat) (q : Rat) : Rat :=
  (degree : Rat)*q/(2^(2*g.d+1)*g.d*g.d : Nat)

def parallelCount (r : Rat) : Nat := r.num.natAbs/r.den

def retainedEnds (r : RolePositions) (second : Bool) : List (NewPosition × NewPosition) :=
  if second then [(r.a,r.c),(r.a,r.m),(r.c,r.m),(r.dstar,r.n)]
  else [(r.b,r.c),(r.b,r.n),(r.c,r.n),(r.dstar,r.m)]

def shrinkLinks (g : SlotGraph) (degree low : Nat) (second : Bool) :
    Option (List Link) := do
  if !slotGood g || !powTwo degree || !powTwo low || g.rest%low != 0 then none else
  let z ← structuralDemands g
  let r : ShrinkReport := {z with graph := g}
  let chunks ← z.demands.mapM fun d => do
    let d := liftDemand g z.colors d
    let p ← roles r second d
    (retainedEnds p second).zipIdx.mapM fun ((u,v),i) => do
      let count := parallelCount (shrinkRatio g degree supplyMasses[i]!)
      if count == 0 then none else
      let shift := u.remaining ^^^ v.remaining
      let f := d.cPort
      pure ((List.range count).map fun j =>
        (⟨u.base*g.tags+u.tag,v.base*g.tags+v.tag,shift/low,shift%low,
          u.remaining,⟨0,f.arc,f.lane.tag,f.lane.colors,f.lane.slot,
            (if second then i else i+4),j⟩⟩ : Link))
  pure (sortedLinks chunks.flatten.flatten)

structure GraphStep where
  graph : PublicGraph
  links : List Link
  deriving Repr

def shrinkPublic (g : SlotGraph) (degree low : Nat) (reports : List SubstitutionReport) :
    Option GraphStep := do
  let ls ← shrinkLinks g degree low (placement reports)
  let ps ← pad g.bases g.tags degree ls
  let links := ls++ps
  let graph ← finish (g.bases*g.tags) (g.rest/low) low degree links
  pure ⟨graph,links⟩

-- Every link has a source-normalized relative occurrence and subslot.
-- Recover its actual CD field origin at any source residual address.
def cdCoordinate (g : SlotGraph) (e : Link) (sourceRemaining : Nat)
    (cs : List Nat) : Coordinate :=
  let a := g.arcs[e.origin.arc]!
  let c : Coordinate := ⟨e.origin.colors,e.origin.slot,e.origin.tag,0⟩
  let anchor := if thick cs ⟨a.src,c⟩ then a.shift.remaining else 0
  {c with remaining := sourceRemaining ^^^ e.sourceDelta ^^^ anchor}

-- Instantiate the *same* subslot against actual selected occurrences.
-- Width comes from the retained supply type, never from a caller's
-- proposed new arc or unrelated array. The source's whole-list check
-- keeps selector multiplicities, corrected terms and both placements.
def actualLinkWidth (g : SlotGraph) (degree : Nat) (second : Bool)
    (cs : List Nat) (os : List SelectedOccurrence) (e : Link)
    (remaining : Nat) : Option Nat := do
  if e.origin.kind == 3 then pure 0 else
  if e.origin.kind != 0 then none else
  let c := cdCoordinate g e remaining cs
  let o ← os.find? fun o => o.demand.cPort.arc == e.origin.arc &&
    o.demand.cPort.lane == c
  let i := e.origin.supply%4
  if e.origin.supply/4 != (if second then 0 else 1) then none else
  let w := (copyTotals o.template (if second then Choice.widthsOne else Choice.widthsTwo))[i]!
  let count := parallelCount (shrinkRatio g degree supplyMasses[i]!)
  (divideBundle w count)[e.origin.parallel]?

def shrinkActual (phase m : Nat) (g : SlotGraph) (degree low : Nat)
    (oldWidths : List (List Nat)) (a : FixedAdvice)
    (catalog : List (TemplateDirection × List TemplateTerm))
    (guesses : List HistogramGuess) (reports : List SubstitutionReport) :
    Option (GraphStep × List (List Nat)) := do
  let r ← shrinkingDemands g oldWidths
  let os ← selectedOccurrences phase m r a catalog guesses
  if os.map SelectedOccurrence.report != reports then none else
  let p ← shrinkPublic g degree low reports
  let ws ← p.links.mapM fun e =>
    (List.range g.rest).mapM (actualLinkWidth g degree (placement reports) r.colors os e)
  pure (p,ws)

-- The public movement of every old table following its thick or thin
-- placement is separate from selector and supply records. The new
-- destination uses the residual index at source low=0 and carries the
-- residual XOR translation for the entire coset.
structure TableMove where
  source : Position
  destination : Position
  displacement : Nat
  deriving DecidableEq, Repr

def shrinkTableMoves (phase low : Nat) (g : SlotGraph) (second : Bool) :
    Option (List TableMove) := do
  if low == 0 || g.rest%low != 0 then none else
  let cs ← colors g
  let phis ← offsets g
  let high := 2^(2*g.d+1)*g.d*g.tags*(g.rest/low)
  let rows ← (List.range g.bases).mapM fun b =>
    (List.range high).mapM fun h => do
      let c := decodeShift g.d g.tags low h 0
      let dest ← placeOld g cs phis second ⟨b,c⟩
      pure (⟨⟨phase,b,h⟩,⟨phase+1,dest.base*g.tags+dest.tag,dest.remaining/low⟩,
        dest.remaining%low⟩ : TableMove)
  pure rows.flatten

-- Restore ports. The supplied fixed graph is restricted to symmetric
-- loopless degree 64; its expansion inequality is a later proof obligation.
def portAdviceOK (ports : Nat) (es : List (Nat × Nat)) : Bool :=
  ports > 1 &&
  (List.range (2^ports)).all (fun mask =>
    let marked := (List.range ports).filter (fun i => mask.testBit i)
    marked.length > ports/2 ||
      (es.filter (fun (u,v) => mask.testBit u && !mask.testBit v)).length ≥ 2*marked.length) &&
  es.all (fun (u,v) => u < ports && v < ports && u != v) &&
  (List.range ports).all (fun u =>
    (es.filter fun e => e.1 == u).length == 64 &&
    (List.range ports).all (fun v =>
      (es.filter (· == (u,v))).length == (es.filter (· == (v,u))).length))

def restoreLinks (p : PublicGraph) (degree : Nat) (advice : List (Nat × Nat)) :
    Option (List Link) := do
  if !graphOK p || !powTwo p.degree || !powTwo degree || degree < 65 ||
    p.high%p.degree != 0 || !portAdviceOK p.degree advice then none else
  let ps := p.degree
  let concat := p.slots.zipIdx |>.map fun (a,i) =>
    (⟨a.source*ps+a.sourceSlot,a.destination*ps+a.destinationSlot,
      a.highDisplacement/ps,a.lowDisplacement,0,⟨1,i,0,0,0,0,0⟩⟩ : Link)
  let network := (List.range p.bases).flatMap fun b =>
    advice.zipIdx |>.map fun ((u,v),i) =>
      (⟨b*ps+u,b*ps+v,0,0,0,⟨2,b,0,0,0,i,0⟩⟩ : Link)
  pure (concat++network)

def restorePublic (p : PublicGraph) (degree : Nat) (advice : List (Nat × Nat)) :
    Option GraphStep := do
  let ls ← restoreLinks p degree advice
  let ps ← pad p.bases p.degree degree ls
  let links := ls++ps
  let g ← finish (p.bases*p.degree) (p.high/p.degree) p.low degree links
  pure ⟨g,links⟩

def restoreTableMoves (phase : Nat) (p : PublicGraph) : List TableMove :=
  (List.range p.bases).flatMap fun b =>
    (List.range p.high).map fun h =>
      ⟨⟨phase,b,h⟩,⟨phase+1,b*p.degree+h%p.degree,h/p.degree⟩,0⟩

-- Every original arc is concatenated once in its own ordered port set;
-- all local/nonlocal ties are inherited, including incoming XOR ports.
def restoreOrigin (phase : Nat) (p : PublicGraph) (widths : List (List Nat))
    (advice : List (Nat × Nat)) :
    Option (Restoration × List (PortSetOccurrence × WireScheme)) := do
  if !graphOK p || !portAdviceOK p.degree advice then none else
  let r ← restoreDemands p.bases p.degree p.high p.low (graphArcs p) widths
  let occ ← restorationOccurrences phase p.bases p.degree p.high p.low r
  pure (r,occ.map fun o => (o,portScheme p.degree o advice))

-- Ordered source segments and exact split offsets for each concatenation.
def concatSegments (c : Concatenation) : List (Nat × Nat × Nat) :=
  c.widths.zipIdx |>.map fun (w,i) => (i,(c.widths.take i).sum,w)

-- Public reports per arc bundle: lengths are declarations, not evidence
-- of actual private field widths. Sender and receiver share each ID.
structure DirectoryRecord where
  origin : Origin
  source : Position
  destination : Position
  displacement : Nat
  length : Nat
  deriving DecidableEq, Repr

def recordDirectory (phase : Nat) (p : GraphStep) (lengths : List Nat) :
    Option (List DirectoryRecord) := do
  let g := p.graph
  let exact ← finish g.bases g.high g.low g.degree p.links
  if g.edges != exact.edges || g.slots != exact.slots ||
    lengths.length != p.links.length*g.high then none else
  let rs : List DirectoryRecord := p.links.zipIdx.flatMap fun (e,i) =>
    (List.range p.graph.high).map fun h =>
      ⟨e.origin,⟨phase,e.src,h⟩,⟨phase,e.dst,h ^^^ e.highShift⟩,
        e.lowShift,lengths[i*p.graph.high+h]!⟩
  if !rs.all (fun r => r.source.base < g.bases && r.destination.base < g.bases &&
    r.source.high < g.high && r.destination.high < g.high &&
    r.displacement < g.low) then none else
  pure rs

-- Owner scan by old high coordinate, never low. A thick--thick
-- field is sent to its own bundle owner, other fields to the bundle
-- assigned to C. The record is one padded array in old source order.
def oldFieldOwner (g : SlotGraph) (cs phis : List Nat) (arc : Nat)
    (c : Coordinate) : Option BundleId := do
  let a ← g.arcs[arc]?
  let f : ActualField := ⟨arc,c,⟨a.src,c⟩,⟨a.dst,move a c⟩,0⟩
  if thick cs f.source && thick cs f.destination then
    pure ⟨arc,c.tag,c.remaining⟩
  else assigned g phis (thinSource cs f)

def shrinkOwnerRecords (phase low recordWidth : Nat) (g : SlotGraph) :
    Option (List DirectoryRecord) := do
  if low == 0 || g.rest%low != 0 then none else
  let cs ← colors g
  let phis ← offsets g
  let high := 2^(2*g.d+1)*g.d*g.tags*(g.rest/low)
  let rows ← g.arcs.zipIdx.mapM fun (a,i) =>
    (List.range high).mapM fun h => do
      let c := decodeShift g.d g.tags low h 0
      let owner ← oldFieldOwner g cs phis i c
      let port := bundleOwner (phase+1) g owner
      pure (⟨⟨4,i,c.tag,c.colors,c.slot,0,0⟩,⟨phase,a.src,h⟩,
        ⟨phase+1,port.pos.base,owner.remaining/low*g.tags+port.pos.high⟩,
        owner.remaining%low,recordWidth*low⟩ : DirectoryRecord)
  pure rows.flatten

-- Each surviving subdivision is reported once by its owner to both
-- actual endpoints. Relative old-CD address reconstructs the owner,
-- using the same subslot identifier on both copies.
def shrinkSupplyRecords (phase low recordWidth : Nat)
    (g : SlotGraph) (p : GraphStep) : Option (List DirectoryRecord) := do
  let cs ← colors g
  let phis ← offsets g
  let rows ← (p.links.filter (fun e => e.origin.kind == 0)).mapM fun e =>
    (List.range p.graph.high).mapM fun h => do
      let c := cdCoordinate g e (h*low) cs
      let owner ← oldFieldOwner g cs phis e.origin.arc c
      let port := bundleOwner phase g owner
      let own : Position := ⟨phase,port.pos.base,owner.remaining/low*g.tags+port.pos.high⟩
      let dest : Position := ⟨phase+1,e.dst,h ^^^ e.highShift⟩
      let src : Position := ⟨phase+1,e.src,h⟩
      pure [ (⟨e.origin,own,src,owner.remaining%low,recordWidth*low⟩ : DirectoryRecord),
             ⟨e.origin,own,dest,owner.remaining%low ^^^ e.lowShift,recordWidth*low⟩]
  pure rows.flatten.flatten

def tableRecords (low recordWidth : Nat) (ms : List TableMove) : List DirectoryRecord :=
  ms.zipIdx.map fun (m,i) =>
    ⟨⟨5,i,0,0,0,0,0⟩,m.source,m.destination,m.displacement,recordWidth*low⟩

-- Restore old field reports to both port-set owners and their corresponding
-- concatenate port. Each sender is already the actual old endpoint, and
-- each owner uses the same endpoint-local residual lane coordinates.
-- In particular the incoming width array is in old destination-local order;
-- no second low XOR is applied. The true arc XOR remains on inter-base
-- concatenation and supply transport.
def restoreOwnerRecords (phase recordWidth : Nat) (p : PublicGraph) :
    List DirectoryRecord :=
  p.slots.zipIdx.flatMap fun (e,i) =>
    (List.range p.high).flatMap fun h =>
      let th := h ^^^ e.highDisplacement
      let src : Position := ⟨phase,e.source,h⟩
      let dst : Position := ⟨phase,e.destination,th⟩
      let so : Position := ⟨phase+1,e.source,h/p.degree⟩
      let targetOwner : Position := ⟨phase+1,e.destination,th/p.degree⟩
      [⟨⟨6,i,0,0,h%p.degree,0,0⟩,src,so,0,recordWidth*p.low⟩,
        ⟨⟨6,i,0,0,h%p.degree,1,0⟩,dst,targetOwner,0,recordWidth*p.low⟩]

-- Cut variables stay outside the active graph. Both destinations are
-- computed from the same original high coset and its cut-field count.
-- The advertised count can be false until the sender's private check.
def cutDirectory (phase fieldPad : Nat) (a : PublicRepack) (d : DeclaredScan)
    (p : IssuedPhase) (counts : List Nat) : Option (List DirectoryRecord) := do
  let cs := (crossings a p.repack).filter Crossing.cut
  if counts.length != cs.length then none else
  let rows ← (cs.zip counts).mapM fun (c,count) => do
    let e ← a.arcs[c.arc]?
    let u ← p.repack.groups[c.sourceGroup]?
    let v ← p.repack.groups[c.destinationGroup]?
    let (_,dx) ← u.oldHighParts[c.sourcePart]?
    let (_,dy) ← v.oldHighParts[c.destinationPart]?
    let orig : Origin := ⟨7,c.arc,c.oldHigh,0,0,0,0⟩
    let src : Position := ⟨phase,e.source,c.oldHigh⟩
    let du : Position := ⟨phase+1,groupBase d a.R u,groupHigh d a.R u⟩
    let dv : Position := ⟨phase+1,groupBase d a.R v,groupHigh d a.R v⟩
    pure [(⟨orig,src,du,dx,count*fieldPad⟩ : DirectoryRecord),
      ⟨orig,src,dv,dy ^^^ e.lowShift,count*fieldPad⟩]
  pure rows.flatten

def privateCutRecord (a : PublicRepack) (ss : List (List SlotBinding))
    (fieldPad : Nat) (r : DirectoryRecord) (bits : List Bool) : Prop :=
  r.origin.kind = 7 ∧ bits.length = r.length ∧
    cutArray a ss r.origin.arc r.origin.tag fieldPad = some bits

structure TaskDirectory where
  base : Nat
  records : List DirectoryRecord
  offsets : List Nat
  header : List Nat
  cap : Nat
  deriving Repr

def issueStage (short phase cap bases : Nat)
    (records : List DirectoryRecord) : Option (List TaskDirectory) := do
  if short == 0 then none else
  (List.range bases).mapM fun v => do
    let rs := records.filter fun t => (t.source.phase == phase && t.source.base == v) ||
      (t.destination.phase == phase && t.destination.base == v)
    let lens := rs.map DirectoryRecord.length
    let payload := [phase,v] ++ rs.flatMap (fun r =>
      key r.origin ++ [r.source.phase,r.source.base,r.source.high,r.destination.phase,r.destination.base,r.destination.high,r.displacement])
    let header := paidHeader short payload lens
    if !header.all (· < 2^short) || header.length*short+lens.sum > cap then none else
    pure ⟨v,rs,lens.zipIdx |>.map (fun (_,i) => (lens.take i).sum),header,cap⟩

def issueTasks (short phase cap : Nat) (p : GraphStep)
    (lengths : List Nat) : Option (List TaskDirectory) := do
  let records ← recordDirectory phase p lengths
  issueStage short phase cap p.graph.bases records

-- This issued directory is entirely report-only. Width data and
-- sender equalities are later private conditions.
def issuedShrinkTasks (short phase cap recordWidth degree low : Nat)
    (g : SlotGraph) (reports : List SubstitutionReport) :
    Option (GraphStep × List TaskDirectory) := do
  let p ← shrinkPublic g degree low reports
  let a ← shrinkOwnerRecords phase low recordWidth g
  let b ← shrinkSupplyRecords (phase+1) low recordWidth g p
  let c ← shrinkTableMoves phase low g (placement reports)
  let c := tableRecords low recordWidth (c.map fun m =>
    {m with destination := {m.destination with phase := phase+2}})
  let rs := a++b++c
  let x ← issueStage short phase cap g.bases rs
  let y ← issueStage short (phase+1) cap g.bases rs
  let z ← issueStage short (phase+2) cap p.graph.bases rs
  pure (p,x++y++z)

def restoreSupplyRecords (phase recordWidth ports low : Nat) (p : GraphStep) :
    List DirectoryRecord :=
  p.links.flatMap fun e =>
    if e.origin.kind == 3 then [] else
    (List.range p.graph.high).flatMap fun h =>
      let own : Position := ⟨phase,e.src/ports,h⟩
      let src : Position := ⟨phase+1,e.src,h⟩
      let dst : Position := ⟨phase+1,e.dst,h ^^^ e.highShift⟩
      [⟨e.origin,own,src,0,recordWidth*low⟩,
        ⟨e.origin,own,dst,e.lowShift,recordWidth*low⟩]

def issuedRestoreTasks (short phase cap recordWidth degree : Nat)
    (p : PublicGraph) (advice : List (Nat × Nat)) :
    Option (GraphStep × List TaskDirectory) := do
  let next ← restorePublic p degree advice
  let a := restoreOwnerRecords phase recordWidth p
  let b := restoreSupplyRecords (phase+1) recordWidth p.degree p.low next
  let c := tableRecords p.low recordWidth ((restoreTableMoves phase p).map fun m =>
    {m with destination := {m.destination with phase := phase+2}})
  let rs := a++b++c
  let x ← issueStage short phase cap p.bases rs
  let y ← issueStage short (phase+1) cap p.bases rs
  let z ← issueStage short (phase+2) cap next.graph.bases rs
  pure (next,x++y++z)

-- Source phase schedule: no supplied next graph. Advice is per fixed
-- step; the number of shrink steps and blocks is fixed before reports.
structure BlockAdvice where
  stages : List (Nat × Nat) -- degree, tag order for each shrink
  degree : Nat
  ports : List (Nat × Nat)
  deriving Repr

def shrinkSequence (low : Nat) (p : PublicGraph)
    (stages : List (Nat × Nat)) (reports : List (List SubstitutionReport)) :
    Option (List GraphStep) := do
  if stages.length != reports.length then none else
  let (_,out) ← (stages.zip reports).foldlM (fun (g,prior) ((d,t),r) => do
    if !graphOK g then none else
    let a ← shrinkGraph g t
    let next ← shrinkPublic a d low r
    pure (next.graph,prior++[next])) (p,[])
  pure out

def compressionBlock (p : PublicGraph) (a : BlockAdvice)
    (reports : List (List SubstitutionReport)) : Option (List GraphStep) := do
  let stages ← shrinkSequence p.low p a.stages reports
  let old := (stages.getLast?).map GraphStep.graph |>.getD p
  let restored ← restorePublic old a.degree a.ports
  pure (stages++[restored])

def nextRepack (a : PublicRepack) (g : PublicGraph) (poly : Nat)
    (shears : List (List Nat)) : PublicRepack :=
  {a with high := g.high,low := g.low, d := g.degree,baseCount := g.bases, arcs := graphArcs g,X := a.X/2,poly := poly,shears := shears}

-- The public round is generated from the prior graph, rather than
-- accepting a graph for its output. Each fixed block consumes its
-- declared shrink reports; repack reverse choices are checked by
-- graphFromRepack and all later arcs follow from fixed advice.
structure RoundReport where
  scan : DeclaredScan
  reverses : List Nat
  blocks : List (List (List SubstitutionReport))
  deriving Repr

structure RoundResult where
  repack : IssuedPhase
  compression : List GraphStep
  finalGraph : PublicGraph
  deriving Repr

def roundPublic (short phase recordWidth cap copies : Nat) (a : PublicRepack)
    (fixed : BlockAdvice) (r : RoundReport) : Option RoundResult := do
  if r.blocks.length != copies then none else
  let p ← issuePhase short phase recordWidth cap a r.scan r.reverses
  let (g,steps) ← r.blocks.foldlM (fun (g,prior) rep => do
    let out ← compressionBlock g fixed rep
    let last ← out.getLast?
    pure (last.graph,prior++out)) (p.graph,[])
  pure ⟨p,steps,g⟩

structure NextTransformAdvice where
  polynomial : Nat
  shears : List (List Nat)

def roundsPublic (short phase recordWidth cap copies : Nat)
    (a : PublicRepack) (fixed : BlockAdvice)
    (rs : List (RoundReport × NextTransformAdvice)) : Option (List RoundResult) := do
  let (_,_,out) ← rs.foldlM (fun (input,k,prior) (r,next) => do
    let x ← roundPublic short k recordWidth cap copies input fixed r
    pure (nextRepack input x.finalGraph next.polynomial next.shears,
      k+1+3*x.compression.length,prior++[x])) (a,phase,[])
  pure out

-- Complete public directory for the implemented compression passes,
-- with the same graph transitions used above. The earlier repack
-- header and its original input wires are retained alongside these.
structure BlockTaskResult where
  graph : PublicGraph
  directories : List TaskDirectory
  phase : Nat
  deriving Repr

def issuedBlockTasks (short phase cap recordWidth : Nat) (p : PublicGraph)
    (a : BlockAdvice) (reports : List (List SubstitutionReport)) :
    Option BlockTaskResult := do
  if a.stages.length != reports.length then none else
  let (g,k,prior) ← (a.stages.zip reports).foldlM (fun (g,k,prior) ((degree,tags),rs) => do
    if !graphOK g then none else
    let z ← shrinkGraph g tags
    let (next,tasks) ← issuedShrinkTasks short k cap recordWidth degree g.low z rs
    pure (next.graph,k+3,prior++tasks)) (p,phase,[])
  let (next,tasks) ← issuedRestoreTasks short k cap recordWidth a.degree g a.ports
  pure ⟨next.graph,prior++tasks,k+3⟩

structure RoundTaskResult where
  repack : IssuedPhase
  compression : BlockTaskResult
  deriving Repr

def issuedRoundTasks (short phase cap recordWidth copies : Nat)
    (a : PublicRepack) (fixed : BlockAdvice) (r : RoundReport) :
    Option RoundTaskResult := do
  if r.blocks.length != copies then none else
  let p ← issuePhase short phase recordWidth cap a r.scan r.reverses
  let result ← r.blocks.foldlM (fun prior rep => do
    let next ← issuedBlockTasks short prior.phase cap recordWidth prior.graph fixed rep
    pure {next with directories := prior.directories++next.directories})
    (⟨p.graph,[],phase+1⟩ : BlockTaskResult)
  pure ⟨p,result⟩

def fixture : SlotGraph := ⟨2,1,16,2,[⟨0,1,0,0,⟨0,0,0,1⟩⟩,⟨1,0,0,0,⟨0,0,0,1⟩⟩]⟩
#eval (shrinkLinks fixture 128 2 false).map (fun ls => (ls.length, (ls.filter (fun e => e.lowShift == 1)).length))
#eval (shrinkPublic fixture 128 2 []).map (fun p => (p.graph.bases,p.graph.degree,p.links.length))
example : (pad 1 2 1 []).map (List.map Link.dst) = some [1,0] := by decide
example : (finish 2 1 1 1 [
  ⟨0,1,0,0,0,⟨3,0,0,0,0,0,0⟩⟩,
  ⟨1,0,0,0,0,⟨3,1,0,0,0,0,0⟩⟩]).isSome = true := by decide

-- Reviewer regressions: high=3 with XOR=1 used to issue high=3 at h=2.
def badLinks : List Link := [
  ⟨0,1,1,0,0,⟨0,0,0,0,0,0,0⟩⟩,
  ⟨1,0,1,0,0,⟨0,1,0,0,0,0,0⟩⟩]

example : (finish 2 3 1 1 badLinks).isNone = true := by decide
example : (finish 2 2 3 1 badLinks).isNone = true := by decide
example : (finish 2 2 1 1
  (badLinks.map fun e => {e with highShift := 2})).isNone = true := by decide
example : (finish 2 2 1 1
  (badLinks.map fun e => {e with lowShift := 1})).isNone = true := by decide

def validShiftOne : PublicGraph :=
  (finish 2 4 1 1 badLinks).getD ⟨0,0,0,0,[],[]⟩
example : (recordDirectory 0 ⟨{validShiftOne with high := 3},badLinks⟩
  (List.replicate 6 1)).isNone = true := by decide

def properLinks : List Link := [
  ⟨0,1,3,1,0,⟨0,0,0,0,0,0,0⟩⟩,
  ⟨0,1,0,0,0,⟨0,1,0,0,0,0,0⟩⟩,
  ⟨1,0,0,0,0,⟨0,2,0,0,0,0,0⟩⟩,
  ⟨1,0,0,0,0,⟨0,3,0,0,0,0,0⟩⟩]
def properGraph : PublicGraph :=
  (finish 2 4 2 2 properLinks).getD ⟨0,0,0,0,[],[]⟩
def properAdvice : List (Nat × Nat) := (List.replicate 64 [(0,1),(1,0)]).flatten
example : portAdviceOK 2 properAdvice = true := by decide
example : graphOK properGraph = true := by decide
-- Direct caller of directory cannot bypass finish with forged dimensions,
-- inconsistent slots or link shifts different from the issued graph.
example : (recordDirectory 0 ⟨{properGraph with high := 3},properLinks⟩
  (List.replicate 12 4)).isNone = true := by decide
example : (recordDirectory 0 ⟨{properGraph with low := 3},properLinks⟩
  (List.replicate 16 4)).isNone = true := by decide
example : (recordDirectory 0 ⟨{properGraph with slots := []},properLinks⟩
  (List.replicate 16 4)).isNone = true := by decide
example : (recordDirectory 0 ⟨properGraph,
  properLinks.map fun e => {e with lowShift := 0}⟩
  (List.replicate 16 4)).isNone = true := by decide
example : (recordDirectory 0 ⟨properGraph,properLinks⟩
  (List.replicate 16 4)).bind (fun rs => rs[0]?.map fun r =>
    (rs.length,r.destination.high,r.displacement)) = some (16,3,1) := by decide

def properTies : Option (List (Nat × Nat)) := do
  let r ← restoreDemands 2 2 4 2 (graphArcs properGraph)
    [[10,20,30,40,50,60,70,80],List.replicate 8 0,List.replicate 8 0,List.replicate 8 0]
  pure ((r.portTies.filter fun t => t.incoming && t.source.base == 1 &&
    t.source.high == 1 && t.source.port == 1 && t.destination.port == 0).map
    fun t => (t.source.low,t.width))
example : properTies = some [(1,10),(0,20)] := by decide
example : ((restoreOwnerRecords 0 1 properGraph)[1]?).map
  (fun r => (r.source.base,r.source.high,r.destination.base,r.destination.high,r.displacement)) =
  some (1,3,1,1,0) := by decide

-- Nonuniform values encode distinguishable width markers for receivedLane.
-- This is a local record-order check, not a private sender acceptance proof.
def incomingWidthMarkers : Option (List Nat) := do
  let ts ← properTies
  let ws ← ([0,1] : List Nat).mapM fun l => (ts.find? fun t => t.1 == l).map Prod.snd
  let r ← (restoreOwnerRecords 0 1 properGraph)[1]?
  let ks : List PackedKeyDictionaryDefinitions.Key := ws.map fun w => ⟨[],[],w⟩
  ([0,1] : List Nat).mapM fun l =>
    (receivedLane ks r.displacement l).map (·.digit)
example : incomingWidthMarkers = some [20,10] := by decide

-- Independent second reviewer fixture, high=low=degree=2.
def secondGraph : PublicGraph :=
  (finish 2 2 2 2 (properLinks.map fun e => {e with highShift := 0})).getD ⟨0,0,0,0,[],[]⟩
def secondIncoming : Option (List (Nat × Nat × Nat × Nat)) := do
  let r ← restoreDemands 2 2 2 2 (graphArcs secondGraph)
    [[1,2,3,4],[0,0,0,0],[0,0,0,0],[0,0,0,0]]
  pure ((r.portTies.filter fun t => t.incoming && t.width > 0).map
    fun t => (t.source.port,t.source.low,t.destination.low,t.width))
example : secondIncoming = some [(0,1,1,1),(1,1,1,3),(0,0,0,2),(1,0,0,4)] := by decide
example : ((restoreOwnerRecords 0 8 secondGraph)[1]?).map
  (fun r => (r.source.base,r.source.high,r.destination.base,r.destination.high,r.displacement)) =
  some (1,0,1,0,0) := by decide

-- True low shift survives inter-base concatenation and corresponding supply.
#eval (restorePublic properGraph 128 properAdvice).bind (fun g =>
  (restoreSupplyRecords 1 1 2 2 g)[1]?.map fun r =>
    (g.graph.high,g.graph.low,g.links[0]!.highShift,g.links[0]!.lowShift,r.displacement))

#print axioms graphOK
#print axioms recordDirectory
#print axioms issuedRoundTasks
#print axioms cutDirectory
#print axioms privateCutRecord
#print axioms issuedRestoreTasks
#print axioms issuedShrinkTasks
#print axioms restoreOwnerRecords
#print axioms shrinkActual
#print axioms shrinkTableMoves
#print axioms restoreOrigin
#print axioms roundsPublic
#print axioms shrinkPublic
#print axioms restorePublic
#print axioms issueTasks
#print axioms compressionBlock
end ShrinkRestoreGraph
