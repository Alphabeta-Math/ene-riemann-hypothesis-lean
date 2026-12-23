import Personal.RepackTaskDomain

/- Source: Antoine-Auguste Le Blanc, §A.5 Repacking and Reports and tasks,
CC BY 4.0. Partial executable source composition. Reference design only:
OpenAI/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Lean Apache-2.0;
ordered slot/occurrence ideas (SlotGraph, CompressorRecordsBundleKeys,
CompressorRecordsShrink, SlotPacking, CompressorBlockProgram,
Hierarchy/ProbeRouteOccurrences and FactorPinIntervals). No code or
theorems imported from that repository.
Inspected exact Lean source blobs:
CompressorRecordsBundleKeys 1115b82d7b8ac0e2a444f3c9856fa0006145d1d5
(numericKey/oldArcOrder: source-slot identity);
CompressorRecordsShrink e15c541abdc86e62410936a1a42f914aa4327d9c
(row/decode: coordinate-first placement);
SlotPacking 03294a0ebabc7504711d23d87039fb0f3885eb73
(PackingData, actual, thick, assignedBundle);
CompressorBlockProgram 548a4c271843d9e02612ddcab641d3a56569f93f
(shrink, refreshPlacement: phased plan order);
SlotGraph 83249abceb571b7792fe0f9d1fcd84db95add586
(LiftedSlots.actualTarget: separate source and destination slots);
Hierarchy/ProbeRouteOccurrences 1e7266d029f69a7f6d5b47e5034ebaff440c1052
(RouteOccurrence: dependent list index, no collapse of repeated edge uses);
Hierarchy/FactorPinIntervals 4b6c1fbc070088a97d067a7d8e5a9dc122e655a2
(Layout.slot/address: original input position identities).
Only source design ideas; all code below written against local definitions.
-/
namespace SourceFieldTreeComposition
open PackedPhaseCompiler PackedKeyDictionaryDefinitions MultiRoundSourcePlan RepackTaskDomain
set_option autoImplicit false

-- The identity of a source endpoint is its base, actual high/low
-- position, direction and numbered slot. Arc IDs are computed from
-- the actual graph; they are not inferred from the width or value.
structure Endpoint where
  base : Nat
  high : Nat
  low : Nat
  outgoing : Bool
  slot : Nat
  deriving DecidableEq, Repr, Inhabited

def orderedEndpoints (a : PublicRepack) (b h l : Nat) : List Endpoint :=
  [true,false].flatMap fun d => (List.range a.d).map fun s => ⟨b,h,l,d,s⟩

-- A dependent finite source address, with separate out/in slots.
-- Raw transport addresses are accepted only after checking every bound.
structure TypedEndpoint (a : PublicRepack) where
  base : Fin a.baseCount
  high : Fin a.high
  low : Fin a.low
  outgoing : Bool
  slot : Fin a.d

def TypedEndpoint.raw {a : PublicRepack} (e : TypedEndpoint a) : Endpoint :=
  ⟨e.base.val,e.high.val,e.low.val,e.outgoing,e.slot.val⟩

def typedEndpoint (a : PublicRepack) (e : Endpoint) : Option (TypedEndpoint a) :=
  if hb : e.base < a.baseCount then if hh : e.high < a.high then
    if hl : e.low < a.low then if hs : e.slot < a.d then
      some ⟨⟨e.base,hb⟩,⟨e.high,hh⟩,⟨e.low,hl⟩,e.outgoing,⟨e.slot,hs⟩⟩
    else none else none else none else none

def endpointArc (a : PublicRepack) (e : Endpoint) : Option Nat := do
  let xs := a.arcs.zipIdx |>.filter fun (r,_) =>
    if e.outgoing then r.source == e.base && r.outSlot == e.slot
    else r.destination == e.base && r.inSlot == e.slot
  match xs with
  | [(_,i)] => some i
  | _ => none

-- Root occurrence labels are fixed by typed original pin positions.
-- The two list indices are not freely supplied data. A repeated field
-- slice in a w-bundle does not produce another pin.
def originalRootIds (b : OriginalBundle) : List (OriginalField × Nat) :=
  b.fields.zipIdx

def activeIds (k : Key) : List Nat :=
  (k.fields.zipIdx.filter fun (f,_) => f.role == 0).map Prod.snd

-- Validate a field's root exposure without changing the root or leaf
-- slice order.  A temporary list sorted by bit start is a validation
-- witness only. Every successive positive-width interval must start
-- at the preceding end; the final end must equal the field width.
-- Width zero has a distinct, single empty slice identity.
def coversIntervals (endPos : Nat) : Nat → List Slice → Bool
  | pos, [] => pos == endPos
  | pos, s::ss =>
    s.start == pos && s.width != 0 && pos+s.width <= endPos &&
      coversIntervals endPos (pos+s.width) ss

def rootFieldCovered (layout : List Slice) (i width : Nat) : Bool :=
  let ss := layout.filter (fun s => s.field == i)
  if width == 0 then ss == [⟨i,0,0⟩]
  else coversIntervals width 0 (ss.mergeSort (fun x y => x.start ≤ y.start))

-- Root layout order need not equal slot order: the registered initial
-- bundle interleaves bit slices and translates each incoming pin.
-- Check exact nonoverlapping full coverage of each numbered field;
-- the original semantic input order and nested slice maps are retained.
def activeRootIds (lane : Lane) (count : Nat) : Option (List Nat) := do
  if !admissible lane.tree then none else
  let fs := activeIds lane.tree
  let root ← lane.tree.nodes.getLast?
  if fs.length != count ||
    lane.widths != fs.map (fun i => lane.tree.fields[i]!.width) ||
    !fs.all (fun i => rootFieldCovered root.layout i lane.tree.fields[i]!.width) then none else some fs

-- This lane format requires the active root fields to be stored in
-- outgoing, then incoming slot order. It rejects a permuted claim;
-- initial port order must separately be converted using typed pins.
def canonicalRoots (a : PublicRepack) (b h l : Nat) (lane : Lane) :
    Option (List (Endpoint × Nat)) := do
  if b ≥ a.baseCount || h ≥ a.high || l ≥ a.low then none else
  let es := orderedEndpoints a b h l
  let fs ← activeRootIds lane es.length
  let _ ← es.mapM (typedEndpoint a)
  let _ ← es.mapM (endpointArc a)
  pure (es.zip fs)

def checksRoots (a : PublicRepack) (b h l : Nat) (lane : Lane)
    (claim : List (Endpoint × Nat)) : Bool :=
  canonicalRoots a b h l lane == some claim

-- Common ordered crossings give the exact source occurrence, lane
-- transport and arc. A receiver lookup uses the incoming slot of
-- that very arc (not a search by field width or field value).
def crossingEndpoint (a : PublicRepack) (r : IssuedRepack)
    (c : Crossing) (out : Bool) (lane : Nat) : Option Endpoint := do
  let e ← a.arcs[c.arc]?
  let gd ← r.groups[if out then c.sourceGroup else c.destinationGroup]?
  let (h,dx) ← gd.oldHighParts[if out then c.sourcePart else c.destinationPart]?
  pure ⟨gd.oldBase,h,lane ^^^ dx,out,if out then e.outSlot else e.inSlot⟩

def laneAt (a : PublicRepack) (old : Bases) (e : Endpoint) : Option Lane := do
  let row ← old[e.base]?
  row[e.high*a.low+e.low]?

-- Move complete trees only; using checked report and the exact ordered
-- descriptors. Low lane displacement comes from the chosen affine map.
def movedTrees (a : PublicRepack) (d : DeclaredScan) (old : Bases)
    (group lane : Nat) : Option (List (Endpoint × Lane)) := do
  if lane ≥ a.low || old.length != a.baseCount ||
    !old.zipIdx.all (fun (ls,b) => localScan a d b ls) then none else
  let r ← issueRepack a d
  let g ← r.groups[group]?
  (g.oldHighParts.map fun (h,dx) => (⟨g.oldBase,h,lane ^^^ dx,true,0⟩ : Endpoint)).mapM
    fun p => do
      let l ← laneAt a old p
      let _ ← canonicalRoots a p.base p.high p.low l
      pure (p,l)

-- A whole-tree assembly carries the exact root lookup for each moved
-- occurrence, renaming all node slices/ties/histograms/sums by one offset.
structure Assembly where
  fields : List Field
  nodes : List Node
  roots : List (Endpoint × Nat)
  layout : List Slice
  children : Nat
  deriving Repr

def gather (a : PublicRepack) (ls : List (Endpoint × Lane)) : Option Assembly :=
  ls.foldlM (fun acc (p,l) => do
    let rs ← canonicalRoots a p.base p.high p.low l
    if rs.any (fun (e,_) => acc.roots.any (fun (e',_) => e == e')) then none else
    let n := acc.fields.length
    let ns := l.tree.nodes.map (shiftNode n)
    let root ← ns.getLast?
    pure ⟨acc.fields++l.tree.fields,
      acc.nodes++ns.dropLast++[{root with hasDigit:=true,digit:=l.tree.digit}],
      acc.roots++rs.map (fun (e,i) => (e,i+n)),
      acc.layout++root.layout,acc.children+1⟩)
    ⟨[],[],[],[],0⟩

def rootAt (as : Assembly) (e : Endpoint) : Option Nat :=
  (as.roots.find? (fun x => x.1 == e)).map Prod.snd

-- Typed original pin -> slot normalization.  The permutation is computed
-- from the exact source block endpoint pin, not from equal field values.
-- Every original field is retained exactly once and every nested reference
-- is renamed; in particular repeated original leaf slices remain repeated.
def renameSlice (rename : Nat → Nat) (s : Slice) : Slice :=
  {s with field := rename s.field}

def renameNode (ren : Nat → Nat) (n : Node) : Node :=
  ⟨n.op,n.arity,n.role,n.layout.map (renameSlice ren),
    n.ties.map (fun t => ⟨renameSlice ren t.first,renameSlice ren t.second⟩),
    n.sums.map ren,
    n.histograms.map (fun h => ⟨h.selectors.map (renameSlice ren),h.counts⟩),
    n.hasDigit,n.digit,
    {n.leaf with slices := n.leaf.slices.map (List.map (renameSlice ren))}⟩

def permuteFields (key : Key) (order : List Nat) : Option Key := do
  if !admissible key || order.length != key.fields.length || !order.Nodup ||
    !order.all (· < key.fields.length) then none else
  let fs ← order.mapM (fun i => key.fields[i]?)
  let rename := fun i => order.idxOf i
  let k := {key with fields:=fs,nodes:=key.nodes.map (renameNode rename)}
  if admissible k then some k else none

open PackedSourceInterface in
def originalLane {H : Nat} (b : Block H) (code : Code)
    (a : PublicRepack) (wide cap Q w : Nat) (v : Fin (baseSize b)) (h l : Nat)
    (value : OriginalField → Nat) : Option Lane := do
  if !publicGraphOK a || a.baseCount != baseSize b || a.high*Q != H || a.low*w != Q then none else
  let oa := originalArcs b Q w
  if oa.length != a.arcs.length ||
    !(oa.zip a.arcs).all (fun (o,e) => o.srcBase == e.source && o.dstBase == e.destination &&
      o.highXor == e.highShift && o.lowXor == e.lowShift) then none else
  let original ← originalBundleAt b code wide cap Q w v h l value
  let eps := orderedEndpoints a v.val h l
  let pins ← eps.mapM fun e => do
    let i ← endpointArc a e
    let arc ← oa[i]?
    let pin := if e.outgoing then arc.srcPin else arc.dstPin
    let f ← original.fields[pin]?
    match f with
    | .active id sh sl _ =>
      if id == i && sh == (if e.outgoing then h else h ^^^ arc.highXor) &&
         sl == (if e.outgoing then l else l ^^^ arc.lowXor) then some pin else none
    | _ => none
  let order := pins ++ (List.range original.fields.length).filter (fun i => !pins.contains i)
  let key ← permuteFields original.tree order
  let lane : Lane := ⟨(key.fields.filter (fun f => f.role == 0)).map Field.width,key⟩
  let _ ← canonicalRoots a v.val h l lane
  pure lane

-- Exact sequential allocation, with old source endpoints tied to the
-- fresh field slices instead of replacing/rewriting the old subtrees.
structure Allocation where
  assembly : Assembly
  ties : List Tie
  sums : List Nat
  freshLayout : List Slice
  deriving Repr

def attachField (ac : Allocation) (ids : List Nat) (f : Field) :
    Option Allocation := do
  if !goodField f || !ids.Nodup ||
    ids.any (fun i => ac.sums.contains i || !ac.assembly.roots.any (fun p => p.2 == i)) then none else
  let ws ← ids.mapM (fun i => ac.assembly.fields[i]?.map Field.width)
  if ws.sum != f.width then none else
  let next := ac.assembly.fields.length
  let ties := (ids.zip ws).zipIdx |>.map fun ((i,w),j) =>
    (⟨⟨i,0,w⟩,⟨next,(ws.take j).sum,w⟩⟩ : Tie)
  let fs := ac.assembly.fields.zipIdx |>.map (fun (old,i) =>
    if ids.contains i then {old with role:=3,value:=0} else old)
  pure ⟨{ac.assembly with fields:=fs++[f]},ac.ties++ties,ac.sums++ids,
    ac.freshLayout++[⟨next,0,f.width⟩]⟩

def finish (ac : Allocation) (level : Nat) : Option Key := do
  if !(ac.assembly.roots.map Prod.snd).all (ac.sums.contains ·) then none else
  let layout := (ac.assembly.layout.filter (fun s => !ac.sums.contains s.field)) ++ ac.freshLayout
  let k : Key := ⟨ac.assembly.fields,ac.assembly.nodes++
    [⟨1,ac.assembly.children,0,layout,ac.ties,ac.sums,[],false,0,emptyLeaf⟩],level⟩
  if admissible k then some k else none

-- Fresh contracted variables are indexed by the actual trunk or
-- individual cut occurrence. Only their values are choices.
inductive FreshWire where
  | trunk (arc group : Nat) (out : Bool) (lane : Nat)
  | cut (arc oldHigh sourceLow : Nat)
  deriving DecidableEq, Repr, Inhabited

def crossingId (a : PublicRepack) (r : IssuedRepack) (as : Assembly)
    (c : Crossing) (out : Bool) (lane : Nat) : Option Nat := do
  let e ← crossingEndpoint a r c out lane
  if endpointArc a e != some c.arc then none else rootAt as e

-- It is the crossing list, grouped in actual trunk branch order,
-- that determines subdivision origins. Each old cut field gets its
-- own fixed padded field, not a single merged cut-coset field.
def allocateGroup (a : PublicRepack) (r : IssuedRepack) (as : Assembly)
    (group lane pad : Nat) (value : FreshWire → Nat) : Option Key := do
  let ts := [true,false].flatMap (fun out => (trunks a r).filter (fun t => t.group == group && t.outgoing == out))
  let initial : Allocation := ⟨as,[],[],[]⟩
  let ac ← ts.foldlM (fun ac t => do
    let ids ← t.branches.flatMap Prod.snd |>.mapM (fun c => crossingId a r as c t.outgoing lane)
    let ws ← ids.mapM (fun i => as.fields[i]?.map Field.width)
    attachField ac ids ⟨0,ws.sum,ws.sum,value (.trunk t.arc group t.outgoing lane)⟩) initial
  let cs := (crossings a r).filter Crossing.cut
  let entries := cs.flatMap fun c =>
    (if c.sourceGroup == group then [(c,true)] else []) ++
    (if c.destinationGroup == group then [(c,false)] else [])
  let ac ← entries.foldlM (fun ac (c,out) => do
    let i ← crossingId a r as c out lane
    let source ← crossingEndpoint a r c true (if out then lane else lane ^^^ c.displacement)
    let f ← as.fields[i]?
    attachField ac [i] ⟨1,f.width,pad,value (.cut c.arc c.oldHigh source.low)⟩) ac
  finish ac 0

def repackGroup (a : PublicRepack) (d : DeclaredScan) (old : Bases)
    (group lane pad : Nat) (value : FreshWire → Nat) : Option Lane := do
  let r ← issueRepack a d
  let ls ← movedTrees a d old group lane
  let as ← gather a ls
  let key ← allocateGroup a r as group lane pad value
  pure ⟨(key.fields.filter (fun f => f.role == 0)).map Field.width,key⟩

-- Consume only issued, exact paid sender records. Sender equality checks
-- all padding bits, and the old arrays are parsed from the actual tape
-- rather than supplied as separate private data.
def checkedRepackArrays (a : PublicRepack) (d : DeclaredScan)
    (short phase recordWidth cap : Nat) (args : List (List (List Bool))) : Option Bases := do
  if args.length != a.baseCount then none else
  (args.zipIdx).mapM fun (tape,b) => do
    let t ← RepackTaskDomain.issue a d short phase recordWidth b cap
    if !RepackTaskDomain.accepts a d t tape then none else
    let ls ← (tape.take a.high).mapM (parseCoset recordWidth a.low)
    pure ls.flatten

def repackFromRecords (a : PublicRepack) (d : DeclaredScan)
    (short phase recordWidth cap group lane pad : Nat)
    (args : List (List (List Bool))) (value : FreshWire → Nat) : Option Lane := do
  let old ← checkedRepackArrays a d short phase recordWidth cap args
  repackGroup a d old group lane pad value

-- Real concatenation table for a trunk's branches.  A local binary
-- vertex connects ordered left/right slices to the allocated combined
-- field, with all three actual active values supplied as contraction
-- variables.  Width-zero fields remain distinct by ID.
def trunkVertex (left right : Nat) (values : Nat × Nat × Nat) : Option Key := do
  let fs : List Field := [⟨0,left,left,values.1⟩,⟨0,right,right,values.2.1⟩,
      ⟨0,left+right,left+right,values.2.2⟩]
  let ss : List Slice := [⟨0,0,left⟩,⟨1,0,right⟩,⟨2,0,left+right⟩]
  let ts : List Tie := [⟨⟨0,0,left⟩,⟨2,0,left⟩⟩,⟨⟨1,0,right⟩,⟨2,left,right⟩⟩]
  let k : Key := ⟨fs,[⟨1,0,0,ss,ts,[],[],false,0,emptyLeaf⟩],0⟩
  if admissible k then some k else none

-- SlotGraph occurrence address: its coordinate is not inferred from
-- the width. The two endpoints of one physical field use the two
-- independently numbered slots of that very arc.
def slotEndpointId (g : SlotGraph) (old : Bases) (f : ActualField) (out : Bool) :
    Option (OldPosition × Nat) := do
  if !slotGood g then none else
  let arc ← g.arcs[f.arc]?
  let p := if out then f.source else f.destination
  if !(coords g).contains f.lane || !(coords g).contains p.coord then none else
  if f.source != ⟨arc.src,f.lane⟩ || f.destination != ⟨arc.dst,move arc f.lane⟩ then none else
  let row ← old[p.base]?
  let j := (coords g).idxOf p.coord
  let l ← row[j]?
  let ids ← activeRootIds l (2*g.d)
  let i ← ids[if out then arc.sourceSlot else g.d+arc.destSlot]?
  let field ← l.tree.fields[i]?
  if f.width != field.width then none else
  pure (p,i)

-- Actual widths derive from the ordered source slot, then must agree
-- with the specifically shifted destination slot, including empty fields.
def slotWidths (g : SlotGraph) (old : Bases) : Option (List (List Nat)) := do
  if !slotGood g || old.length != g.bases ||
    !old.all (fun ls => ls.length == (coords g).length) then none else
  if !old.all (fun row => row.all (fun lane => (activeRootIds lane (2*g.d)).isSome)) then none else
  (g.arcs.zipIdx).mapM fun (arc,i) => do
    ((coords g).zipIdx).mapM fun (c,j) => do
      let row ← old[arc.src]?
      let lane ← row[j]?
      let id ← (activeIds lane.tree)[arc.sourceSlot]?
      let field ← lane.tree.fields[id]?
      let f : ActualField := ⟨i,c,⟨arc.src,c⟩,⟨arc.dst,move arc c⟩,field.width⟩
      let _ ← slotEndpointId g old f true
      let _ ← slotEndpointId g old f false
      pure field.width

structure ShrinkMovement where
  source : OldPosition
  destination : NewPosition
  lane : Lane
  deriving Repr

-- Whole prior trees are sent once by the actual thick/thin placement.
def shrinkMovement (r : ShrinkReport) (old : Bases) (second : Bool) :
    Option (List ShrinkMovement) := do
  let nested ← (old.zipIdx).mapM fun (row,b) => do
    (row.zip (coords r.graph)).mapM fun (l,c) => do
      let p : OldPosition := ⟨b,c⟩
      let dst ← placeOld r.graph r.colors r.offsets second p
      pure ⟨p,dst,l⟩
  pure nested.flatten

-- The selected copy and role determine a real template map fragment.
-- Its demand pins are ordered by actual demand endpoint, then supplies
-- by the actual template edge index. A fragment is not yet the new tree:
-- old demand-piece ties and common across-copy supply subdivision must
-- be installed before it can be assembled at its destination.
structure MapFragment where
  owner : PackedPlanOrigin.PortId
  occurrence : Nat
  copy : Nat
  role : Nat
  destination : NewPosition
  widths : List Nat
  leaf : Node
  deriving Repr

def roleList (p : RolePositions) : List NewPosition :=
  [p.a,p.b,p.c,p.dstar,p.m,p.n]

def exactMapFragments (m : Nat) (r : ShrinkReport) (second : Bool)
    (catalog : List (TemplateDirection × List TemplateTerm))
    (os : List SelectedOccurrence) : Option (List MapFragment) := do
  let nested ← os.zipIdx |>.mapM fun (o,i) => do
    let roles ← roles r second o.demand
    if o.template.copies == 0 then pure [] else
      let norm := demandNormSq [o.demand.aWidth,o.demand.cdWidth] [1/3,1]
      let dr ← catalog.find? fun (dr,_) => dr.rounded.length == 2 &&
        (dr.rounded.zip [o.demand.aWidth,o.demand.cdWidth]).all (fun (v,b) =>
           decide (0 ≤ v && (b : Rat)^2 ≤ v^2*norm))
      let bs ← integralRounded m dr.1.rounded
      let ns ← o.chosenTerms.zipIdx |>.mapM fun (t,j) => do
        if !termShapeOK bs t then none else
        ((roleList roles).zipIdx).mapM fun (pos,k) =>
          let ws := localWidths bs t.supply k
          pure ⟨o.owner,i,j,k,pos,ws,templateLeaf bs t k (List.range ws.length)⟩
      pure ns.flatten
  pure nested.flatten

-- Common source-ordered supply subdivisions, with one address per
-- occurrence, retained edge type and parallel piece.  The two endpoints
-- see the same offsets, including the selector bits, not independently
-- guessed partitions.  The span ordinal is 2*copy for the actual map
-- argument and 2*copy+1 for its replicated selector.
structure CommonSupplyPiece where
  occurrence : Nat
  edge : Nat
  parallel : Nat
  source : NewPosition
  destination : NewPosition
  width : Nat
  parts : List PiecePart
  deriving Repr

def commonSupplyPieces (p0 p' : Rat) (r : ShrinkReport) (second : Bool)
    (os : List SelectedOccurrence) : Option (List CommonSupplyPiece) := do
  let nested ← os.zipIdx |>.mapM fun (o,i) => do
    let ps ← roles r second o.demand
    let fs := retainedFields second ps o.template
    let pieces ← fs.zipIdx |>.mapM fun (f,k) => do
      let edge := if second then k else k+4
      let spans := o.chosenTerms.flatMap (fun t => [t.supply[edge]!,o.template.selectorBits])
      if spans.sum != f.width then none else
      let splits ← splitSupply p0 p' f
      pure ((splits.zipIdx).map fun (s,j) =>
        (⟨i,edge,j,s.source,s.destination,s.width,
          pieceParts spans ((splits.take j).map SupplyField.width).sum s.width⟩ : CommonSupplyPiece))
    pure pieces.flatten
  pure nested.flatten

structure ShrinkInputs where
  widths : List (List Nat)
  movement : List ShrinkMovement
  maps : List MapFragment
  supply : List SupplyField
  subdivisions : List CommonSupplyPiece
  deriving Repr

def checkedShrinkInputs (phase m : Nat) (g : SlotGraph) (old : Bases)
    (advice : FixedAdvice) (catalog : List (TemplateDirection × List TemplateTerm))
    (histograms : List HistogramGuess) (announced : List PackedPlanOrigin.SubstitutionReport)
    (p0 p' : Rat) : Option ShrinkInputs := do
  let widths ← slotWidths g old
  let r ← shrinkingDemands g widths
  let os ← selectedOccurrences phase m r advice catalog histograms
  let fs ← retainedSupply phase m r advice catalog histograms announced p0 p'
  let second := PackedPlanOrigin.placement announced
  let move ← shrinkMovement r old second
  let maps ← exactMapFragments m r second catalog os
  let pieces ← commonSupplyPieces p0 p' r second os
  pure ⟨widths,move,maps,fs,pieces⟩

-- Restoration's port sets are obtained from the original slot procedure,
-- not from externally supplied ordered demand or endpoint lists.
def restoreInputs (phase : Nat) (a : PublicRepack) (old : Bases) :
    Option (Restoration × List PortSetOccurrence) := do
  if !publicGraphOK a || old.length != a.baseCount ||
    !old.all (fun ls => ls.length == a.high*a.low) then none else
  let widths ← a.arcs.zipIdx |>.mapM fun (arc,i) =>
    ((List.range a.high).flatMap fun h => (List.range a.low).map fun l => (h,l)).mapM fun (h,l) => do
      let e : Endpoint := ⟨arc.source,h,l,true,arc.outSlot⟩
      let e' : Endpoint := ⟨arc.destination,h ^^^ arc.highShift,l ^^^ arc.lowShift,false,arc.inSlot⟩
      let ls ← laneAt a old e
      let lt ← laneAt a old e'
      let rs ← canonicalRoots a e.base e.high e.low ls
      let rt ← canonicalRoots a e'.base e'.high e'.low lt
      let (_,si) ← rs.find? (fun q => q.1 == e)
      let (_,ti) ← rt.find? (fun q => q.1 == e')
      if endpointArc a e != some i || endpointArc a e' != some i then none else
      let sf ← ls.tree.fields[si]?
      let tf ← lt.tree.fields[ti]?
      if sf.width == tf.width then some sf.width else none
  let r ← restoreDemands a.baseCount a.d a.high a.low a.arcs widths
  let ps ← restorationOccurrences phase a.baseCount a.d a.high a.low r
  pure (r,ps)

-- Test: equal-valued identical-width slot fields still have separate IDs.
def slotLane : Lane :=
  let ss : List Slice := [⟨0,0,1⟩,⟨1,0,1⟩]
  ⟨[1,1],⟨[⟨0,1,1,0⟩,⟨0,1,1,0⟩],
    [⟨0,0,0,ss,[],[],[],false,0,⟨1,1,0,false,[ss],[[1,1,1,1]]⟩⟩],0⟩⟩

#guard checksRoots testPublic 0 0 0 slotLane [(⟨0,0,0,true,0⟩,0),(⟨0,0,0,false,0⟩,1)]
#guard !checksRoots testPublic 0 0 0 slotLane [(⟨0,0,0,true,0⟩,1),(⟨0,0,0,false,0⟩,0)]
#guard (gather testPublic [(⟨0,0,0,true,0⟩,slotLane),(⟨0,0,0,true,0⟩,slotLane)]).isNone

def testAssembly := gather testPublic [(⟨0,0,0,true,0⟩,slotLane)]
#guard (testAssembly.bind fun a => attachField ⟨a,[],[],[]⟩ [0,1] ⟨1,2,4,4⟩).isNone
#guard (testAssembly.bind fun a => attachField ⟨a,[],[],[]⟩ [0,0] ⟨1,2,4,0⟩).isNone
#guard (testAssembly.bind fun a => attachField ⟨a,[],[],[]⟩ [0,1] ⟨1,2,4,1⟩ >>= (fun ac => finish ac 0)).isSome

def actualFixture : Bases := List.replicate 2 (List.replicate 2 slotLane)
def publicFixture : PublicRepack := {testPublic with X:=12}
def declaredFixture : DeclaredScan :=
  ⟨List.replicate 2 ⟨2,6,18,2⟩,
    (candidates 2 3 [[0]]).map (fun t =>
      actualFixture.map (fun ls => stats 1 2 1 3 2 2 ls t))⟩

#guard (issueRepack publicFixture declaredFixture).isSome
#guard (repackGroup publicFixture declaredFixture actualFixture 0 0 8 (fun _ => 0)).isSome
#guard (repackGroup publicFixture declaredFixture actualFixture 0 0 8 (fun _ => 64)).isNone
#guard (restoreInputs 0 publicFixture actualFixture).isSome
#guard (restoreInputs 0 publicFixture [actualFixture[0]!,[]]).isNone
#guard (trunkVertex 1 2 (1,2,5)).map contraction == some 1
#guard (trunkVertex 1 2 (1,2,4)).map contraction == some 0
#guard (trunkVertex 0 1 (0,1,1)).map contraction == some 1
#guard (trunkVertex 0 1 (1,1,1)).isNone
#guard (permuteFields slotLane.tree [1,0]).map contraction == some 1
#guard (permuteFields slotLane.tree [0,0]).isNone

def fixtureTape : Option (List (List (List Bool))) := do
  (List.range 2).mapM fun b => do
    let t ← RepackTaskDomain.issue publicFixture declaredFixture 16 0 512 b 1000000
    let rs ← cosetRecord 512 [slotLane]
    pure (List.replicate t.lengths.length rs)

#guard (fixtureTape.bind fun args =>
  repackFromRecords publicFixture declaredFixture 16 0 512 1000000 0 0 8 args (fun _ => 0)).isSome
#guard (fixtureTape.bind fun args =>
  repackFromRecords publicFixture declaredFixture 16 0 512 1 0 0 8 args (fun _ => 0)).isNone
#guard (fixtureTape.bind fun args =>
  repackFromRecords publicFixture declaredFixture 16 0 512 1000000 0 0 8
    (args.map (fun tape => tape.map (fun bits => bits.take 511 ++ [true]))) (fun _ => 0)).isNone

def shrinkFixtureOld : Bases :=
  List.replicate 2 (List.replicate (coords shrinkFixture).length slotLane)
def shrinkCatalog : List (TemplateDirection × List TemplateTerm) :=
  [(⟨[1,1],0,[termChoice validTerm]⟩,[validTerm])]

def checkedShrinkFixture (candidate : Bases) : Option ShrinkInputs := do
  let ws ← slotWidths shrinkFixture shrinkFixtureOld
  let r ← shrinkingDemands shrinkFixture ws
  let hs ← r.demands.mapM fun d => do
    let t ← selectTemplate 1 [1/3,1] [d.aWidth,d.cdWidth] (shrinkCatalog.map Prod.fst) [] []
    pure (⟨List.replicate t.copies 0,[t.copies]⟩ : HistogramGuess)
  let occ ← selectedOccurrences 0 1 r fixtureAdvice shrinkCatalog hs
  checkedShrinkInputs 0 1 shrinkFixture candidate fixtureAdvice shrinkCatalog hs
    (occ.map SelectedOccurrence.report) 100 1

def actualShrinkFixture : Option ShrinkInputs := checkedShrinkFixture shrinkFixtureOld

-- The reviewer's previously accepted phantom endpoint fixture.
def malformedLane : Lane :=
  ⟨[1,1],⟨[⟨0,1,1,0⟩,⟨0,1,1,0⟩],
    [⟨0,0,0,[],[],[],[],false,0,⟨1,1,0,false,[[]],[[1]]⟩⟩],0⟩⟩
-- Presence of an ID alone is insufficient: a zero-width sub-slice of
-- a width-one field does not expose the endpoint's entire value.
def sliceLane (ss : List Slice) : Lane :=
  ⟨[1,1],⟨[⟨0,1,1,0⟩,⟨0,1,1,0⟩],
    [⟨0,0,0,ss,[],[],[],false,0,⟨1,1,0,false,[[]],[[1]]⟩⟩],0⟩⟩
def partialLane : Lane := sliceLane [⟨0,1,0⟩,⟨1,0,1⟩]
def repeatedLane : Lane := sliceLane [⟨0,0,1⟩,⟨0,0,1⟩,⟨1,0,1⟩]
def emptyWidthLane : Lane :=
  let ss : List Slice := [⟨0,0,0⟩,⟨1,0,0⟩]
  ⟨[0,0],⟨[⟨0,0,0,0⟩,⟨0,0,0,0⟩],
    [⟨0,0,0,ss,[],[],[],false,0,⟨1,1,0,false,[ss],[[1]]⟩⟩],0⟩⟩
def repeatedOld (l : Lane) : Bases :=
  List.replicate 2 (List.replicate (coords shrinkFixture).length l)
def firstActual : ActualField :=
  let a := shrinkFixture.arcs[0]!
  let c := (coords shrinkFixture)[0]!
  ⟨0,c,⟨a.src,c⟩,⟨a.dst,move a c⟩,1⟩
#guard admissible malformedLane.tree && admissible partialLane.tree && admissible repeatedLane.tree
#guard [malformedLane,partialLane,repeatedLane].all (fun l => (canonicalRoots testPublic 0 0 0 l).isNone)
#guard [malformedLane,partialLane,repeatedLane].all
  (fun l => (slotEndpointId shrinkFixture (repeatedOld l) firstActual true).isNone &&
    (slotEndpointId shrinkFixture (repeatedOld l) firstActual false).isNone)
#guard [malformedLane,partialLane,repeatedLane].all
  (fun l => (slotWidths shrinkFixture (repeatedOld l)).isNone)
#guard (repeatedOld malformedLane).flatten.length == 256
#guard (checkedShrinkFixture (repeatedOld malformedLane)).isNone
#guard (checkedShrinkFixture (repeatedOld partialLane)).isNone
#guard (checkedShrinkFixture (repeatedOld repeatedLane)).isNone
#guard (activeRootIds emptyWidthLane 2) == some [0,1]
#guard (slotWidths shrinkFixture (repeatedOld emptyWidthLane)).isSome
#guard (slotEndpointId shrinkFixture shrinkFixtureOld firstActual true).isSome
#guard (slotEndpointId shrinkFixture shrinkFixtureOld firstActual false).isSome

#guard (slotWidths shrinkFixture shrinkFixtureOld).isSome
#guard (slotWidths shrinkFixture [shrinkFixtureOld[0]!,[]]).isNone
#guard (actualShrinkFixture.map (fun s => s.movement.length)) == some 256
#guard (actualShrinkFixture.map (fun s => s.maps.length > 0 && s.supply.length > 0)) == some true
#guard (actualShrinkFixture.map (fun s => s.subdivisions.map CommonSupplyPiece.width == s.supply.map SupplyField.width)) == some true

-- A real typed source block with outgoing pin 1 and incoming pin 0.
-- Distinct source values make the normalization's direction observable.
open PackedSourceInterface in
def reversedPinBlock : Block 2 :=
  ⟨2,fun _ => 2,2,
    fun (e,dst) => ⟨if dst then ⟨1-e.val,by omega⟩ else e,
      if dst then 0 else 1⟩,
    fun _ => 0,fun _ => []⟩

def edgeValue : OriginalField → Nat
  | .active e _ _ _ => e
  | _ => 0

#guard (originalBundleAt reversedPinBlock [] 16 100 1 1 ⟨0,by decide⟩ 0 0 edgeValue).map
  (fun b => b.tree.fields.map Field.value) == some [1,0]
#guard (originalLane reversedPinBlock [] testPublic 16 100 1 1 ⟨0,by decide⟩ 0 0 edgeValue).map
  (fun l => l.tree.fields.map Field.value) == some [0,1]

-- Exact registered width-two original bundles, with the same reversed
-- pair of source pins and a nontrivial within-bundle XOR displacement.
open PackedSourceInterface in
def reversedPinBlock4 (dx : BitVec 2) : Block 4 :=
  ⟨2,fun _ => 2,2,
    fun (e,dst) => ⟨if dst then ⟨1-e.val,by omega⟩ else e,
      if dst then 0 else 1⟩,
    fun _ => dx,fun _ => []⟩

def wideOriginal (dx : BitVec 2) : Option OriginalBundle :=
  originalBundleAt (reversedPinBlock4 dx) [] 16 100 2 2 ⟨0,by change 0 < 2; decide⟩ 0 0 edgeValue

def wideLane (dx : BitVec 2) : Option Lane :=
  originalLane (reversedPinBlock4 dx) [] testPublic 16 100 2 2
    ⟨0,by change 0 < 2; decide⟩ 0 0 edgeValue

#guard publicGraphOK testPublic
#guard (wideOriginal 0).map (fun b => b.tree.nodes.getLast!.layout.map
  (fun s => (s.field,s.start,s.width))) == some [(0,0,1),(1,0,1),(0,1,1),(1,1,1)]
#guard (wideLane 0).map (fun l => l.tree.nodes.getLast!.layout.map
  (fun s => (s.field,s.start,s.width))) == some [(1,0,1),(0,0,1),(1,1,1),(0,1,1)]
#guard (wideOriginal 1).map (fun b => b.tree.nodes.getLast!.layout.map
  (fun s => (s.field,s.start,s.width))) == some [(0,1,1),(1,0,1),(0,0,1),(1,1,1)]
#guard (wideLane 1).map (fun l => l.tree.nodes.getLast!.layout.map
  (fun s => (s.field,s.start,s.width))) == some [(1,1,1),(0,0,1),(1,0,1),(0,1,1)]
#guard (wideLane 1).map (fun l => l.widths) == some [2,2]
#guard (wideLane 1).map (fun l => l.tree.fields.map Field.value) == some [0,1]
#guard (wideLane 1).bind (fun l => canonicalRoots testPublic 0 0 0 l) ==
  some [(⟨0,0,0,true,0⟩,0),(⟨0,0,0,false,0⟩,1)]
#guard (wideLane 1).map (fun l => l.tree.nodes.getLast!.leaf.slices) ==
  (wideOriginal 1).map (fun b => b.tree.nodes.getLast!.leaf.slices.map
    (List.map (renameSlice fun i => [1,0].idxOf i)))
#guard (wideLane 1).map (fun l => contraction l.tree) ==
  (wideOriginal 1).map (fun b => contraction b.tree)
#guard ((wideLane 1).bind (fun l => gather testPublic [(⟨0,0,0,true,0⟩,l)])).map
  (fun a => a.layout.map (fun s => (s.field,s.start,s.width))) ==
  some [(1,1,1),(0,0,1),(1,0,1),(0,1,1)]

-- Interval checks exclude holes, overlap, spurious empty pieces, and
-- absent/repeated zero-width identities; arbitrary translated order is
-- valid but is never used to reorder the actual data.
#guard rootFieldCovered [⟨0,2,2⟩,⟨0,0,2⟩] 0 4
#guard !rootFieldCovered [⟨0,0,1⟩,⟨0,2,1⟩] 0 3
#guard !rootFieldCovered [⟨0,0,2⟩,⟨0,1,2⟩] 0 3
#guard !rootFieldCovered [⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] 0 2
#guard !rootFieldCovered [] 0 0
#guard !rootFieldCovered [⟨0,0,0⟩,⟨0,0,0⟩] 0 0
#guard rootFieldCovered [⟨0,0,0⟩] 0 0

#print axioms coversIntervals
#print axioms rootFieldCovered
#print axioms typedEndpoint
#print axioms commonSupplyPieces
#print axioms originalRootIds
#print axioms originalLane
#print axioms permuteFields
#print axioms activeRootIds
#print axioms canonicalRoots
#print axioms crossingEndpoint
#print axioms movedTrees
#print axioms gather
#print axioms attachField
#print axioms allocateGroup
#print axioms repackGroup
#print axioms slotEndpointId
#print axioms slotWidths
#print axioms checkedShrinkInputs
#print axioms restoreInputs
#print axioms checkedRepackArrays
#print axioms repackFromRecords
#print axioms trunkVertex
end SourceFieldTreeComposition
