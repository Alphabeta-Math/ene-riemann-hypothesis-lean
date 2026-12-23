import Personal.PackedTaskCodeBinding

/- Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
CC BY 4.0, §A.5 pp. 98–103, Repacking; From distances to widths;
Reports and tasks; §A.6. Finite exhaustive specification for the repacking
scan and a checked-input specialized compiler. No resource or full phase
generation theorem.
Inspiration consulted at OpenAI/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2
(Lean Apache-2.0): OAI/Computability/VPVNP/CompressorRecordsBundleKeys.lean
(numericKey, numericBucket), CompressorRecordsBundleRAM.lean (visit, readAddress,
bucket, key), CompressorRecordsShrink.lean (row, decode), SlotPacking.lean
(PackingData placement, C, D). Source order below adopts the mixed-radix key
idea in independent Nat tuples; the OpenAI RAM model has additional opcodes,
so no RAM proof or code is imported. See provenance notes for exact blobs. -/
namespace PackedPhaseCompiler
open PackedSourceInterface PackedPlanOrigin PackedKeyDictionaryDefinitions PackedTaskCodeBinding
set_option autoImplicit false

-- First high bits are interpreted as the low-significance coordinates of
-- the high-index integer, consistently throughout this local representation.
def powTwo (x : Nat) : Bool := x > 0 && x == 2^x.log2
def laneIndices (high low : Nat) : List (Nat × Nat) :=
  (List.range high).flatMap fun g => (List.range low).map fun l => (g,l)

-- Finite field multiplication from a binary polynomial reduction mask.
-- Require each nonzero multiplier to permute the high indices.
def gfMul (high polynomial a b : Nat) : Nat :=
  ((List.range high.log2).foldl (fun (acc,x) i =>
    (if b.testBit i then acc ^^^ x else acc,
     if 2*x < high then 2*x else (2*x) ^^^ polynomial))
    (0,a)).1

structure Affine where
  a : Nat
  b : Nat
  columns : List Nat
  deriving DecidableEq, Repr

def shear (cs : List Nat) (g : Nat) : Nat :=
  (cs.zipIdx).foldl (fun acc (c,i) => if g.testBit i then acc ^^^ c else acc) 0

def image (high polynomial : Nat) (t : Affine) (gl : Nat × Nat) : Nat × Nat :=
  (gfMul high polynomial t.a gl.1 ^^^ t.b, gl.2 ^^^ shear t.columns gl.1)

def validMultiplier (high poly a : Nat) : Bool :=
  let xs := (List.range high).map (gfMul high poly a)
  xs.Nodup && xs.all (· < high)

def candidates (high _poly : Nat) (shears : List (List Nat)) : List Affine :=
  ((List.range high).drop 1).flatMap fun a =>
    (List.range high).flatMap fun b => shears.map fun cs => ⟨a,b,cs⟩

-- Original per-lane arrays: widths on actual incidences and old trees.
structure Lane where
  widths : List Nat
  tree : Key
  deriving DecidableEq, Repr, Inhabited

def load (m : Nat) (lane : Lane) : Nat := m + lane.widths.sum

abbrev Bases := List (List Lane)
abbrev Edge := Nat × Nat

def neighbors (edges : List Edge) (v : Nat) : List Nat :=
  edges.filterMap fun (a,b) => if a == v then some b else if b == v then some a else none

def reachable (edges : List Edge) (v : Nat) : Nat → List Nat
  | 0 => [v]
  | k+1 => let old := reachable edges v k
           (old ++ old.flatMap (neighbors edges)).eraseDups

def baseMean (m : Nat) (ls : List Lane) : Rat :=
  ((ls.map (load m)).sum : Rat) / ls.length

def nu (m d : Nat) (x : Rat) (bases : Bases) (edges : List Edge) (v : Nat) : Rat :=
  (List.range bases.length).foldl (fun acc k =>
    (reachable edges v k).foldl (fun best u =>
      max best (baseMean m bases[u]! / (4*d : Rat)^k)) acc) x

def groupSize (R : Nat) (x v : Rat) : Nat :=
  ((List.range (R.log2+1)).filter (fun i => decide ((2^i : Rat)*v ≤ R*x))).foldl
    (fun _ i => 2^i) 0

def laneAt (low : Nat) (ls : List Lane) (gl : Nat × Nat) : Lane :=
  ls[gl.1*low+gl.2]!

def slices (high low R : Nat) : List (List (Nat × Nat)) :=
  (List.range R).map fun r => (laneIndices high low).filter fun gl => gl.1 % R == r

def groups (high low t : Nat) : List (List (Nat × Nat)) :=
  (laneIndices (high/t) low).map fun (g,l) =>
    (List.range t).map fun i => (g*t+i,l)

def stats (m high low poly R t : Nat) (ls : List Lane) (a : Affine) : CandidateBaseReport :=
  let raw := ls.map (load m)
  let changed := fun gl => load m (laneAt low ls (image high poly a gl))
  ⟨⟨ls.length,raw.sum,(raw.map (·^2)).sum,t⟩,
    (slices high low R).map (fun sl => ⟨sl.length,(sl.map changed).sum⟩),
    ((groups high low t).map fun gr => (gr.map changed).sum^2).sum⟩

deriving instance Inhabited for BaseReport
deriving instance Inhabited for CandidateBaseReport

structure Scan where
  transform : Affine
  reports : List CandidateBaseReport
  deriving Repr

def passes (x D : Rat) (R high n : Nat) (M2sq : Rat) (s : Scan) : Bool :=
  decide (((s.reports.filter (exceptional x)).length : Rat)*high ≤
    4*D^2*R^2*s.reports.length) &&
  decide ((s.reports.map centeredTotal).sum ≤ 8*n*M2sq)

def character (low v mask : Nat) : Int :=
  if ((List.range low.log2).filter fun i => v.testBit i && mask.testBit i).length % 2 == 0
    then 1 else -1

-- Check the actual finite small-bias shear list rather than assume it.
def smallBias (high low R : Nat) (ms : List (List Nat)) : Bool :=
  !ms.isEmpty && ((List.range high).drop 1).all (fun g =>
    ((List.range low).drop 1).all fun mask =>
      R*((ms.map fun cols => character low (shear cols g) mask).sum).natAbs ≤ ms.length)

structure RepackInput where
  m : Nat
  d : Nat
  high : Nat
  low : Nat
  R : Nat
  poly : Nat
  x : Rat
  D : Rat
  bases : Bases
  edges : List Edge
  shears : List (List Nat)

structure RepackResult where
  sizes : List Nat
  scans : List Scan
  selected : Scan
  exceptionalBases : List Nat
  oldGroups : List (Nat × List (List (Nat × Nat)))
  deriving Repr

-- The reference is a separate public quantity in (mp:mix).  The
-- existing finite input record stores x; when no explicit X is passed,
-- its reference is necessarily n*x.  The M1 check is pointwise over base
-- means, and the M2 check uses squares (nonnegative loads and D*x).
def positionCount (r : RepackInput) : Nat :=
  r.bases.length*r.high*r.low

def referenceX (r : RepackInput) : Rat := positionCount r * r.x

def rmsSquared (r : RepackInput) : Rat :=
  ((r.bases.flatten.map fun l => load r.m l ^ 2).sum : Rat) / positionCount r

def loadDomain (r : RepackInput) (X : Rat) : Bool :=
  decide (0 < positionCount r) &&
  decide (r.x * positionCount r = X) &&
  decide (((r.bases.flatten.map (load r.m)).sum : Rat) ≤ X) &&
  r.bases.all (fun ls => decide (((ls.map (load r.m)).sum : Rat) ≤ ls.length*r.D*r.x)) &&
  decide (((r.bases.flatten.map fun l => load r.m l ^ 2).sum : Rat) ≤ positionCount r * (r.D*r.x)^2)

-- This is the finite checked-input repack scan. It checks the numeric
-- starting-load domain, not the construction of the prior round, public
-- graph, finite-field polynomial, shear advice or the induced source tasks.
def repackWithReference (r : RepackInput) (X : Rat) : Option RepackResult := do
  if !(powTwo r.high && powTwo r.low && powTwo r.R) || r.R > r.high || r.R < 2 ||
    r.d == 0 || r.bases.isEmpty || r.shears.isEmpty || r.x ≤ 0 ||
    r.D < 1 || r.x < r.m || (r.R : Rat) < r.D^2 ||
    !smallBias r.high r.low r.R r.shears ||
    !r.bases.all (fun ls => ls.length == r.high*r.low) ||
    !r.edges.all (fun (a,b) => a < r.bases.length && b < r.bases.length) ||
    !((List.range r.high).drop 1).all (validMultiplier r.high r.poly) ||
    !r.shears.all (fun cs => cs.length == r.high.log2 && cs.all (· < r.low)) ||
    !loadDomain r X
    then none else
  let sizes := (List.range r.bases.length).map fun v =>
    groupSize r.R r.x (nu r.m r.d r.x r.bases r.edges v)
  if !sizes.all (fun t => t > 0 && r.R % t == 0) then none else
  let scans := (candidates r.high r.poly r.shears).map fun a =>
    ⟨a,(r.bases.zip sizes).map fun (ls,t) => stats r.m r.high r.low r.poly r.R t ls a⟩
  let n := positionCount r
  let M2sq := rmsSquared r
  let selected ← scans.find? (passes r.x r.D r.R r.high n M2sq)
  let ex := (List.range r.bases.length).filter fun v =>
    exceptional r.x selected.reports[v]!
  let oldGroups := sizes.zipIdx |>.map fun (t,v) =>
    (v,(groups r.high r.low t).map (List.map (image r.high r.poly selected.transform)))
  pure ⟨sizes,scans,selected,ex,oldGroups⟩

-- Convenience entry point for the x-only input: define X=n*x exactly.
-- For source data with a separately supplied X, use repackWithReference.
def repack (r : RepackInput) : Option RepackResult :=
  repackWithReference r (referenceX r)

-- The checked finite decision and all candidate reports must match, not only
-- the winning transform. This checks the finite exhaustive reference.
def verifyRepackWithReference (r : RepackInput) (X : Rat)
    (announced : List (Affine × List CandidateBaseReport)) (chosen : Affine) : Bool :=
  match repackWithReference r X with
  | none => false
  | some result =>
    announced == result.scans.map (fun s => (s.transform,s.reports)) &&
    chosen == result.selected.transform

def verifyRepack (r : RepackInput) (announced : List (Affine × List CandidateBaseReport))
    (chosen : Affine) : Bool :=
  verifyRepackWithReference r (referenceX r) announced chosen

-- Initial active wire map is finite upstream Plan data indexed by original
-- edge and source high coset. An open pin reads its original interval.
-- For an incoming arc, invert its lane XOR displacement; for outgoing
-- arcs use source order. Verify actual Plan port ownership by lookup.
def originalPin {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (task : Fin (tasksOf p))
    (wireMap : Fin (linkCount b) → Fin U → Fin (wiresOf p))
    (v : Fin (baseSize b)) (pin : Fin (valence b v)) (high : Fin U)
    (start w : Nat) : Option Field := do
  let edges := (List.ofFn fun e : Fin (linkCount b) =>
    [(e,false),(e,true)]).flatten.filter fun (e,endFlag) =>
      let port := endAt b (e,endFlag)
      decide (port = ⟨v,pin⟩)
  if edges.length > 1 || start+w > Q || w == 0 then none else
  let args := arguments p short x path task
  let order := (taskOf p task).2.2.2
  match edges with
  | [] =>
    let index ← (order.zipIdx).find? fun (tok,_) =>
      match tok with
      | .inl (openPort,j) => decide (openPort.val = ⟨v,pin⟩) && j == high
      | _ => false
    let row ← args[index.2]?
    if row.length != Q then none else
    pure ⟨2,w,w,fromBits ((row.drop start |>.take w).map (· != 0))⟩
  | [(e,endFlag)] =>
    let shift := (b.2.2.2.2.1 e).toNat
    let sourceHigh := if endFlag then high.val ^^^ (shift/Q) else high.val
    if hh : sourceHigh < U then
      let wire := wireMap e ⟨sourceHigh,hh⟩
      let index ← (order.zipIdx).find? fun (tok,_) =>
        match tok with
        | .inr (e',side) => e' == wire && side == endFlag
        | _ => false
      let row ← args[index.2]?
      let inds := (List.range w).map fun j =>
        if endFlag then (start+j) ^^^ (shift%Q) else start+j
      if row.length != Q || !inds.all (· < Q) then none else
      pure ⟨0,w,w,fromBits (inds.map fun j => row[j]! != 0)⟩
    else none
  | _ => none

def originalBundle {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (task : Fin (tasksOf p))
    (wireMap : Fin (linkCount b) → Fin U → Fin (wiresOf p))
    (evaluator : Code) (wide cap : Nat)
    (v : Fin (baseSize b)) (high : Fin U) (start w : Nat) (uniform : Bool) : Option Lane := do
  if !powTwo w || !powTwo Q || Q*U != H || start+w > Q then none else
  let fields ← (List.ofFn fun pin : Fin (valence b v) => pin).mapM
    (fun pin => originalPin p short x path task wireMap v pin high start w)
  let slices := (List.range w).map fun j =>
    (List.range fields.length).map fun id => ⟨id,j,1⟩
  let first := high.val*Q+start
  if uniform && !(List.range w).all (fun i =>
      rowTable b evaluator wide cap v (first+i) == rowTable b evaluator wide cap v first)
    then none else
  let leaf := initialLeaf b evaluator wide cap v first w 0 slices uniform
  let node : Node := ⟨0,0,0,slices.flatten,[],[],[],false,0,leaf⟩
  let key : Key := ⟨fields,[node],0⟩
  if admissible key then pure ⟨(fields.filter (fun f => f.role == 0)).map Field.width,key⟩
  else none

-- Generate every original bundle before the first mixing scan. The task
-- owning each original coset is selected by the finite upstream plan.
def originalArrays {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (taskOfCoset : Fin (baseSize b) → Fin U → Fin (tasksOf p))
    (wireMap : Fin (linkCount b) → Fin U → Fin (wiresOf p))
    (evaluator : Code) (wide cap w : Nat) (uniform : Bool) : Option Bases := do
  if !powTwo w || !powTwo Q || Q % w != 0 then none else
  (List.ofFn fun v : Fin (baseSize b) => v).mapM fun v =>
    ((List.ofFn fun high : Fin U => high).flatMap fun high =>
      (List.range (Q/w)).map fun j => (high,j*w)).mapM fun (high,start) =>
        originalBundle p short x path (taskOfCoset v high) wireMap evaluator wide cap v high start w uniform

-- Actual old arc intersections in the source order, using original
-- binary translations. Exceptional endpoints identify the cut occurrences.
structure Arc where
  source : Nat
  destination : Nat
  outSlot : Nat
  inSlot : Nat
  highShift : Nat
  lowShift : Nat
  deriving DecidableEq, Repr, Inhabited

structure Intersection where
  arc : Nat
  sourceGroup : Nat
  destinationGroup : Nat
  members : List (Nat × Nat)
  cut : Bool
  deriving DecidableEq, Repr

def intersections (r : RepackInput) (out : RepackResult) (arcs : List Arc) :
    Option (List Intersection) := do
  if !arcs.all (fun a => a.source < r.bases.length &&
      a.destination < r.bases.length && a.highShift < r.high && a.lowShift < r.low)
    then none else
  pure ((arcs.zipIdx).flatMap fun (a,id) =>
    let src := out.oldGroups[a.source]!.2
    let dst := out.oldGroups[a.destination]!.2
    src.zipIdx |>.flatMap fun (ss,si) =>
      dst.zipIdx |>.filterMap fun (ds,di) =>
        let members := ss.filter fun (g,l) =>
          ds.contains (g ^^^ a.highShift,l ^^^ a.lowShift)
        if members.isEmpty then none else
          some ⟨id,si,di,members,
            out.exceptionalBases.contains a.source || out.exceptionalBases.contains a.destination⟩)

-- The source shrinking step, §A.5 "A step decreasing energy".
-- A finite graph has numbered source and destination slots and XOR
-- translations specified in its lane coordinates (U,i,j,g).
structure Coordinate where
  colors : Nat
  slot : Nat
  tag : Nat
  remaining : Nat
  deriving DecidableEq, Repr, Inhabited

structure SlotArc where
  src : Nat
  dst : Nat
  sourceSlot : Nat
  destSlot : Nat
  shift : Coordinate
  deriving DecidableEq, Repr, Inhabited

structure SlotGraph where
  bases : Nat
  d : Nat
  tags : Nat
  rest : Nat
  arcs : List SlotArc
  deriving Repr

def slotGood (g : SlotGraph) : Bool :=
  powTwo g.d && powTwo g.tags && powTwo g.rest &&
  g.tags > 2*g.d*((g.d+1)+(g.d+1)^2) &&
  g.arcs.all (fun a => a.src < g.bases && a.dst < g.bases && a.src != a.dst &&
    a.sourceSlot < g.d && a.destSlot < g.d && a.shift.colors < 2^(2*g.d+1) &&
    a.shift.slot < g.d && a.shift.tag < g.tags && a.shift.remaining < g.rest) &&
  (List.range g.bases).all (fun v =>
    (List.range g.d).all fun i =>
      (g.arcs.filter (fun a => a.src == v && a.sourceSlot == i)).length == 1 &&
      (g.arcs.filter (fun a => a.dst == v && a.destSlot == i)).length == 1)

def colors (g : SlotGraph) : Option (List Nat) :=
  (List.range g.bases).foldlM (fun prior v => do
    let adj := neighbors (g.arcs.map fun a => (a.src,a.dst)) v
    let c ← (List.range (2*g.d+1)).find? fun c =>
      !(adj.filter (· < prior.length)).any (fun u => prior[u]! == c)
    pure (prior++[c])) []

def outgoingTag (g : SlotGraph) (v : Nat) : List Nat :=
  0 :: (g.arcs.filter (fun a => a.src == v)).map (fun a => a.shift.tag)

def incidentTag (g : SlotGraph) (v : Nat) : List (Nat × Nat) :=
  g.arcs.filterMap fun a => if a.src == v then some (a.dst,a.shift.tag)
    else if a.dst == v then some (a.src,a.shift.tag) else none

def offsets (g : SlotGraph) : Option (List Nat) :=
  (List.range g.bases).foldlM (fun prior v => do
    let phi ← (List.range g.tags).find? fun phi =>
      (incidentTag g v).all fun (u,tau) =>
        !(outgoingTag g v).any (fun l => phi == tau ^^^ l) &&
        (u ≥ v || !(outgoingTag g v).any (fun l =>
          (outgoingTag g u).any (fun l' => (phi ^^^ prior[u]!) == (tau ^^^ l ^^^ l'))))
    pure (prior++[phi])) []

def coords (g : SlotGraph) : List Coordinate :=
  (List.range (2^(2*g.d+1))).flatMap fun u =>
    (List.range g.d).flatMap fun i =>
      (List.range g.tags).flatMap fun j =>
        (List.range g.rest).map fun k => ⟨u,i,j,k⟩

def move (a : SlotArc) (c : Coordinate) : Coordinate :=
  ⟨c.colors ^^^ a.shift.colors,c.slot ^^^ a.shift.slot,
    c.tag ^^^ a.shift.tag,c.remaining ^^^ a.shift.remaining⟩

structure OldPosition where
  base : Nat
  coord : Coordinate
  deriving DecidableEq, Repr, Inhabited

structure NewPosition where
  base : Nat
  tag : Nat
  remaining : Nat
  deriving DecidableEq, Repr, Inhabited

structure BundleId where
  arc : Nat
  tag : Nat
  remaining : Nat
  deriving DecidableEq, Repr, Inhabited

def thick (cs : List Nat) (p : OldPosition) : Bool :=
  p.coord.colors.testBit cs[p.base]!

def assigned (g : SlotGraph) (phis : List Nat) (p : OldPosition) : Option BundleId := do
  let (_,i) ← g.arcs.zipIdx.find? fun (a,_) => a.src == p.base && a.sourceSlot == p.coord.slot
  pure ⟨i,p.coord.tag ^^^ phis[p.base]!,p.coord.remaining⟩

def startBundle (g : SlotGraph) (id : BundleId) : NewPosition :=
  ⟨g.arcs[id.arc]!.src,id.tag,id.remaining⟩

def endBundle (g : SlotGraph) (id : BundleId) : NewPosition :=
  let a := g.arcs[id.arc]!
  ⟨a.dst,id.tag ^^^ a.shift.tag,id.remaining ^^^ a.shift.remaining⟩

def placeOld (g : SlotGraph) (cs phis : List Nat) (second : Bool)
    (p : OldPosition) : Option NewPosition :=
  if thick cs p then some ⟨p.base,p.coord.tag,p.coord.remaining⟩ else do
    let id ← assigned g phis p
    pure (if second then endBundle g id else startBundle g id)

structure ActualField where
  arc : Nat
  lane : Coordinate
  source : OldPosition
  destination : OldPosition
  width : Nat
  deriving DecidableEq, Repr, Inhabited

def fieldsAt (g : SlotGraph) (widths : List (List Nat)) : Option (List ActualField) :=
  if widths.length != g.arcs.length || !widths.all (fun w => w.length == (coords g).length)
    then none else
  some (g.arcs.zipIdx.flatMap fun (a,i) =>
    (coords g).zipIdx.map fun (c,j) =>
      ⟨i,c,⟨a.src,c⟩,⟨a.dst,move a c⟩,widths[i]![j]!⟩)

def thinSource (cs : List Nat) (f : ActualField) : OldPosition :=
  if thick cs f.source then f.destination else f.source

def thinOther (cs : List Nat) (f : ActualField) : OldPosition :=
  if thick cs f.source then f.source else f.destination

structure DemandPair where
  bundle : BundleId
  cPort : ActualField
  aWidth : Nat
  cdWidth : Nat
  deriving Repr

-- Adapted order idea from OpenAI's CompressorRecordsBundleKeys.numericKey:
-- remove the common residual lane and retain normalized source coordinates,
-- source outgoing slot, mask, slot label. This defines an explicit relative
-- order independent of the public arc list's enumeration.
def relativeOrderKey (g : SlotGraph) (f : ActualField) : Nat :=
  let c := f.lane
  let a := g.arcs[f.arc]!
  (((a.src*g.tags+c.tag)*g.d+a.sourceSlot)*2^(2*g.d+1)+c.colors)*g.d+c.slot

def orderedFields (g : SlotGraph) (fs : List ActualField) : List ActualField :=
  fs.mergeSort (fun a b => relativeOrderKey g a ≤ relativeOrderKey g b)

-- Each AB bundle's full source-ordered width is divided among exactly
-- Q_d ordered CD fields, counted rather than chosen independently.
def demands (g : SlotGraph) (cs phis : List Nat) (fs : List ActualField) :
    Option (List DemandPair) := do
  let bundleIds := (List.range g.arcs.length).flatMap fun i =>
    (List.range g.tags).flatMap fun j => (List.range g.rest).map fun k =>
      (⟨i,j,k⟩ : BundleId)
  let qd := 3*(2^(2*g.d+1)*g.d)/4
  let pairs ← bundleIds.mapM fun id => do
    let ab := orderedFields g <| fs.filter fun f => f.arc == id.arc && f.lane.tag == id.tag &&
      f.lane.remaining == id.remaining && thick cs f.source && thick cs f.destination
    let others := orderedFields g <| fs.filter fun f =>
      !(thick cs f.source && thick cs f.destination) &&
      assigned g phis (thinSource cs f) == some id
    if others.length != qd || qd == 0 then none else
    let total := (ab.map ActualField.width).sum
    pure (others.zipIdx.map fun (f,i) =>
      ⟨id,f,total/qd+(if i < total%qd then 1 else 0),f.width⟩)
  pure pairs.flatten

structure ShrinkReport where
  graph : SlotGraph
  colors : List Nat
  offsets : List Nat
  demands : List DemandPair

def shrinkingDemands (g : SlotGraph) (widths : List (List Nat)) : Option ShrinkReport := do
  if !slotGood g then none else
  let cs ← colors g
  let phis ← offsets g
  let fs ← fieldsAt g widths
  let ds ← demands g cs phis fs
  pure ⟨g,cs,phis,ds⟩

-- All six roles, with D* following the actual thick/thin old placement.
structure RolePositions where
  a : NewPosition
  b : NewPosition
  c : NewPosition
  dstar : NewPosition
  m : NewPosition
  n : NewPosition
  deriving DecidableEq, Repr

def roles (r : ShrinkReport) (second : Bool) (d : DemandPair) :
    Option RolePositions := do
  let a := startBundle r.graph d.bundle
  let b := endBundle r.graph d.bundle
  let c ← placeOld r.graph r.colors r.offsets second (thinSource r.colors d.cPort)
  let dst ← placeOld r.graph r.colors r.offsets second (thinOther r.colors d.cPort)
  if dst == a || dst == b then none else
  pure ⟨a,b,c,dst,if second then dst else a,if second then b else dst⟩

-- Demand widths: ordered concatenation divided evenly, with surplus
-- at the beginning. Each matching CD occurrence has one paired piece.
def divideBundle (width count : Nat) : List Nat :=
  (List.range count).map fun i => width/count + if i < width%count then 1 else 0

structure Choice where
  widthsOne : List Nat
  widthsTwo : List Nat
  correction : Nat -- 0 ordinary, 1 high, 2 low
  exponent : Int
  deriving DecidableEq, Repr, Inhabited

structure TemplateInput where
  demand : List Nat
  copies : Nat
  selectorBits : Nat
  choices : List Choice
  selector : List Nat
  announced : List Nat
  deriving Repr

def counts (n : Nat) (xs : List Nat) : List Nat :=
  (List.range n).map fun j => (xs.filter (· == j)).length

def demandNormSq (bs : List Nat) (masses : List Rat) : Rat :=
  ((bs.zip masses).map fun (b,p) => (b : Rat)^2/p).sum

structure TemplateDirection where
  rounded : List Rat
  selectorBits : Nat
  choices : List Choice
  deriving Repr

-- Finite advice catalog represents the chosen rational net and its
-- actual template term tables. Selection compares squares without
-- evaluating square roots, and chooses the first adequate grid vector.
def selectTemplate (m : Nat) (masses : List Rat) (bs : List Nat)
    (catalog : List TemplateDirection) (selector announced : List Nat) : Option TemplateInput := do
  if m == 0 || masses.length != bs.length || !masses.all (fun p => decide (0 < p))
    then none else
  let norm := demandNormSq bs masses
  if norm == 0 then
    if selector.isEmpty && announced.isEmpty then pure ⟨bs,0,0,[],[],[]⟩ else none
  else
    let dir ← catalog.find? fun e =>
      e.rounded.length == bs.length && (e.rounded.zip bs).all (fun (v,b) =>
        decide (0 ≤ v && (b : Rat)^2 ≤ v^2*norm))
    -- A rational upper bound for sqrt(norm)/m keeps the search finite
    -- even with very small positive masses.
    let upper := norm.num.natAbs + norm.den + 1
    let copies ← (List.range (upper+1)).find? fun k => decide (norm ≤ (k*m : Nat)^2)
    if !((dir.rounded.zip bs).all (fun (v,b) => decide ((b : Rat) ≤ copies*m*v)))
      then none else
    pure ⟨bs,copies,dir.selectorBits,dir.choices,selector,announced⟩

def supplyMasses : List Rat := [8/31,4/31,40/93,16/31]
def copyTotals (p : TemplateInput) (f : Choice → List Nat) : List Nat :=
  let chosen := p.selector.map fun j => p.choices[j]!
  (List.range 4).map fun i =>
    (chosen.map (fun c => (f c)[i]!)).sum + p.selectorBits*p.copies

-- Histograms checked from the actual selector witness, with ordered
-- selector replicated on each supply edge. Energy One uses group two
-- (group one is local in placement one); vice versa for placement two.
def occurrenceStats (p : TemplateInput) (m : Nat) : Option SubstitutionReport := do
  if p.selector.length != p.copies || !p.selector.all (· < p.choices.length) ||
    !p.choices.all (fun c => c.correction < 3 && c.widthsOne.length == 4 &&
      c.widthsTwo.length == 4) ||
    p.choices.length > 2^p.selectorBits ||
    counts p.choices.length p.selector != p.announced then none else
  let chosen := p.selector.map fun j => p.choices[j]!
  let groupOne := copyTotals p Choice.widthsOne
  let groupTwo := copyTotals p Choice.widthsTwo
  pure ⟨p.announced,demandNormSq groupTwo supplyMasses,demandNormSq groupOne supplyMasses,
    m*(chosen.filter fun c => c.correction == 1).length,
    m*(chosen.filter fun c => c.correction == 2).length,
    chosen.map Choice.exponent,[],groupOne++groupTwo⟩

structure HistogramGuess where
  selector : List Nat
  counts : List Nat
  deriving Repr

structure SupplyField where
  source : NewPosition
  destination : NewPosition
  width : Nat
  mass : Rat
  deriving Repr

def retainedFields (second : Bool) (r : RolePositions) (p : TemplateInput) : List SupplyField :=
  let ends := if second then [(r.a,r.c),(r.a,r.m),(r.c,r.m),(r.dstar,r.n)]
    else [(r.b,r.c),(r.b,r.n),(r.c,r.n),(r.dstar,r.m)]
  let widths := copyTotals p (if second then Choice.widthsOne else Choice.widthsTwo)
  ((ends.zip widths).zip supplyMasses).map fun (((a,b),width),mass) => ⟨a,b,width,mass⟩

structure ShrinkResult where
  templates : List TemplateInput
  substitutionReports : List SubstitutionReport
  second : Bool
  positions : List RolePositions
  fields : List SupplyField
  deriving Repr

def substitute (r : ShrinkReport) (m : Nat) (catalog : List TemplateDirection)
    (guesses : List HistogramGuess) : Option ShrinkResult := do
  if r.demands.length != guesses.length then none else
  let templates ← (r.demands.zip guesses).mapM fun (d,h) =>
    selectTemplate m [1/3,1] [d.aWidth,d.cdWidth] catalog h.selector h.counts
  let reports ← templates.mapM (fun p => occurrenceStats p m)
  let second := placement reports
  let positions ← r.demands.mapM (roles r second)
  let fs := (positions.zip templates).flatMap fun (pos,template) => retainedFields second pos template
  if fs.any (fun f => f.source == f.destination) then none else
    pure ⟨templates,reports,second,positions,fs⟩

-- Arc splitting by the source mass ratio floor(p0 q_e/p'). Count and
-- field widths are calculated, not taken from the histogram report.
def splitSupply (p0 p' : Rat) (f : SupplyField) : Option (List SupplyField) := do
  if p0 ≤ 0 || p' ≤ 0 || f.mass ≤ 0 then none else
  let ratio := p0*f.mass/p'
  let count := ratio.num.natAbs/ratio.den
  if count == 0 then none else
    pure ((divideBundle f.width count).map fun w => {f with width := w, mass := p'})

-- Returning to a bounded degree: old high bits become ports, and
-- actual outgoing and arriving widths generate two ordered port demand
-- lists. Equal-port terms are local ties rather than supply demands.
structure PortPosition where
  base : Nat
  port : Nat
  high : Nat
  low : Nat
  deriving DecidableEq, Repr, Inhabited

structure PortTie where
  source : PortPosition
  destination : PortPosition
  width : Nat
  incoming : Bool
  deriving DecidableEq, Repr

structure Concatenation where
  source : PortPosition
  destination : PortPosition
  widths : List Nat
  deriving DecidableEq, Repr

structure Restoration where
  concatenations : List Concatenation
  portTies : List PortTie
  deriving Repr

def restoreDemands (baseCount degree high low : Nat) (arcs : List Arc)
    (widths : List (List Nat)) : Option Restoration := do
  if !powTwo high || !powTwo low || !powTwo degree || degree > high ||
    widths.length != arcs.length || !widths.all (fun w => w.length == high*low) ||
    !arcs.all (fun a => a.source < baseCount && a.destination < baseCount &&
      a.outSlot < degree && a.inSlot < degree && a.highShift < high && a.lowShift < low)
    then none else
  let entries := (arcs.zip widths).flatMap fun (a,ws) =>
    (laneIndices (high/degree) low).map fun (h,l) =>
      let targetHigh := h ^^^ (a.highShift/degree)
      let targetLow := l ^^^ a.lowShift
      let source : PortPosition := ⟨a.source,a.outSlot,h,l⟩
      let destination : PortPosition := ⟨a.destination,a.inSlot,targetHigh,targetLow⟩
      let segs := (List.range degree).map fun port => ws[(h*degree+port)*low+l]!
      let outgoing := (segs.zipIdx).map fun (w,i) =>
        (⟨⟨a.source,i,h,l⟩,source,w,false⟩ : PortTie)
      let incoming := (segs.zipIdx).map fun (w,i) =>
        (⟨⟨a.destination,i ^^^ (a.highShift%degree),targetHigh,targetLow⟩,
          destination,w,true⟩ : PortTie)
      ((⟨source,destination,segs⟩ : Concatenation),outgoing++incoming)
  pure ⟨entries.map Prod.fst,entries.flatMap Prod.snd⟩

-- All field identifiers are relocated when joining ordered old trees.
def shiftSlice (offset : Nat) (s : Slice) : Slice := {s with field := s.field+offset}
def shiftNode (offset : Nat) (n : Node) : Node :=
  ⟨n.op,n.arity,n.role,n.layout.map (shiftSlice offset),
    n.ties.map (fun t => ⟨shiftSlice offset t.first,shiftSlice offset t.second⟩),
    n.sums.map (·+offset),
    n.histograms.map (fun h => ⟨h.selectors.map (shiftSlice offset), h.counts⟩),
    n.hasDigit,n.digit,
    {n.leaf with slices := n.leaf.slices.map (List.map (shiftSlice offset))}⟩

-- Gather actual trees in source group order. The old selected digit is
-- retained as a digit node; new root selects its level in the key.
def joinTrees (ks : List Key) (level : Nat) : Option Key := do
  if !ks.all admissible then none else
  let (fs,ns,ss) := ks.foldl (fun (fs,ns,ss) k =>
    let offset := fs.length
    let nodes := k.nodes.map (shiftNode offset)
    let root := nodes.getLast!
    (fs++k.fields,ns++nodes.dropLast++[{root with hasDigit := true, digit := k.digit}],
       ss++root.layout)) (([] : List Field),([] : List Node),([] : List Slice))
  let key : Key := ⟨fs,ns++[⟨1,ks.length,0,ss,[],[],[],false,0,emptyLeaf⟩],level⟩
  if admissible key then some key else none

def gathered (r : RepackInput) (out : RepackResult) (levels : List Nat) : Option (List Key) := do
  let gs := out.oldGroups.flatMap fun (v,groups) => groups.map fun gr => (v,gr)
  if gs.length != levels.length then none else
  (gs.zip levels).mapM fun ((v,gr),d) =>
    joinTrees (gr.map fun gl => (laneAt r.low r.bases[v]! gl).tree) d

-- Actual ordered tree transport in a shrinking placement. Each old
-- lane appears once; new positions enumerate base, tag, remaining lane.
-- This gathers the old leaves but does not yet add the supply template
-- leaves or identify their fields with the old demands.
def gatherShrink (r : ShrinkReport) (result : ShrinkResult) (old : List (List Key))
    (levels : List Nat) : Option (List Key) := do
  let cs := coords r.graph
  if old.length != r.graph.bases || !old.all (fun ks => ks.length == cs.length)
    then none else
  let placed ← ((List.range r.graph.bases).flatMap fun v =>
    cs.zipIdx |>.map fun (c,j) => ((⟨v,c⟩ : OldPosition),old[v]![j]!)).mapM
      fun (p,k) => do
        let q ← placeOld r.graph r.colors r.offsets result.second p
        pure (q,k)
  let positions := (List.range r.graph.bases).flatMap fun v =>
    (List.range r.graph.tags).flatMap fun tag =>
      (List.range r.graph.rest).map fun g => (⟨v,tag,g⟩ : NewPosition)
  if levels.length != positions.length then none else
  (positions.zip levels).mapM fun (pos,level) =>
    joinTrees ((placed.filter fun (q,_) => q == pos).map Prod.snd) level

-- Canonical sender record in source order, checked against actual wire bits.
def recordBits (width : Nat) (ks : List Key) : Option (List Bool) := do
  let bs := ks.map serialize
  if !bs.all (fun b => b.length ≤ width) then none else
  pure (message (bs.map fun b => ⟨b,width⟩))

def checkWire {H U : Nat} {b : Block H} (p : Plan (U := U) b) (short : Nat)
    (path : Paths p short) (wire : Fin (wiresOf p)) (width : Nat) (ks : List Key) : Bool :=
  match recordBits width ks with
  | none => false
  | some bs => bs == wireBits p short path wire

-- Compile a guarded specialization. The input is initialized by *reading*
-- header and message cells in the registered Plan order; each cell and list
-- length is checked at run time before writing source-generated key bits.
-- This is not yet the uniform source compiler: distinct input assignments
-- may require different code, and the specialized construction is not
-- a short-word report algorithm.
def checkCell (reject arg index value : Nat) : Code :=
  [ins 3 1 arg, ins 3 2 index, ins 17 3 1 2,
    ins 3 4 value, ins 14 5 3 4, ins 19 reject 5]

def checkArg (reject arg : Nat) (cells : CellList) : Code :=
  [ins 3 1 arg, ins 22 3 1, ins 3 4 cells.length, ins 14 5 3 4, ins 19 reject 5] ++
  (cells.zipIdx).flatMap fun (v,i) => checkCell reject arg i v

def guards (reject : Nat) (input : List CellList) : Code :=
  input.zipIdx |>.flatMap fun (cells,i) => checkArg reject i cells

def layouts (keys : List (List Bool)) : List QueryLayout :=
  (keys.foldl (fun (atAddr,qs) b => (atAddr+b.length,qs++[⟨atAddr,b.length⟩])) (6,[])).2

def writeKeys (keys : List (List Bool)) : Code :=
  ((keys.zip (layouts keys)).flatMap fun (b,q) =>
    b.zipIdx |>.map fun (bit,i) => ins 3 (q.start+i) (if bit then 1 else 0))

def specializedCode (input : List CellList) (keys : List (List Bool)) : Code :=
  let prefixLen := (guards 0 input).length + (writeKeys keys).length
  let suffix := emitSuffix prefixLen (layouts keys)
  guards (prefixLen+suffix.length-1) input ++ writeKeys keys ++ suffix

def checkedCompiler {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short keyLimit : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p)) (r : RepackInput)
    (levels : List Nat) : Option Code := do
  let out ← repack r
  let ks ← gathered r out levels
  let keys := ks.map serialize
  let input := (taskOf p t).2.1 :: arguments p short x path t
  let code := specializedCode input keys
  if keys.all (fun s => s.length ≤ keyLimit) &&
    (layouts keys).all (fun q => q.start + q.length ≤ 2^short && q.length < 2^short) &&
    code.length < 2^short &&
    code.all (fun (op,a,b,c) => op.val < 2^short && a < 2^short && b < 2^short && c < 2^short) &&
    taskInputBits p Q short t + code.length + (keys.map List.length).sum ≤ (taskOf p t).2.2.1
    then some code else none

-- A genuinely data-dependent key writer for unit-width original fields.
-- For values 0/1 the installed canonical enc always has three bits
-- [true,false,value]. Compile the last bit as an actual input read.
inductive KeyBit where
  | literal (bit : Bool)
  | input (arg index : Nat)
  deriving DecidableEq, Repr

def runtimeLayouts (keys : List (List KeyBit)) : List QueryLayout :=
  (keys.foldl (fun (atAddr,qs) b => (atAddr+b.length,qs++[⟨atAddr,b.length⟩])) (6,[])).2

def emitRuntimeBit (address : Nat) (b : KeyBit) : Code :=
  match b with
  | .literal bit => [ins 3 address (if bit then 1 else 0)]
  | .input arg index => [ins 3 1 arg,ins 3 2 index,ins 17 address 1 2]

def emitRuntimeKeys (keys : List (List KeyBit)) : Code :=
  ((keys.zip (runtimeLayouts keys)).flatMap fun (b,q) =>
    b.zipIdx |>.flatMap fun (bit,i) => emitRuntimeBit (q.start+i) bit)

def runtimeCode (keys : List (List KeyBit)) : Code :=
  let code := emitRuntimeKeys keys
  code ++ emitSuffix code.length (runtimeLayouts keys)

structure UnitField where
  role : Nat
  arg : Nat
  index : Nat
  deriving Repr

def unitFieldBits (f : UnitField) : List KeyBit :=
  ((enc f.role ++ enc 1 ++ enc 1 ++ [true,false]).map KeyBit.literal) ++
    [KeyBit.input f.arg f.index]

def unitKeyRecipe (fields : List UnitField) (nodes : List Node) (level : Nat) :
    List KeyBit :=
  (enc fields.length).map KeyBit.literal ++ fields.flatMap unitFieldBits ++
  (encList encNode nodes ++ enc level).map KeyBit.literal

-- Resolve primitive unit fields directly from the registered Plan order,
-- no guessed memory address and no input values used by code generation.
def originalUnitField {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (task : Fin (tasksOf p)) (Q : Nat)
    (wireMap : Fin (linkCount b) → Fin U → Fin (wiresOf p))
    (v : Fin (baseSize b)) (pin : Fin (valence b v)) (high : Fin U)
    (lane : Nat) : Option UnitField := do
  if lane ≥ Q then none else
  let es := (List.ofFn fun e : Fin (linkCount b) => [(e,false),(e,true)]).flatten.filter
    fun (e,side) => decide (endAt b (e,side) = ⟨v,pin⟩)
  let order := (taskOf p task).2.2.2
  match es with
  | [] =>
    let (_,i) ← order.zipIdx.find? fun (tok,_) =>
      match tok with
      | .inl (port,j) => decide (port.val = ⟨v,pin⟩) && j == high
      | _ => false
    pure ⟨2,i+1,lane⟩
  | [(e,side)] =>
    let shift := (b.2.2.2.2.1 e).toNat
    let g := if side then high.val ^^^ (shift/Q) else high.val
    let l := if side then lane ^^^ (shift%Q) else lane
    if hg : g < U then
      let wire := wireMap e ⟨g,hg⟩
      if l ≥ Q || lengthOf p wire != Q then none else
      let (_,i) ← order.zipIdx.find? fun (tok,_) =>
        match tok with
        | .inr (e',side') => e' == wire && side' == side
        | _ => false
      pure ⟨0,i+1,l⟩
    else none
  | _ => none

def originalUnitRecipe {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (task : Fin (tasksOf p)) (Q : Nat)
    (wireMap : Fin (linkCount b) → Fin U → Fin (wiresOf p))
    (evaluator : Code) (wide cap : Nat) (v : Fin (baseSize b)) (high : Fin U)
    (lane : Nat) : Option (List KeyBit) := do
  if !powTwo Q || Q*U != H then none else
  let fields ← (List.ofFn fun pin : Fin (valence b v) => pin).mapM
    (fun pin => originalUnitField p task Q wireMap v pin high lane)
  let slices := (List.range fields.length).map fun i => (⟨i,0,1⟩ : Slice)
  let leaf := initialLeaf b evaluator wide cap v (high.val*Q+lane) 1 0 [slices] false
  let node : Node := ⟨0,0,0,slices,[],[],[],false,0,leaf⟩
  pure (unitKeyRecipe fields [node] 0)

-- Every original lane in this one coset task produces its own recipe,
-- in original lane order. Code depends on public choices, table evaluator,
-- and the actual Plan order, not on the private paid argument bits.
def compileOriginalUnitCoset {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (task : Fin (tasksOf p)) (short keyLimit Q : Nat)
    (wireMap : Fin (linkCount b) → Fin U → Fin (wiresOf p))
    (evaluator : Code) (wide cap : Nat) (v : Fin (baseSize b)) (high : Fin U) : Option Code := do
  let keys ← (List.range Q).mapM (originalUnitRecipe p task Q wireMap evaluator wide cap v high)
  let code := runtimeCode keys
  if keys.all (fun k => k.length ≤ keyLimit) &&
    (runtimeLayouts keys).all (fun q => q.start+q.length ≤ 2^short && q.length < 2^short) &&
    code.length < 2^short &&
    code.all (fun (op,a,b,c) => op.val < 2^short && a < 2^short && b < 2^short && c < 2^short) &&
    taskInputBits p Q short task+code.length+(keys.map List.length).sum ≤ (taskOf p task).2.2.1
    then some code else none

-- Host-side specialized reconstruction from the original upstream Plan.
-- This reads all bases' assignments, not necessarily the paid inputs of
-- the selected task. It neither derives nor verifies the supplied owner
-- maps or that these gathered keys belong to that task. Consequently it
-- is only a guarded specialization, not an installation procedure or a
-- uniform source compiler. The comparison below does not prove otherwise.
-- Explicit source reconstruction from the original upstream Plan.
-- Configuration carries only fixed parameters and shear advice; its
-- previously supplied bases are overridden by actual original arrays.
def compileInitialRepack {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short keyLimit : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (task : Fin (tasksOf p))
    (cosetTask : Fin (baseSize b) → Fin U → Fin (tasksOf p))
    (wireMap : Fin (linkCount b) → Fin U → Fin (wiresOf p))
    (evaluator : Code) (wide cap w : Nat) (uniform : Bool)
    (config : RepackInput) (levels : List Nat) : Option Code := do
  if config.high != U || config.low != Q/w then none else
  let bases ← originalArrays p short x path cosetTask wireMap evaluator wide cap w uniform
  let edges := (List.ofFn fun e : Fin (linkCount b) =>
    ((endAt b (e,false)).1.val,(endAt b (e,true)).1.val))
  checkedCompiler p short keyLimit x path task {config with bases := bases, edges := edges} levels

-- A necessary code-equality check, not a uniform installation result.
-- An installation candidate must match the actual registered Plan code,
-- not merely a code fragment with a compatible final suffix.
def sameRegisteredCode {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (t : Fin (tasksOf p)) (compiled : Option Code) : Bool :=
  compiled == some (taskOf p t).1

-- Concrete functional tests, including actual installed short word run.
theorem bundle_test : divideBundle 10 3 = [4,3,3] := by decide
theorem multiply_test : gfMul 4 7 2 3 = 1 := by decide
theorem group_test : groups 4 2 2 = [[(0,0),(1,0)],[(0,1),(1,1)],[(2,0),(3,0)],[(2,1),(3,1)]] := by decide
theorem histogram_test :
    counts 3 [0,2,2,1] = [1,1,2] := by decide
theorem template_bad_hist :
    (occurrenceStats ⟨[1,0],1,1,[⟨[1,0,0,0],[0,0,1,0],0,0⟩],[0],[0]⟩ 1).isNone = true := by decide
theorem scan_test :
    (stats 0 2 1 3 2 1 [⟨[1],default⟩,⟨[3],default⟩] ⟨1,1,[0]⟩).groupTotalsSquaredSum = 10 := by decide
theorem checked_input_test :
    (run 6 1 40 2 (fun b => if b == [true] then 2 else 0)
      (specializedCode [[1]] [[true]]) [[1]] (fun _ => false)).1 = 2 := by decide
theorem rejected_input_test :
    (run 6 1 40 2 (fun _ => 2)
      (specializedCode [[1]] [[true]]) [[0]] (fun _ => false)).1 = 0 := by decide
def evalKeyBit (input : List CellList) : KeyBit → Bool
  | .literal bit => bit
  | .input arg index => (input[arg]![index]!) != 0

theorem unit_recipe_true :
    (unitKeyRecipe [⟨0,0,0⟩] [] 0).map (evalKeyBit [[1]]) =
      serialize ⟨[⟨0,1,1,1⟩],[],0⟩ := by decide
theorem unit_recipe_false :
    (unitKeyRecipe [⟨0,0,0⟩] [] 0).map (evalKeyBit [[0]]) =
      serialize ⟨[⟨0,1,1,0⟩],[],0⟩ := by decide
-- Regression fixtures reproduce both independently rejected examples
-- and isolate each starting-load check. The valid fixture checks that
-- restricting the input domain does not discard the accepted uniform case.
def uniformRepack : RepackInput :=
  ⟨0,1,2,1,2,3,1,1,[[⟨[1],default⟩,⟨[1],default⟩]],[],[[0]]⟩

theorem tiny_R_rejected : (repack {uniformRepack with R := 1}).isNone = true := by decide

#guard (repack {uniformRepack with bases := [[⟨[2],default⟩,⟨[2],default⟩]]}).isNone = true

#guard (repackWithReference uniformRepack 3).isNone = true

#guard loadDomain uniformRepack 2 = true

-- Base means 2 and 0 with x=D=1; global total equals X.
-- A more selective M1-only violation has D=2, n=16, X=16,
-- one base of mean 3, other means zero and RMS squared 9/4.
def badM1Only : RepackInput :=
  {uniformRepack with high := 4, R := 4, poly := 7, D := 2, shears := [[0,0]], bases := [List.replicate 4 ⟨[3],default⟩,
      List.replicate 4 ⟨[0],default⟩, List.replicate 4 ⟨[0],default⟩,
      List.replicate 4 ⟨[0],default⟩]}

#guard !loadDomain badM1Only 16

-- Isolate total-load rejection with mean/RMS = D*x = 2.
def badTotalOnly : RepackInput :=
  {uniformRepack with high := 4, R := 4, poly := 7, D := 2, shears := [[0,0]], bases := [List.replicate 4 ⟨[2],default⟩]}

#guard !loadDomain badTotalOnly 4

def badBaseMean : RepackInput :=
  {uniformRepack with D := 1, bases := [[⟨[2],default⟩,⟨[2],default⟩],
    [⟨[0],default⟩,⟨[0],default⟩]]}

#guard (repack badBaseMean).isNone = true

-- The mean and sum satisfy their bounds, while RMS squared = 2 > 1.
def badRms : RepackInput :=
  {uniformRepack with bases := [[⟨[0],default⟩,⟨[2],default⟩]]}

#guard (repack badRms).isNone = true

theorem bad_rms_isolated :
    (badRms.bases.flatten.map (load badRms.m)).sum = positionCount badRms ∧
    (badRms.bases.flatten.map (fun l => load badRms.m l ^ 2)).sum = 2 * positionCount badRms := by decide

-- The #guard checks above use executable reduction (Rat.mul is opaque
-- to the kernel decide tactic), not proof declarations. A failed guard
-- rejects compilation; no native-decision proof axiom is introduced.
-- Check the successful scan as executable computation; no general
-- transform-existence or resource theorem follows.
#guard (repackWithReference uniformRepack 2).isSome
#eval (repackWithReference uniformRepack 2).map (fun o => (o.sizes,o.selected.transform,o.exceptionalBases,o.oldGroups))

#print axioms tiny_R_rejected
#print axioms bad_rms_isolated
#print axioms unit_recipe_true
#print axioms unit_recipe_false
theorem runtime_input_true :
    (run 5 1 20 1 (fun k => if k == [true] then 2 else 1)
      (runtimeCode [[.input 0 0]]) [[1]] (fun _ => false)).1 = 2 := by decide
theorem runtime_input_false :
    (run 5 1 20 1 (fun k => if k == [true] then 2 else 1)
      (runtimeCode [[.input 0 0]]) [[0]] (fun _ => false)).1 = 1 := by decide
#print axioms runtime_input_true
#print axioms runtime_input_false
#print axioms histogram_test
#print axioms template_bad_hist
#print axioms bundle_test
#print axioms multiply_test
#print axioms group_test
#print axioms scan_test
#print axioms checked_input_test
#print axioms rejected_input_test
end PackedPhaseCompiler
