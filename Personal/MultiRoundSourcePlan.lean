import Personal.PackedPhaseCompiler
import Personal.GraphFactorBinding

/- Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
CC BY 4.0, §A.5, Repacking and Reports and tasks. Partial source definitions.
Unlike the checked scan in PackedPhaseCompiler, the public scan here contains
no private lane array, and its outcome can be issued on false announcements.
No compiler existence, resource bound or complete multiround relation follows.
Source-adjacent inspiration inspected in pinned OpenAI/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, lean/LICENSE Apache-2.0:
OAI/Computability/VPVNP/CompressorBlockProgram (ordered phases),
CompressorRecordsBundleRAM (physical old-port classification),
CompressorRecordsBundleKeys (source-ordered relative key),
CompressorRecordsShrink (separate numeric placement fields), SlotPacking
(thick and thin ownership), SlotGraph (separate outgoing/incoming slots),
OAI/Computability/BorderVNP/RoutingISAEvaluator (separate public/owned roles).
Only design ideas, no code or proofs imported. -/
namespace MultiRoundSourcePlan
open PackedSourceInterface PackedPlanOrigin PackedPhaseCompiler PackedKeyDictionaryDefinitions
set_option autoImplicit false

-- Public graph and finite ordered report domain, without lane data.
structure PublicRepack where
  m : Nat
  d : Nat
  high : Nat
  low : Nat
  R : Nat
  poly : Nat
  X : Rat
  D : Rat
  baseCount : Nat
  arcs : List Arc
  shears : List (List Nat)

structure DeclaredScan where
  bases : List BaseReport
  candidates : List (List CandidateBaseReport)
  deriving Repr

def nPositions (a : PublicRepack) := a.baseCount*a.high*a.low

def xMean (a : PublicRepack) : Rat := a.X / nPositions a

def reportedMean (r : BaseReport) : Rat := (r.loadSum : Rat)/r.lanes

def reportedNu (a : PublicRepack) (rs : List BaseReport) (v : Nat) : Rat :=
  (List.range a.baseCount).foldl (fun acc k =>
    (reachable (a.arcs.map fun e => (e.source,e.destination)) v k).foldl
      (fun best u => max best (reportedMean rs[u]!/(4*a.d : Rat)^k)) acc) (xMean a)

def declaredSizes (a : PublicRepack) (rs : List BaseReport) : List Nat :=
  (List.range a.baseCount).map fun v => groupSize a.R (xMean a) (reportedNu a rs v)

def publicGraphOK (a : PublicRepack) : Bool :=
  powTwo a.d && a.baseCount > 0 &&
  a.arcs.all (fun e => e.source < a.baseCount && e.destination < a.baseCount &&
    e.source != e.destination && e.outSlot < a.d && e.inSlot < a.d &&
    e.highShift < a.high && e.lowShift < a.low) &&
  (List.range a.baseCount).all (fun v => (List.range a.d).all fun i =>
    (a.arcs.filter (fun e => e.source == v && e.outSlot == i)).length == 1 &&
    (a.arcs.filter (fun e => e.destination == v && e.inSlot == i)).length == 1)

def publicDomain (a : PublicRepack) (r : DeclaredScan) : Bool :=
  powTwo a.high && powTwo a.low && powTwo a.R && a.R ≤ a.high && a.R ≥ 2 &&
  publicGraphOK a && decide (a.D ≥ 1) && decide (a.X > 0) &&
  decide ((a.m : Rat) ≤ xMean a) && decide ((a.R : Rat) ≥ a.D^2) &&
  r.bases.length == a.baseCount && r.bases.all (fun b => b.lanes == a.high*a.low) &&
  decide (((r.bases.map BaseReport.loadSum).sum : Rat) ≤ a.X) &&
  r.bases.all (fun b => decide (reportedMean b ≤ a.D*xMean a)) &&
  decide (((r.bases.map BaseReport.squaredLoadSum).sum : Rat) ≤ nPositions a*(a.D*xMean a)^2) &&
  r.candidates.length == (candidates a.high a.poly a.shears).length &&
  a.arcs.all (fun e => e.source < a.baseCount && e.destination < a.baseCount &&
    e.highShift < a.high && e.lowShift < a.low) &&
  smallBias a.high a.low a.R a.shears &&
  a.shears.all (fun c => c.length == a.high.log2 && c.all (· < a.low)) &&
  ((List.range a.high).drop 1).all (validMultiplier a.high a.poly)

def checkCandidate (a : PublicRepack) (rs : List BaseReport)
    (cs : List CandidateBaseReport) : Bool :=
  cs.length == rs.length && (cs.zip rs).all (fun (c,r) =>
    c.base == r && c.slices.length == a.R &&
    c.slices.all (fun s => s.count == a.high*a.low/a.R) &&
    (c.slices.map SliceReport.total).sum == r.loadSum &&
    decide (0 ≤ centeredNumerator c))

structure GroupDescriptor where
  oldBase : Nat
  newCoset : Nat
  oldHighParts : List (Nat × Nat) -- old high and XOR low displacement
  deriving DecidableEq, Repr

structure IssuedRepack where
  groups : List GroupDescriptor
  selected : Affine
  exceptionalBases : List Nat
  deriving Repr

def issueRepack (a : PublicRepack) (r : DeclaredScan) : Option IssuedRepack := do
  if !publicDomain a r then none else
  let sz := declaredSizes a r.bases
  if sz != r.bases.map BaseReport.groupSize || !sz.all (fun t => t > 0 && a.R % t == 0) ||
    !r.candidates.all (checkCandidate a r.bases) then none else
  let scans : List Scan := (candidates a.high a.poly a.shears).zipWith
    (fun t cs => ⟨t,cs⟩) r.candidates
  let rms : Rat := ((r.bases.map BaseReport.squaredLoadSum).sum : Rat)/nPositions a
  let chosen ← scans.find? (passes (xMean a) a.D a.R a.high (nPositions a) rms)
  let ex := (List.range a.baseCount).filter fun v => exceptional (xMean a) chosen.reports[v]!
  let oldGroups := sz.zipIdx |>.flatMap fun (t,v) =>
    (List.range (a.high/t)).map fun h =>
      (⟨v,h,(List.range t).map fun i => image a.high a.poly chosen.transform (h*t+i,0)⟩ : GroupDescriptor)
  pure ⟨oldGroups,chosen.transform,ex⟩

-- Low lanes appear only in execution; all lengths and XOR displacements
-- are fixed by high-index descriptors before private arrays are read.
def groupAtLane (g : GroupDescriptor) (l : Nat) : List (Nat × Nat) :=
  g.oldHighParts.map fun (h,dx) => (h,l ^^^ dx)

-- An intersection descriptor is completely determined by old high parts
-- and arc shifts. Source/destination order is explicit. The receiver low
-- lane is translated by the XOR of the two affine shear displacements and
-- the old arc displacement. No enumeration of private low lanes here.
structure Crossing where
  arc : Nat
  sourceGroup : Nat
  destinationGroup : Nat
  sourcePart : Nat
  destinationPart : Nat
  oldHigh : Nat
  displacement : Nat
  cut : Bool
  deriving DecidableEq, Repr

def crossings (a : PublicRepack) (r : IssuedRepack) : List Crossing :=
  a.arcs.zipIdx |>.flatMap fun (e,id) =>
    (r.groups.zipIdx).flatMap fun (src,si) =>
      if src.oldBase != e.source then [] else
        src.oldHighParts.zipIdx |>.flatMap fun ((h,dx),sp) =>
          (r.groups.zipIdx).flatMap fun (dst,di) =>
            if dst.oldBase != e.destination then [] else
              dst.oldHighParts.zipIdx |>.filterMap fun ((h',dy),dp) =>
                if h ^^^ e.highShift == h' then
                  some ⟨id,si,di,sp,dp,h,dx ^^^ dy ^^^ e.lowShift,
                    r.exceptionalBases.contains e.source || r.exceptionalBases.contains e.destination⟩
                else none

-- The old arc records retain source group ordering. A trunk is one
-- ordered list of distinct destination groups, with actual member slices
-- obtained by the above crossing enumeration. A cut remains out of the
-- active graph and is carried as one original old-high padded coset.
structure Trunk where
  arc : Nat
  group : Nat
  outgoing : Bool
  branches : List (Nat × List Crossing)
  deriving DecidableEq, Repr

def trunks (a : PublicRepack) (r : IssuedRepack) : List Trunk :=
  let cs := (crossings a r).filter (! ·.cut)
  (a.arcs.zipIdx).flatMap fun (_,id) =>
    (r.groups.zipIdx).flatMap fun (_,group) =>
      [true,false].filterMap fun out =>
        let hits := cs.filter fun c => c.arc == id &&
          (if out then c.sourceGroup else c.destinationGroup) == group
        if hits.isEmpty then none else
          let ds := (hits.map (fun c => if out then c.destinationGroup else c.sourceGroup)).eraseDups
          some ⟨id,group,out,ds.map fun j => (j,hits.filter fun c =>
            (if out then c.destinationGroup else c.sourceGroup) == j)⟩

def cutCosets (a : PublicRepack) (r : IssuedRepack) : List (Nat × Nat × Nat × Nat × Nat) :=
  ((crossings a r).filter Crossing.cut).map fun c =>
    (c.arc,c.oldHigh,c.sourceGroup,c.destinationGroup,c.displacement)

-- A binary branching node is the actual ternary concatenation table.
-- Source strings can be split into branches by exactly the same width
-- boundaries at their receiver; zero width is legitimate.
def concatTable (left right combined : List Bool) : Nat :=
  if left ++ right == combined then 1 else 0

def trunkLayout (branchWidths : List Nat) : List (Nat × Nat) :=
  branchWidths.zipIdx |>.map fun (w,i) => ((branchWidths.take i).sum,w)

def trunkNodeWidths (branchWidths : List Nat) : List (Nat × Nat × Nat) :=
  (List.range (branchWidths.length-1)).map fun i =>
    (branchWidths[i]!,(branchWidths.drop (i+1)).sum,(branchWidths.drop i).sum)

-- Each cut lane's width is held as data; transmitted fixed padded lane
-- records include all padding bits. If a declaration is inaccurate, the
-- separate record equality fails rather than producing arbitrary output.
def cutLane (pad : Nat) (actual : List Bool) : Option (List Bool) :=
  if actual.length ≤ pad then some (actual ++ List.replicate (pad-actual.length) false) else none

def cutMessage (pad : Nat) (source : List (List Bool)) : Option (List Bool) :=
  (source.mapM (cutLane pad)).map List.flatten

example : trunkNodeWidths [2,4,3] = [(2,7,9),(4,3,7)] := by decide
example : cutMessage 3 [[true],[false,true]] = some [true,false,false,false,true,false] := by decide
example : concatTable [true] [false,true] [true,false,true] = 1 := by decide

-- Runtime check is a separate proposition, so an issued public plan need
-- not assume the true lane array equals the report.
def privateScan (a : PublicRepack) (r : DeclaredScan) (actual : Bases) : Prop :=
  actual.length = a.baseCount ∧ (∀ b ∈ actual, b.length = a.high*a.low) ∧
  r.candidates = (candidates a.high a.poly a.shears).map (fun t =>
    (actual.zip (r.bases.map BaseReport.groupSize)).map fun (ls,k) =>
      stats a.m a.high a.low a.poly a.R k ls t) ∧
  r.bases = (actual.zip (r.bases.map BaseReport.groupSize)).map (fun (ls,k) =>
    let raw := ls.map (load a.m)
    ⟨ls.length,raw.sum,(raw.map (·^2)).sum,k⟩)

-- Source initialization before any Plan, using the actual shifted Block
-- graph. A bundle's lane number is high*(Q/w)+low; the inner argument
-- permutation acts only on the low log w bits of the original link shift.
structure OriginalArc where
  edge : Nat
  srcBase : Nat
  dstBase : Nat
  srcPin : Nat
  dstPin : Nat
  highXor : Nat
  lowXor : Nat
  withinXor : Nat
  deriving DecidableEq, Repr

def originalArcs {H : Nat} (b : Block H) (Q w : Nat) : List OriginalArc :=
  (List.ofFn fun e : Fin (linkCount b) =>
    let u := endAt b (e,false)
    let v := endAt b (e,true)
    let s := (b.2.2.2.2.1 e).toNat
    ⟨e.val,u.1.val,v.1.val,u.2.val,v.2.val,s/Q,(s%Q)/w,s%w⟩)

-- Original owned interval or source-coordinate arc, not an upstream Plan
-- token. The target-end field refers to precisely the same source bundle.
inductive OriginalField where
  | openInterval (base pin high low : Nat)
  | active (edge high low withinXor : Nat)
  deriving DecidableEq, Repr

def originalField {H : Nat} (b : Block H) (Q w : Nat) (v : Fin (baseSize b))
    (pin : Fin (valence b v)) (high low : Nat) : Option OriginalField :=
  if !powTwo Q || !powTwo w || low*w+w > Q || high*Q+low*w+w > H then none else
  let es := (originalArcs b Q w).flatMap fun a =>
    (if a.srcBase == v.val && a.srcPin == pin.val then [(a,false)] else []) ++
    (if a.dstBase == v.val && a.dstPin == pin.val then [(a,true)] else [])
  match es with
  | [] => some (.openInterval v.val pin.val high low)
  | [(a,false)] => some (.active a.edge high low 0)
  | [(a,true)] => some (.active a.edge (high ^^^ a.highXor) (low ^^^ a.lowXor) a.withinXor)
  | _ => none

structure OriginalBundle where
  fields : List OriginalField
  tree : Key
  deriving DecidableEq, Repr

def isActive : OriginalField → Bool
  | .active .. => true
  | _ => false

def sourceField : OriginalField → OriginalField
  | .active e h l _ => .active e h l 0
  | f => f

def innerDisplacement : OriginalField → Nat
  | .active _ _ _ dx => dx
  | _ => 0

-- The value function supplies only the final contraction variables. It
-- cannot alter incidence, field identities, evaluated rows or lane order.
def originalBundleAt {H : Nat} (b : Block H) (code : Code)
    (wide cap Q w : Nat) (v : Fin (baseSize b)) (high low : Nat)
    (value : OriginalField → Nat) : Option OriginalBundle := do
  if !powTwo Q || !powTwo w || w > Q || (high*Q+low*w+w) > H || low*w+w > Q then none else
  let o ← (List.finRange (valence b v)).mapM fun pin => originalField b Q w v pin high low
  let fs : List Field := o.map fun f =>
    ⟨if isActive f then 0 else 2,w,w,value (sourceField f)⟩
  let slices : List (List Slice) := (List.range w).map fun j =>
    o.zipIdx |>.map fun (f,i) => ⟨i,j ^^^ innerDisplacement f,1⟩
  let start := high*Q+low*w
  let uniform := (List.range w).all (fun j => rowTable b code wide cap v (start+j) == rowTable b code wide cap v start)
  let leaf := initialLeaf b code wide cap v start w 0 slices uniform
  let tree : Key := ⟨fs,[⟨0,0,0,slices.flatten,[],[],[],false,0,leaf⟩],0⟩
  if admissible tree then pure ⟨o,tree⟩ else none

-- Only open or active actual source coordinates can be carried by a bundle.
def originalArrays {H : Nat} (b : Block H) (code : Code) (wide cap U Q w : Nat)
    (value : OriginalField → Nat) : Option (List (List OriginalBundle)) := do
  if U*Q != H || w == 0 || Q%w != 0 then none else
  (List.finRange (baseSize b)).mapM fun v =>
    ((List.range U).flatMap fun i => (List.range (Q/w)).map fun j => (i,j)).mapM
      fun (i,j) => originalBundleAt b code wide cap Q w v i j value

-- Actual open data and independent contracted arc variables use typed
-- original intervals and original source edge coordinates. This avoids
-- inventing an upstream Plan. The natural lookup is partial when a
-- malformed source address is supplied.
noncomputable def inputValue {H U Q : Nat} (b : Block H)
    (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (active : Fin (linkCount b) → Fin U → Nat → Nat) (w : Nat) :
    OriginalField → Option Nat := by
  classical
  exact fun f => match f with
  | .active e h l _ =>
    if he : e < linkCount b then if hh : h < U then
      if 0 < w && l*w+w ≤ Q then some (active ⟨e,he⟩ ⟨h,hh⟩ l) else none
      else none else none
  | .openInterval v p h l =>
    if hv : v < baseSize b then if hp : p < valence b ⟨v,hv⟩ then if hh : h < U then
      let port : Port b := ⟨⟨v,hv⟩,⟨p,hp⟩⟩
      if ho : ∀ e, endAt b e ≠ port then
        if 0 < w && l*w+w ≤ Q then some (fromBits ((bits (x (⟨port,ho⟩,⟨h,hh⟩))).drop (l*w) |>.take w |>.map (· != 0)))
        else none
      else none else none else none else none

def sourceValues {H U Q : Nat} (b : Block H)
    (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (active : Fin (linkCount b) → Fin U → Nat → Nat) (w : Nat)
    (bundles : List (List OriginalBundle)) (value : OriginalField → Nat) : Prop :=
  ∀ row ∈ bundles, ∀ bnd ∈ row, ∀ f ∈ bnd.fields,
    inputValue b x active w (sourceField f) = some (value (sourceField f))

-- Each finite fixed template consists of real signed local maps, not just
-- widths. Six roles in order A,B,C,D,M,N. Demand endpoints are separate
-- external arguments; the supply assignment uses one shared integer per edge.
def demandEnds : List (Nat × Nat) := [(0,1),(2,3)]
def supplyEnds : List (Nat × Nat) := [(0,2),(0,4),(2,4),(3,5),(1,2),(1,5),(2,5),(3,4)]

structure TemplateTerm where
  supply : List Nat
  maps : List (List Nat)
  correction : Nat
  exponent : Int
  deriving DecidableEq, Repr

-- Map inputs: incident demand legs in demand-list order, followed by
-- incident supply legs in supply-list order. For each demand edge the two
-- independently supplied endpoint words index consecutive arguments.
def demandPins (bs : List Nat) (role : Nat) : List (Nat × Nat) :=
  (demandEnds.zipIdx).flatMap fun ((u,v),i) =>
    (if u == role then [(2*i,bs[i]!)] else []) ++
    (if v == role then [(2*i+1,bs[i]!)] else [])

def supplyPins (ws : List Nat) (role : Nat) : List (Nat × Nat) :=
  supplyEnds.zipIdx |>.filterMap fun ((u,v),i) =>
    if u == role || v == role then some (i,ws[i]!) else none

def localWidths (bs ws : List Nat) (role : Nat) : List Nat :=
  (demandPins bs role).map Prod.snd ++ (supplyPins ws role).map Prod.snd

def localIndex (pinWords : List (Nat × Nat)) : Nat :=
  pinWords.foldr (fun (v,w) acc => v + 2^w * acc) 0

def splitWords (widths : List Nat) (z : Nat) : List Nat :=
  (widths.foldl (fun (zs,n) w => (zs ++ [n % 2^w],n/2^w)) ([],z)).1

def originalDemand (bs : List Nat) (z : Nat) : Int :=
  let args := splitWords (bs.flatMap fun w => [w,w]) z
  if (List.range bs.length).all (fun i => args[2*i]! == args[2*i+1]!) then 1 else 0

def mapValue (bs : List Nat) (t : TemplateTerm) (z s role : Nat) : Int :=
  let ds := splitWords (bs.flatMap fun w => [w,w]) z
  let ss := splitWords t.supply s
  let row := localIndex ((demandPins bs role).map (fun (i,w) => (ds[i]!,w)) ++
    (supplyPins t.supply role).map (fun (i,w) => (ss[i]!,w)))
  sign t.maps[role]![row]!

def termValue (bs : List Nat) (t : TemplateTerm) (z : Nat) : Int :=
  ((List.range (2^t.supply.sum)).map fun s =>
    ((List.range 6).map (mapValue bs t z s)).foldl (· * ·) 1).sum

def dyadic (e : Int) : Rat := if e < 0 then (1 : Rat)/(2^e.natAbs) else 2^e.natAbs

def termSum (bs : List Nat) (ts : List TemplateTerm) (z : Nat) : Rat :=
  (ts.map (fun t => dyadic t.exponent * termValue bs t z)).sum

def termsOf (ts : List TemplateTerm) (c : Nat) := ts.filter (fun t => t.correction == c)

def termShape (bs : List Nat) (t : TemplateTerm) : Prop :=
  t.correction < 3 ∧ t.supply.length = 8 ∧ t.maps.length = 6 ∧
  (∀ role < 6, t.maps[role]!.length = 2^(localWidths bs t.supply role).sum ∧
    ∀ x ∈ t.maps[role]!, x < 3) ∧
  (t.correction ≠ 0 → t.supply.sum = 0 ∧
    ∀ role < 6, (t.maps[role]!.filter (· != 0)).length = 1)

-- Exact finite advice admissibility. These are the local arithmetic
-- template equations of Wire substitutions, not a claim that such
-- advice exists, nor the global contraction/resource theorem.
def templateAdmissible (bs : List Nat) (m cL cH M copyBits : Nat)
    (supplyAlternatives : List (List Nat)) (ts : List TemplateTerm) : Prop :=
  bs.length = 2 ∧ 0 < m ∧ 0 < cL ∧ 0 < cH ∧
  (∀ t ∈ ts, termShape bs t) ∧
  (termsOf ts 0).length ≤ 2^copyBits ∧ (termsOf ts 1).length ≤ 2^(M*m) ∧
  (termsOf ts 2).length ≤ 2^(M*m) ∧
  (∀ t ∈ termsOf ts 0, t.supply ∈ supplyAlternatives ∧
    -((cL+M)*m : Int) ≤ t.exponent ∧ t.exponent < (cH*m : Nat)) ∧
  (∀ t ∈ termsOf ts 1, (cH*m : Nat) ≤ t.exponent ∧ t.exponent ≤ ((cH+M)*m : Nat)) ∧
  (∀ t ∈ termsOf ts 2, -((cL+M)*m : Int) ≤ t.exponent ∧ t.exponent ≤ -(cL*m : Int)) ∧
  (∀ z < 2^(2*bs.sum),
    (originalDemand bs z : Rat) = termSum bs ts z ∧
    (∃ k : Int, termSum bs (termsOf ts 1) z = (2:Rat)^(cH*m)*k) ∧
    |termSum bs (termsOf ts 2) z| ≤ (1:Rat)/2^(cL*m))

-- Match actual selected term widths/exponent and correction coordinate to
-- the already registered histogram arithmetic. No independent replacement
-- map can sneak in after the term index is selected.
def termChoice (t : TemplateTerm) : Choice :=
  ⟨t.supply.take 4,t.supply.drop 4,t.correction,t.exponent⟩

def bindCatalog (dir : TemplateDirection) (terms : List TemplateTerm) : Prop :=
  dir.choices = terms.map termChoice

-- Each actual local map becomes a role-specific template leaf. Its table
-- is the selected map's complete signed row array in the canonical pin
-- order, with slices referring to actual field identifiers supplied by
-- common subdivision. A separate tie operation enforces equality of
-- matching field slices at local identification boundaries.
def templateLeaf (bs : List Nat) (t : TemplateTerm) (role : Nat)
    (fieldIds : List Nat) : Node :=
  let ss : List Slice := (fieldIds.zip (localWidths bs t.supply role)).map
    (fun (field,w) => ⟨field,0,w⟩)
  ⟨0,0,(if role < 4 then role+1 else 0),ss,[],[],[],false,0,⟨1,1,0,false,[ss],[t.maps[role]!]⟩⟩

def equalSlice (a b : Slice) : Tie := ⟨a,b⟩

def attachLocal (children : Nat) (role : Nat) (exposed : List Slice)
    (ties : List Tie) (sumFields : List Nat) (histograms : List Histogram)
    (level : Nat) : Node :=
  ⟨1,children,role,exposed,ties,sumFields,histograms,true,level,emptyLeaf⟩

-- Canonical common nearly-even subdivisions. Offset intervals are
-- generated from widths rather than guessed separately at the two ends.
def subdivisions (width count : Nat) : List (Nat × Nat) :=
  let ws := divideBundle width count
  ws.zipIdx |>.map fun (w,i) => ((ws.take i).sum,w)

def subdivisionTies (field : Nat) (pieces : List Nat) (width : Nat) : List Tie :=
  ((subdivisions width pieces.length).zip pieces).map fun ((start,w),piece) =>
    equalSlice ⟨field,start,w⟩ ⟨piece,0,w⟩

example : subdivisions 11 3 = [(0,4),(4,4),(8,3)] := by decide
example : (splitWords [2,1,2] 23) = [3,1,2] := by decide
example : originalDemand [1,1] 15 = 1 := by decide
example : originalDemand [1,1] 1 = 0 := by decide

-- Fixed graph slot completion independent of lane widths: ordered
-- directed edges with explicit binary translations. A zero-width padding
-- edge is distinguished from retained supply/concatenation edges.
structure SourceSlot where
  source : Nat
  destination : Nat
  sourceSlot : Nat
  destinationSlot : Nat
  highDisplacement : Nat
  lowDisplacement : Nat
  origin : Option Nat
  deriving DecidableEq, Repr

def regularSlots (n d high low : Nat) (es : List SourceSlot) : Prop :=
  (∀ e ∈ es, e.source < n ∧ e.destination < n ∧ e.source ≠ e.destination ∧
    e.sourceSlot < d ∧ e.destinationSlot < d ∧
    e.highDisplacement < high ∧ e.lowDisplacement < low) ∧
  (∀ v < n, ∀ i < d,
    (es.filter (fun e => e.source == v && e.sourceSlot == i)).length = 1 ∧
    (es.filter (fun e => e.destination == v && e.destinationSlot == i)).length = 1)

def outgoingDeficit (d v : Nat) (es : List SourceSlot) : Nat :=
  d - (es.filter fun e => e.source == v).length

def incomingDeficit (d v : Nat) (es : List SourceSlot) : Nat :=
  d - (es.filter fun e => e.destination == v).length

-- In the shrinking step the degree deficit is filled by empty arcs to
-- cyclically next tag, no supplied nonzero data on a deficit edge.
def tagPadding (bases tags d : Nat) (es ps : List SourceSlot) : Prop :=
  0 < tags ∧
  (∀ e ∈ ps, e.origin = none ∧ e.source / tags = e.destination / tags ∧
    e.destination % tags = (e.source % tags+1)%tags ∧
    e.highDisplacement = 0 ∧ e.lowDisplacement = 0) ∧
  (∀ v < bases*tags, outgoingDeficit d v es = incomingDeficit d v es ∧
    (ps.filter (fun e => e.source == v)).length = outgoingDeficit d v es)

-- Actual demand ownership and exact AB concatenation boundaries. One
-- owner per corresponding bundle is derived from the source arc start.
def bundleOwner (phase : Nat) (g : SlotGraph) (id : BundleId) : PortId :=
  let arc := g.arcs[id.arc]!
  ⟨⟨phase,arc.src,id.tag⟩,arc.sourceSlot⟩

def demandOwner (phase : Nat) (r : ShrinkReport) (d : DemandPair) : PortId :=
  bundleOwner phase r.graph d.bundle

def restoreOwner (phase : Nat) (base high degree : Nat) : Option PortId :=
  leastPort ((List.range degree).map fun port => ⟨⟨phase,base,high⟩,port⟩)

-- Restoration port sets are derived from the original old graph and
-- actual width arrays. Both ordered directions are retained; local ties
-- and nonlocal demands are separated without discarding repeated ports.
structure PortSetOccurrence where
  base : Nat
  high : Nat
  low : Nat
  owner : PortId
  localTies : List PortTie
  demands : List PortTie
  deriving Repr

def restorationOccurrences (phase bases degree high low : Nat) (r : Restoration) :
    Option (List PortSetOccurrence) :=
  ((List.range bases).flatMap fun b => (List.range (high/degree)).flatMap fun h =>
    (List.range low).map fun l => (b,h,l)).mapM fun (b,h,l) => do
      let own ← restoreOwner phase b h degree
      let ps := r.portTies.filter fun p => p.source.base == b && p.source.high == h && p.source.low == l
      pure ⟨b,h,l,own,ps.filter fun p => p.source.port == p.destination.port,
        ps.filter fun p => p.source.port != p.destination.port⟩

-- General finite incidence scheme for a restoration template. The
-- graph and its independent slot labels are fixed advice, but actual
-- demand indices and widths are taken from the above port set.
structure WireScheme where
  roles : Nat
  demand : List (Nat × Nat)
  supply : List (Nat × Nat)
  deriving DecidableEq, Repr

def portScheme (degree : Nat) (p : PortSetOccurrence) (supply : List (Nat × Nat)) : WireScheme :=
  ⟨degree,p.demands.map fun t => (t.source.port,t.destination.port),supply⟩

def schemeDemandPins (g : WireScheme) (bs : List Nat) (role : Nat) : List (Nat × Nat) :=
  (g.demand.zipIdx).flatMap fun ((u,v),i) =>
    (if u == role then [(2*i,bs[i]!)] else []) ++ (if v == role then [(2*i+1,bs[i]!)] else [])

def schemeSupplyPins (g : WireScheme) (ws : List Nat) (role : Nat) : List (Nat × Nat) :=
  g.supply.zipIdx |>.filterMap fun ((u,v),i) =>
    if u == role || v == role then some (i,ws[i]!) else none

def schemeLocalWidths (g : WireScheme) (bs ws : List Nat) (role : Nat) : List Nat :=
  ((schemeDemandPins g bs role) ++ (schemeSupplyPins g ws role)).map Prod.snd

def schemeMapValue (g : WireScheme) (bs : List Nat) (t : TemplateTerm) (z s role : Nat) : Int :=
  let ds := splitWords (bs.flatMap fun w => [w,w]) z
  let ss := splitWords t.supply s
  sign t.maps[role]![localIndex ((schemeDemandPins g bs role).map (fun (i,w) => (ds[i]!,w)) ++
    (schemeSupplyPins g t.supply role).map (fun (i,w) => (ss[i]!,w)))]!

def schemeTermValue (g : WireScheme) (bs : List Nat) (t : TemplateTerm) (z : Nat) : Int :=
  ((List.range (2^t.supply.sum)).map fun s =>
    ((List.range g.roles).map (schemeMapValue g bs t z s)).foldl (· * ·) 1).sum

def schemeTermSum (g : WireScheme) (bs : List Nat) (ts : List TemplateTerm) (z : Nat) : Rat :=
  (ts.map (fun t => dyadic t.exponent * schemeTermValue g bs t z)).sum

def schemeTermShape (g : WireScheme) (bs : List Nat) (t : TemplateTerm) : Prop :=
  t.correction < 3 ∧ t.supply.length = g.supply.length ∧ t.maps.length = g.roles ∧
  (∀ role < g.roles, t.maps[role]!.length = 2^(schemeLocalWidths g bs t.supply role).sum ∧
    ∀ x ∈ t.maps[role]!, x < 3) ∧
  (t.correction ≠ 0 → t.supply.sum = 0 ∧
    ∀ role < g.roles, (t.maps[role]!.filter (· != 0)).length = 1)

def schemeAdviceAdmissible (g : WireScheme) (bs : List Nat) (m cL cH M copyBits : Nat)
    (q : List Rat) (lambda : Rat) (ts : List TemplateTerm) : Prop :=
  bs.length = g.demand.length ∧ q.length = g.supply.length ∧ 0 < lambda ∧
  (∀ p ∈ q, 0 < p) ∧ (∀ t ∈ ts, schemeTermShape g bs t) ∧
  (∀ e ∈ g.demand++g.supply, e.1 < g.roles ∧ e.2 < g.roles ∧ e.1 ≠ e.2) ∧
  (termsOf ts 0).length ≤ 2^copyBits ∧ (termsOf ts 1).length ≤ 2^(M*m) ∧
  (termsOf ts 2).length ≤ 2^(M*m) ∧
  (∀ t ∈ termsOf ts 0, demandNormSq t.supply q ≤ (lambda*m)^2 ∧
    -((cL+M)*m : Int) ≤ t.exponent ∧ t.exponent < (cH*m : Nat)) ∧
  (∀ t ∈ termsOf ts 1, (cH*m : Nat) ≤ t.exponent ∧ t.exponent ≤ ((cH+M)*m : Nat)) ∧
  (∀ t ∈ termsOf ts 2, -((cL+M)*m : Int) ≤ t.exponent ∧ t.exponent ≤ -(cL*m : Int)) ∧
  (∀ z < 2^(2*bs.sum),
    (originalDemand bs z : Rat) = schemeTermSum g bs ts z ∧
    (∃ k : Int, schemeTermSum g bs (termsOf ts 1) z = (2:Rat)^(cH*m)*k) ∧
    |schemeTermSum g bs (termsOf ts 2) z| ≤ (1:Rat)/2^(cL*m))

-- A local map's row order is fixed even when repeated port-set edges
-- occur. Templates are materialized as leaves with explicit field IDs.
def schemeLeaf (g : WireScheme) (bs : List Nat) (t : TemplateTerm) (role : Nat)
    (fieldIds : List Nat) : Node :=
  let ss : List Slice := (fieldIds.zip (schemeLocalWidths g bs t.supply role)).map
    (fun (field,w) => ⟨field,0,w⟩)
  ⟨0,0,0,ss,[],[],[],false,0,⟨1,1,0,false,[ss],[t.maps[role]!]⟩⟩

-- A concrete AB piece references the *source ordered* old field and
-- offset therein. A piece may cross old field boundaries, so compute the
-- common intersections by cumulative widths, not per-end guesses.
structure PiecePart where
  oldIndex : Nat
  oldOffset : Nat
  pieceOffset : Nat
  width : Nat
  deriving DecidableEq, Repr

def pieceParts (oldWidths : List Nat) (start width : Nat) : List PiecePart :=
  oldWidths.zipIdx |>.filterMap fun (w,i) =>
    let oldStart := (oldWidths.take i).sum
    let lo := max oldStart start
    let hi := min (oldStart+w) (start+width)
    if lo < hi then some ⟨i,lo-oldStart,lo-start,hi-lo⟩ else none

def abParts (g : SlotGraph) (cs : List Nat) (fs : List ActualField)
    (id : BundleId) (piece : Nat) : Option (List (ActualField × PiecePart)) := do
  let ab := orderedFields g <| fs.filter fun f => f.arc == id.arc && f.lane.tag == id.tag &&
      f.lane.remaining == id.remaining && thick cs f.source && thick cs f.destination
  let widths := ab.map ActualField.width
  let count := 3*(2^(2*g.d+1)*g.d)/4
  let (start,width) ← (subdivisions widths.sum count)[piece]?
  (pieceParts widths start width).mapM fun p => (ab[p.oldIndex]?).map fun f => (f,p)

example : pieceParts [3,5,2] 2 5 = [⟨0,2,0,1⟩,⟨1,0,1,4⟩] := by decide

-- Preliminary concrete shrinking data from actual old arc array and
-- selected fixed catalog terms. The term selector/order is the unique
-- per-occurrence source variable, and must satisfy its declared histogram.
structure SelectedOccurrence where
  demand : DemandPair
  owner : PortId
  template : TemplateInput
  report : SubstitutionReport
  chosenTerms : List TemplateTerm
  deriving Repr

-- Concrete executable admissibility check for the fixed advice at the
-- integral direction m*v, not the smaller occurrence width b.  The global
-- spectral/grid margin and uniform existence obligations remain separate.
structure FixedAdvice where
  cL : Nat
  cH : Nat
  M : Nat
  lambda : Rat

def integralRounded (m : Nat) (vs : List Rat) : Option (List Nat) :=
  vs.mapM fun v =>
    let a := (m : Rat)*v
    if a.den == 1 && decide (0 ≤ a) then some a.num.toNat else none

def termShapeOK (bs : List Nat) (t : TemplateTerm) : Bool :=
  t.correction < 3 && t.supply.length == 8 && t.maps.length == 6 &&
  (List.range 6).all (fun role =>
    t.maps[role]!.length == 2^(localWidths bs t.supply role).sum &&
      t.maps[role]!.all (· < 3)) &&
  (t.correction == 0 || (t.supply.sum == 0 &&
    (List.range 6).all (fun role => (t.maps[role]!.filter (· != 0)).length == 1)))

def directionOK (a : FixedAdvice) (m : Nat) (d : TemplateDirection)
    (ts : List TemplateTerm) : Bool := Id.run do
  let some bs := integralRounded m d.rounded | return false
  let q := supplyMasses ++ supplyMasses
  let one := termsOf ts 0
  let hi := termsOf ts 1
  let lo := termsOf ts 2
  return bs.length == 2 && m > 0 && a.cL > 0 && a.cH > 0 &&
    decide (0 < a.lambda) && d.choices == ts.map termChoice &&
    ts.all (termShapeOK bs) && ts.length ≤ 2^d.selectorBits &&
    hi.length ≤ 2^(a.M*m) && lo.length ≤ 2^(a.M*m) &&
    one.all (fun t => decide (demandNormSq t.supply q ≤ (a.lambda*m)^2 ∧
      -((a.cL+a.M)*m : Int) ≤ t.exponent ∧ t.exponent < (a.cH*m : Nat))) &&
    hi.all (fun t => decide ((a.cH*m : Nat) ≤ t.exponent ∧ t.exponent ≤ ((a.cH+a.M)*m : Nat))) &&
    lo.all (fun t => decide (-((a.cL+a.M)*m : Int) ≤ t.exponent ∧ t.exponent ≤ -(a.cL*m : Int))) &&
    (List.range (2^(2*bs.sum))).all (fun z =>
      decide ((originalDemand bs z : Rat) = termSum bs ts z) &&
      (termSum bs hi z / (2:Rat)^(a.cH*m)).den == 1 &&
      decide (|termSum bs lo z| ≤ (1:Rat)/2^(a.cL*m)))

def selectedOccurrences (phase m : Nat) (r : ShrinkReport) (a : FixedAdvice)
    (catalog : List (TemplateDirection × List TemplateTerm))
    (histograms : List HistogramGuess) : Option (List SelectedOccurrence) := do
  if histograms.length != r.demands.length ||
      !(catalog.all fun (d,ts) => directionOK a m d ts) then none else
  (r.demands.zip histograms).mapM fun (d,h) => do
    let t ← selectTemplate m [1/3,1] [d.aWidth,d.cdWidth]
      (catalog.map Prod.fst) h.selector h.counts
    let report ← occurrenceStats t m
    let terms ← if t.copies == 0 then some [] else do
      let bs := [d.aWidth,d.cdWidth]
      let norm := demandNormSq bs [1/3,1]
      let c ← catalog.find? fun (dr,_) =>
        dr.rounded.length == bs.length && (dr.rounded.zip bs).all (fun (v,b) =>
          decide (0 ≤ v && (b : Rat)^2 ≤ v^2*norm))
      t.selector.mapM fun k => c.2[k]?
    pure ⟨d,demandOwner phase r d,t,report,terms⟩

-- Derive the entire occurrence list internally from the exact ordered
-- demand list, advice and histogram guesses. No separately supplied
-- occurrence list can omit a demand or substitute a false report.
def retainedSupply (phase m : Nat) (r : ShrinkReport) (a : FixedAdvice)
    (catalog : List (TemplateDirection × List TemplateTerm))
    (histograms : List HistogramGuess)
    (announced : List SubstitutionReport) (p0 p' : Rat) : Option (List SupplyField) := do
  let occ ← selectedOccurrences phase m r a catalog histograms
  if occ.map SelectedOccurrence.report != announced then none else
  let second := placement announced
  let fs ← occ.mapM fun o => do
    let ps ← roles r second o.demand
    pure (retainedFields second ps o.template)
  let pieces ← fs.flatten.mapM (splitSupply p0 p')
  pure pieces.flatten

-- The lane records are concatenated in source order and translated at
-- the receiver. Sender equality includes every zero padding bit.
def recordsAtCoset (a : List Key) (width : Nat) : Option (List Bool) :=
  recordBits width a

def receivedLane (sourceRecords : List Key) (displacement lane : Nat) : Option Key :=
  sourceRecords[lane ^^^ displacement]?

def checksCosetRecord (sourceRecords : List Key) (width : Nat) (bits : List Bool) : Prop :=
  recordsAtCoset sourceRecords width = some bits

-- Ordered paid header from source-selected lengths; no private data in it.
def paidHeader (short : Nat) (payload lengths : List Nat) : List Nat :=
  taskHeader short payload lengths

def publicInputCost (short : Nat) (payload lengths : List Nat) : Nat :=
  (paidHeader short payload lengths).length*short + lengths.sum

-- The repacking transport topology is derived from high descriptors
-- alone. A message has one fixed padded record per low index, and its
-- receiving order applies the known displacement. Variable group sizes
-- are encoded by the prefix offsets of the old-base residue counts.
structure MoveWire where
  source : Position
  destination : Position
  displacement : Nat
  slot : Nat
  length : Nat
  deriving DecidableEq, Repr

def repackMoveWires (phase recordWidth : Nat) (a : PublicRepack)
    (declared : DeclaredScan) (r : IssuedRepack) : List MoveWire :=
  let residues := (declared.bases.map BaseReport.groupSize).map (fun t => a.R/t)
  r.groups.flatMap fun g =>
    let residueCount := residues[g.oldBase]!
    let newBase := (residues.take g.oldBase).sum + g.newCoset%residueCount
    let newHigh := g.newCoset/residueCount
    g.oldHighParts.zipIdx |>.map fun ((h,dx),slot) =>
      ⟨⟨phase,g.oldBase,h⟩,⟨phase+1,newBase,newHigh⟩,dx,slot,recordWidth*a.low⟩

structure RepackTaskHeader where
  base : Nat
  lengths : List Nat
  header : List Nat
  paid : Nat
  deriving DecidableEq, Repr

-- The source's public plan payload contains the selected transform and
-- ordered source-coset/destination-coset/slot/displacement descriptors.
-- A base task receives its complete previous array in high order and
-- sends each newly assigned coset record; both are paid message ports.
def rawRepackHeader (short phase recordWidth : Nat) (a : PublicRepack)
    (d : DeclaredScan) (r : IssuedRepack) (base : Nat) : RepackTaskHeader :=
  let ws := (repackMoveWires phase recordWidth a d r).filter fun w => w.source.base == base
  let lengths := List.replicate a.high (recordWidth*a.low) ++ ws.map MoveWire.length
  let payload := [phase,base,r.selected.a,r.selected.b,r.selected.columns.length] ++
    r.selected.columns ++ ws.flatMap (fun w =>
      [w.source.high,w.destination.base,w.destination.high,w.slot,w.displacement,w.length])
  ⟨base,lengths,paidHeader short payload lengths,publicInputCost short payload lengths⟩

-- Raw arithmetic is not an issued header if one of its cells would
-- truncate to a short word. Produce headers only on a checked public report.
def publicRepackHeader (short phase recordWidth : Nat) (a : PublicRepack)
    (d : DeclaredScan) (base : Nat) : Option RepackTaskHeader := do
  if short == 0 || base >= a.baseCount then none else
  let r ← issueRepack a d
  let h := rawRepackHeader short phase recordWidth a d r base
  if h.header.all (· < 2^short) then some h else none

-- Per-position dictionary operation on the actual tree and field data,
-- with exact zero rejection and sign multiplication. This does not assume
-- the machine has generated, checked or serialized those trees.
def semanticPosition (keyLimit : Nat) (acc : Int) (k : Key) : Option Int :=
  let bs := serialize k
  if bs.length ≤ keyLimit then accumulate acc (dictionary bs) else none

def semanticPositionList (keyLimit : Nat) (ks : List Key) : Option Int :=
  ks.foldlM (semanticPosition keyLimit) 1

example : paidHeader 4 [7] [2,3] = [8,2,37,2,32,3,34,7] := by decide
example : publicInputCost 4 [7] [2,3] = 37 := by decide

def testPublic : PublicRepack := ⟨1,1,2,1,2,3,4,1,2,[⟨0,1,0,0,0,0⟩,⟨1,0,0,0,0,0⟩],[[0]]⟩
def testReport : DeclaredScan :=
  let b : BaseReport := ⟨2,2,2,2⟩
  let c : CandidateBaseReport := ⟨b,[⟨1,1⟩,⟨1,1⟩],4⟩
  ⟨[b,b],[[c,c],[c,c]]⟩
-- Public reports can issue independently of a private array, including
-- one which fails the separate private scan.
/-- info: true -/
#guard_msgs in
#eval (issueRepack testPublic testReport).isSome
/-- info: true -/
#guard_msgs in
#eval publicDomain testPublic testReport
example : issueRepack {testPublic with arcs := []} testReport = none := by rfl
example : publicGraphOK {testPublic with arcs := [⟨0,0,99,99,0,0⟩,⟨1,0,0,0,0,0⟩]} = false := by decide
example : publicGraphOK {testPublic with d := 3} = false := by decide
example : publicGraphOK {testPublic with arcs := [⟨0,1,1,0,0,0⟩,⟨1,0,0,0,0,0⟩]} = false := by decide
#eval declaredSizes testPublic testReport.bases
example : sourceField (.active 7 2 5 3) = .active 7 2 5 0 := by rfl
example : ¬ privateScan testPublic testReport [] := by
  intro h
  have h' := h.1
  contradiction

-- A genuine one-bit demand transported through a one-bit supply wire
-- with equality maps at both ends. This checks the row order and local
-- contraction, not template existence under the source spectral condition.
def testScheme : WireScheme := ⟨2,[(0,1)],[(0,1)]⟩
def testTerm : TemplateTerm := ⟨[1],[[1,0,0,1],[1,0,0,1]],0,0⟩
example : (List.range 4).map (schemeTermValue testScheme [1] testTerm) = [1,0,0,1] := by decide
example : (List.range 4).map (originalDemand [1]) = [1,0,0,1] := by decide

-- Fixed one-bit actual graph shift. Both endpoint IDs agree after
-- translation; within-bundle permutation is kept separate from ownership.
def shiftedBlock : Block 8 :=
  ⟨2,fun _ => 1,1,fun (_,which) => ⟨if which then 1 else 0,0⟩,
    fun _ => (3 : BitVec 3),fun _ => []⟩
example : inputValue (U:=2) (Q:=4) shiftedBlock (fun _ _ => false)
    (fun _ _ l => l) 2 (.active 0 0 999 0) = none := by simp [inputValue, shiftedBlock, linkCount]
example : inputValue (U:=2) (Q:=4) shiftedBlock (fun _ _ => false)
    (fun _ _ l => l) 0 (.active 0 0 0 0) = none := by simp [inputValue, shiftedBlock, linkCount]
example : inputValue (U:=2) (Q:=4) shiftedBlock (fun _ _ => false)
    (fun _ _ l => l) 2 (.active 0 0 1 0) = some 1 := by simp [inputValue, shiftedBlock, linkCount]
example : originalArcs shiftedBlock 4 2 = [⟨0,0,1,0,0,0,1,1⟩] := by decide
example : originalField shiftedBlock 4 2 ⟨0,by decide⟩ ⟨0,by decide⟩ 0 1 = some (.active 0 0 1 0) := by decide
example : originalField shiftedBlock 4 2 ⟨1,by decide⟩ ⟨0,by decide⟩ 0 0 = some (.active 0 0 1 1) := by decide

-- Reviewer regression: real regular d=1 graph and 192 actual demands.
def shrinkFixture : SlotGraph :=
  ⟨2,1,16,1,[⟨0,1,0,0,⟨0,0,0,0⟩⟩,⟨1,0,0,0,⟨0,0,0,0⟩⟩]⟩
def shrinkReportFixture := shrinkingDemands shrinkFixture (List.replicate 2 (List.replicate 128 1))
def badTerm : TemplateTerm := ⟨List.replicate 8 1,[],0,0⟩
def badDirection : TemplateDirection := ⟨[1,1],0,[termChoice badTerm]⟩
def fixtureAdvice : FixedAdvice := ⟨1,1,1,10⟩
example : slotGood shrinkFixture = true := by decide
-- Native evaluation of the entire real finite demand fixture. Expected some 192.
/-- info: some 192 -/
#guard_msgs in
#eval shrinkReportFixture.map (fun r => r.demands.length)
-- Expected true: malformed map cannot be selected.
/-- info: true -/
#guard_msgs in
#eval (shrinkReportFixture.bind fun r => selectedOccurrences 0 3 r fixtureAdvice
    [(badDirection,[badTerm])] (List.replicate 192 ⟨[0],[1]⟩)).isNone
-- Expected true: nonempty real demand report cannot yield empty supply by omission.
/-- info: true -/
#guard_msgs in
#eval (shrinkReportFixture.bind fun r => retainedSupply 0 3 r fixtureAdvice [] [] [] 1 1).isNone
example : (publicRepackHeader 0 0 1 testPublic testReport 0).isNone = true := by decide
/-- info: true -/
#guard_msgs in
#eval (publicRepackHeader 1 0 1 testPublic testReport 0).isNone
/-- info: true -/
#guard_msgs in
#eval (publicRepackHeader 16 0 1 testPublic testReport 0).isSome

-- Positive finite direction: route AB via AC/BC, CD via CN/DN.
def validTerm : TemplateTerm :=
  ⟨[1,0,0,1,1,0,1,0],
    [[1,0,0,1],[1,0,0,1],
     (List.range 16).map (fun z => if z.testBit 0 == z.testBit 3 &&
       z.testBit 1 == z.testBit 2 then 1 else 0),
     [1,0,0,1],[1],[1,0,0,1]],0,0⟩
/-- info: true -/
#guard_msgs in
#eval directionOK fixtureAdvice 1 ⟨[1,1],0,[termChoice validTerm]⟩ [validTerm]
/-- info: false -/
#guard_msgs in
#eval directionOK fixtureAdvice 1 ⟨[1/2,1],0,[termChoice validTerm]⟩ [validTerm]

#print axioms inputValue
#print axioms publicGraphOK
#print axioms publicRepackHeader
#print axioms directionOK
#print axioms issueRepack
#print axioms privateScan
#print axioms originalBundleAt
#print axioms originalArrays
#print axioms templateAdmissible
#print axioms selectedOccurrences
#print axioms retainedSupply
#print axioms abParts
#print axioms sourceValues
#print axioms schemeAdviceAdmissible
#print axioms restorationOccurrences
#print axioms crossings
#print axioms repackMoveWires
#print axioms semanticPositionList
end MultiRoundSourcePlan
