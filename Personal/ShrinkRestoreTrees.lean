import Personal.SourceFieldTreeComposition
import Personal.ShrinkRestoreGraph

/- Source: Antoine-Auguste Le Blanc, paper.tex §A.5, CC BY 4.0.
Independent local implementation. OpenAI/math pinned revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0:
CompressorRecordsShrink (blob e15c541abdc86e62410936a1a42f914aa4327d9c)
row/decode address separation, inspected retained source; no imported code.
Dense local truth tables below are mathematical specifications only.
They are not claimed to have the packed source representation's size bound. -/
namespace ShrinkRestoreTrees
open PackedPhaseCompiler PackedKeyDictionaryDefinitions MultiRoundSourcePlan
open SourceFieldTreeComposition PhasePlanComposition PackedPlanOrigin
open ShrinkRestoreGraph
set_option autoImplicit false

abbrev Values := Nat → Nat → Nat → Nat

def publicOf (p : PublicGraph) : PublicRepack :=
  ⟨0,p.degree,p.high,p.low,1,0,0,0,p.bases,graphArcs p,[]⟩

structure Build where
  fs : List Field
  ns : List Node
  children : Nat
  roots : List (Endpoint × Nat)
  carry : List Slice
  sums : List Nat
  ties : List Tie
  active : List Nat
  deriving Repr

def start (as : Assembly) : Build :=
  let ids := as.roots.map Prod.snd
  ⟨as.fields.zipIdx |>.map (fun (f,i) => if ids.contains i then {f with role:=3,value:=0} else f),
   as.nodes,as.children,as.roots,as.layout.filter (fun s => !ids.contains s.field),ids,[],[]⟩

def oldId (b : Build) (e : Endpoint) : Option Nat :=
  (b.roots.find? (fun q => q.1 == e)).map Prod.snd

def field (b : Build) (w v : Nat) (active : Bool) : Build × Nat :=
  let i := b.fs.length
  let f : Field := ⟨(if active then 0 else 3),w,w,(if active then v else 0)⟩
  (⟨b.fs++[f],b.ns,b.children,b.roots,b.carry,(if active then b.sums else b.sums++[i]), b.ties, (if active then b.active++[i] else b.active)⟩, i)

def tie (b : Build) (a c : Slice) : Build :=
  {b with ties:=b.ties++[⟨a,c⟩]}

def emit (b : Build) (n : Node) : Build :=
  {b with ns:=b.ns++[n],children:=b.children+1}

def width (b : Build) (i : Nat) : Nat := b.fs[i]!.width

def whole (b : Build) (i : Nat) : Slice := ⟨i,0,width b i⟩

def done (b : Build) (digit : Nat) : Option Lane := do
  let connected := b.ties.flatMap (fun t => [t.first,t.second])
  if !(b.roots.map Prod.snd).all (fun i =>
    width b i == 0 || rootFieldCovered connected i (width b i)) then none else
  let layout := b.carry ++ b.active.map (whole b)
  let n : Node := ⟨1,b.children,0,layout,b.ties,b.sums,[],false,0,emptyLeaf⟩
  let k : Key := ⟨b.fs,b.ns++[n],digit⟩
  if !admissible k then none else pure ⟨b.active.map (width b),k⟩

structure ArcEnd where
  arc : Nat
  sourceHigh : Nat
  sourceLow : Nat
  outgoing : Bool
  slot : Nat
  deriving Repr, DecidableEq

def newEnds (p : PublicGraph) (b h l : Nat) : Option (List ArcEnd) :=
  ([true,false].flatMap fun d => (List.range p.degree).map fun s => (d,s)).mapM
    fun (d,s) => do
      let (e,i) ← p.slots.zipIdx.find? fun (e,_) =>
        if d then e.source == b && e.sourceSlot == s else e.destination == b && e.destinationSlot == s
      pure ⟨i,if d then h else h ^^^ e.highDisplacement,
        if d then l else l ^^^ e.lowDisplacement,d,s⟩

def allocateEnds (p : PublicGraph) (b h l : Nat) (v : Values) (ws : ArcEnd → Option Nat)
    (a : Build) : Option (Build × List (ArcEnd × Nat)) := do
  let es ← newEnds p b h l
  es.foldlM (fun (a,rs) e => do
    let w ← ws e
    let (a,i) := field a w (v e.arc e.sourceHigh e.sourceLow) true
    pure (a,rs++[(e,i)])) (a,[])

def oldCoordEndpoint (g : SlotGraph) (p : OldPosition) (out : Bool) (s : Nat) : Endpoint :=
  ⟨p.base,(coords g).idxOf p.coord,0,out,s⟩

def slotPublic (g : SlotGraph) : PublicRepack :=
  ⟨0,g.d,(coords g).length,1,1,0,0,0,g.bases,
    g.arcs.map (fun a => ⟨a.src,a.dst,a.sourceSlot,a.destSlot,0,0⟩),[]⟩

def oldSlice (g : SlotGraph) (a : Build) (f : ActualField) (out : Bool)
    (off w : Nat) : Option Slice := do
  let arc ← g.arcs[f.arc]?
  let e := oldCoordEndpoint g (if out then f.source else f.destination) out
    (if out then arc.sourceSlot else arc.destSlot)
  let i ← oldId a e
  if off+w > width a i then none else pure ⟨i,off,w⟩

-- A dense local role table is determined by its actual rounded template,
-- the incident demand words and full supply words. The record of selectors
-- is first, in source order, followed by the ordered edge-data words.
structure OccData where
  scheme : WireScheme
  actual : List Nat
  rounded : List Nat
  terms : List TemplateTerm
  copies : Nat
  selectorBits : Nat
  histogram : List Nat
  deriving Repr

local instance : Inhabited TemplateTerm := ⟨⟨[],[],0,0⟩⟩

def selectorWidth (o : OccData) : Nat := o.copies*o.selectorBits

def edgeWidth (o : OccData) (e : Nat) : Nat :=
  selectorWidth o + ((o.terms.zip o.histogram).map fun (t,c) => c*t.supply[e]!).sum

def dpins (o : OccData) (r : Nat) := schemeDemandPins o.scheme o.actual r

def spins (o : OccData) (r : Nat) :=
  schemeSupplyPins o.scheme ((List.range o.scheme.supply.length).map (edgeWidth o)) r

def roleCode (o : OccData) (r z : Nat) : Nat := Id.run do
  if o.copies == 0 then return 1
  let ds := dpins o r
  let ss := spins o r
  let words := splitWords ((ds++ss).map Prod.snd) z
  let sw := selectorWidth o
  let supply := words.drop ds.length
  let record := supply.head! % 2^sw
  let sel := splitWords (List.replicate o.copies o.selectorBits) record
  if ss.isEmpty || !supply.all (fun u => u % 2^sw == record) ||
    !sel.all (· < o.terms.length) || counts o.terms.length sel != o.histogram then return 0
  let chosen := sel.map fun i => o.terms[i]!
  let sign := (List.range o.copies).foldl (fun acc j =>
    let t := chosen[j]!
    let dem := ds.zipIdx |>.map fun ((i,_),k) =>
      let w := o.rounded[i/2]!
      (words[k]! / 2^(j*w) % 2^w,w)
    let sup := ss.zipIdx |>.map fun ((e,_),k) =>
      let w := t.supply[e]!
      let off := sw + (((chosen.take j).map fun u => u.supply[e]!).sum)
      (supply[k]! / 2^off % 2^w,w)
    acc * PackedSourceInterface.sign t.maps[r]![localIndex (dem++sup)]!) (1:Int)
  return if sign == 0 then 0 else if sign == 1 then 1 else 2

def roleNode (o : OccData) (r : Nat) (ss : List Slice) : Node :=
  ⟨0,0,0,ss,[],[],[],false,0,⟨1,1,0,false,[ss],
    [(List.range (rowCount ss)).map (roleCode o r)]⟩⟩

-- Internal edges get exactly one common variable even if both roles are
-- the same position. Inter-position supplies are attached to the ordered
-- newly allocated active slots, using the exact common split offsets.
def addLocal (o : OccData) (roles : List Nat)
    (demand : Nat → Nat → Option (List (Slice × Nat)))
    (supply : Nat → Option (List Slice))
    (a : Build) : Option Build := do
  let incident := (List.range o.scheme.supply.length).filter fun e =>
    roles.contains o.scheme.supply[e]!.1 || roles.contains o.scheme.supply[e]!.2
  let (a,ids) ← incident.foldlM (fun (a,ids) e => do
    let w := edgeWidth o e
    let (a,i) := field a w 0 false
    let pieces ← supply e
    if !pieces.isEmpty && (pieces.map Slice.width).sum != w then none else
    let a := pieces.zipIdx |>.foldl (fun a (s,j) =>
      tie a s ⟨i,((pieces.take j).map Slice.width).sum,s.width⟩) a
    pure (a,ids++[(e,i)])) (a,[])
  roles.foldlM (fun a r => do
    let (a,ds) ← (dpins o r).foldlM (fun (a,ds) (d,w) => do
      let ps ← demand r d
      if (ps.map (fun p => p.1.width)).sum != w then none else
      let (a,i) := field a w 0 false
      let a := ps.foldl (fun a (s,off) => tie a s ⟨i,off,s.width⟩) a
      pure (a,ds++[whole a i])) (a,[])
    let ss ← (spins o r).mapM fun (e,_) => do
      let (_,i) ← ids.find? fun x => x.1 == e
      pure (whole a i)
    pure (emit a (roleNode o r (ds++ss)))) a

def shrinkData (m : Nat) (catalog : List (TemplateDirection × List TemplateTerm))
    (o : SelectedOccurrence) : Option OccData := do
  let actual := [o.demand.aWidth,o.demand.cdWidth]
  if o.template.copies == 0 then
    pure ⟨⟨6,demandEnds,supplyEnds⟩,actual,actual,[],0,0,[]⟩
  else
    let norm := demandNormSq actual [1/3,1]
    let (d,ts) ← catalog.find? fun (dr,_) => dr.rounded.length == 2 &&
      (dr.rounded.zip actual).all (fun (v,b) => decide (0 ≤ v && (b:Rat)^2 ≤ v^2*norm))
    let rounded ← integralRounded m d.rounded
    pure ⟨⟨6,demandEnds,supplyEnds⟩,actual,rounded,ts,o.template.copies,
      d.selectorBits,o.template.announced⟩

def shrinkPosition (g : SlotGraph) (r : ShrinkReport) (p : GraphStep)
    (input : ShrinkInputs) (os : List SelectedOccurrence) (ds : List OccData)
    (fs : List ActualField) (second : Bool) (v digit : Values)
    (b h l : Nat) : Option Lane := do
  let pos : NewPosition := ⟨b/g.tags,b%g.tags,h*p.graph.low+l⟩
  let ls := input.movement.filter (fun x => x.destination == pos)
  let as ← gather (slotPublic g) (ls.map fun x =>
    (oldCoordEndpoint g x.source true 0,x.lane))
  let a := start as
  let pieceAt (e : ArcEnd) : Option CommonSupplyPiece := do
    let link ← p.links[e.arc]?
    if link.origin.kind != 0 then none else
    let c := cdCoordinate g link (e.sourceHigh*p.graph.low+e.sourceLow) r.colors
    let (_,j) ← os.zipIdx.find? fun (o,_) => o.demand.cPort.arc == link.origin.arc &&
       o.demand.cPort.lane == c
    input.subdivisions.find? fun s => s.occurrence == j && s.edge == link.origin.supply &&
      s.parallel == link.origin.parallel
  let (a,ends) ← allocateEnds p.graph b h l v (fun e => do
    let link ← p.links[e.arc]?
    if link.origin.kind == 3 then some 0 else (pieceAt e).map CommonSupplyPiece.width) a
  let attached := ends.filterMap fun (ep,i) => (pieceAt ep).map (fun pc => (pc,i))
  let a ← (os.zip ds).zipIdx.foldlM (fun a ((o,d),j) => do
    let rs ← roles r second o.demand
    let positions := roleList rs
    let localRoles := (positions.zipIdx.filter fun (x,_) => x == pos).map Prod.snd
    if localRoles.isEmpty then pure a else
    let same := os.filter fun q => q.demand.bundle == o.demand.bundle
    let index := (same.map (fun q => q.demand.cPort)).idxOf o.demand.cPort
    let ab ← abParts g r.colors fs o.demand.bundle index
    let demand := fun (_role k : Nat) => do
      if k < 2 then
        ab.mapM fun (f,part) => do
          let s ← oldSlice g a f (k == 0) part.oldOffset part.width
          pure (s,part.pieceOffset)
      else do
        let out := thick r.colors o.demand.cPort.source == (k == 3)
        let s ← oldSlice g a o.demand.cPort out 0 o.demand.cdWidth
        pure [(s,0)]
    let supply := fun e =>
      let candidates :=  attached.filterMap fun (pc,i) => do
        if pc.occurrence == j && pc.edge == e then some (pc.parallel,whole a i) else none
      let sorted := candidates.mergeSort fun x y => x.1 ≤ y.1
      if positions[d.scheme.supply[e]!.1]! == positions[d.scheme.supply[e]!.2]! then some []
      else if !sorted.isEmpty then some (sorted.map Prod.snd) else none
    addLocal d localRoles demand supply a) a
  done a (digit b h l)

def shrinkTrees (phase m : Nat) (g : SlotGraph) (old : Bases)
    (degree low : Nat) (advice : FixedAdvice)
    (catalog : List (TemplateDirection × List TemplateTerm))
    (histograms : List HistogramGuess) (reports : List SubstitutionReport)
    (value level : Values) : Option Bases := do
  let p ← shrinkPublic g degree low reports
  let input ← checkedShrinkInputs phase m g old advice catalog histograms reports
     degree (2^(2*g.d+1)*g.d*g.d : Nat)
  let r ← shrinkingDemands g input.widths
  let os ← selectedOccurrences phase m r advice catalog histograms
  let ds ← os.mapM (shrinkData m catalog)
  let fs ← fieldsAt g input.widths
  (List.range p.graph.bases).mapM fun b =>
    (laneIndices p.graph.high p.graph.low).mapM fun (h,l) =>
      shrinkPosition g r p input os ds fs (placement reports) value level b h l

structure RestoreDirection where
  rounded : List Rat
  selectorBits : Nat
  terms : List TemplateTerm
  deriving Repr

structure RestoreChoice where
  catalog : List RestoreDirection
  guess : HistogramGuess
  deriving Repr

def restoreTermOK (scheme : WireScheme) (bs : List Nat) (t : TemplateTerm) : Bool :=
  t.correction < 3 && t.supply.length == scheme.supply.length &&
    t.maps.length == scheme.roles &&
    (List.range scheme.roles).all (fun r =>
      t.maps[r]!.length == 2^(schemeLocalWidths scheme bs t.supply r).sum &&
      t.maps[r]!.all (· < 3)) &&
    (t.correction == 0 || (t.supply.sum == 0 &&
      t.maps.all (fun table => (table.filter (· != 0)).length == 1)))

def restoreDirectionOK (scheme : WireScheme) (m : Nat) (a : FixedAdvice)
    (mass : Rat) (d : RestoreDirection) : Bool := Id.run do
  let some bs := integralRounded m d.rounded | return false
  let q := List.replicate scheme.supply.length mass
  let ordinary := termsOf d.terms 0
  let hi := termsOf d.terms 1
  let lo := termsOf d.terms 2
  return bs.length == scheme.demand.length && m > 0 && a.cL > 0 && a.cH > 0 &&
    decide (0 < a.lambda ∧ 0 < mass) &&
    d.terms.all (restoreTermOK scheme bs) && d.terms.length ≤ 2^d.selectorBits &&
    hi.length ≤ 2^(a.M*m) && lo.length ≤ 2^(a.M*m) &&
    ordinary.all (fun t => decide (demandNormSq t.supply q ≤ (a.lambda*m)^2 ∧
      -((a.cL+a.M)*m : Int) ≤ t.exponent ∧ t.exponent < (a.cH*m : Nat))) &&
    hi.all (fun t => decide ((a.cH*m : Nat) ≤ t.exponent ∧ t.exponent ≤ ((a.cH+a.M)*m : Int))) &&
    lo.all (fun t => decide (-((a.cL+a.M)*m : Int) ≤ t.exponent ∧ t.exponent ≤ -(a.cL*m : Int))) &&
    (List.range (2^(2*bs.sum))).all (fun z =>
      decide ((originalDemand bs z : Rat) = schemeTermSum scheme bs d.terms z) &&
        (schemeTermSum scheme bs hi z / (2:Rat)^(a.cH*m)).den == 1 &&
        decide (|schemeTermSum scheme bs lo z| ≤ (1:Rat)/2^(a.cL*m)))

def restoreData (degree oldDegree m : Nat) (ports : List (Nat × Nat))
    (a : FixedAdvice) (o : PortSetOccurrence) (choice : RestoreChoice) : Option OccData := do
  let scheme := portScheme oldDegree o ports
  let actual := o.demands.map PortTie.width
  let norm := demandNormSq actual (List.replicate actual.length 1)
  if norm == 0 then
    if choice.guess.selector.isEmpty && choice.guess.counts.isEmpty then
      pure ⟨scheme,actual,actual,[],0,0,[]⟩
    else none
  else
    if !choice.catalog.all (restoreDirectionOK scheme m a ((oldDegree : Rat)/degree)) then none else
    let d ← choice.catalog.find? fun d =>
      d.rounded.length == actual.length &&
      (d.rounded.zip actual).all (fun (v,b) => decide (0 ≤ v && (b:Rat)^2 ≤ v^2*norm))
    let rounded ← integralRounded m d.rounded
    let copies ← (List.range (norm.num.natAbs+norm.den+2)).find? fun k =>
      decide (norm ≤ (k*m : Nat)^2)
    if !(actual.zip rounded).all (fun (b,w) => b ≤ copies*w) ||
      choice.guess.selector.length != copies ||
      !choice.guess.selector.all (· < d.terms.length) ||
      counts d.terms.length choice.guess.selector != choice.guess.counts then none else
    pure ⟨scheme,actual,rounded,d.terms,copies,d.selectorBits,choice.guess.counts⟩

def concatFor (p : PublicGraph) (r : Restoration) (e : ArcEnd) (link : Link) :
    Option Concatenation := do
  let old ← p.slots[link.origin.arc]?
  r.concatenations.find? fun c =>
    c.source == ⟨old.source,old.sourceSlot,e.sourceHigh,e.sourceLow⟩ &&
    c.destination == ⟨old.destination,old.destinationSlot,
      e.sourceHigh ^^^ (old.highDisplacement/p.degree),e.sourceLow ^^^ old.lowDisplacement⟩

def restoreOldSlice (p : PublicGraph) (a : Build) (t : PortTie) : Option Slice := do
  let e : Endpoint := ⟨t.source.base,t.source.high*p.degree+t.source.port,
    t.source.low,!t.incoming,t.destination.port⟩
  let i ← oldId a e
  if width a i != t.width then none else pure (whole a i)

def restoreNewSlice (p : PublicGraph) (step : GraphStep) (_a : Build)
    (ends : List (ArcEnd × Nat)) (r : Restoration) (t : PortTie) : Option Slice := do
  let (e,i) ← ends.find? fun (e,_) =>
    let link := step.links[e.arc]!
    match p.slots[link.origin.arc]? with
    | none => false
    | some old => link.origin.kind == 1 && e.outgoing == !t.incoming &&
      (if t.incoming then old.destinationSlot else old.sourceSlot) == t.destination.port
  let link ← step.links[e.arc]?
  let old ← p.slots[link.origin.arc]?
  let c ← concatFor p r e link
  -- Old incoming local port already includes the low/high transport.
  -- XOR only its port number to recover the source segment ordinal.
  let j := if t.incoming then t.source.port ^^^ (old.highDisplacement%p.degree) else t.source.port
  let w ← c.widths[j]?
  if w != t.width then none else pure ⟨i,(c.widths.take j).sum,w⟩

def restorePosition (p : PublicGraph) (step : GraphStep) (old : Bases)
    (r : Restoration) (o : PortSetOccurrence) (d : OccData)
    (value level : Values) (port : Nat) : Option Lane := do
  let b := o.base*p.degree+port
  let h := o.high
  let l := o.low
  let a := publicOf p
  let e : Endpoint := ⟨o.base,h*p.degree+port,l,true,0⟩
  let lane ← laneAt a old e
  let as ← gather a [(e,lane)]
  let a := start as
  let (a,ends) ← allocateEnds step.graph b h l value (fun e => do
    let link ← step.links[e.arc]?
    if link.origin.kind == 3 then pure 0
    else if link.origin.kind == 1 then (concatFor p r e link).map (fun c => c.widths.sum)
    else if link.origin.kind == 2 then pure (edgeWidth d link.origin.supply)
    else none) a
  let a ← (o.localTies.filter fun t => t.source.port == port).foldlM (fun a t => do
    let s ← restoreOldSlice p a t
    let v ← restoreNewSlice p step a ends r t
    pure (tie a s v)) a
  let demand := fun (_role k : Nat) => do
    let t ← o.demands[k/2]?
    let s ← if k%2 == 0 then restoreOldSlice p a t else restoreNewSlice p step a ends r t
    pure [(s,0)]
  let supply := fun e => do
    let (_,i) ← ends.find? fun (ep,_) =>
      let link := step.links[ep.arc]!
      link.origin.kind == 2 && link.origin.supply == e
    pure [whole a i]
  let a ← addLocal d [port] demand supply a
  done a (level b h l)

def restoreTrees (phase m : Nat) (p : PublicGraph) (old : Bases)
    (degree : Nat) (ports : List (Nat × Nat)) (advice : FixedAdvice)
    (choices : List RestoreChoice) (value level : Values) : Option Bases := do
  let step ← restorePublic p degree ports
  let (r,occ) ← restoreInputs phase (publicOf p) old
  if occ.length != choices.length then none else
  let data ← (occ.zip choices).mapM fun (o,c) => restoreData degree p.degree m ports advice o c
  (List.range step.graph.bases).mapM fun b =>
    (laneIndices step.graph.high step.graph.low).mapM fun (h,l) => do
      let (o,d) ← (occ.zip data).find? fun (o,_) => o.base == b/p.degree && o.high == h && o.low == l
      restorePosition p step old r o d value level (b%p.degree)


-- Tests: concrete signed zero-width old trees, actual shifted restoration,
-- and same selector record on every incident edge (mismatch rejects).
def zeroLane (degree : Nat) : Lane :=
  let fs : List Field := List.replicate (2*degree) ⟨0,0,0,0⟩
  let ss : List Slice := (List.range (2*degree)).map fun i => ⟨i,0,0⟩
  ⟨List.replicate (2*degree) 0,⟨fs,
    [⟨0,0,0,ss,[],[],[],false,0,⟨1,1,0,false,[ss],[[2]]⟩⟩],0⟩⟩

def zeroRestore : Option Lane := do
  let old := List.replicate properGraph.bases
    (List.replicate (properGraph.high*properGraph.low) (zeroLane 2))
  let step ← restorePublic properGraph 128 properAdvice
  let (r,occ) ← restoreInputs 0 (publicOf properGraph) old
  let o ← occ[0]?
  let d ← restoreData 128 properGraph.degree 1 properAdvice fixtureAdvice o ⟨[],⟨[],[]⟩⟩
  restorePosition properGraph step old r o d (fun _ _ _ => 0) (fun _ _ _ => 0) 0

/-- info: some (256, -1) -/
#guard_msgs in
#eval (zeroRestore.map fun lane => (lane.widths.length,contraction lane.tree))

def selectorDemo : OccData :=
  ⟨⟨2,[],[(0,1),(1,0)]⟩,[],[],
    [⟨[0,0],[[1],[1]],0,0⟩,⟨[0,0],[[2],[1]],1,2⟩],1,1,[0,1]⟩

#guard roleCode selectorDemo 0 3 == 2
#guard roleCode selectorDemo 0 1 == 0
#guard roleCode selectorDemo 0 0 == 0

-- One actual position of the full structural shrink; deliberately
-- avoid a quadratic exhaustive whole-graph regression in the compiler.
def zeroShrinkPosition : Option Lane := do
  let old := List.replicate shrinkFixture.bases
    (List.replicate (coords shrinkFixture).length (zeroLane 1))
  let ws ← slotWidths shrinkFixture old
  let r ← shrinkingDemands shrinkFixture ws
  let hs := List.replicate r.demands.length (⟨[],[]⟩ : HistogramGuess)
  let os ← selectedOccurrences 0 1 r fixtureAdvice [] hs
  let reports := os.map SelectedOccurrence.report
  let p ← shrinkPublic shrinkFixture 128 1 reports
  let input ← checkedShrinkInputs 0 1 shrinkFixture old fixtureAdvice [] hs reports 128 8
  let ds ← os.mapM (shrinkData 1 [])
  let fs ← fieldsAt shrinkFixture ws
  shrinkPosition shrinkFixture r p input os ds fs (placement reports)
    (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0 0

/-- info: some 256 -/
#guard_msgs in
#eval zeroShrinkPosition.map (fun l => l.widths.length)

-- A fixed catalog is indexed by the actual incidence scheme before any
-- histogram is guessed. The only occurrence-level payload is a histogram.
def canonicalHistogram (cs : List Nat) : HistogramGuess :=
  ⟨cs.zipIdx.flatMap (fun (n,i) => List.replicate n i),cs⟩

def restoreTreesFixed (phase m : Nat) (p : PublicGraph) (old : Bases)
    (degree : Nat) (ports : List (Nat × Nat)) (advice : FixedAdvice)
    (catalog : WireScheme → List RestoreDirection) (counts : List (List Nat))
    (value level : Values) : Option Bases := do
  let (_,occ) ← restoreInputs phase (publicOf p) old
  if occ.length != counts.length then none else
  let choices := (occ.zip counts).map fun (o,c) =>
    (⟨catalog (portScheme p.degree o ports),canonicalHistogram c⟩ : RestoreChoice)
  restoreTrees phase m p old degree ports advice choices value level

def scalarExponent (o : OccData) : Int :=
  ((o.terms.zip o.histogram).map fun (t,c) => t.exponent*(c : Int)).sum

#print axioms restoreTreesFixed
#print axioms shrinkTrees
#print axioms restoreTrees
end ShrinkRestoreTrees
