import Personal.RoutingControlCompiler

/- Source §§A.7 8260–8642, Antoine-Auguste Le Blanc, CC BY 4.0.
   Typed source instructions, with actual accessed state before decision.
   No primitive RAM compilation, resource estimate, or paper theorem.
   Existing RoutingControlCompiler supplies finite rational menu evaluation,
   arithmetic and packing; its postcomputed machineRun is NOT used.
   OpenAI math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
   Apache-2.0 (see repository reference license). Inspected exact files:
   VPVNP/CompressorRecordsBundleRAM.lean (aec1960245ca2100fed896f1dcb3b35559b5282d),
   readColumn/visit: input-dependent address read then classifier writes;
   VPVNP/RAMSuccessor.lean (bcde56cb0b057f0c3583e854779a2b7959734334),
   SiteCheck/Cut.advance: adjacent entry/exit validation;
   VPVNP/RAMTranscript.lean (a1a07cdde3d589f9b45ac200b695fdfeaa2c416e),
   localRecords/Validator: initialization, chronology and sorted-memory separation;
   VPVNP/RAMTapePublicExprCompiler.lean (816b257cb68cdc64f4392c3fa6e581094362b2f2),
   compile: fixed scratch register expression syntax;
   BorderVNP/RoutingISAEvaluator.lean (5e40b28f94a600dfde64f3e065837cb38acdb8f9),
   route/evaluate/select: actual staged branch and physical input read;
   Hierarchy/TaggedSortLiftRecursive.lean (358513d14c472da0b16503150cee5200e35a87e1),
   whole/recursive_sorts: fixed-clock recursive sorts;
   Hierarchy/TaggedRadixChainCalls.lean (eae4aacdca174b2a7a06ee4c79cc73c8a0d1f8b4),
   install_chain: graph linkage of verified call stages. These motivate
   independent typed state/row and dynamic address design, not a copied ISA
   or imported proof. Recursive sorting/call installation not implemented here.
   No external proof is imported. This module does not establish the correspondence of
   Advice to all the anonymous geometry types of BoundedRoutingRoundsAndCost. -/
namespace EnePaper.RoutingProcessorSemantics
open RoutingControlInterface RoutingControlCompiler RoutingTraceWireBinding
inductive Phase
  | mark | outer | inner | pack | halt
  deriving DecidableEq, Repr
structure PC where
  phase : Phase
  scan : Nat := 0
  outerMesh : Nat := 0
  reductions : Nat := 0
  probes : Nat := 0
  innerMesh : Nat := 0
  innerReductions : Nat := 0
  probeKey : Nat := 0
  deriving DecidableEq, Repr
-- P is immutable public configuration for the entire transition system.
-- Scalar constants and static advice shape/schedule validation are public
-- instruction parameters, not retained-input memory banks. Indexed dynamic
-- parameter, decision, menu and probe lookups are still emitted explicitly.
structure Parameters where
  advice : Advice
  schedule : SourceSchedule
  childWidth : Nat
  childHeight : Nat
  capacity : Nat
  reserved : Nat
  bins : Nat
  compactFuel : Nat
  adjacency : Bool → Nat → List Nat
structure Output where
  description : Descriptor
  children : List Child
structure Memory where
  input : Input
  marks : List Nat
  control : Control
  held : Vec
  output : Option Output
structure Machine where
  pc : PC
  memory : Memory

def initial (P : Parameters) (i : Input) : Machine :=
  ⟨⟨.mark,0,0,0,0,0,0,0⟩,⟨i,[],
    ⟨zeroes P.advice.caps.length,P.advice.initialReserve,0,[],[],[],[],0,[]⟩,[],none⟩⟩
def forgetLog (v : Control) : Control := {v with operations := []}
def strictStop (P : Parameters) (pc : PC) : Bool :=
  pc.outerMesh == P.advice.outerEnd ||
  cutoffCost P.schedule < savings P.schedule pc.reductions pc.probes

-- The immutable retained-input header is a distinct compound memory bank.
-- Its two cells are precisely the first two words of initialWords; input
-- addressing never writes these lengths. A checked indexed lookup reads the
-- complete addressed entry (absence rejects); no failed access is a row.
def inputHeader (I : Input) : Nat × Nat :=
  (I.addresses.length, I.histograms.length)

-- No permutation test that bypasses the marking pass; all address checks are
-- made by the indexed reads and mark writes in the mark instruction below.
def shapeCheck (A : Advice) (I : Input) : Bool :=
    (inputHeader I).1 == 2^A.parentHeight &&
    A.insertSteps > 0 && A.innerSteps > 0 && A.width > 0 && A.c0 > 0 &&
    A.c1 ≥ 0 && A.W > 0 && A.t > 0 && A.parameters.length > A.outerEnd &&
    A.parameters.all (fun s => s > 0 && s ≤ 1) && A.distances.length == A.caps.length &&
    A.caps.length == A.signed.length && A.corePaths.length == A.caps.length &&
    A.corePaths.all (fun p => p.length == A.channels.length) &&
    A.tiles.length == A.channels.length && A.channels.Nodup &&
    (A.sourceSlots.map WordSlot.index).Nodup && (A.targetSlots.map WordSlot.index).Nodup

-- Control compound instructions: the table lookup is made using the
-- current demand vector, and the next histogram is read at nextHist.
-- Their internal arithmetic remains the independently defined kernel.
def step (P : Parameters) (m : Machine) : Option Machine := do
  let A := P.advice
  let q := m.pc
  let b := m.memory
  let v := b.control
  let update := fun (p : PC) (z : Control) => ⟨p,{b with control := forgetLog z}⟩
  match q.phase with
  | .halt => none
  | .mark =>
    if q.scan == 0 && !(shapeCheck A b.input && scheduleCheck A P.schedule) then none
    else if q.scan == (inputHeader b.input).1 then
      some ⟨{q with phase := .outer},b⟩
    else do
      let i ← b.input.addresses[q.scan]?
      let seen ← mark (2^A.parentHeight) b.marks i
      pure ⟨{q with scan := q.scan+1},{b with marks := seen}⟩
  | .outer =>
    if strictStop P q then
      some (update {q with phase := .pack} (finish A v q.outerMesh))
    else do
      let s ← A.parameters[q.outerMesh]?
      let d ← test A 0 q.outerMesh s v
      if !d.passes then do
        let dest ← substitute A b.input v d.menu
        pure (update {q with reductions := q.reductions+1} dest)
      else if d.excessive then do
        let links ← A.probes[d.purchase]?
        if links.length != A.channels.length then none else
        let q' := {q with phase := .inner, innerMesh := 0, innerReductions := 0,
                           probeKey := d.purchase}
        let v' := {v with z := v.z.map (· / 2),
                           history := v.history ++ [.inr (.inl (traffic A.channels links))]}
        pure ⟨q', {b with held := v.z, control := v'}⟩
      else
        some (update {q with outerMesh := q.outerMesh+1}
          (addDemand A v (minus (inserted A (q.outerMesh+1)) (inserted A q.outerMesh))))
  | .inner =>
    if q.innerMesh == A.innerSteps || q.innerReductions == A.innerLimit then
      some (update {q with phase := .outer, probes := q.probes+1}
        (addDemand A v (minus b.held (cumulative A b.held q.innerMesh))))
    else do
      let s ← A.parameters[q.outerMesh]?
      let d ← test A (q.probeKey+1) q.innerMesh
        (s/2+(q.innerMesh : Rat)*s/(2*A.innerSteps)) v
      if d.passes then
        pure (update {q with innerMesh := q.innerMesh+1} (addDemand A v
          (minus (cumulative A b.held (q.innerMesh+1)) (cumulative A b.held q.innerMesh))))
      else do
        let dest ← substitute A b.input v d.menu
        pure (update {q with innerReductions := q.innerReductions+1} dest)
  | .pack =>
    if v.nextHist != (inputHeader b.input).2 then none else do
      let batches ← children A P.childWidth P.childHeight P.capacity P.reserved P.bins v A.channels
      let cs ← batches.mapM (compactChild P.childHeight P.compactFuel P.adjacency)
      let d := descriptor A v P.childWidth batches
      if (batches.map fun batch => batch.length*P.childWidth).sum > d.tileProbeLength then none else
      pure ⟨{q with phase := .halt},{b with output := some ⟨d,cs⟩}⟩

-- Source rows contain the complete entry and exit typed state.
-- Acceptance means every chronological adjacent pair is a checked step;
-- the initial memory is prescribed by the actual input, not a supplied run.
def transition (P : Parameters) (m n : Machine) : Prop := step P m = some n
inductive execution (P : Parameters) : Machine → List Machine → Machine → Prop
  | nil (m) : execution P m [] m
  | cons {m n f} {tail} : transition P m n → execution P n tail f →
      execution P m (n::tail) f

def run (P : Parameters) : Nat → Machine → Option Machine
  | 0,m => if m.pc.phase == .halt then some m else none
  | k+1,m => if m.pc.phase == .halt then some m else
      (step P m).bind (run P k)

-- Explicit source addresses are disjoint typed banks; table keys contain
-- the actual rounded vector.  A compound access reads an entire finite
-- vector/record; splitting it into primitive RAM words is a later theorem.
inductive Address
  | inputHeader
  | address (i : Nat)
  | mark (i : Nat)
  | histogram (i : Nat)
  | demand | reserve | exponent | history | corrected | histCursor
  | held | output
  | parameter (mesh : Nat)
  | testTable (probe mesh : Nat) (rounded : List Rat)
  | menu (i : Nat)
  | purchasedProbe (i : Nat)
  deriving DecidableEq, Repr

def vecImage (v : Vec) : Vec := v.length :: v
def ratImage (q : Rat) : Vec := [zigzag q.num,q.den]
def eventImage (A : Advice) (e : Event Nat) : Vec :=
  let image := fun b : Traffic Nat => A.channels.map b
  match e with
  | .inl (r,h,l) => 0 :: (image r ++ image h ++ image l)
  | .inr (.inl p) => 1 :: image p
  | .inr (.inr b) => 2 :: image b
def termImage (t : Term) : Vec :=
  [zigzag t.exponent,t.highWidth,t.lowWidth] ++ vecImage t.returned ++
    vecImage t.sent ++ vecImage t.high ++ vecImage t.low
def menuImage (m : Menu) : Vec :=
  vecImage m.removed ++ vecImage m.debited ++ [m.multiplicity,m.terms.length] ++
    m.terms.flatMap termImage
def descriptorImage (d : Descriptor) : Vec :=
  vecImage (d.exponentIncrements.map zigzag) ++ vecImage d.highWidths ++
    vecImage d.lowWidths ++ [d.totalWeightedLength,d.crossLength,d.tileProbeLength,d.enabledChildren]
def transportImage (t : Transport) : Vec :=
  [t.sourceSlot,t.targetSlot,t.payload.length] ++ t.payload.flatMap
    (fun b => match b with | none => [0,0,0,0] | some (i,j,k) => [1,i,j,k])
def childImage (P : Parameters) (c : Child) : Vec :=
  [c.transports.length] ++ c.transports.flatMap transportImage ++
    [if enabled c.transports then 1 else 0] ++
    (List.range (2^P.childHeight)).flatMap (fun i =>
      [(c.src.owners i).map (·+1) |>.getD 0,
       (c.dst.owners i).map (·+1) |>.getD 0,
       (compactedAddress (2^P.childHeight) c.transports c.src c.dst i).map (·+1) |>.getD 0])

def readBank (P : Parameters) (m : Machine) (a : Address) : Option Vec :=
  let A := P.advice
  let b := m.memory
  let v := b.control
  match a with
  | .inputHeader => some [(inputHeader b.input).1,(inputHeader b.input).2]
  | .address i => (b.input.addresses[i]?).map (fun n => [n])
  | .mark i => some [if b.marks.contains i then 1 else 0]
  | .histogram i => b.input.histograms[i]?
  | .demand => some v.z
  | .reserve => some v.reserve
  | .exponent => some [zigzag v.exponent]
  | .history => some (v.history.flatMap (eventImage A))
  | .corrected => some (vecImage (v.exponents.map zigzag) ++ vecImage v.highs ++ vecImage v.lows)
  | .histCursor => some [v.nextHist]
  | .held => some b.held
  | .output => some (match b.output with
    | none => []
    | some o => descriptorImage o.description ++ o.children.flatMap (childImage P))
  | .parameter i => A.parameters[i]?.map ratImage
  | .testTable p i r => (A.test.find? fun e => e.probe == p && e.mesh == i && e.rounded == r).map
      (fun e => ratImage e.discrepancy ++ [e.menu,e.purchase])
  | .menu i => A.menus[i]?.map menuImage
  | .purchasedProbe i => A.probes[i]?

def controlBanks : List Address :=
  [.demand,.reserve,.exponent,.history,.corrected,.histCursor]
def checkedTestBanks (P : Parameters) (m : Machine) : Option (List Address) := do
  let A := P.advice
  let q := m.pc
  let v := m.memory.control
  let s ← A.parameters[q.outerMesh]?
  let (p,j,t) := if q.phase == .inner then
    (q.probeKey+1,q.innerMesh,s/2+(q.innerMesh : Rat)*s/(2*A.innerSteps))
    else (0,q.outerMesh,s)
  let d ← test A p j t v
  pure ([.parameter q.outerMesh,.demand,.testTable p j (roundedMax A t v)] ++
    if !d.passes then [.menu d.menu,.histCursor,.histogram v.nextHist] ++ controlBanks
    else if q.phase == .outer && d.excessive then [.purchasedProbe d.purchase] ++ controlBanks
    else controlBanks ++ if q.phase == .inner then [.held] else [])
def readAddresses (P : Parameters) (m : Machine) : Option (List Address) := do
  let q := m.pc
  match q.phase with
  | .halt => none
  | .mark =>
    if q.scan == (inputHeader m.memory.input).1 then some [.inputHeader] else do
      let i ← m.memory.input.addresses[q.scan]?
      some [.inputHeader,.address q.scan,.mark i]
  | .outer =>
    if strictStop P q then some controlBanks else checkedTestBanks P m
  | .inner =>
    if q.innerMesh == P.advice.innerSteps || q.innerReductions == P.advice.innerLimit then
      some (.held :: controlBanks)
    else checkedTestBanks P m
  | .pack => some (.inputHeader :: controlBanks)
def writeAddresses (_P : Parameters) (m n : Machine) : List Address :=
  match m.pc.phase with
  | .mark => if m.pc.scan == (inputHeader m.memory.input).1 then [] else
      (m.memory.input.addresses[m.pc.scan]?.map (fun i => Address.mark i)).toList
  | .outer => controlBanks ++ if n.pc.phase == .inner then [.held] else []
  | .inner => controlBanks
  | .pack => [.output]
  | .halt => []

structure SourceAccess where
  address : Address
  before : Vec
  after : Option Vec
  deriving DecidableEq, Repr
structure SourceRow where
  entry : PC
  exit : PC
  accesses : List SourceAccess
  deriving DecidableEq, Repr

-- These accesses are obtained at the current instruction, with the actual
-- read key used by the decision and actual next state. They are not images
-- of Control.operations, which is always erased at each compound update.
def executeRow (P : Parameters) (m : Machine) : Option (Machine × SourceRow) := do
  let rs ← readAddresses P m
  let reads ← rs.mapM fun a => do
    let v ← readBank P m a
    pure (SourceAccess.mk a v none)
  let n ← step P m
  let ws ← (writeAddresses P m n).mapM fun a => do
    let old ← readBank P m a
    let new ← readBank P n a
    pure (SourceAccess.mk a old (some new))
  pure (n,⟨m.pc,n.pc,reads ++ ws⟩)

inductive recordedExecution (P : Parameters) : Machine → List SourceRow → Machine → Prop
  | nil (m) : recordedExecution P m [] m
  | cons {m n f r tail} : executeRow P m = some (n,r) →
      recordedExecution P n tail f → recordedExecution P m (r::tail) f

-- Concrete width-checked, injectivity to be proved, compound row image.
-- This is not the registered primitive record codec: a lowering theorem
-- has to split the finite typed banks into actual O(g)-bit accesses.
def addressImage : Address → Vec
  | .inputHeader => [15]
  | .address i => [0,i]
  | .mark i => [1,i]
  | .histogram i => [2,i]
  | .demand => [3]
  | .reserve => [4]
  | .exponent => [5]
  | .history => [6]
  | .corrected => [7]
  | .histCursor => [8]
  | .held => [9]
  | .output => [10]
  | .parameter i => [11,i]
  | .testTable p j r => [12,p,j,r.length] ++ r.flatMap ratImage
  | .menu i => [13,i]
  | .purchasedProbe i => [14,i]
def phaseCode : Phase → Nat
  | .mark => 0 | .outer => 1 | .inner => 2 | .pack => 3 | .halt => 4
def pcImage (p : PC) : Vec :=
  [phaseCode p.phase,p.scan,p.outerMesh,p.reductions,p.probes,p.innerMesh,
   p.innerReductions,p.probeKey]
def sourceAccessImage (a : SourceAccess) : Vec :=
  vecImage (addressImage a.address) ++ vecImage a.before ++
    (match a.after with | none => [0] | some x => 1 :: vecImage x)
def sourceRowImage (r : SourceRow) : Vec :=
  1 :: (pcImage r.entry ++ pcImage r.exit ++ [r.accesses.length] ++
    r.accesses.flatMap sourceAccessImage)
def packCompound (word slots : Nat) (vs : Vec) : Option (BitVec (word*slots)) :=
  if vs.length+1 ≤ slots && (vs.length::vs).all (· < 2^word) then
    some (BitVec.ofNat _ ((vs.length::vs).zipIdx.map (fun (v,i) => v * 2^(word*i))).sum)
  else none
def compoundTrace (word initSlots rowSlots cap : Nat) (I : Input) (rows : List SourceRow) :
    Option ((Fin 1 → BitVec (word*initSlots)) × (Fin cap → BitVec (word*rowSlots))) := do
  let init ← packCompound word initSlots (initialWords I)
  if rows.length > cap then none else do
    let encoded ← rows.mapM (fun r => packCompound word rowSlots (sourceRowImage r))
    pure (fun _ => init,fun i => encoded[i.val]?.getD 0)

-- Decode actual parent permutation address pins rather than accepting
-- an unconstrained duplicate address array. Histograms are retained
-- separately as source input fields, their gate codec is still required.
def parentAddresses {m g w N : Nat}
    (x : CellPin m g w N → Bool) (parent : Fin m) : Vec :=
  (List.ofFn fun i : Fin (2^g) => (pack (fun j : Fin g =>
    x (.inl (parent,.inr (.inr (i,j)))))).toNat)

-- Source output comparison uses the *same* retained block, not an
-- independent circuit or an externally supplied list of transports.
def outputCheck {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1) (P : Parameters) (I : Input) (d : Descriptor)
    (parent : Fin m) (word initSlots rowSlots cap : Nat)
    (layout : TraceLayout B 1 cap (word*initSlots) (word*rowSlots))
    (payload : Fin a → Transport → BitRef → Bool) : Prop :=
  ∃ rows f o, I.addresses = parentAddresses x parent ∧
    P.advice.parentHeight = g ∧ recordedExecution P (initial P I) rows f ∧
    compoundTrace word initSlots rowSlots cap I rows = some (readTrace layout internal) ∧
    f.pc.phase = .halt ∧ f.memory.output = some o ∧
    P.childHeight = g₁ ∧ P.childWidth = w₁ ∧ o.children.length = a ∧
    sameDescriptor o.description d = true ∧
    countEnabled B x setting internal = d.enabledChildren ∧
    ∀ i : Fin a, match o.children[i.val]? with
      | none => False
      | some c => ∀ p, some (firstBit B x setting internal i p) =
        childCall g₁ w₁ (payload i) c.transports c.src c.dst p

theorem stopAtEnd (P : Parameters) (q : PC) (h : q.outerMesh = P.advice.outerEnd) :
    strictStop P q = true := by simp [strictStop,h]
theorem noStepAfterHalt (P : Parameters) (m : Machine) (h : m.pc.phase = .halt) :
    step P m = none := by simp [step,h]
theorem stepDeterministic {P : Parameters} {m n k : Machine}
    (h : transition P m n) (h' : transition P m k) : n = k :=
  Option.some.inj (h.symm.trans h')

def sampleP : Parameters :=
  ⟨scheduleAdvice,sampleSchedule,2,1,2,1,1,3,fun _ _ => [0,1]⟩
#guard strictStop sampleP ⟨.outer,0,0,1,0,0,0,0⟩ == false
#guard strictStop sampleP ⟨.outer,0,0,2,0,0,0,0⟩ == true
#guard (step sampleP (initial sampleP ⟨[0],[]⟩)).isSome
#guard ((step sampleP (initial sampleP ⟨[1],[]⟩)).isNone)
#print axioms step
#print axioms executeRow
#print axioms readBank
#print axioms compoundTrace
#print axioms parentAddresses
#print axioms outputCheck
#print axioms stopAtEnd
#print axioms noStepAfterHalt
#guard ((executeRow sampleP (initial sampleP ⟨[0],[]⟩)).map
  (fun (_,r) => r.accesses)) ==
  some [⟨.inputHeader,[1,0],none⟩,⟨.address 0,[0],none⟩,⟨.mark 0,[0],none⟩,⟨.mark 0,[0],some [1]⟩]
#print axioms stepDeterministic
-- Regression: actual mark-to-probe-to-terminal trajectory. A closing
-- instruction needs no parameter lookup: both the selector and evaluator
-- skip it, while nonterminal lookups remain explicit.
def probeP : Parameters := {sampleP with advice := {sampleP.advice with
 c0 := 1/10, distances := [2], probes := [[0]],
 test := [⟨0,0,[0],0,0,0⟩,⟨0,1,[2],0,0,0⟩,⟨1,0,[2],0,0,0⟩]}}
def reachableAfter (P : Parameters) (I : Input) (k : Nat) : Option Machine :=
  (List.range k).foldlM (fun m _ => (executeRow P m).map Prod.fst) (initial P I)
def reachableInnerEnd : Option Machine := reachableAfter probeP ⟨[0],[]⟩ 5
#guard (reachableInnerEnd.map (fun m => (m.pc.phase,m.pc.innerMesh))) == some (.inner,1)
#guard (reachableInnerEnd.bind (readAddresses probeP)) == some (.held :: controlBanks)
#guard (reachableInnerEnd.bind (executeRow probeP)).isSome
def missingParameterP : Parameters := {probeP with advice := {probeP.advice with parameters := []}}
#guard (reachableInnerEnd.bind (executeRow missingParameterP)).isSome
#guard ((reachableAfter probeP ⟨[0],[]⟩ 4).bind (readAddresses probeP)).any
  (List.contains · (.parameter 1))
#guard ((reachableAfter probeP ⟨[0],[]⟩ 4).bind (executeRow missingParameterP)).isNone
-- Mark-end tests read the same actual length even without an indexed address.
#guard (((reachableAfter sampleP ⟨[0],[]⟩ 1).bind (executeRow sampleP)).map
  (fun (_,r) => r.accesses)) == some [⟨.inputHeader,[1,0],none⟩]
#guard (step sampleP (initial sampleP ⟨[],[]⟩)).isNone
#guard (step sampleP (initial sampleP ⟨[0,0],[]⟩)).isNone
-- Packing checks the retained histogram count, including zero histograms.
def packState : Machine := {initial sampleP ⟨[0],[]⟩ with pc := ⟨.pack,1,0,0,0,0,0,0⟩}
def packBadState : Machine := {packState with memory := {packState.memory with
 input := ⟨[0],[[0]]⟩}}
#guard readBank sampleP packState .inputHeader == some [1,0]
#guard readBank sampleP packBadState .inputHeader == some [1,1]
#guard readAddresses sampleP packState == some (.inputHeader :: controlBanks)
#guard (executeRow sampleP packBadState).isNone
#guard ((executeRow sampleP packState).map (fun (_,r) => r.accesses.head?)) ==
 some (some ⟨.inputHeader,[1,0],none⟩)
-- A successful ordinary trajectory also reaches packing without relying
-- on a synthetic PC. An extra retained histogram reaches the same phase
-- but is rejected by the actual histogram-count check.
def ordinaryP : Parameters := {sampleP with advice := {sampleP.advice with
 test := [⟨0,0,[0],0,0,0⟩,⟨0,1,[1],0,0,0⟩]}}
def reachablePack (I : Input) : Option Machine := reachableAfter ordinaryP I 5
#guard ((reachablePack ⟨[0],[]⟩).map (fun m => m.pc.phase)) == some .pack
#guard ((reachablePack ⟨[0],[[0]]⟩).map (fun m => m.pc.phase)) == some .pack
#guard ((reachablePack ⟨[0],[]⟩).bind (executeRow ordinaryP)).isSome
#guard ((reachablePack ⟨[0],[[0]]⟩).bind (executeRow ordinaryP)).isNone
#guard ((reachablePack ⟨[0],[]⟩).bind (executeRow ordinaryP)).any
  (fun (_,r) => r.accesses.head? == some ⟨.inputHeader,[1,0],none⟩)
#guard ((executeRow sampleP (initial sampleP ⟨[0],[]⟩)).bind
  (fun (_,r) => compoundTrace 8 8 128 2 ⟨[0],[]⟩ [r])).isSome
#guard ((executeRow sampleP (initial sampleP ⟨[0],[]⟩)).bind
  (fun (_,r) => compoundTrace 3 8 128 2 ⟨[0],[]⟩ [r])).isNone
#guard (addressImage .inputHeader) == [15]
#guard (packCompound 1 3 [2]).isNone
#guard (packCompound 2 1 [1]).isNone
#guard (packCompound 2 3 [1,0]).map BitVec.toNat == some 6
#guard ((compoundTrace 3 5 5 2 ⟨[0],[]⟩ []).map (fun (_,r) => (r 0).toNat)) == some 0
#print axioms inputHeader
#print axioms reachableAfter
end EnePaper.RoutingProcessorSemantics
