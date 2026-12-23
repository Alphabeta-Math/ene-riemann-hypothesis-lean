import Personal.ControllerPublicSettingDomain
import Personal.WideTraceCompiler

/- Antoine-Auguste Le Blanc, paper.tex §A.9, Verifying exterior map,
Packing instructions and A fixed program, CC BY 4.0. Partial kernels only.
The prospective joint load skeleton below DOES NOT implement the source's
trace-to-pin deliveries: no edges connect chronology's trailing reads to
pin packets; the global trace compacts initialization/native events, so the
fixed public tile placement of trailing reads is not furnished. There is
no dense read tiling at both tile and interval boundaries, no sparse-control
single delivery/local zero implementation, and no source-validity claim.
The packet reader and paid argument adapter are disconnected from the global
trace and from the prospective packet edges. The optional issuer, actual
configuration/routing traces, chronology/memory and sparse/output checks,
resource bounds and the fixed public/side native compilers remain missing.
no assertion of native realization, coverage, weighted identity or rank.
Read exact OpenAI math revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
Lean Apache-2.0, sources:
GridNativeDistribution (eaec0639fb54ddccb3116d66375b5d0697ff1559; native_distribution);
GridDistributed (a140b8833dc42b1e1c15b6b2634acd45673ec335; cellFactor, distributed);
GridDescription (99685adddaa4a041b1d4df9bdb86aa6580252be3; code, input);
GridSelector (84715a0385aac3453ea3af9be32f3c44b9c672c0; body, read, decode);
RoutingISAEvaluator (5e40b28f94a600dfde64f3e065837cb38acdb8f9; route, select, assemble);
RAMTranscript (a1a07cdde3d589f9b45ac200b695fdfeaa2c416e; Messages/localRecords/Validator);
RAMSortReplay (6a478f0e9729c62bc04961a61b609ae35a280c7f; sourceSite, localLayer);
RAMTapePublicExprCompiler (816b257cb68cdc64f4392c3fa6e581094362b2f2; compile);
FixedNativeProgram (c1aa5e53e0f16ecc861311d6b91a45ac2ba9d5c8; native/literal).
Local independent ideas: fixed branch parsing, unique typed message occurrences,
XOR partner records and code independent of runtime witnesses. No copied proof
or external import. The cited realization assumptions are NOT premises here.
-/
namespace EnePaper.ControllerPlannerComposition
open UniversalControllerSourceInterface ControllerSideTraceBridge
open FixedControllerProgram ControllerPublicSettingDomain RoutedGraphCompiler
set_option autoImplicit false
set_option maxRecDepth 10000

structure TileShape where
  word : Nat
  tilePower : Nat
  power : Nat
  work : Nat
  allowance : Nat
  deriving Repr

def tiles (s : TileShape) := 2^(s.power-s.tilePower)
def stages (s : TileShape) := (WideTraceCompiler.schedule s.power).length
def tileBits (s : TileShape) := 7*s.word*2^s.tilePower

-- The first n tasks are retained main pieces. Side tasks are chronological
-- tiles, one layer of tiles per sorting stage, then memory-check tiles.
-- Prospective pin packets are indexed by actual graph intervals, but remain
-- disconnected from trace reads. This is not a complete side resource list.
inductive SidePart where
  | chronological (tile : Nat)
  | sorting (layer tile : Nat)
  | memory (tile : Nat)
  | pinPacket (interval : Nat)
  deriving DecidableEq, Repr

def parts (s : TileShape) (pins : Nat) : List SidePart :=
  (List.range (tiles s)).map .chronological ++
  ((List.range (stages s)).flatMap fun k =>
    (List.range (tiles s)).map (.sorting k)) ++
  (List.range (tiles s)).map .memory ++
  (List.range pins).map .pinPacket

def chronologyId (_s : TileShape) (n t : Nat) := n+t
def sortingId (s : TileShape) (n k t : Nat) := n+(k+1)*tiles s+t
def memoryId (s : TileShape) (n t : Nat) := n+(stages s+1)*tiles s+t
def pinId (s : TileShape) (n i : Nat) := n+(stages s+2)*tiles s+i

structure Link where
  src : Nat
  dst : Nat
  width : Nat
  deriving DecidableEq, Repr

-- All communication derived from public dimensions, never from the guessed
-- old selector or a run's observed contents. Include adjacent boundary rows
-- and the prescribed XOR partner on cross-tile sorting layers.
def traceLinks (s : TileShape) (n : Nat) : List Link :=
  ((List.range (tiles s-1)).flatMap fun t =>
    [⟨chronologyId s n t, chronologyId s n (t+1), 10*s.word⟩,
     ⟨memoryId s n t,memoryId s n (t+1),7*s.word⟩]) ++
  ((List.range (tiles s)).map fun t =>
    ⟨chronologyId s n t, if stages s=0 then memoryId s n t else sortingId s n 0 t,tileBits s⟩) ++
  (((WideTraceCompiler.schedule s.power).zipIdx).flatMap fun (g,k) =>
    (List.range (tiles s)).flatMap fun t =>
      let src := sortingId s n k t
      let dst := fun u => if k+1=stages s then memoryId s n u else sortingId s n (k+1) u
      [⟨src,dst t,tileBits s⟩] ++
      (if g.j < s.tilePower then [] else
        [⟨src,src-t+WideTraceCompiler.sourceTile s.tilePower g t,tileBits s⟩]))

def nonrail (r : PinRole) : Bool := r != .row && r != .col

def pinPackets {H U : Nat} (c : Compiled H U) :=
  c.intervalOrder.filter fun (role,_,_) => nonrail role

noncomputable def prospectiveDeliveries {H U : Nat} (s : TileShape)
    (c : Compiled H U) (p : PackedSourceInterface.Plan (U := U) c.base)
    (Q : Nat) : Option (List Link) := do
  ((pinPackets c).zipIdx).mapM fun ((_,_,iv),i) => do
    let task ← tokenTask p (.inl iv)
    pure ⟨pinId s (PackedSourceInterface.tasksOf p) i,task.val,Q⟩

def linkIncident (ls : List Link) (t : Nat) : Nat :=
  (ls.map fun l => (if l.src==t then l.width else 0) +
    (if l.dst==t then l.width else 0)).sum

def sideLoad (s : TileShape) (U : Nat) (ls : List Link) (t : Nat)
    (part : SidePart) : Load :=
  let incident := linkIncident ls t
  let base := match part with
    | .pinPacket _ => s.word*4
    | _ => tileBits s
  ⟨s.work,incident,base+s.allowance+
    s.word*4*(ls.filter fun l => l.src==t || l.dst==t).length,
    List.replicate U 0⟩

def linkMessages (start : Nat) (owners : List (Nat × Nat)) (ls : List Link) :
    Option (List Message) :=
  ls.zipIdx.mapM fun (l,i) => do
    let a ← assignedFactor owners l.src
    let b ← assignedFactor owners l.dst
    pure ⟨a,b,.wire (start+i),l.width⟩

structure JointPacking extends Packing where
  side : List SidePart
  links : List Link
  loads : List Load
  deriving Repr

-- Generic allocation skeleton, NOT the source-composed planner. One cycle
-- includes both load types, but prospective packet→main edges have no
-- upstream read→packet edges. Costs exclude that missing incidence, so do
-- not use this to certify source allocations or exact resource caps.
-- Both rail ends retain the source task owner.
noncomputable def packProspectiveJoint {H U Q : Nat} (c : Compiled H U)
    (p : PackedSourceInterface.Plan (U := U) c.base) (size : U*Q=H)
    (s : TileShape) (num den bound T quota short allowance lam pw taskCap : Nat) :
    Option JointPacking := by
  classical
  exact do
    if s.tilePower > s.power ∨ s.word=0 ∨ s.allowance=0 ∨ allowance=0 ∨
      ¬ checkedPaid p Q short taskCap ∨
      ¬ GraphFactorBinding.scheduleAdmissible c size p short then none else
    let n := PackedSourceInterface.tasksOf p
    let ds ← prospectiveDeliveries s c p Q
    let ls := traceLinks s n ++ ds
    let side := parts s (pinPackets c).length
    let main := (List.ofFn fun t =>
      let x := taskLoad c p short allowance t
      {x with incident := x.incident + linkIncident ls t.val})
    let loads := main ++ side.zipIdx.map (fun (part,i) => sideLoad s U ls (n+i) part)
    if !(loads.all fun x => x.work ≤ taskCap && x.incident ≤ x.work) then none else
    let owners ← cyclicAllocate num den bound T loads
    let old ← railAssignments c p owners
    let rails ← balanceRails T quota U old
    let wires ← planMessages p owners
    let messages ← linkMessages (PackedSourceInterface.wiresOf p) owners ls
    let all := wires++messages++forwardMessages Q rails
    if checkedSchedule H T lam pw all then
      pure ⟨⟨owners,rails,all,orderedWires H T all⟩,side,ls,loads⟩
    else none

-- The exact physical pair order contains even self-messages and padding.
-- The two copies are materialized from one list, never independently guessed.
def pairPayload (H T lam : Nat) (pk : Packing) (value : MessageKind → Nat → Bool) :=
  bothCopies lam ((orderedWires H T pk.messages).map fun
    | none => false
    | some (kind,k) => value kind k)

-- Finite old choice domain and actual initialized execution. This is an
-- evaluator of the relation for a fixed old choice, not the public planner
-- running every possible trace in order to emit its code.
def actualTrace {l m d yLen : Nat} (H lam : Nat) (s : TileShape)
    (parameters : List Nat) (Y : Bits yLen) (self : Bits (programBits l))
    (i : OldIndex m d) (layout : List OutputRead) :=
  WideTraceCompiler.sideTranscript l m H lam s.tilePower s.power parameters Y self
    (oldChoice i).old layout

-- Source-derived pin-value projection in common graph interval order.
-- This reference evaluator is disconnected from the global trace delivery
-- graph: it uses pinData directly, not chronological read occurrences.
-- It is not a physically delivered packet witness.
def packetData {l H ext U nRail nShared groups auxWidth yLen : Nat}
    (c : Compiled H U) (Q m cr cs w planWork lam : Nat) (planner : Code)
    (parameters description : List Nat) (Y : Bits yLen)
    (u : Bits (programBits l)) (acc : Accelerator H ext) (choice : SideChoice acc.1)
    (row col : Data nRail H) : List (List Bool) :=
  (pinPackets c).map fun (role,index,iv) =>
    (List.range Q).map fun k =>
      if h : iv.2.val*Q+k < H then
        pinData (U := U) (nShared := nShared) (groups := groups) (auxWidth := auxWidth)
          m Q cr cs w planWork lam planner parameters description Y u acc choice row col
          ⟨role,index,(0,0)⟩ ⟨iv.2.val*Q+k,h⟩
      else false

-- Reference paid arguments from the same pin reader (not delivered messages).
-- Coverage is just the
-- dependent original-index lookup, not a theorem of correctness.
def paidFromSource {l H ext U Q nRail nShared groups auxWidth yLen : Nat}
    (c : Compiled H U) (size : U*Q=H)
    (covered : ∀ i : PackedSourceInterface.Interval (U := U) c.base,
      (GraphFactorBinding.originalIndex c i).isSome = true)
    (m cr cs w planWork lam : Nat) (planner : Code)
    (parameters description : List Nat) (Y : Bits yLen)
    (u : Bits (programBits l)) (acc : Accelerator H ext) (choice : SideChoice acc.1)
    (row col : Data nRail H) :=
  GraphFactorBinding.graphInput c size covered
    (pinData (U := U) (nShared := nShared) (groups := groups) (auxWidth := auxWidth)
      m Q cr cs w planWork lam planner parameters description Y u acc choice row col)

-- Selector parsing is the registered source encoding; the supplied issuer
-- must construct its Plan from the public setting on this very block.
-- No arbitrary-plan existence is established by this relation.
inductive Branch where
  | identity (code : Code)
  | prospective (exponent : Int) (packing : JointPacking)

noncomputable def branchPlan {H U : Nat} (shape : ReportShape) (D E N V w p : Nat)
    (sel : Selector)
    (produce : PublicIndex shape → Option JointPacking) : Option Branch := do
  let parsed ← parsePublic shape D sel
  match parsed with
  | none => some (.identity (identityFactorCode w p))
  | some v => do
    let (j,_) ← decodeSummary shape D V E N v
    let pk ← produce v
    pure (.prospective j pk)

-- Dense auxiliary trailing reads follow graph interval order. Controller
-- output length is read separately for the activity flags; configuration
-- and routing-control circuit outputs still require their own trace subruns.
def controllerReadLayout {H U : Nat} (c : Compiled H U)
    (Q nRail nShared auxWidth w : Nat) : List OutputRead :=
  ((pinPackets c).zipIdx).flatMap fun ((role,index,iv),i) =>
    if role == .aux then (List.range Q).map fun k =>
      let lane := iv.2.val*Q+k
      let f := index/auxWidth*H+lane
      let bitIndex := f*auxWidth+index%auxWidth
      ⟨i*Q+k,auxiliaryStart U nRail nShared+bitIndex/w,bitIndex%w⟩
    else []

-- Evaluate the actual old trace for the fixed padded program, including
-- acceptance and old-config validation. No arbitrary guessed trace tensor.
-- The returned trace is uniquely defined when the reference execution passes.
noncomputable def acceptedSide {l H ext U nRail nShared yLen : Nat}
    (c : Compiled H U) (Q D m E lam T r s auxWidth : Nat)
    (tile : TileShape) (parameters : List Nat) (Y : Bits yLen)
    (u : Bits (programBits l)) (acc : Accelerator H ext) (j₀ : Int)
    (old : OldIndex m acc.1) : Option WideTraceCompiler.Transcript := by
  classical
  exact if tile.word = width l ∧
    sideValid (U:=U) (nRail:=nRail) (nShared:=nShared)
      D m E lam T r s parameters acc Y u j₀ (oldChoice old) then
      actualTrace H lam tile parameters Y u old
        (controllerReadLayout c Q nRail nShared auxWidth tile.word)
    else none

-- The chronological and sorted row arrays actually returned by the
-- initialized run supply every sorting tile's layer input/output. Cross
-- partners from the fixed plan are exactly the source tiles checked here.
-- The chronological array must explicitly contain all rows and use the
-- generator's canonical suffix of none (not implicit tileArray defaults).
def canonicalChronology (s : TileShape) (rows : Array (Option WideTraceCompiler.Access)) : Bool :=
  rows.size == 2^s.power &&
  WideTraceCompiler.paddedRows s.power (rows.toList.filterMap id) == some rows &&
  rows.toList.all (fun a => (WideTraceCompiler.slotWords a).all (fun n => n < 2^s.word))

def checkSortTiles (s : TileShape) (tr : WideTraceCompiler.Transcript) : Bool :=
  s.word > 0 && s.tilePower ≤ s.power &&
  canonicalChronology s tr.chronological &&
  tr.layers.length == stages s + 1 &&
  tr.layers.all (fun rows => rows.size == 2^s.power) &&
  tr.layers.head? == some tr.chronological &&
  ((WideTraceCompiler.schedule s.power).zipIdx).all fun (g,k) =>
    (List.range (tiles s)).all fun t =>
      let rows := tr.layers[k]?.getD #[]
      let next := tr.layers[k+1]?.getD #[]
      let current := WideTraceCompiler.tileArray s.tilePower rows t
      let out := WideTraceCompiler.tileArray s.tilePower next t
      let remote := WideTraceCompiler.tileArray s.tilePower rows
        (WideTraceCompiler.sourceTile s.tilePower g t)
      WideTraceCompiler.tileExchangeOK s.tilePower g t current
        (if g.j < s.tilePower then #[] else current)
        (if g.j < s.tilePower then #[] else remote) out

-- Identity parser and prospective public-branch skeleton from the issuer
-- for the same graph; the prospective alternative does not realize the source.
-- The issuer is deliberately a function returning an optional registered
-- Plan, not an assumption that valid settings have plans or are correct.
noncomputable def prospectiveSourceBranch {H U Q : Nat} (c : Compiled H U) (size : U*Q=H)
    (shape : ReportShape) (D E N V w p : Nat)
    (sel : Selector) (issue : PublicIndex shape →
      Option (PackedSourceInterface.Plan (U := U) c.base))
    (s : TileShape) (num den bound T quota short allowance lam pw taskCap : Nat) :
    Option Branch :=
  branchPlan (H:=H) (U:=U) shape D E N V w p sel fun v => do
    let plan ← issue v
    packProspectiveJoint c plan size s num den bound T quota short allowance lam pw taskCap

-- Canonical fixed-capacity selector storage: the length field is checked
-- before extracting a variable-length selector. Unused bits must all be 0.
def fromPaddedSelector (D len : Nat) (storage : Bits (D+1)) : Option Selector :=
  if h : len ≤ D+1 then
    if (List.range (D+1-len)).all (fun i => !bit storage (len+i)) then
      some ⟨len,fun i => storage ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩⟩
    else none
  else none

-- Enumerate the complete physical shared array, including both lambda
-- suffixes and the final shared capacity. Owner assignment is taken from
-- the canonical registered sharedBundleOwners. A final-tail field has
-- no copy tag; all unused slots carry none, decoded as false.
structure CopyField where
  senderCopy : Option Bool
  factor : Nat
  address : Nat
  bit : Option (MessageKind × Nat)
  deriving DecidableEq, Repr

-- Prefix projection only, retaining original interleaved endpoint listing.
def pairPrefixFields (H T lam : Nat) (pk : Packing) : List CopyField :=
  let pairs := (List.range T).flatMap fun i =>
    (List.range T).flatMap fun j =>
      (paddedPair H pk.messages i j).map fun b => (i,j,b)
  pairs.zipIdx.flatMap fun ((i,j,b),k) =>
    [⟨some true,i,k,b⟩,⟨some false,j,lam+k,b⟩]

def physicalFields (H T lam nShared quota : Nat) (pk : Packing) : Option (List CopyField) := do
  if T=0 || !(pk.messages.all fun m => m.sender < T && m.receiver < T) then none else
  let owners ← sharedBundleOwners H T lam nShared quota pk.messages
  let bits := orderedWires H T pk.messages
  if bits.length > lam then none else
  (List.range (nShared*H)).mapM fun addr => do
    let f ← owners[addr/H]?
    pure (if addr < lam then ⟨some true,f,addr,bits[addr]?.getD none⟩
      else if addr < 2*lam then ⟨some false,f,addr,bits[addr-lam]?.getD none⟩
      else ⟨none,f,addr,none⟩)

def fieldValue (value : MessageKind → Nat → Bool) (field : CopyField) : Bool :=
  match field.bit with
  | none => false
  | some (kind,k) => value kind k

def factorFields (H T lam nShared quota f : Nat) (pk : Packing) : Option (List CopyField) := do
  let fs ← physicalFields H T lam nShared quota pk
  pure (fs.filter fun field => field.factor == f)

-- The actual registered router computes the destination bundle index.
-- Enumerate every shared slot owned by this factor, including all zeros.
-- Relative slot is the destination modulo the physical per-factor quota.
noncomputable def routedFields {U nRail nShared : Nat}
    (H T lam railQuota sharedQuota w cap f : Nat) (planner : Code)
    (parameters description : List Nat) (pk : Packing) :
    Option (List (CopyField × Nat)) := do
  if H=0 || sharedQuota=0 || f≥T then none else
  let route ← packedRouter (U:=U) (nRail:=nRail) (nShared:=nShared)
    H T lam railQuota sharedQuota w cap planner parameters description pk
  let fields ← factorFields H T lam nShared sharedQuota f pk
  fields.mapM fun field =>
    let bundle := field.address/H
    if bundle < nShared then
      let dest := route (U*nRail+bundle)
      if dest/sharedQuota == f then
        some (field,(dest%sharedQuota)*H+field.address%H)
      else none
    else none

-- Fixed header representation for every assigned main task. It includes
-- raw interpreter instructions, original paid header, and exact per-wire
-- or interval offsets. No evaluated output is embedded in the program.
noncomputable def mainHeaders {H U : Nat} {b : PackedSourceInterface.Block H}
    (plan : PackedSourceInterface.Plan (U := U) b) (Q short f : Nat)
    (pk : Packing) : List (List Nat) :=
  ((List.finRange (PackedSourceInterface.tasksOf plan)).filter
    fun t => assignedFactor pk.owners t.val == some f).map fun t =>
      (serializedShortTask plan t) ++
        (GraphFactorBinding.fields plan Q short t).flatMap
          (fun field => [field.start,field.width])

-- This records the fixed public program candidate as its single padded
-- self-code field. It is deliberately not a claim that arbitrary supplied
-- code realizes the planner; that compiler remains a conclusion.
def fixedText (l : Nat) (publicCode : Code) := paddedCode l publicCode

theorem canonicalZeroSuffix :
    (fromPaddedSelector 3 1 (fun _ => false)).isSome = true := by decide

theorem rejectNonzeroSuffix :
    (fromPaddedSelector 3 1 (fun i => i.val == 3)).isSome = false := by decide

theorem sourceIdentity (shape : ReportShape) (D E N V w p : Nat)
    (produce : PublicIndex shape → Option JointPacking) :
    branchPlan (H:=1) (U:=1) shape D E N V w p publicIdentity produce =
      some (.identity (identityFactorCode w p)) := rfl

theorem sameFactorIncluded :
    pairMessageBits [⟨0,0,.wire 4,2⟩] 0 0 =
      [some (.wire 4,0),some (.wire 4,1)] := by decide

theorem ownIncidentTwice : linkIncident [⟨2,2,5⟩] 2 = 10 := by decide

theorem sidePartCount :
    (parts ⟨8,1,2,100,8⟩ 3).length = 13 := by decide

-- Frozen independent rejection regressions and positive checks.
def badEmpty : WideTraceCompiler.Transcript := ⟨[],#[],[],[],[]⟩
def inconsistentTrace : WideTraceCompiler.Transcript :=
  ⟨[],#[some ⟨0,1,0,0,1,true⟩],[],[],[]⟩

theorem rejectMissingLayers : checkSortTiles ⟨8,1,2,100,8⟩ badEmpty = false := by decide
theorem rejectMissingLayersReal : checkSortTiles ⟨8,1,2,100,8⟩ inconsistentTrace = false := by decide

def replayFixture (rows : Array (Option WideTraceCompiler.Access)) : WideTraceCompiler.Transcript :=
  ⟨[],rows,WideTraceCompiler.replay 2 rows,[],[]⟩

def paddedFixture : WideTraceCompiler.Transcript :=
  replayFixture #[some ⟨0,1,0,0,1,true⟩,none,none,none]

theorem acceptPaddedReplay : checkSortTiles ⟨8,1,2,100,8⟩ paddedFixture = true := by decide
theorem rejectShape : checkSortTiles ⟨8,3,2,100,8⟩ paddedFixture = false := by decide
theorem rejectZeroWord : checkSortTiles ⟨0,1,2,100,8⟩ paddedFixture = false := by decide
theorem rejectInteriorPad : checkSortTiles ⟨8,1,2,100,8⟩
  (replayFixture #[none,some ⟨0,1,0,0,1,true⟩,none,none]) = false := by decide
theorem rejectWrongInitial : checkSortTiles ⟨8,1,2,100,8⟩
  {paddedFixture with chronological := #[none,none,none,none]} = false := by decide
theorem rejectShortLayer : checkSortTiles ⟨8,1,2,100,8⟩
  {paddedFixture with layers := paddedFixture.layers.take 1 ++ [#[]] ++ paddedFixture.layers.drop 2} = false := by decide

def emptyPacking : Packing := ⟨[],[],[],[]⟩
def ownPacking : Packing := ⟨[],[],[⟨0,0,.wire 3,1⟩],[]⟩

theorem emptyComplete : (physicalFields 2 1 4 5 5 emptyPacking).map List.length = some 10 := by decide
theorem emptyMatchesPayload :
    (physicalFields 2 1 4 5 5 emptyPacking).map (fun fs =>
      fs.map (fieldValue (fun _ _ => true))) =
    some (pairPayload 2 1 4 emptyPacking (fun _ _ => true) ++ [false,false]) := by decide
theorem selfMatchesPayload :
    (physicalFields 2 1 4 5 5 ownPacking).map (fun fs =>
      fs.map (fieldValue (fun _ _ => true))) =
    some (pairPayload 2 1 4 ownPacking (fun _ _ => true) ++ [false,false]) := by decide
theorem sameFactorPhysical :
    physicalFields 2 1 4 5 5 ownPacking =
    some [⟨some true,0,0,some (.wire 3,0)⟩,⟨some true,0,1,none⟩,
      ⟨some true,0,2,none⟩,⟨some true,0,3,none⟩,
      ⟨some false,0,4,some (.wire 3,0)⟩,⟨some false,0,5,none⟩,
      ⟨some false,0,6,none⟩,⟨some false,0,7,none⟩,⟨none,0,8,none⟩,⟨none,0,9,none⟩] := by decide
theorem quotaOwnership :
    (physicalFields 2 2 4 6 3 ⟨[],[],[⟨1,0,.wire 0,1⟩],[]⟩).map
      (fun fs => fs.map CopyField.factor) = some [1,1,0,0,0,0,0,0,1,1,1,1] := by decide
theorem invalidCapacity : physicalFields 2 1 4 3 3 emptyPacking = none := by decide
theorem rejectLongSelector : (fromPaddedSelector 3 5 (fun _ => false)).isNone = true := by decide
theorem malformedSelector : (parsePublic ⟨8,0,0⟩ 16 ⟨0,fun _ => false⟩).isNone = true := by decide
theorem boundSelector : (parsePublic ⟨8,0,0⟩ 7 (publicSetting ⟨8,fun _ => false⟩)).isNone = true := by decide
theorem classRestart : cyclicAllocate 2 1 5 2 [⟨3,2,1,[0]⟩,⟨3,2,1,[0]⟩,⟨3,2,1,[0]⟩] = some [(0,0),(1,1),(2,0)] := by decide
theorem badRatio : cyclicAllocate 1 1 5 2 [⟨3,2,1,[0]⟩] = none := by decide
theorem badBound : cyclicAllocate 2 1 0 2 [⟨3,2,1,[0]⟩] = none := by decide
theorem badFactors : cyclicAllocate 2 1 5 0 [⟨3,2,1,[0]⟩] = none := by decide
theorem duplicateOccurrences : linkMessages 1 [(0,0),(1,1)] [⟨0,1,1⟩,⟨0,1,1⟩] =
  some [⟨0,1,.wire 1,1⟩,⟨0,1,.wire 2,1⟩] := by decide

#print axioms rejectMissingLayers
#print axioms rejectMissingLayersReal
#print axioms acceptPaddedReplay
#print axioms rejectShape
#print axioms rejectZeroWord
#print axioms rejectInteriorPad
#print axioms rejectWrongInitial
#print axioms rejectShortLayer
#print axioms emptyComplete
#print axioms emptyMatchesPayload
#print axioms selfMatchesPayload
#print axioms sameFactorPhysical
#print axioms quotaOwnership
#print axioms invalidCapacity
#print axioms rejectLongSelector
#print axioms malformedSelector
#print axioms boundSelector
#print axioms classRestart
#print axioms badRatio
#print axioms badBound
#print axioms badFactors
#print axioms duplicateOccurrences
#print axioms physicalFields
#print axioms canonicalChronology
#print axioms prospectiveSourceBranch
#print axioms acceptedSide
#print axioms checkSortTiles
#print axioms routedFields
#print axioms mainHeaders
#print axioms canonicalZeroSuffix
#print axioms rejectNonzeroSuffix
#print axioms sourceIdentity
#print axioms sameFactorIncluded
#print axioms ownIncidentTwice
#print axioms sidePartCount
#print axioms packProspectiveJoint
#print axioms actualTrace
#print axioms paidFromSource
end EnePaper.ControllerPlannerComposition
