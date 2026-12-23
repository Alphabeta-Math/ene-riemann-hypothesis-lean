import Personal.CommonRoutedCompressionBlock
import Lean.Elab.Tactic.Omega

/- §A.9, Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
   archived Sources/paper.tex, CC BY 4.0. Source graph assembly, not a proof of
   compression or the identity endpoint. No outside proof source consulted. -/
namespace EnePaper.RoutedGraphCompiler
open UniversalControllerSourceInterface
open ControllerSideTraceBridge

abbrev Port := Nat × Nat
abbrev Wire := Port × Port × Nat
abbrev Table := Nat → Nat → Nat

-- One signal is produced once; the ordered consumers below are retained even if
-- two input edges of a gate read the same signal. A copy tree is compiled later.
structure Signal where
  source : Port
  consumers : List (Port × Nat) := []

inductive PinRole where
  | row | col | aux | setting | railControl | sharedControl | activity
  deriving DecidableEq, Repr

structure Pin where
  role : PinRole
  index : Nat
  port : Port
  deriving DecidableEq, Repr

structure Vertex where
  arity : Nat
  table : Table

structure Net where
  vertices : Array Vertex := #[]
  wires : Array Wire := #[]
  signals : Array Signal := #[]
  pins : Array Pin := #[]

def Net.vertex (n : Net) (arity : Nat) (table : Table) : Net × Nat :=
  ({n with vertices := n.vertices.push ⟨arity,table⟩}, n.vertices.size)
def Net.signal (n : Net) (p : Port) : Net × Nat :=
  ({n with signals := n.signals.push ⟨p,[]⟩}, n.signals.size)
def Net.consume (n : Net) (s : Nat) (p : Port) (shift : Nat := 0) : Net :=
  {n with signals := n.signals.modify s (fun a => {a with consumers := a.consumers ++ [(p,shift)]})}
def Net.pin (n : Net) (kind : PinRole) (i : Nat) (p : Port) : Net :=
  {n with pins := n.pins.push ⟨kind,i,p⟩}
def Net.wire (n : Net) (a b : Port) (d : Nat := 0) : Net :=
  {n with wires := n.wires.push (a,b,d)}

def bitAt (row i : Nat) : Bool := row.testBit i
def indicator (b : Bool) : Nat := if b then 1 else 0
def equalityTable : Table := fun _ row => indicator (bitAt row 0 == bitAt row 1)
def copyTable : Table := fun _ row =>
  indicator ((bitAt row 0 == bitAt row 1) && (bitAt row 0 == bitAt row 2))
def zeroTable : Table := fun _ row => indicator (!bitAt row 0)
def freeTable : Table := fun _ _ => 1
def activityTable : Table := fun _ row => indicator (bitAt row 0 || !bitAt row 1)
def railTable : Table := fun _ row =>
  indicator ((bitAt row 0 == bitAt row 2) && (bitAt row 1 == bitAt row 3))

-- A disconnected signal is summed once, with unit terminal. Each extra
-- occurrence creates one trivalent copy, rather than collapsing duplicates.
def fanout : Net → Port → List (Port × Nat) → Net
  | n,p,[] => let (n', v) := n.vertex 1 freeTable; n'.wire p (v,0)
  | n,p,[(q,d)] => n.wire p q d
  | n,p,(q,d)::r::rs =>
    let (n',v) := n.vertex 3 copyTable
    fanout ((n'.wire p (v,0)).wire (v,1) q d) (v,2) (r::rs)
def closeSignals (n : Net) : Net :=
  n.signals.foldl (fun acc s => fanout acc s.source s.consumers) n

def exterior (n : Net) (kind : PinRole) (i : Nat) : Net × Nat :=
  let (n,v) := n.vertex 2 equalityTable
  (n.pin kind i (v,0)).signal (v,1)
def sparse (n : Net) (kind : PinRole) (i stride : Nat) : Net × Nat :=
  let (n,v) := n.vertex 2 (fun lane row =>
    if lane % stride = 0 then equalityTable lane row
    else indicator (!bitAt row 0 && !bitAt row 1))
  (n.pin kind i (v,0)).signal (v,1)
def zeroSignal (n : Net) : Net × Nat :=
  let (n,v) := n.vertex 1 zeroTable
  n.signal (v,0)
def rail (n : Net) (i : Nat) : Net × (Nat × Nat) :=
  let (n,v) := n.vertex 4 railTable
  let (n,a) := ((n.pin .row i (v,0)).pin .col i (v,1)).signal (v,2)
  let (n,b) := n.signal (v,3)
  (n,(a,b))

-- The flag arrives on port 0. Its one free bit exits on port 1 and is
-- consumed by both copies of the shared string, so inactive lanes are zero.
def sharedPair (n : Net) (flag : Nat) : Net × Nat :=
  let (n,v) := n.vertex 2 activityTable
  (n.consume flag (v,0)).signal (v,1)

-- The exact control broadcast layout in registered LinearSelectedPortRouter.
def controlFabric (controls depth : Nat) : Fabric :=
  let stageInput (stage channel : Nat) :=
    if stage = 0 then channel else 2 * controls * stage + channel
  let copy (v : Nat) : Gate := (some (v,0),none,[12])
  let stage (level : Nat) : List Gate :=
    let channels := List.range controls
    let copies := channels.map (fun channel => copy (stageInput level channel))
    let joins := channels.map (fun channel =>
      let fromCopy := controls + 2 * controls * level + channel
      (some (fromCopy,0),some (fromCopy,2^level),[14]))
    copies ++ joins
  (((List.range depth).flatMap stage) ++
    (List.range controls).map (fun c => copy (stageInput depth c))).toArray

-- local gates omit missing input pins, which are evaluated as zero, rather
-- than introducing additional guesses. Row pins are in increasing input order.
def gateTable (a b : Bool) (truth : Nat → Nat) : Table :=
  fun lane row =>
    let x := a && bitAt row 0
    let y := b && bitAt row (if a then 1 else 0)
    let z := bitAt row (bitNat a + bitNat b)
    indicator (z == (truth lane).testBit (2 * bitNat x + bitNat y))

def compileGate (n : Net) (state : Array Nat) (gate : Gate)
    (truth : Nat → Nat) : Net × Nat :=
  let a := gate.1
  let b := gate.2.1
  let inCount := bitNat a.isSome + bitNat b.isSome
  let (n,v) := n.vertex (inCount + 1) (gateTable a.isSome b.isSome truth)
  let n := match a with
    | none => n
    | some (i,d) => n.consume (state.getD i n.signals.size) (v,0) d
  let n := match b with
    | none => n
    | some (i,d) => n.consume (state.getD i n.signals.size) (v,bitNat a.isSome) d
  n.signal (v,inCount)

def fabric (n : Net) (inputs : Array Nat) (f : Fabric)
    (outputs : Nat) (truth : Nat → Nat → List Nat → Nat) : Net × Array Nat :=
  let (n,state) := (f.toList.zipIdx).foldl (fun (n,state) (g,i) =>
    let (n,s) := compileGate n state g (fun lane => truth lane i g.2.2)
    (n,state.push s)) (n,inputs)
  (n,(List.range outputs).map (fun i =>
      state.getD (UniversalControllerSourceInterface.endAt f inputs.size outputs i)
        n.signals.size) |>.toArray)

def fixedTruth (_lane _base : Nat) (record : List Nat) := record.headD 0
def routerTruth (evaluator : Code) (w time : Nat) (lane base : Nat) (record : List Nat) :=
  (run w evaluator #[#[lane,base],record.toArray] time).2 0

def createInputs (n : Net) (kind : PinRole) (count : Nat) (stride : Option Nat) :
    Net × Array Nat :=
  (List.range count).foldl (fun (n,ss) i =>
    let (n,s) := match stride with
      | none => exterior n kind i
      | some k => sparse n kind i k
    (n,ss.push s)) (n,#[])

def createRails (n : Net) (count : Nat) : Net × Array Nat × Array Nat :=
  (List.range count).foldl (fun (n,rs,cs) i =>
    let (n,a,b) := rail n i
    (n,rs.push a,cs.push b)) (n,#[],#[])

def activeShared (n : Net) (H nShared lam depth : Nat) : Net × Array Nat :=
  let count := lam / H
  let (n,flags) := createInputs n .activity count (some H)
  let (n,flags) := fabric n flags (controlFabric count depth) count fixedTruth
  let (n,first) := (List.range count).foldl (fun (n,ss) i =>
    let (n,s) := sharedPair n (flags.getD i n.signals.size)
    (n,ss.push s)) (n,#[])
  let (n,tail) := (List.range (nShared - 2*count)).foldl (fun (n,ss) _ =>
    let (n,s) := zeroSignal n
    (n,ss.push s)) (n,#[])
  (n, first ++ first ++ tail)

def attachAccelerator {H exterior : Nat} (n : Net) (acc : Accelerator H exterior)
    (xs : Array Nat) : Net :=
  let g := acc.2.2.1
  let offset := n.vertices.size
  let n := (List.range g.1).foldl (fun n i =>
    if h : i < g.1 then
      let v : Fin g.1 := ⟨i,h⟩
      (n.vertex (g.2.1 v).val
        (fun _ row => (g.2.2.2.2.2 v (fun p => row.testBit p.val)).val)).1
    else n) n
  let port := fun (p : Σ v : Fin g.1, Fin (g.2.1 v).val) =>
    (offset + p.1.val,p.2.val)
  let n := (List.ofFn fun e : Fin g.2.2.1 => g.2.2.2.1 e).foldl
    (fun n (a,b,d) => n.wire (port a) (port b) d.val) n
  (List.ofFn fun i : Fin (exterior + acc.2.1) => i).foldl (fun n i =>
    let p := port (g.2.2.2.2.1 i)
    if i.val < exterior then n.consume (xs.getD i.val n.signals.size) p
    else n.pin .setting (i.val-exterior) p) n

-- Complete assembly from actual selected fabrics and accelerator. No selector
-- or public setting enters this construction. All original rail row/column
-- pins lie at the paired base vertex; the two shared copies use one signal.
def routedNet {H ext : Nat} (acc : Accelerator H ext)
    (nRail nShared nAux cr cs Q railDepth sharedDepth lam w time : Nat)
    (evaluator : Code) (railF sharedF placeF : Fabric) : Net :=
  let (n,row,col) := createRails {} nRail
  let (n,msg) := activeShared n H nShared lam sharedDepth
  let (n,aux) := createInputs n .aux nAux none
  let (n,rc) := createInputs n .railControl cr (some Q)
  let (n,sc) := createInputs n .sharedControl cs (some H)
  let (n,rc) := fabric n rc (controlFabric cr railDepth) cr fixedTruth
  let (n,sc) := fabric n sc (controlFabric cs sharedDepth) cs fixedTruth
  let truth := routerTruth evaluator w time
  let (n,row) := fabric n (row ++ rc) railF nRail truth
  let (n,col) := fabric n (col ++ rc) railF nRail truth
  let (n,msg) := fabric n (msg ++ sc) sharedF nShared truth
  let (n,out) := fabric n (row ++ col ++ msg ++ aux) placeF ext truth
  closeSignals (attachAccelerator n acc out)


-- A common base block with the concrete lane-dependent truth tables.
-- This literal implementation expands the finite tables per lane; it does
-- NOT establish the source's poly(h) record cost. A compact evaluator using
-- router record and interpreter dispatch is still needed for that bound.
def record (H : Nat) (v : Vertex) : List Bool :=
  (List.range H).flatMap fun lane =>
    (List.range 16).flatMap fun row =>
      let entry := v.table lane row
      [entry.testBit 0,entry.testBit 1]

def endpoints (n : Net) : List Port :=
  n.wires.toList.flatMap (fun (a,b,_) => [a,b]) ++ n.pins.toList.map Pin.port
def allPorts (n : Net) : List Port :=
  (n.vertices.toList.zipIdx).flatMap fun (v,i) =>
    (List.range v.arity).map fun j => (i,j)

def incidenceOK (H : Nat) (n : Net) : Bool :=
  let ends := endpoints n
  let ports := allPorts n
  ends.length == ports.length &&
    ports.all (fun p => ends.count p == 1) &&
    n.wires.toList.all (fun w => w.2.2 < H) &&
    n.vertices.toList.all (fun v => v.arity ≤ 4)

def portValid (n : Net) (p : Port) : Prop :=
  ∃ h : p.1 < n.vertices.size, p.2 < (n.vertices[p.1]'h).arity

instance (n : Net) (p : Port) : Decidable (portValid n p) := by
  unfold portValid
  infer_instance

def typedPort (n : Net) (p : Port) (hp : portValid n p) :
    Σ v : Fin n.vertices.size, Fin (n.vertices[v.val]'v.isLt).arity :=
  ⟨⟨p.1,hp.1⟩,⟨p.2,hp.2⟩⟩

def block (H : Nat) (n : Net) : Option (PackedSourceInterface.Block H) :=
  if incidenceOK H n then
    if h : ∀ e : Fin n.wires.size, portValid n n.wires[e.val].1 ∧
      portValid n n.wires[e.val].2.1 then
      some ⟨n.vertices.size, fun v => n.vertices[v.val].arity,
        n.wires.size,
        (fun e => if e.2 then typedPort n n.wires[e.1.val].2.1 (h e.1).2
          else typedPort n n.wires[e.1.val].1 (h e.1).1),
        (fun e => BitVec.ofNat (Nat.log2 H) n.wires[e.val].2.2),
        fun v => record H n.vertices[v.val]⟩
    else none
  else none

-- Actual original ordered open-pin interval list from the same graph.
-- The concrete role/index list records precisely which lanes of each open
-- bundle are consumed. Dense intervals are ordered by pin then interval.
def intervals (n : Net) (U Q : Nat) : List (Pin × Nat × Nat) :=
  n.pins.toList.flatMap fun p =>
    (List.range U).map fun j => (p,j*Q,Q)

-- The registered short-word machine receives [length :: record, [lane], pins].
-- Compute row and address directly using its opcodes; no arbitrary evaluator.
def ins (op a b c : Nat) : PackedSourceInterface.Instruction :=
  (⟨op % 25,Nat.mod_lt _ (by decide)⟩,a,b,c)

def recordCode : PackedSourceInterface.Code :=
  [ins 3 1 1 0, ins 3 2 0 0, ins 17 3 1 2, -- lane
   ins 3 4 32 0, ins 3 5 5 0, ins 11 3 3 5, -- 32*lane
   ins 3 1 2 0, ins 3 6 0 0] ++
  (List.range 4).flatMap (fun i =>
    [ins 3 2 i 0, ins 17 7 1 2, ins 11 7 7 2, ins 8 6 6 7]) ++
  [ins 3 5 1 0, ins 11 6 6 5, ins 5 3 3 6, ins 5 3 3 5,
   ins 3 1 0 0, ins 17 8 1 3, ins 5 3 3 5, ins 17 9 1 3,
   ins 19 34 9 0, ins 2 0 0 0,
   ins 19 36 8 0, ins 1 0 0 0, ins 0 0 0 0]

def evaluation (w : Nat) (r : List Bool) (lane : Nat) (pins : List Nat) : Nat :=
  (PackedSourceInterface.run w 0 64 0 (fun _ => 0) recordCode
    [r.length :: r.map bitNat,[lane],pins] (fun _ => false)).1

theorem inactive_exact (b : Bool) : activityTable 0 (2 * bitNat b) =
    if b then 0 else 1 := by cases b <;> decide
theorem active_exact (b : Bool) : activityTable 0 (1 + 2 * bitNat b) = 1 := by
  cases b <;> decide

theorem copy_exact (a b c : Bool) :
    copyTable 0 (bitNat a + 2 * bitNat b + 4 * bitNat c) =
      if a = b ∧ a = c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> decide

theorem rail_exact (a b x y : Bool) :
    railTable 0 (bitNat a + 2 * bitNat b + 4 * bitNat x + 8 * bitNat y) =
      if a = x ∧ b = y then 1 else 0 := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

#print axioms routedNet
#print axioms block
#print axioms recordCode
#print axioms inactive_exact
#print axioms active_exact
#print axioms copy_exact
#print axioms rail_exact

def compilePin {H : Nat} (b : PackedSourceInterface.Block H) (p : Pin) :
    Option (PackedSourceInterface.OpenPort b) :=
  if hv : p.port.1 < PackedSourceInterface.baseSize b then
    if hp : p.port.2 < PackedSourceInterface.valence b ⟨p.port.1,hv⟩ then
      let port : PackedSourceInterface.Port b := ⟨⟨p.port.1,hv⟩,⟨p.port.2,hp⟩⟩
      if h : ∀ e : Fin (PackedSourceInterface.linkCount b),
          PackedSourceInterface.endAt b (e,false) ≠ port ∧
          PackedSourceInterface.endAt b (e,true) ≠ port then
        some ⟨port, fun (e,side) => if hs : side = true then by simpa [hs] using (h e).2
          else by have hh : side = false := Bool.eq_false_iff.mpr hs; simpa [hh] using (h e).1⟩
      else none
    else none
  else none

def compiledIntervals {H : Nat} (U : Nat) (n : Net) (b : PackedSourceInterface.Block H) :
    List (PinRole × Nat × PackedSourceInterface.Interval (U := U) b) :=
  n.pins.toList.flatMap fun p =>
    match compilePin b p with
    | none => []
    | some port => List.ofFn fun j : Fin U => (p.role,p.index,(port,j))

-- Independent controller and configuration choices. They are indexed
-- separately even when transmitted pin values happen to coincide.
def sideChoices (m bits : Nat) := Σ n : Fin (m+1), Bits n.val × Bits bits

def sideChoice {m bits : Nat} (choice : sideChoices m bits) :
    SideChoice bits := ⟨⟨choice.1.val,choice.2.1⟩,choice.2.2⟩

-- Pure, executable test: all 16 ordered four-pin rows at two distinct lanes,
-- including the sign code 2, through the actual registered interpreter.
def evaluatorFixture : Bool :=
  let v : Vertex := ⟨4,fun lane row => (lane + row) % 3⟩
  (List.range 2).all fun lane =>
    (List.range 16).all fun row =>
      evaluation 8 (record 2 v) lane ((List.range 4).map fun i =>
        bitNat (row.testBit i)) == v.table lane row

#eval evaluatorFixture
#eval incidenceOK 2 (closeSignals (createRails {} 2).1)
#print axioms compilePin
#print axioms compiledIntervals
#print axioms sideChoice

def fabricAdmissible (H input output laneBlock : Nat) (f : Fabric) : Bool :=
  output ≤ f.size &&
    (f.toList.zipIdx).all (fun (g,i) =>
      [g.1,g.2.1].all fun e => match e with
      | none => true
      | some (v,d) => v < input+i && d < laneBlock && d < H)

def padTo (s : Nat) (n : Net) : Option Net :=
  if n.vertices.size ≤ s then
    some ((List.range (s - n.vertices.size)).foldl
      (fun n _ => (n.vertex 0 freeTable).1) n)
  else none

def commonGraph {H ext : Nat} (acc : Accelerator H ext)
    (s nRail nShared nAux cr cs U Q railDepth sharedDepth lam w time : Nat)
    (evaluator : Code) (railF sharedF placeF : Fabric) : Option Net :=
  if H > 0 && H == 2 ^ Nat.log2 H && Q > 0 && U * Q == H &&
    Q == 2 ^ railDepth && H == 2 ^ sharedDepth &&
    lam % H == 0 && 2 * (lam / H) ≤ nShared &&
    fabricAdmissible H (nRail + cr) nRail Q railF &&
    fabricAdmissible H (nShared + cs) nShared H sharedF &&
    fabricAdmissible H (2*nRail+nShared+nAux) ext H placeF then
    padTo s (routedNet acc nRail nShared nAux cr cs Q railDepth sharedDepth lam
      w time evaluator railF sharedF placeF)
  else none

structure Compiled (H U : Nat) where
  graph : Net
  base : PackedSourceInterface.Block H
  pinOrder : Array (Pin × PackedSourceInterface.OpenPort base)
  intervalOrder : List (PinRole × Nat × PackedSourceInterface.Interval (U := U) base)

def compileCommon {H : Nat} (U : Nat) (n : Net) : Option (Compiled H U) := do
  let b ← block H n
  let ps ← n.pins.toList.mapM fun p => do
    let q ← compilePin b p
    pure (p,q)
  let is := ps.flatMap fun (p,q) =>
    List.ofFn fun j : Fin U => (p.role,p.index,(q,j))
  pure ⟨n,b,ps.toArray,is⟩

def pinData {l H ext U nRail nShared groups auxWidth yLen : Nat}
    (m Q cr cs w planWork lam : Nat) (planner : Code)
    (parameters description : List Nat) (Y : Bits yLen)
    (u : Bits (programBits l)) (acc : Accelerator H ext) (choice : SideChoice acc.1)
    (row col : Data nRail H) (p : Pin) (lane : Fin H) : Bool :=
  let out := sideOutputs (H := H) (U := U) (nRail := nRail)
    (nShared := nShared) (groups := groups) (auxWidth := auxWidth)
    m Q cr cs w planWork planner parameters description Y u choice.old
  match p.role with
  | .row => signal row p.index lane.val
  | .col => signal col p.index lane.val
  | .aux => signal out.2.1 p.index lane.val
  | .setting => signal (acceleratorPins (l := l) acc choice.descriptor) p.index lane.val
  | .railControl => signal out.2.2.1 p.index lane.val
  | .sharedControl => signal out.2.2.2 p.index lane.val
  | .activity => signal (CommonRoutedCompressionBlock.activityData H nShared lam out.1) p.index lane.val

#print axioms commonGraph
#print axioms compileCommon

-- Access the actual role at the registered original open port. No fallback
-- pin assignment is introduced; Q-lane slices use the original order.
def orderedIntervalData {H U Q : Nat} (c : Compiled H U)
    (size : U * Q = H) (data : Pin → Fin H → Bool)
    (p : Fin c.pinOrder.size) (j : Fin U) : Bits Q :=
  fun k => data (c.pinOrder[p.val]'p.isLt).1 ⟨j.val*Q+k.val, by
    calc
      j.val*Q+k.val < j.val*Q+Q := Nat.add_lt_add_left k.isLt _
      _ = (j.val+1)*Q := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ U*Q := Nat.mul_le_mul_right Q j.isLt
      _ = H := size⟩

def tinyAccelerator : Accelerator 2 2 :=
  (0, ⟨0, ⟨2,fun _ => 1,0, (fun e => Fin.elim0 e),
    (fun i => ⟨i,⟨0,by change 0 < 1; decide⟩⟩), (fun _ x => if x ⟨0,by change 0 < 1; decide⟩ then 2 else 1)⟩, #[]⟩)

def tinyCopy (src : Nat) : Gate := (some (src,0),none,[12])
-- Original fixed table evaluator: returns record word 0 in memory[0].
def literalRouter : Code := #[(3,1,1,0),(3,2,0,0),(17,0,1,2),(1,0,0,0)]

def commonFixture : Bool :=
  let g := commonGraph tinyAccelerator 40 1 0 0 0 0 1 2 1 1 0 8 4
    literalRouter #[tinyCopy 0] #[] #[tinyCopy 0,tinyCopy 1]
  match g with
  | none => false
  | some n => match compileCommon (H := 2) 1 n with
    | none => false
    | some c => c.pinOrder.size == 2 &&
      PackedSourceInterface.baseSize c.base == 40 &&
      c.intervalOrder.length == 2

#eval commonFixture
#print axioms pinData
#print axioms orderedIntervalData
end EnePaper.RoutedGraphCompiler
