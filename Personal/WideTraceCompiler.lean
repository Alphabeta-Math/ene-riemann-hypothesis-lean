import Personal.FixedControllerProgram

/-!
Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
CC BY 4.0, paper.tex § A.9, Verifying the exterior map and A fixed program.
Native event semantics are an explicit local instrumentation of the registered
UniversalControllerSourceInterface.runMachine; no cross-interpreter theorem,
resource bound, signed contraction identity or paper proof is asserted.

Design references inspected at openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, lean/LICENSE Apache-2.0:
VPVNP/RAMTranscript.localRecords, Messages, Validator;
RAMSuccessor.Cut.advance, canonicalCuts, SiteCheck;
RAMSortReplay.Stage, strides, phases, sourceSite, localLayer;
RAMMemoryMessages.actualMemoryMessages, MemoryAt, outputAt;
RAMTapeSortReplaySlot.Canonical, fieldWords, readSlot_eq;
RAMTapeSortReplayRow.pick, cross_ok, local_ok;
RAMTapeSortReplay.fold_spec, fold_messages;
RAMTapePublicExprCompiler.extra, compile;
CompressorBlockProgram.geometry, shrink;
FixedNativeProgram.Program.native, operands, literal;
Hierarchy/TaggedWideProgramSyntax.Terminal.code.
Adapted ideas: canonical cuts and tagged padded slots, XOR partner, fixed
schedule local block exchange, predecessor at boundary, fixed operand code.
BurstRAM differs from this native machine; no code or theorem imported.

-/
namespace EnePaper.WideTraceCompiler
open UniversalControllerSourceInterface ControllerSideTraceBridge FixedControllerProgram
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

structure Access where
  space : Nat
  address : Nat
  tick : Nat
  before : Nat
  after : Nat
  write : Bool
  deriving DecidableEq, Repr, Inhabited

structure Cut where
  pc : Nat
  negative : Bool
  halted : Option Bool
  deriving DecidableEq, Repr, Inhabited

structure State (w : Nat) where
  pc : BitVec w
  mem : BitVec w → BitVec w
  negative : Bool
  halted : Option Bool

def initial (w : Nat) : State w := ⟨0, fun _ => 0, false, none⟩
def cut {w : Nat} (s : State w) : Cut := ⟨s.pc.toNat, s.negative,s.halted⟩

def fetch (w count : Nat) (program : Array Nat) (pc : BitVec w) : Option Instruction :=
  let base := 4 * pc.toNat
  if pc.toNat < count ∧ base+4 ≤ program.size ∧ base+4 ≤ 2^w then
    let op := program.getD base 0
    let a := program.getD (base+1) 0
    let b := program.getD (base+2) 0
    let c := program.getD (base+3) 0
    if op < 2^w ∧ a < 2^w ∧ b < 2^w ∧ c < 2^w then some (op,a,b,c)
    else none
  else none

-- Each instruction reserves eight access slots. Failed fetch and halted
-- steps emit none. Program and input accesses occupy distinct spaces.
def step {w : Nat} (count : Nat) (program : Array Nat)
    (inputs : Array (Array Nat)) (guesses : Option (Nat → Nat))
    (tick : Nat) (s : State w) : State w × List Access := Id.run do
  let word := BitVec.ofNat w
  let reject := {s with halted := some false}
  let guess := guesses.elim 0 (fun g => g tick)
  if s.halted.isSome then
    return (if guess = 0 then s else reject, [])
  let start := 4*s.pc.toNat
  let fetched := (List.range 4).map fun k =>
    ⟨1,start+k,tick*8+k,program.getD (start+k) 0,program.getD (start+k) 0,false⟩
  match fetch w count program s.pc with
  | none => return (reject, [])
  | some (op,a,b,c) =>
    if op ≠ 20 ∧ guess ≠ 0 then return (reject,fetched)
    let x := s.mem (word b)
    let y := s.mem (word c)
    let rd (slot : Nat) (addr : BitVec w) : Access :=
      ⟨0,addr.toNat,tick*8+slot,(s.mem addr).toNat,(s.mem addr).toNat,false⟩
    let r := rd 4 (word b)
    let r₂ := rd 5 (word c)
    let write (address z : BitVec w) (reads : List Access) : State w × List Access :=
      (⟨s.pc+1,fun j => if j=address then z else s.mem j,s.negative,none⟩,
       fetched ++ reads ++ [⟨0,address.toNat,tick*8+7,(s.mem address).toNat,z.toNat,true⟩])
    let put := write (word a)
    let jump (j : BitVec w) := {s with pc := j, halted := none}
    match op with
    | 0 => return (reject,fetched)
    | 1 => return ({s with halted := some true},fetched)
    | 2 => return ({s with pc := s.pc+1, negative := !s.negative},fetched)
    | 3 => return put (word b) []
    | 4 => return put x [r]
    | 5 => return put (x+y) [r,r₂]
    | 6 => return put (x-y) [r,r₂]
    | 7 => return put (x &&& y) [r,r₂]
    | 8 => return put (x ||| y) [r,r₂]
    | 9 => return put (x ^^^ y) [r,r₂]
    | 10 => return put (~~~x) [r]
    | 11 => return put (BitVec.shiftLeft x y.toNat) [r,r₂]
    | 12 => return put (BitVec.ushiftRight x y.toNat) [r,r₂]
    | 13 => return put (if x.toNat < y.toNat then 1 else 0) [r,r₂]
    | 14 => return put (if x = y then 1 else 0) [r,r₂]
    | 15 => return put (s.mem x) [r,rd 6 x]
    | 16 => return write x y [r,r₂]
    | 17 =>
      let v := (inputs.getD x.toNat #[]).getD y.toNat 0
      return put (word v) [r,r₂,⟨3+x.toNat,y.toNat,tick*8+6,v,v,false⟩]
    | 18 =>
      let v := (inputs.getD x.toNat #[]).size
      return put (word v) [r,⟨2,x.toNat,tick*8+6,v,v,false⟩]
    | 19 => return (jump (if x=0 then word a else s.pc+1),fetched++[r])
    | 20 => return if guesses.isSome then put (word guess) [] else (reject,fetched)
    | 21 => return (jump (word a),fetched)
    | 22 => return put (BitVec.sshiftRight x y.toNat) [r,r₂]
    | 23 => return (jump (if x=0 then s.pc+1 else word a),fetched++[r])
    | _ => return (reject,fetched)

structure Run (w : Nat) where
  final : State w
  cuts : List Cut
  events : List Access

def execute (w count : Nat) (program : Array Nat)
    (inputs : Array (Array Nat)) (guesses : Option (Nat → Nat)) (steps : Nat) : Run w :=
  (List.range steps).foldl (fun acc i =>
    let (next,events) := step count program inputs guesses i acc.final
    ⟨next,acc.cuts++[cut next],acc.events++events⟩)
    ⟨initial w,[cut (initial w)],[]⟩

def codeRun (w : Nat) (code : Code) (inputs : Array (Array Nat)) (steps : Nat) :=
  execute w code.size (code.toList.flatMap encodeInstruction).toArray inputs none steps

-- No guessed trace is needed to construct the reads; all addresses come
-- from the already fixed output layout, and bits from the executed state.
def insertRead (r : OutputRead) : List OutputRead → List OutputRead
  | [] => [r]
  | a :: as => if r.destination ≤ a.destination then r :: a :: as
    else a :: insertRead r as

def orderReads (rs : List OutputRead) : List OutputRead :=
  rs.foldr insertRead []

def outputRows {w : Nat} (steps : Nat) (s : State w) (layout : List OutputRead) :
    List (Access × (Nat × Bool)) :=
  ((orderReads layout).zipIdx).map
    fun (r,i) =>
      let a := BitVec.ofNat w r.address
      let x := s.mem a
      (⟨0,a.toNat,8*steps+i,x.toNat,x.toNat,false⟩,
       (r.destination,x.getLsbD r.bitIndex))

-- Canonical padding is a distinguished all-zero slot, never an access.
def slotWords (a : Option Access) : List Nat :=
  match a with
  | none => [0,0,0,0,0,0,0]
  | some r => [1,r.space,r.address,r.tick,r.before,r.after,bitNat r.write]

def decodeSlot (xs : List Nat) : Option (Option Access) :=
  match xs with
  | [0,0,0,0,0,0,0] => some none
  | [1,s,a,t,b,c,flag] =>
    if flag ≤ 1 then some (some ⟨s,a,t,b,c,flag==1⟩) else none
  | _ => none

def cutWords (c : Cut) : List Nat :=
  [c.pc,bitNat c.negative,match c.halted with | none => 0 | some false => 1 | some true => 2]

def decodeCut (xs : List Nat) : Option Cut :=
  match xs with
  | [p,n,h] => if n ≤ 1 && h ≤ 2 then
      some ⟨p,n==1, if h==0 then none else some (h==2)⟩ else none
  | _ => none

theorem slotRoundtrip (a : Option Access) : decodeSlot (slotWords a) = some a := by
  cases a with
  | none => rfl
  | some a => cases a with | mk s ad t b c f => cases f <;> rfl

theorem cutRoundtrip (c : Cut) : decodeCut (cutWords c) = some c := by
  rcases c with ⟨p,n,h⟩
  cases n <;> cases h with
  | none => rfl
  | some b => cases b <;> rfl

def leAccess (a b : Option Access) : Bool :=
  match a,b with
  | _,none => true
  | none,some _ => false
  | some a,some b =>
    if a.space != b.space then a.space ≤ b.space
    else if a.address != b.address then a.address ≤ b.address
    else a.tick ≤ b.tick

-- Stage (k,j) has stride 2^j, direction given by bit k of the
-- global row. Each target computes from its local row and XOR partner.
structure Stage where
  k : Nat
  j : Nat
  deriving DecidableEq, Repr

def schedule (power : Nat) : List Stage :=
  (List.range power).flatMap fun k =>
    (List.range (k+1)).reverse.map fun j => ⟨k+1,j⟩

def sourceTile (tilePower : Nat) (g : Stage) (t : Nat) : Nat :=
  if g.j < tilePower then t else t ^^^ (2^(g.j-tilePower))

def exchange (g : Stage) (rows : Array (Option Access)) (i : Nat) : Option Access :=
  let a := rows.getD i none
  let b := rows.getD (i ^^^ 2^g.j) none
  let ascending := !(i.testBit g.k)
  let lower := !(i.testBit g.j)
  if ascending == lower then (if leAccess a b then a else b)
  else (if leAccess a b then b else a)

def layer (g : Stage) (rows : Array (Option Access)) : Array (Option Access) :=
  (List.range rows.size).map (exchange g rows) |>.toArray

def replay (power : Nat) (rows : Array (Option Access)) : List (Array (Option Access)) :=
  (schedule power).foldl (fun states g =>
    states++[layer g (states.getLastD rows)]) [rows]

def paddedRows (power : Nat) (events : List Access) : Option (Array (Option Access)) :=
  if events.length ≤ 2^power then
    some ((events.map some ++ List.replicate (2^power-events.length) none).toArray)
  else none

-- Initial value at each address is fixed by the actual input/program image
-- (data memory is zero). Read consistency crosses tile boundaries.
def initialValue (program : Array Nat) (inputs : Array (Array Nat)) (a : Access) : Nat :=
  match a.space with
  | 0 => 0
  | 1 => program.getD a.address 0
  | 2 => (inputs.getD a.address #[]).size
  | k+3 => (inputs.getD k #[]).getD a.address 0

def sameAddress (a b : Access) := a.space == b.space && a.address == b.address

def predecessor (program : Array Nat) (inputs : Array (Array Nat))
    (prev : Option Access) (a : Access) : Bool :=
  let expected := match prev with
    | none => initialValue program inputs a
    | some p => if sameAddress p a then p.after else initialValue program inputs a
  let ordered := match prev with
    | none => true
    | some p => leAccess (some p) (some a) && (!sameAddress p a || p.tick < a.tick)
  ordered && a.before == expected && (if a.write then a.space == 0 else a.after == a.before)

def checkRows (program : Array Nat) (inputs : Array (Array Nat)) (rows : Array (Option Access)) : Bool :=
  (List.range rows.size).all fun i =>
    let a := rows.getD i none
    let prev := if i=0 then none else rows.getD (i-1) none
    match a with
    | none => true
    | some a => (i==0 || prev.isSome) && predecessor program inputs prev a

def tile (tilePower : Nat) (rows : Array (Option Access)) (t : Nat) :=
  (List.range (2^tilePower)).map fun k => rows.getD (t*2^tilePower+k) none

def tileWords (tilePower : Nat) (rows : Array (Option Access)) (t : Nat) :=
  (tile tilePower rows t).flatMap slotWords

def messageBits (w : Nat) (xs : List Nat) :=
  xs.flatMap fun x => (List.range w).map x.testBit

-- Explicit sorting exchange messages, sender and receiver both computed
-- from the fixed schedule. No second independently guessed copy.
def sortMessages (wordWidth tilePower power : Nat)
    (states : List (Array (Option Access))) : List Bool :=
  ((schedule power).zipIdx).flatMap fun (g,i) =>
    if g.j < tilePower then []
    else (List.range (2^(power-tilePower))).flatMap fun t =>
      messageBits wordWidth (tileWords tilePower (states[i]?.getD #[]) t)

-- Each row tile calculates its next block from local records and the
-- received block of the prescribed XOR partner. An outgoing message must
-- equal the current block. Compare-and-exchange never accesses other tiles.
def localLayer (tilePower : Nat) (g : Stage) (t : Nat)
    (cur incoming : Array (Option Access)) : Array (Option Access) :=
  (List.range (2^tilePower)).map (fun k =>
    let i := t*2^tilePower+k
    let a := cur.getD k none
    let b := if g.j < tilePower then cur.getD (k ^^^ 2^g.j) none
      else incoming.getD k none
    let wantMin := i.testBit g.k == i.testBit g.j
    if leAccess a b == wantMin then a else b) |>.toArray

def tileArray (tilePower : Nat) (rows : Array (Option Access)) (t : Nat) :=
  (tile tilePower rows t).toArray

def tileExchangeOK (tilePower : Nat) (g : Stage) (t : Nat)
    (current sent incoming next : Array (Option Access)) : Bool :=
  current.size == 2^tilePower &&
  (if g.j < tilePower then sent.isEmpty && incoming.isEmpty
   else sent == current && incoming.size == current.size) &&
  next == localLayer tilePower g t current incoming

def checkTileRows (program : Array Nat) (inputs : Array (Array Nat))
    (tilePower t : Nat) (incoming : Option Access) (rows : Array (Option Access)) : Bool :=
  rows.size == 2^tilePower &&
  (List.range rows.size).all fun i =>
    let prev := if i=0 then incoming else rows.getD (i-1) none
    match rows.getD i none with
    | none => true
    | some a => (t==0 && i==0 || prev.isSome) && predecessor program inputs prev a

def chronologicalSlots (steps : Nat) (events : List Access) : Array (Option Access) :=
  (List.range (8*steps)).map (fun i => events.find? (fun a => a.tick==i)) |>.toArray

def chronologicalTileCuts (stepsPerTile : Nat) {w : Nat} (r : Run w) : List (List Nat) :=
  ((List.range ((r.cuts.length-1)/stepsPerTile+1)).map fun t =>
    cutWords (r.cuts[t*stepsPerTile]?.getD default))

def runSelf (l m : Nat) (parameters : List Nat) {yLen : Nat}
    (Y : Bits yLen) (self : Bits (programBits l)) (old : Selector) : Run (width l) :=
  execute (width l) (programBits l / (4*width l)) (pack (width l) self)
    (sideInitialization l parameters Y self old) none m

def packedSortCopies (w H lam tilePower power : Nat) (states : List (Array (Option Access))) :=
  bothCopies lam (paddedMessage H (sortMessages w tilePower power states))

-- Materialize the read-only program and input image as initialization
-- writes from zero, then shift timestamps of native events behind it.
def initializeImage (program : Array Nat) (inputs : Array (Array Nat)) : List Access :=
  let words := (program.toList.zipIdx).map (fun (v,a) => (1,a,v)) ++
    (inputs.toList.zipIdx).flatMap (fun (arr,k) =>
      (2,k,arr.size) :: ((arr.toList.zipIdx).map fun (v,a) => (3+k,a,v)))
  (words.zipIdx).map fun ((s,a,v),t) => ⟨s,a,t,0,v,true⟩

def entireEvents {w : Nat} (program : Array Nat) (inputs : Array (Array Nat))
    (steps : Nat) (run : Run w) (layout : List OutputRead) : List Access :=
  let init := initializeImage program inputs
  init ++ (run.events ++ (outputRows steps run.final layout).map Prod.fst).map
    (fun a => {a with tick := init.length + a.tick})

-- Initialization writes are accepted only before the execution begins and
-- match their fixed source-image entries, not arbitrary read claims.
def checkInitialized (init : List Access) (rows : Array (Option Access)) : Bool :=
  (List.range rows.size).all fun i =>
    let prev := if i==0 then none else rows.getD (i-1) none
    match rows.getD i none with
    | none => true
    | some a =>
      let expected := match prev with
        | some p => if sameAddress p a then p.after else 0
        | none => 0
      let ordered := match prev with
        | none => i==0
        | some p => leAccess (some p) (some a) && (!sameAddress p a || p.tick < a.tick)
      ordered && a.before==expected &&
      (if a.tick < init.length then init[a.tick]? == some a
       else if a.write then a.space==0 else a.after==a.before)

structure Transcript where
  cuts : List (List Nat)
  chronological : Array (Option Access)
  layers : List (Array (Option Access))
  destinationBits : List (Nat × Bool)
  copies : List Bool
  deriving Repr

-- The supplied layout describes only output address and destination,
-- not read values. All memory and wire bits come from native execution.
-- This generator is global; local chronology checks by instruction
-- decoder and physically compiled sorting checks remain missing.
def buildTranscript (w H lam tilePower power steps count : Nat)
    (program : Array Nat) (inputs : Array (Array Nat)) (layout : List OutputRead) :
    Option Transcript := do
  if tilePower > power || H==0 || w==0 then none else
  let r := execute w count program inputs none steps
  let init := initializeImage program inputs
  let events := entireEvents program inputs steps r layout
  let rows ← paddedRows power events
  let states := replay power rows
  let final := states.getLastD #[]
  let messages := paddedMessage H (sortMessages w tilePower power states)
  if r.final.halted != some true || !checkInitialized init final ||
      messages.length > lam ||
      !(events.all (fun a => (slotWords (some a)).all (fun n => n < 2^w))) then none
  else some ⟨r.cuts.map cutWords,rows,states,
    (outputRows steps r.final layout).map Prod.snd,bothCopies lam messages⟩

def sideTranscript (l m H lam tilePower power : Nat) (parameters : List Nat) {yLen : Nat}
    (Y : Bits yLen) (self : Bits (programBits l)) (old : Selector)
    (layout : List OutputRead) :=
  buildTranscript (width l) H lam tilePower power m (programBits l / (4*width l))
    (pack (width l) self) (sideInitialization l parameters Y self old) layout

-- Compile equality checks of fixed input-word operands to native reads,
-- equality and conditional rejection. The code is fixed before the values
-- are supplied; it does not hardcode observed output or publish arbitrary
-- accepted trace. This primitive is not the complete tiled compiler.
def wordEquality (reject left right : Nat) : List Instruction :=
  [wi 3 0 0 0,wi 3 1 left 0,wi 17 2 0 1,
   wi 3 1 right 0,wi 17 3 0 1,wi 14 4 2 3,wi 19 reject 4 0]

def equalityCode (pairs : List (Nat × Nat)) : Code :=
  ((pairs.flatMap fun (a,b) => wordEquality (7*pairs.length+1) a b) ++
    [wi 1 0 0 0,wi 0 0 0 0]).toArray

-- Live public operands: compiler's opcodes/addresses depend only on syntax.
-- Values of input leaves are taken at runtime; sub-expression scratch
-- is allocated above the destination, never overwritten by the right child.
inductive Operand where
  | literal (n : Nat)
  | input (index : Nat)
  | binary (op : Fin 3) (a b : Operand)
  deriving Repr

def compileOperand (base : Nat) : Operand → List Instruction
  | .literal n => [wi 3 base n 0]
  | .input i => [wi 3 base 0 0,wi 3 (base+1) i 0,wi 17 base base (base+1)]
  | .binary op a b => compileOperand base a ++ compileOperand (base+1) b ++
      [wi (if op.val==0 then 5 else if op.val==1 then 6 else 9) base base (base+1)]

def operandCode (o : Operand) : Code := (compileOperand 0 o ++ [wi 1 0 0 0]).toArray

def sampleOperand : Operand := .binary 0 (.input 0) (.binary 1 (.input 1) (.literal 2))

theorem operandRuntime :
    (run 8 (operandCode sampleOperand) #[#[9,5]] 16).2 0 = 12 ∧
    (run 8 (operandCode sampleOperand) #[#[4,11]] 16).2 0 = 13 := by decide

def smallCode : Code := #[wi 3 1 3 0,wi 3 2 9 0,wi 16 0 1 2,wi 15 4 1 0,wi 1 0 0 0]
def smallRun := codeRun 8 smallCode #[] 6

theorem smallState : smallRun.final.halted = some true ∧
    (smallRun.final.mem 4).toNat = 9 ∧ (smallRun.final.mem 3).toNat=9 := by decide

theorem smallNativeAgreement :
    let r := run 8 smallCode #[] 6
    r.1 = smallRun.final.halted ∧ r.2 4 = (smallRun.final.mem 4).toNat := by decide

theorem sortingCheck :
    let prog := (smallCode.toList.flatMap encodeInstruction).toArray
    let rows := (paddedRows 6 smallRun.events).getD #[]
    checkRows prog #[] ((replay 6 rows).getLastD #[]) = true := by decide

theorem badSlot : decodeSlot [0,0,1,0,0,0,0] = none := by decide
theorem duplicatesRead :
    (outputRows 6 smallRun.final [⟨0,3,0⟩,⟨0,3,0⟩]).map Prod.snd =
      [(0,true),(0,true)] := by decide

theorem fixedOperandAccept :
    (run 8 (equalityCode [(0,2),(1,3)]) #[#[7,9,7,9]] 16).1 = some true := by decide
theorem fixedOperandReject :
    (run 8 (equalityCode [(0,2),(1,3)]) #[#[7,9,7,8]] 16).1 = some false := by decide

theorem localExchangeSample :
    let rows := (paddedRows 6 smallRun.events).getD #[]
    let s : Stage := ⟨3,2⟩
    tileExchangeOK 2 s 0 (tileArray 2 rows 0) (tileArray 2 rows 0)
      (tileArray 2 rows (sourceTile 2 s 0)) (tileArray 2 (layer s rows) 0) = true := by decide

theorem initializedSorting :
    let prog := (smallCode.toList.flatMap encodeInstruction).toArray
    let es := entireEvents prog #[] 6 smallRun [⟨0,3,0⟩]
    let rows := (paddedRows 6 es).getD #[]
    checkInitialized (initializeImage prog #[]) ((replay 6 rows).getLastD #[]) = true := by decide

#print axioms initializedSorting
#print axioms sideTranscript
#print axioms buildTranscript
#print axioms operandRuntime
#print axioms localExchangeSample
#print axioms runSelf
#print axioms chronologicalSlots
#print axioms chronologicalTileCuts
#print axioms checkTileRows
#print axioms slotRoundtrip
#print axioms cutRoundtrip
#print axioms step
#print axioms replay
#print axioms checkRows
#print axioms packedSortCopies
#print axioms smallNativeAgreement
#print axioms sortingCheck
#print axioms duplicatesRead
#print axioms fixedOperandAccept
#print axioms fixedOperandReject
end EnePaper.WideTraceCompiler
