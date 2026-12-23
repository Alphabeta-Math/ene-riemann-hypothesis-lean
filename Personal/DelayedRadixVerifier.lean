import Personal.RoutingTraceWireBinding

/- Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
   hexagon:2612.02867v1, CC BY 4.0, §A.7 pp.113–114, paper.tex 8574–8642.
   Executable finite reference constructors for the stable delayed passes.
   No graph-lifting, size estimate, or manuscript theorem asserted. -/
namespace EnePaper.DelayedRadixVerifier
open RoutingControlInterface RoutingTraceWireBinding

abbrev Access (w t : Nat) := BitVec (2+3*w+t)
def live {w t : Nat} (x : Access w t) := x.getLsbD 0
def writing {w t : Nat} (x : Access w t) := x.getLsbD 1
def addr {w t : Nat} (x : Access w t) := BitVec.extractLsb' 2 w x
def time {w t : Nat} (x : Access w t) := BitVec.extractLsb' (2+w) t x
def old {w t : Nat} (x : Access w t) := BitVec.extractLsb' (2+w+t) w x
def new {w t : Nat} (x : Access w t) := BitVec.extractLsb' (2+2*w+t) w x
def key {w t : Nat} (x : Access w t) := (addr x).toNat * 2^t + (time x).toNat

def tiles {C : Block m g w N a b g₁ w₁ g₂ w₂}
    {p t init cap slots state : Nat}
    (L : TraceLayout C init cap (2+3*p+t) (4+p+2*state+slots*(2+3*p+t)))
    (internal : BitsOf C.2.2.1) : List (Access p t) :=
  let trace := readTrace L internal
  List.ofFn trace.1 ++ (List.ofFn trace.2).flatMap fun row =>
    List.ofFn fun j : Fin slots =>
      BitVec.extractLsb' (4+p+2*state+j.val*(2+3*p+t)) (2+3*p+t) row

def canonicalAt {w t : Nat} (init serial : Nat) (x : Access w t) : Bool :=
  if live x then
    (time x).toNat == serial && (if serial < init then writing x else true) &&
      (writing x || old x == new x)
  else x == 0 && !(serial < init)

def chronologicalCheck {w t : Nat} (init : Nat) (xs : List (Access w t)) :=
  init ≤ xs.length && xs.zipIdx.all (fun (x,i) => canonicalAt init i x)

def adjacent {w t : Nat} (prev : Option (Access w t)) (x : Access w t) : Bool :=
  match prev with
  | none => old x == 0
  | some p =>
    if addr p == addr x then (time p).toNat < (time x).toNat && new p == old x
    else (addr p).toNat < (addr x).toNat && old x == 0

def scan {w t : Nat} (prev : Option (Access w t)) : List (Access w t) → Bool
  | [] => true
  | x::xs => if live x then adjacent prev x && scan (some x) xs
             else x == 0 && scan prev xs

def pad {α : Type} (z : α) (n : Nat) (xs : List α) :=
  xs ++ List.replicate (n-xs.length) z

def digit {w t : Nat} (shift bits : Nat) (x : Access w t) :=
  if live x then key x / 2^shift % 2^bits else 2^bits

/-- Tag direction is output → input, as in the registered exact tagged tensor. -/
structure Call (width : Nat) where
  input : List (BitVec width)
  output : List (BitVec width)
  tags : List Nat
  deriving DecidableEq

def Call.check {width : Nat} (height : Nat) (c : Call width) : Bool :=
  let n := 2^height
  c.input.length == n && c.output.length == n && c.tags.length == n &&
  (List.range n).all (fun i => c.tags.contains i) &&
  (c.output.zip c.tags).all fun (word,j) => c.input[j]? == some word

def Call.pin {width : Nat} (c : Call width) {height : Nat} : TagPins height width → Bool
  | .inl (i,k) => (c.input[i.val]?.getD 0).getLsbD k.val
  | .inr (.inl (i,k)) => (c.output[i.val]?.getD 0).getLsbD k.val
  | .inr (.inr (i,k)) => (c.tags[i.val]?.getD 0).testBit k.val

def insertOrdered {α : Type} (f : α → Nat) (v : α × Nat) :
    List (α × Nat) → List (α × Nat)
  | [] => [v]
  | x::xs => if f v.1 < f x.1 || (f v.1 == f x.1 && v.2 ≤ x.2)
      then v::x::xs else x::insertOrdered f v xs

def stableOrder {α : Type} (f : α → Nat) (xs : List α) : List (α × Nat) :=
  xs.zipIdx.foldl (fun ys x => insertOrdered f x ys) []

def sortingCall {width : Nat} (f : BitVec width → Nat) (xs : List (BitVec width)) :
    Call width :=
  let ordered := stableOrder f xs
  ⟨xs, ordered.map Prod.fst, ordered.map Prod.snd⟩

def roundPack (b n : Nat) := ((n+b-1)/b)*b

/-- A block's local sorting call has full height, old half first, new dummy half.
    Insertion uses positions of all old entries, even preexisting dummies. -/
structure LocalPass (w t : Nat) where
  sortCall : Call (2+3*w+t)
  reversedCall : Call (2+3*w+t)
  enlarged : List (Access w t)

def insertSlots {w t : Nat} (bits b enlarged : Nat)
    (f : Access w t → Nat) (xs : List (Access w t)) : List (Option Nat) :=
  let ordered := xs.zipIdx
  let runs := (List.range (2^bits+1)).flatMap fun d =>
    let run := (ordered.filter (fun (x,_) => f x == d)).map (some ∘ Prod.snd)
    pad none (roundPack b run.length) run
  pad none enlarged runs

/-- Position of a preexisting entry in the enlarged ordered list. -/
def destination (slots : List (Option Nat)) (i : Nat) : Option Nat :=
  (slots.zipIdx.find? (fun (j,_) => j == some i)).map Prod.snd

def localPass {w t : Nat} (height shift bits b enlarged : Nat)
    (xs : List (Access w t)) : Option (LocalPass w t) := do
  let n := 2^height
  let half := n/2
  if b == 0 || xs.length != half || enlarged ≥ n || enlarged % b != 0 then none else
    let d := digit (w := w) (t := t) shift bits
    let s := sortingCall d (pad 0 n xs)
    let ordered := s.output.take half
    let slots := insertSlots bits b enlarged d ordered
    if slots.length != enlarged then none else
      let allSlots := pad none n slots
      let dest ← (List.range half).mapM (destination allSlots)
      let gaps := (allSlots.zipIdx.filter (fun (x,_) => x.isNone)).map Prod.snd
      let out := allSlots.map (fun i => i.bind (fun j => ordered[j]?) |>.getD 0)
      let rev : Call (2+3*w+t) := ⟨out, pad 0 n ordered, dest ++ gaps⟩
      if s.check height && rev.check height then some ⟨s,rev,out.take enlarged⟩ else none

def chunks {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  (List.range ((xs.length+n-1)/n)).map (fun i => (xs.drop (i*n)).take n)

def packWord {w : Nat} (b : Nat) (xs : List (BitVec w)) : BitVec (b*w) :=
  BitVec.ofNat (b*w) ((xs.zipIdx.map fun (x,i) => x.toNat * 2^(i*w)).sum)

structure RadixPass (w t : Nat) where
  locals : List (LocalPass w t)
  inputPacks : List (List (Access w t))
  outputPacks : List (List (Access w t))
  packTags : List Nat

/-- The abstract stable pack-sort reference operation is NOT the graph
    implementation of Lemma A.10 when the pack list exceeds 2^height. -/
def pass {w t : Nat} (height shift bits b enlarged : Nat) (xs : List (Access w t)) :
    Option (RadixPass w t) := do
  let half := 2^height/2
  if half == 0 || b == 0 then none else
    let blocks := chunks half (pad 0 (roundPack half xs.length) xs)
    let locals ← blocks.mapM (localPass height shift bits b enlarged)
    let packs := locals.flatMap (fun p => chunks b p.enlarged)
    let f := fun ys : List (Access w t) =>
      (ys.find? live).map (digit shift bits) |>.getD (2^bits)
    let order := stableOrder f packs
    some ⟨locals,packs,order.map Prod.fst,order.map Prod.snd⟩

def RadixPass.output {w t : Nat} (p : RadixPass w t) := p.outputPacks.flatten

def RadixPass.packCall {w t : Nat} (b : Nat) (p : RadixPass w t) :
    Call (b*(2+3*w+t)) :=
  ⟨p.inputPacks.map (packWord b), p.outputPacks.map (packWord b), p.packTags⟩

def radix {w t : Nat} (height bits b enlarged : Nat) (xs : List (Access w t)) :
    Option (List (RadixPass w t) × List (Access w t)) :=
  if bits == 0 then none else
  (List.range ((w+t+bits-1)/bits)).foldlM (fun (ps,ys) i => do
    let p ← pass height (i*bits) bits b enlarged ys
    pure (ps++[p],p.output)) ([],xs)

/-- Local delayed call settings bind both actual word sides and the tag bits. -/
def delayedSocket {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (C : Block m g w N a b g₁ w₁ g₂ w₂) (i : Fin b) (p : TagPins g₂ w₂) :
    Port C := .inr (.inr (i,p))

def delayedCheck (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) (calls : Fin b → Call w₂) : Prop :=
  ∀ i p, (calls i).check g₂ = true ∧
    portValue C x setting internal (delayedSocket C i p) = (calls i).pin p

/-- Concrete ordinary Boolean tables, exact nonzero weight +1 (code 1).
    The output of each binary operation is the last of its three sockets. -/
inductive GateKind | assert0 | assert1 | copy | neg | and | or | xor
  deriving DecidableEq
def GateKind.arity : GateKind → Fin 4
  | .assert0 | .assert1 => 1
  | .copy | .neg => 2
  | .and | .or | .xor => 3

def GateKind.table : (k : GateKind) → BitsOf k.arity.val → Fin 3
  | .assert0, v => if !v ⟨0, by decide⟩ then 1 else 0
  | .assert1, v => if v ⟨0, by decide⟩ then 1 else 0
  | .copy, v => if v ⟨0, by decide⟩ == v ⟨1, by decide⟩ then 1 else 0
  | .neg, v => if (!v ⟨0, by decide⟩) == v ⟨1, by decide⟩ then 1 else 0
  | .and, v => if (v ⟨0, by decide⟩ && v ⟨1, by decide⟩) == v ⟨2, by decide⟩ then 1 else 0
  | .or, v => if (v ⟨0, by decide⟩ || v ⟨1, by decide⟩) == v ⟨2, by decide⟩ then 1 else 0
  | .xor, v => if (v ⟨0, by decide⟩ != v ⟨1, by decide⟩) == v ⟨2, by decide⟩ then 1 else 0

abbrev WireRef (m g w N config wires : Nat) :=
  CellPin m g w N ⊕ ((Bool ⊕ Fin config) ⊕ (Fin wires × Bool))

/-- Literal constructor of the registered Block. Dependencies, fanout and
    endpoint incidence discipline are not silently supplied by it. -/
def makeBlock {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (gates wires config : Nat) (kind : Fin gates → GateKind)
    (bind : Socket gates (fun i => (kind i).arity) a b g₁ w₁ g₂ w₂ →
      WireRef m g w N config wires) : Block m g w N a b g₁ w₁ g₂ w₂ :=
  ⟨gates, fun i => (kind i).arity, wires, config, bind, fun i => (kind i).table⟩

def ordinaryCheck (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) : Prop :=
  ∀ i, C.2.2.2.2.2 i (fun j => portValue C x setting internal (.inl (⟨i,j⟩))) ≠ 0

def nonSortingGateCount (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (sortGate : Fin C.1 → Bool) : Nat :=
  (Finset.univ.filter fun i => sortGate i = false).card

theorem exactFlagCount (C : Block m g w N a b g₁ w₁ g₂ w₂) x setting internal
    ts payload src dst (h : childCheck C x setting internal ts payload src dst) :
    countEnabled C x setting internal =
      (Finset.univ.filter fun i : Fin a => enabled (ts i) = true).card :=
  countEnabled_eq C x setting internal ts payload src dst h


/-- Preserve record and original position in the delayed call's word width.
    Reject overflow instead of truncating a position. -/
def positionedCall {width : Nat} (height : Nat) (c : Call width) :
    Option (Call (width+height)) :=
  if c.check height then
    let join := fun (x : BitVec width) (i : Nat) =>
      BitVec.ofNat (width+height) (x.toNat+i*2^width)
    some ⟨c.input.zipIdx.map (fun (x,i) => join x i),
      (c.output.zip c.tags).map (fun (x,i) => join x i), c.tags⟩
  else none

/-- A width extension for the actual common delayed call word interface:
    reject a narrow payload instead of discarding bits. -/
def widenCall {u : Nat} (v : Nat) (c : Call u) : Option (Call v) :=
  if u ≤ v then
    some ⟨c.input.map (fun x => BitVec.ofNat v x.toNat),
      c.output.map (fun x => BitVec.ofNat v x.toNat),c.tags⟩
  else none

/-- One native height-l pack-sort call, only when the whole list fits.
    The paper's lifted pack sorter for longer lists is still absent. -/
def padCall {u : Nat} (height : Nat) (c : Call u) : Option (Call u) :=
  let n := 2^height
  if c.input.length ≤ n && c.output.length == c.input.length &&
      c.tags.length == c.input.length then
    let z : Call u := ⟨pad 0 n c.input,pad 0 n c.output,
      c.tags ++ (List.range (n-c.input.length)).map (·+c.input.length)⟩
    if z.check height then some z else none
  else none

def nativeCalls {w t : Nat} (height width b : Nat) (p : RadixPass w t) :
    Option (List (Call width)) := do
  let localCalls ← p.locals.flatMapM fun l => do
    let s ← positionedCall height l.sortCall
    let s ← widenCall width s
    let r ← widenCall width l.reversedCall
    pure [s,r]
  let pc ← padCall height (p.packCall b)
  let pc ← positionedCall height pc
  let pc ← widenCall width pc
  pure (localCalls++[pc])

def traceRadixCheck {w t : Nat} (height bits b enlarged init : Nat)
    (xs : List (Access w t)) : Bool :=
  chronologicalCheck init xs && match radix height bits b enlarged xs with
  | none => false
  | some (_,ys) => scan none ys

/-- Combined mathematical finite reference checker and direct actual delayed
    pins for the restricted native-call-size case. No invented supplier list. -/
def generatedDelayedCheck
    {C : Block m g w N a b g₁ w₁ g₂ w₂} {p t init cap slots state : Nat}
    (L : TraceLayout C init cap (2+3*p+t) (4+p+2*state+slots*(2+3*p+t)))
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) (bits packSize enlarged : Nat) : Prop :=
  let records := tiles L internal
  chronologicalCheck init records = true ∧
  match radix g₂ bits packSize enlarged records with
  | none => False
  | some (passes,ys) =>
    scan none ys = true ∧
    match passes.flatMapM (nativeCalls g₂ w₂ packSize) with
    | none => False
    | some calls =>
      calls.length = b ∧
      ∀ i : Fin b, ∀ q, ∃ c, calls[i.val]? = some c ∧
        c.check g₂ = true ∧
        portValue C x setting internal (delayedSocket C i q) = c.pin q

/-- The ripple increment equations are ordinary Boolean gates on the
    same Block ports. The per-bit xor and and gates need distinct copies of
    the shared inputs, supplied by the genuine fanout/graph compiler. -/
structure Increment (n : Nat) where
  before : Fin n → Bool
  after : Fin n → Bool
  carry : Fin (n+1) → Bool

def increment (n : Nat) (bits : Fin n → Bool) (flag : Bool) : Increment n :=
  let carry := fun i : Fin (n+1) =>
    flag && (List.range i.val).all (fun j => (List.ofFn bits)[j]?.getD false)
  ⟨bits, fun j => bits j != carry ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, carry⟩

def sumFlags (width : Nat) (flags : List Bool) : BitVec width :=
  flags.foldl (fun s f => pack (increment width (fun j => s.getLsbD j.val) f).after) 0

/-- Gate witness binding: one exact truth table and its inputs/outputs,
    expressed using actual sockets and actual wire assignment of C. -/
def gateImplements (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (i : Fin C.1) (k : GateKind)
    (h : (C.2.1 i).val = k.arity.val) : Prop :=
  ∀ α : BitsOf (C.2.1 i).val,
    C.2.2.2.2.2 i α = k.table (fun j => α (Fin.cast h.symm j))

def matchesIncrement (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) {n : Nat}
    (v : Increment n) (xorG andG : Fin n → Fin C.1) : Prop :=
  ∀ i, ∃ (hx : (C.2.1 (xorG i)).val = GateKind.xor.arity.val)
      (ha : (C.2.1 (andG i)).val = GateKind.and.arity.val),
    gateImplements C (xorG i) .xor hx ∧ gateImplements C (andG i) .and ha ∧
    (∀ j : Fin 3,
      portValue C x setting internal (.inl ⟨xorG i, Fin.cast hx.symm j⟩) =
        (if j.val = 0 then v.before i else
          if j.val = 1 then v.carry ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ else v.after i)) ∧
    (∀ j : Fin 3,
      portValue C x setting internal (.inl ⟨andG i, Fin.cast ha.symm j⟩) =
        (if j.val = 0 then v.before i else
          if j.val = 1 then v.carry ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ else v.carry i.succ))

def flagTotalCheck (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) (width expected : Nat) : Bool :=
  a < 2^width && (sumFlags width (List.ofFn (fun i : Fin a =>
    firstBit C x setting internal i (.inr ())))).toNat == expected

example : (sumFlags 4 [true,false,true,true,false]).toNat = 3 := by decide
example : (sumFlags 3 [true,true,true,true,true,true,true]).toNat = 7 := by decide
example : GateKind.and.table (fun i => i.val != 1) = 0 := by decide
example : GateKind.xor.table (fun i => i.val != 1) = 1 := by decide

/-- Bit-field construction for native finite regressions. -/
def record {w t : Nat} (write : Bool) (a : BitVec w) (ts : BitVec t)
    (o n : BitVec w) : Access w t :=
  BitVec.ofNat (2+3*w+t)
    (1 + (if write then 2 else 0) + a.toNat*2^2 + ts.toNat*2^(2+w) +
      o.toNat*2^(2+w+t) + n.toNat*2^(2+2*w+t))

def r0 : Access 2 3 := record true 1 0 0 2
def r1 : Access 2 3 := record true 0 1 0 1
def r2 : Access 2 3 := record false 1 2 2 2
def r3 : Access 2 3 := record false 0 3 1 1

example : chronologicalCheck 2 [r0,r1,r2,r3] = true := by decide
example : traceRadixCheck 3 2 1 6 2 [r0,r1,r2,r3] = true := by decide
example : scan none [r1,r3,0,r0,r2] = true := by decide
example : scan none [r1,r3,0,r0,record false 1 2 0 0] = false := by decide
example : chronologicalCheck 2 [r0,r1,2,r3] = false := by decide
example : (sortingCall (digit (w:=2) (t:=3) 3 1) [r0,r1,r2,r3]).tags =
  [1,3,0,2] := by decide
example : (sortingCall (digit (w:=2) (t:=3) 3 1) [r0,r1,r2,r3]).check 2 = true := by decide
example : (Call.check 2 (⟨[r0,r1,r2,r3],[r1,r3,r0,r0],[1,3,0,0]⟩ : Call 11)) =
  false := by decide
example : ((localPass 3 3 1 2 6 [r0,r1,r2,0]).map
    (fun p => p.reversedCall.tags)) = some [0,2,3,4,1,5,6,7] := by decide
example : ((pass 3 3 1 2 6 [r0,r1,r2,0,r3,0,0,0]).map
    (fun p => p.output.filter live)) = some [r1,r3,r0,r2] := by decide
example : ((radix 3 2 1 6 [r0,r1,r2,r3]).map
    (fun p => p.2.filter live)) = some [r1,r3,r0,r2] := by decide

#print axioms generatedDelayedCheck
#print axioms traceRadixCheck
#print axioms nativeCalls
#print axioms flagTotalCheck
#print axioms matchesIncrement
#print axioms sumFlags
#print axioms chronologicalCheck
#print axioms scan
#print axioms tiles
#print axioms sortingCall
#print axioms localPass
#print axioms pass
#print axioms radix
#print axioms positionedCall
#print axioms delayedCheck
#print axioms makeBlock
#print axioms ordinaryCheck
#print axioms exactFlagCount
#print axioms nonSortingGateCount
end EnePaper.DelayedRadixVerifier
