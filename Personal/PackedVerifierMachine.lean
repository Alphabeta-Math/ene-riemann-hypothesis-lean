import Personal.PackedSourceInterface
import Personal.PackedKeyDictionaryDefinitions
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise

/- Antoine-Auguste Le Blanc, CC BY 4.0, paper.tex §A.6 Packing the small computations.
Local executable definitions, not the theorem. Opcode semantics copied/refactored
from PackedSourceInterface.run. OpenAI inspiration consulted after initial local definition draft: openai/math
revision 25d68c071b4859f800ddbe07a3d51f37830104d2, lean/LICENSE Apache-2.0.
NumberTheory/Transcendence/Tensor/Diagonal/HostNetwork.lean
(blob 0f3f9bb2892c2b6c315e80955c352dbe0d3182b9), xorBit_bit, partnerIndex,
xorBit_slot: the partner-bit identity below adapts its one-bit proof to Nat
indices; distributed partner separation guides the packet-layer proof.
Shared/Batcher.lean (f12c54d506638d08fd0a8478ed207bc8a6f88ff2), partner_split,
partner_local, partner_cross: adapted these three routing identities to this
module's Layer representation, independently checked using pinned Mathlib.
Computability/VPVNP/RAMSortNetwork.lean (6f44f3dc061705956186b1fc4dd8b9b931bc8651)
and RAMSortPulse.lean (1e086f4df7cc3c95a4bebf4892b6fc7ef92bbe72) consulted for
recursive sort and cyclic pulse strategy. Their exact correctness not assumed.
SpectralBooks/BitonicNetwork.lean (e3addc97d0429a6af88196ef206815723a83870c)
mergeNet/sortNet/depth and BitonicMerge.lean (68eb37ef886da7214ee22be5e9eee15fc7c4bb4d)
mergeNet_lower_cut/mergeNet_monotone: strategy for future recursive layer
correctness. No outside module is imported or assumed; no sorting proof
transferred. Original author reported inspecting ThreeFlat/Diagonal/TraceAdjacent.lean
and TraceMass.lean for local-pair/fixed-padding and signed-count strategies;
these two reference paths were not independently located, and no code or
proof from them was imported or adapted. See retained provenance note. -/
namespace PackedVerifierMachine
open PackedSourceInterface
set_option autoImplicit false

-- Bank zero is RAM; bank one is immutable paid input. Addresses are separate.
structure Access where
  bank : Nat
  addr : Nat
  old : Nat
  new : Nat
  deriving DecidableEq, Repr, Inhabited

structure Control where
  stage : Nat -- 0 fetch, 1 first operand, 2 second operand, 3 operation,
              -- 4 indirect read, 5 query bits, 6 answer/write, 7 padding
  pc : Nat
  work : Nat
  cursor : Nat
  op : Nat
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  i : Nat
  z : Nat
  deriving DecidableEq, Repr, Inhabited

structure Row where
  ctl : Control
  access : Option Access
  guess : Nat
  status : Nat -- 0 no halt, 1 reject, 2 positive, 3 negative
  deriving DecidableEq, Repr, Inhabited

structure Config where
  w : Nat
  cap : Nat
  keyLimit : Nat
  inputCost : Nat
  code : Code
  -- Each input cell's width, in consecutive input order (header words, then bits).
  inputWidths : List (List Nat)

def word (c : Config) (n : Nat) : Nat := n % (2^c.w)
def inputAddr (c : Config) (j k : Nat) : Nat :=
  ((c.inputWidths.take j).map List.length).sum + k
def inputWidth (c : Config) (j k : Nat) : Option Nat :=
  (c.inputWidths[j]?.getD [])[k]?
def initial (c : Config) : Control := { (default : Control) with work := c.inputCost }
def padRow : Row := { (default : Row) with ctl := { (default : Control) with stage := 7 } }
def RAMread (a : Nat) (r : Row) : Bool :=
  r.access == some ⟨0,a,r.access.map Access.old |>.getD 0,r.access.map Access.old |>.getD 0⟩
def readVal (r : Row) : Nat := (r.access.map Access.old).getD 0
def write (bank a v : Nat) (r : Row) : Bool :=
  r.access == some ⟨bank,a,readVal r,v⟩
def silent (r : Row) : Bool := r.access.isNone
def noExtras (r : Row) : Bool := r.guess == 0 && r.status == 0
def nextFetch (s : Control) (pc cost : Nat) : Control :=
  { (default : Control) with pc := pc, work := s.work+cost, cursor := s.cursor }
def dest (s : Control) (z : Nat) : Control := {s with stage := 6, z := z}

def alu (c : Config) (s : Control) : Nat :=
  let x := BitVec.ofNat c.w s.x
  let y := BitVec.ofNat c.w s.y
  match s.op with
  | 3 => word c s.b
  | 4 => s.x
  | 5 => (x+y).toNat
  | 6 => (x-y).toNat
  | 7 => (x &&& y).toNat
  | 8 => (x ||| y).toNat
  | 9 => (x ^^^ y).toNat
  | 10 => (~~~x).toNat
  | 11 => (x <<< s.y).toNat
  | 12 => (x >>> s.y).toNat
  | 13 => if s.x < s.y then word c 1 else 0
  | 14 => if s.x == s.y then word c 1 else 0
  | _ => (BitVec.sshiftRight x s.y).toNat

-- Validate each micro-transition; a query marker's complete key is checked
-- separately across the same/next packet. Every row has at most one access.
def transition (c : Config) (r : Row) (n : Control) : Bool :=
  let s := r.ctl
  match s.stage with
  | 0 =>
    if s.work >= c.cap then false
    else match c.code[s.pc]? with
      | none => false
      | some (op,a,b,d) => silent r && noExtras r &&
          n == {s with stage := 1, op := op.val, a := a, b := b, c := d}
  | 1 => RAMread (word c s.b) r && noExtras r &&
      n == {s with stage := 2, x := readVal r}
  | 2 => RAMread (word c s.c) r && noExtras r &&
      n == {s with stage := 3, y := readVal r}
  | 3 =>
    if s.op < 3 then silent r && r.guess == 0 && r.status == s.op+1 &&
      n == padRow.ctl
    else if s.op == 15 then silent r && noExtras r && n == {s with stage := 4}
    else if s.op == 16 then write 0 s.x s.y r && noExtras r &&
      n == nextFetch s (s.pc+1) 1
    else if s.op == 17 then
      if (inputWidth c s.x s.y).isSome then
        r.access == some ⟨1,inputAddr c s.x s.y,readVal r,readVal r⟩ &&
        noExtras r && n == dest s (word c (readVal r))
      else silent r && noExtras r && n == dest s 0
    else if s.op == 18 then silent r && noExtras r && n == nextFetch s (s.pc+1) 1
    else if s.op == 19 then silent r && noExtras r &&
      n == nextFetch s (if s.x == 0 then s.a else s.pc+1) 1
    else if s.op == 20 then silent r && r.guess < 2^c.w && r.status == 0 &&
      n == {dest s r.guess with cursor := s.cursor+c.w}
    else if s.op == 21 then silent r && noExtras r && s.y <= c.keyLimit &&
      s.work + max 1 s.y <= c.cap &&
      n == {s with stage := if s.y == 0 then 6 else 5, i := 0, z := 0}
    else if s.op == 22 then silent r && noExtras r &&
      n == dest s (word c ((c.inputWidths[s.x]?.getD []).length))
    else if s.op == 23 then silent r && noExtras r && n == nextFetch s s.a 1
    else silent r && noExtras r && n == dest s (alu c s)
  | 4 => RAMread s.x r && noExtras r && n == dest s (readVal r)
  | 5 => s.op == 21 && s.i < s.y && RAMread (word c (s.x+s.i)) r &&
      noExtras r && n == {s with i := s.i+1, stage := if s.i+1 == s.y then 6 else 5}
  | 6 =>
    let cost := if s.op == 21 then max 1 s.y else 1
    (s.op != 21 || s.i == s.y) && s.work+cost <= c.cap &&
    noExtras r && (if s.op == 21 then (r.access.map Access.new).getD 3 < 3
      && write 0 (word c s.a) ((r.access.map Access.new).getD 3) r
      else write 0 (word c s.a) s.z r) &&
    n == nextFetch s (s.pc+1) cost
  | 7 => r == padRow && n == padRow.ctl
  | _ => false

-- Ordered single-bit input initialization, with partial word writes
-- and no free copy of input data in RAM. Cells exist in bank one only.
def layout (c : Config) : List (Nat × Nat) :=
  (c.inputWidths.flatten.zipIdx).flatMap fun (width,a) =>
    (List.range width).map fun k => (a,k)

def initCheck (ak : Nat × Nat) (bit : Bool) (r : Row) : Bool :=
  r.ctl == default && noExtras r &&
  write 1 ak.1 (readVal r + if bit then 2^ak.2 else 0) r &&
  readVal r < 2^ak.2

-- Exact widths for an encoding: one presence bit and all fields r bits.
-- Bound every field before using this encoding as a truth table key.
def fields (r : Row) : List Nat :=
  let s := r.ctl; let a := r.access.getD default
  [s.stage,s.pc,s.work,s.cursor,s.op,s.a,s.b,s.c,s.x,s.y,s.i,s.z,
    a.bank,a.addr,a.old,a.new,r.guess,r.status]
def rowWidth (r : Nat) : Nat := 1+18*r
def rowFits (c : Config) (width : Nat) (r : Row) : Bool :=
  (fields r).all (· < 2^width) &&
  [r.ctl.x,r.ctl.y,r.ctl.z,r.guess].all (· < 2^c.w) &&
  match r.access with
  | none => true
  | some a => a.bank <= 1 && a.old < 2^c.w && a.new < 2^c.w
def encodeRow (width : Nat) (r : Row) : List Bool :=
  r.access.isSome :: (fields r).flatMap (fun a =>
    List.ofFn fun i : Fin width => a.testBit i.val)

-- Query payload may cross the packet boundary. Never accept a short payload
-- or wrong answer, even when local execution transitions alone would permit one.
def queryOK (dict : Dictionary) (suffix : List Row) : Bool :=
  match suffix with
  | [] => true
  | marker :: tail =>
    if marker.ctl.stage == 3 && marker.ctl.op == 21 then
      let len := marker.ctl.y
      let bits := (tail.take len).map fun r => readVal r != 0
      match tail[len]? with
      | none => false
      | some answer =>
        bits.length == len && (tail.take len).all (fun r => r.ctl.stage == 5) &&
        answer.ctl.stage == 6 &&
        (answer.access.map Access.new).getD 3 == (dict bits).val
    else true

-- Consecutive initialization and ordinary execution rows, no reinitialization.
def neighborOK (c : Config) (dict : Dictionary) (paid : List Bool)
    (width t packetNo : Nat) (first second : List Row) : Bool :=
  let rows := first ++ second
  let init := layout c
  first.length == t && second.length == t &&
  (List.range t).all fun i =>
    let j := packetNo*t+i
    match rows[i]?, rows[i+1]? with
    | some r, some nxt => rowFits c width r &&
      if j < init.length then
        match init[j]?,paid[j]? with
        | some k,some b => initCheck k b r &&
           (if j+1 == init.length then nxt.ctl == initial c else nxt.ctl == default)
        | _,_ => false
      else (j != init.length || r.ctl == initial c) &&
        transition c r nxt.ctl && queryOK dict (rows.drop i)
    | _,_ => false

def packetSign (rs : List Row) : Int :=
  rs.foldl (fun acc r => acc * (if r.status == 0 then 1 else sign (r.status-1))) 1

-- Each real access carries its original chronological serial. Nonaccess
-- rows and final padding have separate unique serials, sorting after accesses.
structure Entry where
  dummy : Bool
  bank : Nat
  addr : Nat
  time : Nat
  old : Nat
  new : Nat
  deriving DecidableEq, Repr, Inhabited
def entry (r : Row) (time : Nat) : Entry :=
  match r.access with
  | none => ⟨true,0,0,time,0,0⟩
  | some a => ⟨false,a.bank,a.addr,time,a.old,a.new⟩
def entryKey (e : Entry) : Nat × Nat × Nat × Nat :=
  (if e.dummy then 1 else 0,e.bank,e.addr,e.time)
def entryLE (a b : Entry) : Bool := if a.dummy != b.dummy then !a.dummy else
  if a.bank != b.bank then a.bank < b.bank else
  if a.addr != b.addr then a.addr < b.addr else a.time <= b.time

-- Batcher bitonic network: all pairs in a layer differ by distance 2^bit.
structure Layer where
  outer : Nat
  bit : Nat
  deriving DecidableEq, Repr
def layers (logN : Nat) : List Layer :=
  (List.range logN).flatMap fun k =>
    (List.range (k+1)).reverse.map fun j => ⟨k+1,j⟩
def partner (l : Layer) (i : Nat) : Nat := i ^^^ (2^l.bit)
-- Adapted elementary identity from HostNetwork.xorBit_bit, using only Mathlib.
theorem partner_bit (l : Layer) (i j : Nat) :
    (partner l i).testBit j = (i.testBit j ^^ decide (l.bit = j)) := by
  simp [partner, Nat.testBit_two_pow]

-- Adapted from OpenAI Shared/Batcher.lean routing proof, Apache-2.0.
private theorem partner_split (l : Layer) (site h off : Nat) (ho : off < 2^h) :
    partner l (site * 2^h + off) =
      (site ^^^ 2^l.bit / 2^h) * 2^h + (off ^^^ 2^l.bit % 2^h) := by
  have hdiv : (site * 2^h + off) / 2^h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner l (site * 2^h + off)) (2^h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

theorem partner_local (l : Layer) (site h off : Nat) (ho : off < 2^h) (hj : l.bit < h) :
    partner l (site * 2^h + off) = site * 2^h + partner l off := by
  have hstride : 2^l.bit < 2^h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split l site h off ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

theorem partner_cross (l : Layer) (site h off : Nat) (ho : off < 2^h) (hj : h <= l.bit) :
    partner l (site * 2^h + off) = (site ^^^ 2^(l.bit-h)) * 2^h + off := by
  have hm : (2^l.bit : Nat) % 2^h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split l site h off ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : Nat)), hm]

def increasing (l : Layer) (i : Nat) : Bool :=
  !(i.testBit l.outer)
def wantsMin (l : Layer) (i : Nat) : Bool :=
  increasing l i != i.testBit l.bit
def applyLayer (l : Layer) (es : List Entry) : List Entry :=
  (List.range es.length).map fun i =>
    let a := es[i]?.getD default
    let b := es[partner l i]?.getD default
    if entryLE a b == wantsMin l i then a else b
def bitonicSort (logN : Nat) (es : List Entry) : List Entry :=
  (layers logN).foldl (fun acc l => applyLayer l acc) es

def consistent (previous : Option Entry) (e : Entry) : Bool :=
  if e.dummy then true else
    match previous with
    | none => e.old == 0
    | some p =>
      !p.dummy && entryLE p e &&
      if p.bank == e.bank && p.addr == e.addr then p.time < e.time && p.new == e.old
      else e.old == 0
def sortedOK (es : List Entry) : Bool :=
  (es.zip (none :: es.map some)).all fun (e,p) => consistent p e

def memoryCheck (logN : Nat) (rs : List Row) : Bool :=
  rs.length <= 2^logN &&
  let es := (List.range (2^logN)).map fun i => entry (rs[i]?.getD padRow) i
  sortedOK (bitonicSort logN es)

def configOK (c : Config) : Bool :=
  c.w >= 2 && c.inputCost < c.cap && c.code.length < 2^c.w &&
  c.code.all (fun (op,a,b,d) => [op.val,a,b,d].all (· < 2^c.w))

def packetCheck (c : Config) (dict : Dictionary) (paid : List Bool)
    (width t logN : Nat) (packets : List (List Row)) : Bool :=
  let rows := packets.flatten
  configOK c && t > 0 && t == 2^(Nat.log2 t) && t <= 2^logN && 2^logN <= 2^width &&
  c.keyLimit+2 <= t && paid.length == c.inputCost &&
  paid.length == (layout c).length && (c.inputWidths.flatten).all (· <= c.w) &&
  (List.range packets.length).all (fun i =>
    neighborOK c dict paid width t i
      (packets[i]?.getD []) (packets[i+1]?.getD (List.replicate t padRow))) &&
  (rows.filter fun r => r.status != 0).length == 1 &&
  memoryCheck logN rows

def verifierWeight (c : Config) (dict : Dictionary) (paid : List Bool)
    (width t logN : Nat) (packets : List (List Row)) : Int :=
  if packetCheck c dict paid width t logN packets then packetSign packets.flatten else 0

-- Exact finite truth table, not a predicate supplied as a verifier.
-- The source bank can include any deterministic finite-width evaluator.
def table {k ans : Nat} (eval : BitVec k → BitVec ans) : List (BitVec ans) :=
  List.ofFn fun i : Fin (2^k) => eval (BitVec.ofNat k i.val)
def tableLookup {k ans : Nat} (eval : BitVec k → BitVec ans) (key : BitVec k) : BitVec ans :=
  (table eval)[key.toNat]?.getD 0
def tableBits (k ans : Nat) : Nat := 2^k*ans

theorem table_length {k ans : Nat} (f : BitVec k → BitVec ans) :
    (table f).length = 2^k := by simp [table]
def bankBits (widths : List (Nat × Nat)) : Nat :=
  (widths.map fun (k,a) => tableBits k a).sum
-- Count one neighbor-table call per chronological packet, one layer-table
-- call per padded packet per layer, one adjacency table per sorted packet.
-- Calls only; exact large-word program instruction schedule not yet supplied.
def tableCalls (packetCount t logN : Nat) : Nat :=
  let paddedPackets := (2^logN + t-1)/t
  packetCount + paddedPackets * ((layers logN).length + 1)

theorem marker_empty (d : Dictionary) (s : Control) (r : Row)
    (h : s.stage = 3) (o : s.op = 21) (y : s.y = 0) :
    queryOK d [{(default : Row) with ctl := s},r] =
      (r.ctl.stage == 6 && (r.access.map Access.new).getD 3 == (d []).val) := by
  simp [queryOK,h,o,y]

def exampleCode : Code := [(3,1,7,0),(1,0,0,0)]
def cfg : Config := ⟨5,9,2,0,exampleCode,[]⟩
def s0 : Control := initial cfg
def s1 : Control := {s0 with stage := 1,op := 3,a := 1,b := 7}
def s2 : Control := {s1 with stage := 2}
def s3 : Control := {s2 with stage := 3}
def s4 : Control := dest s3 7
def s5 : Control := nextFetch s4 1 1
def s6 : Control := {s5 with stage := 1,op := 1}
def s7 : Control := {s6 with stage := 2}
def s8 : Control := {s7 with stage := 3}
def trace : List Row :=
  [⟨s0,none,0,0⟩,⟨s1,some ⟨0,7,0,0⟩,0,0⟩,⟨s2,some ⟨0,0,0,0⟩,0,0⟩,
   ⟨s3,none,0,0⟩,⟨s4,some ⟨0,1,0,7⟩,0,0⟩,⟨s5,none,0,0⟩,
   ⟨s6,some ⟨0,0,0,0⟩,0,0⟩,⟨s7,some ⟨0,0,0,0⟩,0,0⟩,⟨s8,none,0,2⟩]
def d : Dictionary := fun _ => 1
def packets : List (List Row) :=
  [trace.take 4,(trace.drop 4).take 4,trace.drop 8 ++ List.replicate 3 padRow]
theorem regression_trace : verifierWeight cfg d [] 6 4 4 packets = 1 := by decide +kernel
theorem regression_memory : memoryCheck 2 [⟨default,some ⟨0,1,0,3⟩,0,0⟩,
    ⟨default,some ⟨0,1,2,2⟩,0,0⟩] = false := by decide +kernel
theorem regression_sort : (bitonicSort 2 ([3,1,0,2].map fun n => ⟨false,0,n,0,0,0⟩)).map Entry.addr
    = [0,1,2,3] := by decide +kernel
theorem regression_init : initCheck (2,1) true ⟨default,some ⟨1,2,1,3⟩,0,0⟩ = true := by decide +kernel
theorem regression_query : queryOK d [⟨{(default : Control) with stage := 3,op := 21,y := 1},none,0,0⟩,
    ⟨{(default : Control) with stage := 5},some ⟨0,0,1,1⟩,0,0⟩,
    ⟨{(default : Control) with stage := 6},some ⟨0,1,0,1⟩,0,0⟩] = true := by decide +kernel


-- Concrete evaluator keys for neighboring packets and their paid-input
-- slice: packet index (width bits), two adjacent encoded packets, t input bits.
-- Code and layout are evaluator parameters, not guessed record data.
def decodeNat (bs : List Bool) : Nat :=
  bs.foldr (fun bit n => 2*n + if bit then 1 else 0) 0
def decodeRow (w : Nat) (bs : List Bool) : Row :=
  let f := fun i => decodeNat ((bs.drop (1+i*w)).take w)
  ⟨⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11⟩,
    if bs.head?.getD false then some ⟨f 12,f 13,f 14,f 15⟩ else none,f 16,f 17⟩
def decodePacket (w t : Nat) (bs : List Bool) : List Row :=
  (List.range t).map fun i => decodeRow w ((bs.drop (i*rowWidth w)).take (rowWidth w))
def keyBits {n : Nat} (key : BitVec n) : List Bool :=
  List.ofFn (fun i : Fin n => key.toNat.testBit i.val)
def neighborKeyWidth (w t : Nat) : Nat := w+2*t*rowWidth w+t
def neighborEval (c : Config) (dict : Dictionary) (w t : Nat)
    (key : BitVec (neighborKeyWidth w t)) : BitVec 3 :=
  let bs := keyBits key
  let p := decodeNat (bs.take w)
  let first := decodePacket w t (bs.drop w)
  let second := decodePacket w t (bs.drop (w+t*rowWidth w))
  let localPaid := (bs.drop (w+2*t*rowWidth w)).take t
  let paid := List.replicate (p*t) false ++ localPaid
  if (first ++ second).flatMap (encodeRow w) ==
      ((bs.drop w).take (2*t*rowWidth w)) &&
      neighborOK c dict paid w t p first second then
    BitVec.ofNat 3 (if packetSign first == 1 then 1 else if packetSign first == -1 then 2 else 3)
  else 0

def entryWidth (w : Nat) : Nat := 1+5*w
def encodeEntry (w : Nat) (e : Entry) : List Bool :=
  e.dummy :: ([e.bank,e.addr,e.time,e.old,e.new].flatMap fun n =>
    List.ofFn fun i : Fin w => n.testBit i.val)
def decodeEntry (w : Nat) (bs : List Bool) : Entry :=
  let f := fun i => decodeNat ((bs.drop (1+i*w)).take w)
  ⟨bs.head?.getD false,f 0,f 1,f 2,f 3,f 4⟩
def decodeEntries (w t : Nat) (bs : List Bool) : List Entry :=
  (List.range t).map fun i => decodeEntry w ((bs.drop (i*entryWidth w)).take (entryWidth w))
def layerKeyWidth (w t : Nat) : Nat := w+2*t*entryWidth w
def layerEval (w t : Nat) (l : Layer) (key : BitVec (layerKeyWidth w t)) :
    BitVec (t*entryWidth w) :=
  let bs := keyBits key
  let p := decodeNat (bs.take w)
  let a := decodeEntries w t (bs.drop w)
  let b := decodeEntries w t (bs.drop (w+t*entryWidth w))
  let answers := (List.range t).map fun j =>
    let i := p*t+j
    let q := partner l i
    let x := a[j]?.getD default
    let y := (if q/t == p then a else b)[q%t]?.getD default
    if entryLE x y == wantsMin l i then x else y
  BitVec.ofNat (t*entryWidth w) (decodeNat (answers.flatMap (encodeEntry w)))

def adjacencyEval (w t : Nat) (key : BitVec (1+(t+1)*entryWidth w)) : BitVec 1 :=
  let bs := keyBits key
  let es := decodeEntries w (t+1) (bs.drop 1)
  let prev := if bs.head?.getD false then es.head? else none
  let rest := es.drop 1
  if (rest.zip (prev :: rest.map some)).all (fun (e,p) => consistent p e) then 1 else 0

def neighborTable (c : Config) (dict : Dictionary) (w t : Nat) :=
  table (neighborEval c dict w t)
def layerTable (w t : Nat) (l : Layer) := table (layerEval w t l)
def adjacencyTable (w t : Nat) := table (adjacencyEval w t)

def verifierBankBits (w t logN : Nat) : Nat :=
  tableBits (neighborKeyWidth w t) 3 +
  (layers logN).length * tableBits (layerKeyWidth w t) (t*entryWidth w) +
  tableBits (1+(t+1)*entryWidth w) 1

theorem regression_rowCodec : decodeRow 5 (encodeRow 5 ⟨⟨3,2,4,0,21,2,0,0,0,1,0,0⟩,
    some ⟨0,4,3,3⟩,0,0⟩) =
  ⟨⟨3,2,4,0,21,2,0,0,0,1,0,0⟩,some ⟨0,4,3,3⟩,0,0⟩ := by decide +kernel

theorem regression_entryCodec : decodeEntry 5 (encodeEntry 5 ⟨false,1,2,3,4,5⟩) =
  ⟨false,1,2,3,4,5⟩ := by decide +kernel


def taskConfig {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short keyLimit : Nat) (x : Interval (U := U) b → Bits Q)
    (path : Paths p short) (task : Fin (tasksOf p)) : Config :=
  let (code,header,cap,_) := taskOf p task
  ⟨short,cap,keyLimit,taskInputBits p Q short task,code,
    List.replicate header.length short ::
      (arguments p short x path task).map (fun cells => List.replicate cells.length 1)⟩

def fixedPacketCount (c : Config) (t : Nat) : Nat :=
  (c.inputCost+6*c.cap+t-1)/t

def fixedPacketCheck (c : Config) (dict : Dictionary) (paid : List Bool)
    (width t logN : Nat) (packets : List (List Row)) : Bool :=
  packets.length == fixedPacketCount c t &&
    packetCheck c dict paid width t logN packets

-- Capacity of the full record, not just its packet or memory entry.
-- This check uses the input-independent configuration and sorting extent;
-- it does not assume that any trace is correct (or even exists).
def recordCapacity (c : Config) (w logN : Nat) : Bool :=
  c.w <= w && 24 < 2^w && -- stage, opcode, status, bank, and data words
  c.cap < 2^w && c.inputCost < 2^w && c.w*c.cap < 2^w &&
  c.code.length < 2^w && c.keyLimit < 2^w &&
  c.code.all (fun (op,a,b,d) => [op.val,a,b,d].all (· < 2^w)) &&
  c.inputWidths.length < 2^w &&
  c.inputWidths.all (fun ws => ws.length < 2^w && ws.all (· <= c.w)) &&
  c.inputWidths.flatten.length <= 2^w &&
  (layout c).length == c.inputCost &&
  2^logN <= 2^w -- all real/dummy sort-entry serials are strictly below 2^logN

def widthAdmissible (c : Config) (h w t logN : Nat) : Bool :=
  configOK c && recordCapacity c w logN &&
  c.keyLimit+2 <= t && t == 2^(Nat.log2 t) &&
  t*rowWidth w <= h/100 &&
  4*neighborKeyWidth w t < h &&
  4*layerKeyWidth w t < h &&
  4*(1+(t+1)*entryWidth w) < h &&
  t*entryWidth w <= h &&
  fixedPacketCount c t*t <= 2^logN

-- The registered plan contains raw header words; check them independently
-- rather than infer their representability from truncating paidInput.
def taskHeaderFits {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (task : Fin (tasksOf p)) : Bool :=
  ((taskOf p task).2.1).all (· < 2^short)

def expandedGuesses (c : Config) (rs : List Row) : List Bool :=
  (rs.filter fun r => r.ctl.stage == 3 && r.ctl.op == 20).flatMap fun r =>
    List.ofFn fun i : Fin c.w => r.guess.testBit i.val
def emittedWords (rs : List Row) : List Nat :=
  (rs.filter fun r => r.ctl.stage == 3 && r.ctl.op == 18).map fun r => r.ctl.x

/- Future run/packet correspondence obligation (NOT asserted or proved):
   For actual A.5 source-issued, compiler-bound tasks with checked header and
   layout, sufficient field and packet widths, and the prescribed dictionary,
   each nonzero halted run with canonical unused guess padding should
   correspond to a unique accepted fixed-length packet trace, with the same
   guess prefix, signed weight and ordered emitted words. Conversely every
   nonzero accepted packet trace should yield such a run. Rejecting runs and
   invalid padding should not contribute. This needs independent general
   proof of input reconstruction, field capacity along runs, local transition
   and query soundness/completeness, fixed-padding/guess uniqueness, and
   sorting permutation/order and memory consistency. The former standalone
   CorrespondenceObligation over arbitrary plans is deliberately removed:
   its old capacity premise was false and the remaining source restrictions
   and adequacy conditions must be proved, not guessed. Uniform common-bank,
   actual large-word schedule and resource estimates remain separate.
-/

-- Both independent reviewers' cases: the source opcode is legal at short
-- width, but the operands cannot be encoded in the claimed row width.
def reviewerWidthA : Config := ⟨10,2,0,0,[(3,1,100,0),(1,0,0,0)],[[]]⟩
def reviewerWidthB : Config := ⟨8,2,0,0,[(3,1,128,0),(1,0,0,0)],[]⟩
theorem regression_widthA :
    widthAdmissible reviewerWidthA 100000 6 2 4 = false := by decide +kernel
theorem regression_widthB :
    widthAdmissible reviewerWidthB 50000 4 2 4 = false := by decide +kernel
theorem regression_widthA_source :
    run 10 0 2 0 d reviewerWidthA.code [[]] (fun _ => false) = (1,[],0,true) := by decide +kernel
theorem regression_widthB_source :
    run 8 0 2 0 d reviewerWidthB.code [] (fun _ => false) = (1,[],0,true) := by decide +kernel

-- Even short = row and fitting time extent do not imply cursor capacity.
-- At w = 8, 6*cap = 192 fits a 256-record extent, but 8*cap = 256
-- is unencodable. The other packet-width inequalities hold here.
def cursorConfig : Config := ⟨8,32,0,0,[(1,0,0,0)],[]⟩
theorem regression_cursor :
    widthAdmissible cursorConfig 100000 8 2 8 = false := by decide +kernel
theorem regression_widthGood :
    widthAdmissible cfg 100000 6 4 6 = true := by decide +kernel

-- Empty/zero-width cells must still occupy distinct input addresses.
-- A capacity test counting only paid bits would miss this overflow.
def addressConfig : Config :=
  ⟨5,2,0,0,[(1,0,0,0)],List.replicate 2 (List.replicate 33 0)⟩
theorem regression_inputAddress :
    recordCapacity addressConfig 6 4 = false := by decide +kernel
theorem regression_inputWidth :
    recordCapacity {cfg with inputWidths := [[6]], inputCost := 6} 6 6 = false := by decide +kernel
theorem regression_inputCost :
    recordCapacity {cfg with inputWidths := [[1]]} 6 6 = false := by decide +kernel
theorem regression_serial :
    recordCapacity cfg 6 7 = false := by decide +kernel
theorem regression_keyLimit :
    recordCapacity {cfg with keyLimit := 64} 6 6 = false := by decide +kernel

theorem regression_queryBad : queryOK d [⟨{(default : Control) with stage := 3,op := 21,y := 1},none,0,0⟩,
    ⟨{(default : Control) with stage := 5},some ⟨0,0,1,1⟩,0,0⟩,
    ⟨{(default : Control) with stage := 6},some ⟨0,1,0,2⟩,0,0⟩] = false := by decide +kernel

theorem regression_source :
    run 5 2 9 0 d exampleCode [] (fun _ => false) = (1,[],0,true) := by decide +kernel

theorem regression_table : tableLookup (fun x : BitVec 2 => x+1) 3 = 0 := by decide +kernel

def queryConfig : Config := ⟨5,9,2,0,[(21,1,0,0),(1,0,0,0)],[]⟩
def queryS1 : Control := {(initial queryConfig) with stage := 1,op := 21,a := 1}
def queryS2 : Control := {queryS1 with stage := 2}
def queryS3 : Control := {queryS2 with stage := 3}
def queryS4 : Control := {queryS3 with stage := 6}
def queryFirst : List Row := [⟨initial queryConfig,none,0,0⟩,
    ⟨queryS1,some ⟨0,0,0,0⟩,0,0⟩,⟨queryS2,some ⟨0,0,0,0⟩,0,0⟩,
    ⟨queryS3,none,0,0⟩]
def querySecond : List Row := [⟨queryS4,some ⟨0,1,0,1⟩,0,0⟩] ++
    (trace.drop 5).take 3
theorem regression_crossBoundary :
    neighborOK queryConfig d [] 6 4 0 queryFirst querySecond = true := by decide +kernel
theorem regression_crossBoundaryBad :
    neighborOK queryConfig d [] 6 4 0 queryFirst
      (⟨queryS4,some ⟨0,1,0,2⟩,0,0⟩ :: querySecond.drop 1) = false := by decide +kernel

#print axioms regression_crossBoundary
#print axioms regression_crossBoundaryBad

#print axioms regression_source
#print axioms regression_queryBad
#print axioms regression_table
#print axioms partner_bit
#print axioms partner_local
#print axioms partner_cross
#print axioms regression_trace
#print axioms regression_memory
#print axioms regression_sort
#print axioms regression_init
#print axioms regression_query
#print axioms regression_rowCodec
#print axioms regression_entryCodec

#print axioms table_length
#print axioms marker_empty
#print axioms regression_widthA
#print axioms regression_widthB
#print axioms regression_widthA_source
#print axioms regression_widthB_source
#print axioms regression_cursor
#print axioms regression_widthGood
#print axioms regression_inputAddress
#print axioms regression_inputWidth
#print axioms regression_inputCost
#print axioms regression_serial
#print axioms regression_keyLimit
end PackedVerifierMachine
