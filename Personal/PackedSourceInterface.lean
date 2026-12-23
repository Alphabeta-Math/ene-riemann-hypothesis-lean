import Mathlib.Data.List.OfFn
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise

/- Extracted verbatim (apart from let -> def/abbrev) from registered Compression
in context.json, §A.5, Antoine-Auguste Le Blanc, CC BY 4.0.
No resource, verification, compressor or paper theorem supplied.
The following input extraction is exact; source generation remains unbound.
No OpenAI source was used. -/
namespace PackedSourceInterface
set_option autoImplicit false
abbrev Bits (n : _root_.Nat) := _root_.Fin n → _root_.Bool

def bits {n : _root_.Nat} (x : Bits n) : _root_.List _root_.Nat :=
  _root_.List.ofFn (fun i => if x i then 1 else 0)

def sign (n : _root_.Nat) : _root_.Int := if n = 1 then 1 else if n = 2 then -1 else 0

abbrev Instruction := _root_.Fin 25 × _root_.Nat × _root_.Nat × _root_.Nat

abbrev Code := _root_.List Instruction

abbrev CellList := _root_.List _root_.Nat

abbrev Dictionary := _root_.List _root_.Bool → _root_.Fin 3

def taskHeader (w : _root_.Nat) (payload : CellList) (lengths : _root_.List _root_.Nat) : CellList :=
  let words := 3 + 2 * lengths.length + payload.length
  let cost := words * w + lengths.sum
  [words, lengths.length, cost] ++
    _root_.List.flatten (_root_.List.ofFn (fun i : _root_.Fin lengths.length =>
      [lengths.get i, words * w + (lengths.take i.val).sum])) ++ payload

def legalCode (w : _root_.Nat) (code : Code) : Prop :=
  code.length < 2 ^ w ∧ ∀ ins ∈ code,
    let (op, a, b, c) := ins
    op.val < 2 ^ w ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ c < 2 ^ w

def run (w keyLimit cap inputCost : _root_.Nat) (dict : Dictionary) (code : Code)
    (inputs : _root_.List CellList) (guess : Bits (w * cap)) :=
  let Word := _root_.BitVec w
  let State := _root_.Nat × _root_.Nat × _root_.Nat × (Word → Word) × CellList ×
    _root_.Option (_root_.Fin 4)
  let initial : State := (0, inputCost, 0, fun _ => 0, [], _root_.Option.none)
  let step (st : State) : State :=
    let (pc, work, cursor, mem, out, halted) := st
    let stop : State := (pc, work, cursor, mem, out, _root_.Option.some 3)
    if halted.isSome then st
    else if cap ≤ work then stop
    else
      match code[pc]? with
      | _root_.Option.none => stop
      | _root_.Option.some (op, a, b, c) =>
        let x := mem (_root_.BitVec.ofNat w b)
        let y := mem (_root_.BitVec.ofNat w c)
        let t := x.toNat
        let u := y.toNat
        let next (pc' cost cursor' : _root_.Nat) (memory : Word → Word)
            (output : CellList) : State :=
          if work + cost ≤ cap then
            (pc', work + cost, cursor', memory, output, _root_.Option.none)
          else stop
        let put (cost : _root_.Nat) (z : Word) :=
          next (pc + 1) cost cursor
            (fun addr => if addr = _root_.BitVec.ofNat w a then z else mem addr) out
        match op.val with
        | 0 => (pc, work + 1, cursor, mem, out, _root_.Option.some 0)
        | 1 => (pc, work + 1, cursor, mem, out, _root_.Option.some 1)
        | 2 => (pc, work + 1, cursor, mem, out, _root_.Option.some 2)
        | 3 => put 1 (_root_.BitVec.ofNat w b)
        | 4 => put 1 x
        | 5 => put 1 (x + y)
        | 6 => put 1 (x - y)
        | 7 => put 1 (_root_.BitVec.and x y)
        | 8 => put 1 (_root_.BitVec.or x y)
        | 9 => put 1 (_root_.BitVec.xor x y)
        | 10 => put 1 (_root_.BitVec.not x)
        | 11 => put 1 (_root_.BitVec.shiftLeft x u)
        | 12 => put 1 (_root_.BitVec.ushiftRight x u)
        | 13 => put 1 (if t < u then 1 else 0)
        | 14 => put 1 (if x = y then 1 else 0)
        | 15 => put 1 (mem x)
        | 16 => next (pc + 1) 1 cursor (fun addr => if addr = x then y else mem addr) out
        | 17 =>
          put 1 (_root_.BitVec.ofNat w
            (_root_.Option.getD ((_root_.Option.getD inputs[t]? ([] : CellList))[u]?) 0))
        | 18 => next (pc + 1) 1 cursor mem (t :: out)
        | 19 => next (if x = 0 then a else pc + 1) 1 cursor mem out
        | 20 =>
          let z := _root_.List.foldl
            (fun acc (i : _root_.Fin w) =>
              if h : cursor + i.val < w * cap then
                if guess ⟨cursor + i.val, h⟩ then acc + 2 ^ i.val else acc
              else acc) 0 (_root_.List.ofFn (fun i : _root_.Fin w => i))
          next (pc + 1) 1 (cursor + w)
            (fun addr => if addr = _root_.BitVec.ofNat w a then _root_.BitVec.ofNat w z else mem addr) out
        | 21 =>
          let cost := _root_.Max.max 1 u
          if u ≤ keyLimit ∧ work + cost ≤ cap then
            let key := _root_.List.ofFn (fun i : _root_.Fin u =>
              mem (x + _root_.BitVec.ofNat w i.val) != 0)
            put cost (_root_.BitVec.ofNat w (dict key).val)
          else stop
        | 22 => put 1 (_root_.BitVec.ofNat w
            (_root_.Option.getD inputs[t]? ([] : CellList)).length)
        | 23 => next a 1 cursor mem out
        | _ => put 1 (_root_.BitVec.sshiftRight x u)
  let finalState : State := _root_.Nat.rec initial (fun _ st => step st) (cap - inputCost)
  let (_, _, cursor, _, out, halted) := finalState
  let status := (_root_.Option.getD halted (3 : _root_.Fin 4)).val
  ((if status < 3 then status else 0), _root_.List.reverse out, cursor, if status < 3 then true else false)

abbrev Block (H : _root_.Nat) :=
  Σ s : _root_.Nat, Σ valence : _root_.Fin s → _root_.Nat,
  Σ links : _root_.Nat, Σ _ends : _root_.Fin links × _root_.Bool →
    (Σ b : _root_.Fin s, _root_.Fin (valence b)),
  (_root_.Fin links → _root_.BitVec (_root_.Nat.log2 H)) ×
  (_root_.Fin s → _root_.List _root_.Bool)

abbrev baseSize {H : _root_.Nat} (b : Block H) := b.1

abbrev valence {H : _root_.Nat} (b : Block H) := b.2.1

abbrev linkCount {H : _root_.Nat} (b : Block H) := b.2.2.1

abbrev endAt {H : _root_.Nat} (b : Block H) := b.2.2.2.1

abbrev Port {H : _root_.Nat} (b : Block H) :=
  Σ v : _root_.Fin (baseSize b), _root_.Fin (valence b v)

abbrev OpenPort {H : _root_.Nat} (b : Block H) :=
  {p : Port b // ∀ e, endAt b e ≠ p}

abbrev Interval {H U : _root_.Nat} (b : Block H) := OpenPort b × _root_.Fin U

abbrev Token {H U : _root_.Nat} (b : Block H) (wires : _root_.Nat) :=
  _root_.Sum (Interval (U := U) b) (_root_.Fin wires × _root_.Bool)

abbrev Plan {H U : _root_.Nat} (b : Block H) :=
  Σ wires : _root_.Nat, Σ _lengths : _root_.Fin wires → _root_.Nat, Σ tasks : _root_.Nat,
    _root_.Fin tasks → (Code × CellList × _root_.Nat × _root_.List (Token (U := U) b wires))

abbrev wiresOf {H U : _root_.Nat} {b : Block H} (p : Plan (U := U) b) := p.1

abbrev lengthOf {H U : _root_.Nat} {b : Block H} (p : Plan (U := U) b) := p.2.1

abbrev tasksOf {H U : _root_.Nat} {b : Block H} (p : Plan (U := U) b) := p.2.2.1

abbrev taskOf {H U : _root_.Nat} {b : Block H} (p : Plan (U := U) b) := p.2.2.2

def taskInputBits {H U : _root_.Nat} {b : Block H} (p : Plan (U := U) b)
    (Q short : _root_.Nat) (t : _root_.Fin (tasksOf p)) :=
  let (_, header, _, order) := taskOf p t
  header.length * short + _root_.List.sum (order.map (fun (arg : Token (U := U) b (wiresOf p)) => match arg with
    | _root_.Sum.inl _ => Q
    | _root_.Sum.inr (e, _) => lengthOf p e))

abbrev Paths {H U : _root_.Nat} {b : Block H} (p : Plan (U := U) b) (short : _root_.Nat) :=
  (∀ e : _root_.Fin (wiresOf p), Bits (lengthOf p e)) ×
  (∀ t : _root_.Fin (tasksOf p), Bits (short * (taskOf p t).2.2.1))

def arguments {H U Q : Nat} {b : Block H}
    (p : Plan (U := U) b) (short : Nat)
    (x : Interval (U := U) b → Bits Q) (path : Paths p short)
    (t : Fin (tasksOf p)) : List CellList :=
  (taskOf p t).2.2.2.map (fun arg => match arg with
    | Sum.inl interval => bits (x interval)
    | Sum.inr (e, _) => bits (path.1 e))

def paidInput {H U Q : Nat} {b : Block H}
    (p : Plan (U := U) b) (short : Nat)
    (x : Interval (U := U) b → Bits Q) (path : Paths p short)
    (t : Fin (tasksOf p)) : List Bool :=
  ((taskOf p t).2.1.flatMap fun word =>
    List.ofFn (fun i : Fin short => word.testBit i.val)) ++
    (arguments p short x path t).flatMap (List.map (· != 0))

theorem bits_length {n : Nat} (x : Bits n) : (bits x).length = n := by
  simp [bits]

theorem wordBits_length (w : Nat) (xs : List Nat) :
    (xs.flatMap fun a => List.ofFn (fun i : Fin w => a.testBit i.val)).length =
      xs.length * w := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem argumentBits_length {H U Q : Nat} {b : Block H}
    (p : Plan (U := U) b) (short : Nat)
    (x : Interval (U := U) b → Bits Q) (path : Paths p short)
    (t : Fin (tasksOf p)) :
    ((arguments p short x path t).flatMap (List.map (· != 0))).length =
      ((taskOf p t).2.2.2.map (fun arg => match arg with
        | Sum.inl _ => Q | Sum.inr (e, _) => lengthOf p e)).sum := by
  unfold arguments
  generalize (taskOf p t).2.2.2 = order
  induction order with
  | nil => simp
  | cons arg order ih =>
    cases arg <;> simp [ih, bits_length]

theorem paidInput_length {H U Q : Nat} {b : Block H}
    (p : Plan (U := U) b) (short : Nat)
    (x : Interval (U := U) b → Bits Q) (path : Paths p short)
    (t : Fin (tasksOf p)) :
    (paidInput p short x path t).length = taskInputBits p Q short t := by
  unfold paidInput taskInputBits
  rw [List.length_append, wordBits_length, argumentBits_length]
  rcases taskOf p t with ⟨code, header, cap, order⟩
  rfl

-- One exact task factor from Compression.pathWeight.
noncomputable def taskFactor {H U Q : Nat} {b : Block H}
    (p : Plan (U := U) b) (short keyLimit : Nat) (dict : Dictionary)
    (x : Interval (U := U) b → Bits Q) (path : Paths p short)
    (t : Fin (tasksOf p)) : Int := by
  classical
  exact
    let (status, _, used, _) :=
      run short keyLimit (taskOf p t).2.2.1 (taskInputBits p Q short t)
        dict (taskOf p t).1 ((taskOf p t).2.1 :: arguments p short x path t) (path.2 t)
    if ∀ i : Fin (short * (taskOf p t).2.2.1), used ≤ i.val → path.2 t i = false then
      sign status
    else 0

-- Exact key extraction operation from opcode 21 (not a proof of a compiler).
def memoryKey {w : Nat} (memory : BitVec w → BitVec w)
    (start : BitVec w) (count : Nat) : List Bool :=
  List.ofFn (fun i : Fin count => memory (start + BitVec.ofNat w i.val) != 0)

def querySign {w : Nat} (dict : Dictionary) (memory : BitVec w → BitVec w)
    (start : BitVec w) (count : Nat) : Int :=
  sign (dict (memoryKey memory start count)).val

-- §A.5 digit operation on the integer contraction, independent of parsing.
def signedDigitCode (z : Int) (d : Nat) : Fin 3 :=
  if z.natAbs.testBit d then if z < 0 then 2 else 1 else 0

theorem signedDigitCode_zero (z : Int) (d : Nat)
    (hz : z.natAbs.testBit d = false) : signedDigitCode z d = 0 := by
  simp [signedDigitCode, hz]

theorem signedDigit_value (z : Int) (d : Nat) :
    sign (signedDigitCode z d).val =
      if z.natAbs.testBit d then (if z < 0 then -1 else 1) else 0 := by
  unfold signedDigitCode sign
  split <;> split <;> simp_all

-- Zero answers reject, nonzero answers multiply the accumulated sign.
def accumulate (acc : Int) (response : Fin 3) : Option Int :=
  if response = 0 then none else some (acc * sign response.val)

theorem accumulate_zero (acc : Int) : accumulate acc 0 = none := by rfl

theorem accumulate_nonzero (acc : Int) (r : Fin 3) (hr : r ≠ 0) :
    accumulate acc r = some (acc * sign r.val) := by simp [accumulate, hr]

#print axioms paidInput_length
#print axioms signedDigit_value
#print axioms accumulate_zero
#print axioms accumulate_nonzero
end PackedSourceInterface
