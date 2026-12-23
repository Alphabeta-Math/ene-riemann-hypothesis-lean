import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Lean.Elab.Tactic.Omega
/-! Exact extraction from registered LinearSelectedPortRouter. The instruction semantics
are a local modeling choice, not quoted opcodes in § A.9; no manuscript theorem proved.
No outside proof source used. -/
noncomputable section
open Classical
namespace EnePaper.UniversalControllerSourceInterface
def sum {T : Type} [ _root_.Fintype T ] {R : Type} [ _root_.AddCommMonoid R ] (f : T → R) :=
  _root_.Finset.sum _root_.Finset.univ f
def prod {T : Type} [ _root_.Fintype T ] {R : Type} [ _root_.CommMonoid R ] (f : T → R) :=
  _root_.Finset.prod _root_.Finset.univ f
abbrev Bits (n : _root_.Nat) := _root_.Fin n → _root_.Bool
def bit {n : _root_.Nat} (x : Bits n) (i : _root_.Nat) :=
  if hi : i < n then x ⟨i, hi⟩ else false
def bitNat (b : _root_.Bool) : _root_.Nat := if b then 1 else 0
def natEqual (left right : _root_.Nat) : _root_.Bool := if left = right then true else false
def pack {n : _root_.Nat} (w : _root_.Nat) (x : Bits n) :=
  _root_.List.toArray ((_root_.List.range ((n + w - 1) / w)).map fun a =>
    (_root_.List.range w).foldl (fun z b => z + bitNat (bit x (a * w + b)) * 2 ^ b) 0)
abbrev Instruction := _root_.Nat × _root_.Nat × _root_.Nat × _root_.Nat
abbrev Code := _root_.Array Instruction
def encodeInstruction (i : Instruction) := [i.1, i.2.1, i.2.2.1, i.2.2.2]
def codeFits (w : _root_.Nat) (c : Code) :=
  4 * c.size < 2 ^ w ∧
    ∀ i ∈ c.toList, i.1 < 24 ∧ i.1 ≠ 20 ∧
      ∀ a ∈ encodeInstruction i, a < 2 ^ w
def runMachine (w instructionCount : _root_.Nat) (program : _root_.Array _root_.Nat)
    (inputs : _root_.Array (_root_.Array _root_.Nat)) (steps : _root_.Nat)
    (guesses : _root_.Option (_root_.Nat → _root_.Nat)) :
    _root_.Option _root_.Bool × (_root_.BitVec w → _root_.BitVec w) × _root_.Bool :=
  let Word := _root_.BitVec w
  let word := _root_.BitVec.ofNat w
  let State := Word × (Word → Word) × _root_.Bool × _root_.Option _root_.Bool
  let initial : State := (0, fun _ => 0, false, _root_.Option.none)
  let fetch (pc : Word) : _root_.Option Instruction :=
    let start := 4 * pc.toNat
    if pc.toNat < instructionCount ∧ start + 4 ≤ program.size ∧ start + 4 ≤ 2 ^ w then
      let op := program.getD start 0
      let a := program.getD (start + 1) 0
      let b := program.getD (start + 2) 0
      let c := program.getD (start + 3) 0
      if op < 2 ^ w ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ c < 2 ^ w then
        _root_.Option.some (op, a, b, c)
      else _root_.Option.none
    else _root_.Option.none
  let step (tick : _root_.Nat) (st : State) : State :=
    let (pc, mem, negative, halted) := st
    let reject : State := (pc, mem, negative, _root_.Option.some false)
    let guess := _root_.Option.elim guesses 0 (fun trace => trace tick)
    if halted.isSome then (if guess = 0 then st else reject) else
      match fetch pc with
      | _root_.Option.none => reject
      | _root_.Option.some (op, a, b, c) =>
        if op ≠ 20 ∧ guess ≠ 0 then reject else
        let read (address : Word) : Word := mem address
        let x := read (word b)
        let y := read (word c)
        let write (address z : Word) : State :=
          (pc + 1, fun j => if j = address then z else mem j, negative, _root_.Option.none)
        let put := write (word a)
        let jump (j : Word) : State := (j, mem, negative, _root_.Option.none)
        match op with
        | 0 => reject
        | 1 => (pc, mem, negative, _root_.Option.some true)
        | 2 => (pc + 1, mem, !negative, _root_.Option.none)
        | 3 => put (word b)
        | 4 => put x
        | 5 => put (x + y)
        | 6 => put (x - y)
        | 7 => put (_root_.BitVec.and x y)
        | 8 => put (_root_.BitVec.or x y)
        | 9 => put (_root_.BitVec.xor x y)
        | 10 => put (_root_.BitVec.not x)
        | 11 => put (_root_.BitVec.shiftLeft x y.toNat)
        | 12 => put (_root_.BitVec.ushiftRight x y.toNat)
        | 13 => put (if x.toNat < y.toNat then 1 else 0)
        | 14 => put (if x = y then 1 else 0)
        | 15 => put (read x)
        | 16 => write x y
        | 17 => put (word (_root_.Array.getD (_root_.Array.getD inputs x.toNat #[]) y.toNat 0))
        | 18 => put (word (_root_.Array.getD inputs x.toNat #[]).size)
        | 19 => jump (if x = 0 then word a else pc + 1)
        | 20 => if guesses.isSome then put (word guess) else reject
        | 21 => jump (word a)
        | 22 => put (_root_.BitVec.sshiftRight x y.toNat)
        | 23 => jump (if x = 0 then pc + 1 else word a)
        | _ => reject
  let finalState : State := _root_.Nat.rec initial (fun tick st => step tick st) steps
  let (_, memory, negative, halted) := finalState
  (halted, memory, negative)
def run (w : _root_.Nat) (code : Code)
    (inputs : _root_.Array (_root_.Array _root_.Nat)) (steps : _root_.Nat) :
    _root_.Option _root_.Bool × (_root_.Nat → _root_.Nat) :=
  let words := (code.toList.flatMap encodeInstruction).toArray
  let result := runMachine w code.size words inputs steps _root_.Option.none
  (result.1, fun address => (result.2.1 (_root_.BitVec.ofNat w address)).toNat)
abbrev Edge := _root_.Nat × _root_.Nat
abbrev Gate := _root_.Option Edge × _root_.Option Edge × _root_.List _root_.Nat
abbrev Fabric := _root_.Array Gate
def encodeEdge (a : _root_.Option Edge) :=
  match a with
  | _root_.Option.none => [0, 0, 0]
  | _root_.Option.some (v, shift) => [1, v, shift]
def encodeFabric (g : Fabric) :=
  g.size :: g.toList.flatMap (fun (a, b, record) =>
    encodeEdge a ++ encodeEdge b ++ (record.length :: record))
def endAt (g : Fabric) (inputs outputs i : _root_.Nat) := inputs + g.size - outputs + i
abbrev Data (n H : _root_.Nat) := _root_.Fin n → Bits H
def signal {n H : _root_.Nat} (x : Data n H) (v lane : _root_.Nat) :=
  if hv : v < n then bit (x ⟨v, hv⟩) lane else false
def width (l : _root_.Nat) : _root_.Nat := 128 * 2 ^ l
def programBits (l : _root_.Nat) : _root_.Nat := (2 ^ l) ^ 2
def runSource (l : _root_.Nat) (program : Bits (programBits l))
    (inputs : _root_.Array (_root_.Array _root_.Nat)) (steps : _root_.Nat)
    (guesses : _root_.Option (_root_.Nat → _root_.Nat)) :=
  let w := width l
  runMachine w (programBits l / (4 * w)) (pack w program) inputs steps guesses
def factorProgram {l P : _root_.Nat} (pins : Bits P) : Bits (programBits l) :=
  fun i => bit pins (P - programBits l + i.val)
def factorData (l : _root_.Nat) {P : _root_.Nat} (pins : Bits P) :
    Bits (P - programBits l) := fun i => bit pins i.val
def factorValue (l P L : _root_.Nat)
    (program : Bits (programBits l)) (data : Bits (P - programBits l)) : _root_.Rat :=
  let w := width l
  sum (fun guesses : _root_.Fin L → Bits w =>
    let guessWord (i : _root_.Nat) := if hi : i < L then
      _root_.Array.getD (pack w (guesses ⟨i, hi⟩)) 0 0
      else 0
    let result := runSource l program #[pack w data] L
      (_root_.Option.some guessWord)
    if result.1 = _root_.Option.some true then
      if result.2.2 then -1 else 1
    else 0)
abbrev SignedGraph (H pins : _root_.Nat) :=
  Σ vertices : _root_.Nat, Σ arity : _root_.Fin vertices → _root_.Fin 4,
    Σ wires : _root_.Nat,
      ((_root_.Fin wires → (Σ v : _root_.Fin vertices, _root_.Fin (arity v).val) ×
        (Σ v : _root_.Fin vertices, _root_.Fin (arity v).val) × _root_.Fin H) ×
       (_root_.Fin pins → Σ v : _root_.Fin vertices, _root_.Fin (arity v).val) ×
       ((v : _root_.Fin vertices) → Bits (arity v).val → _root_.Fin 3))
def signedOK {H pins : _root_.Nat} (g : SignedGraph H pins) :=
  _root_.Function.Bijective
    (fun port : (_root_.Fin g.2.2.1 × _root_.Bool) ⊕ _root_.Fin pins =>
      match port with
      | _root_.Sum.inl (i, side) => if side then (g.2.2.2.1 i).2.1 else (g.2.2.2.1 i).1
      | _root_.Sum.inr i => g.2.2.2.2.1 i)
def signedValue {H pins : _root_.Nat} (g : SignedGraph H pins) (x : Data pins H) : _root_.Rat :=
  sum (fun inner : Data g.2.2.1 H =>
    prod (fun v : _root_.Fin g.1 => prod (fun lane : _root_.Fin H =>
      let localBits : Bits (g.2.1 v).val := fun i =>
        let port := (⟨v, i⟩ : Σ v' : _root_.Fin g.1, _root_.Fin (g.2.1 v').val)
        if h : ∃ k : _root_.Fin g.2.2.1, (g.2.2.2.1 k).1 = port then
          inner (_root_.Classical.choose h) lane
        else if h : ∃ k : _root_.Fin g.2.2.1, (g.2.2.2.1 k).2.1 = port then
          let k := _root_.Classical.choose h
          bit (inner k) (_root_.Nat.xor lane.val (g.2.2.2.1 k).2.2.val)
        else if h : ∃ j : _root_.Fin pins, g.2.2.2.2.1 j = port then
          x (_root_.Classical.choose h) lane
        else false
      let entry := (g.2.2.2.2.2 v localBits).val
      if entry = 1 then (1 : _root_.Rat) else if entry = 2 then -1 else 0)))
def scaleH (l : _root_.Nat) : _root_.Nat := 2 ^ l
def volume (l : _root_.Nat) : _root_.Nat := 2 ^ scaleH l
def factors (l : _root_.Nat) : _root_.Nat := 2 ^ (l ^ 4)
def lanes (K l : _root_.Nat) : _root_.Nat := scaleH l ^ K
def pins (A l : _root_.Nat) : _root_.Nat := volume l / scaleH l ^ A
def railPins (A l : _root_.Nat) : _root_.Nat := pins A l / 64
def railCount (A l : _root_.Nat) : _root_.Nat := factors l * railPins A l
def factorLimit (c₀ l : _root_.Nat) : _root_.Nat := volume l / scaleH l ^ c₀
abbrev UniversalFactor (A : _root_.Nat) := (l : _root_.Nat) → SignedGraph 1 (pins A l)
def realizesUniversalFactor (A c₀ : _root_.Nat) (factor : UniversalFactor A) :=
  ∃ threshold : _root_.Nat, ∀ l ≥ threshold,
    let P := pins A l
    let g := factor l
    signedOK g ∧ g.1 + 2 * g.2.2.1 + P ≤ volume l ∧
      ∀ x : Bits P, signedValue g (fun i _ => x i) =
        factorValue l P (factorLimit c₀ l) (factorProgram (l := l) x) (factorData l x)
abbrev Accelerator (H exterior : _root_.Nat) :=
  _root_.Nat × (Σ settings : _root_.Nat, SignedGraph H (exterior + settings) × Fabric)
abbrev AcceleratorFamily (K A : _root_.Nat) :=
  (l : _root_.Nat) → Accelerator (lanes K l) (factors l / lanes K l * pins A l)
def evaluateBoolean (g : Fabric) {n : _root_.Nat} (x : Bits n) :=
  g.foldl (fun (state : _root_.Array _root_.Bool) (gate : Gate) =>
    let read (edge : _root_.Option Edge) : _root_.Bool :=
      _root_.Option.elim edge false (fun e => state.getD e.1 false)
    let a := bitNat (read gate.1)
    let b := bitNat (read gate.2.1)
    state.push (_root_.Nat.testBit (gate.2.2.headD 0) (2 * a + b)))
    (_root_.List.ofFn x).toArray
def configOutputs (l H settings : _root_.Nat) : _root_.Nat := 2 + (3 * scaleH l + 1) + settings * H
def configRead {H exterior : _root_.Nat} (l : _root_.Nat) (acc : Accelerator H exterior)
    (descriptor : Bits acc.1) : _root_.Nat → _root_.Bool :=
  let circuit := acc.2.2.2
  let state := evaluateBoolean circuit descriptor
  fun i => state.getD (endAt circuit acc.1 (configOutputs l H acc.2.1) i) false
def configExponent (l : _root_.Nat) (read : _root_.Nat → _root_.Bool) : _root_.Int :=
  let magnitude := (_root_.List.range (3 * scaleH l + 1)).foldl
    (fun total i => total + bitNat (read (2 + i)) * 2 ^ i) 0
  if read 1 then - (magnitude : _root_.Int) else (magnitude : _root_.Int)
def fixedPin {A l : _root_.Nat}
    (nonrail : Data (factors l) (pins A l - 2 * railPins A l))
    (row col : Bits (railCount A l)) (f i : _root_.Nat) :=
  let p := railPins A l
  if i < p then bit row (f * p + i)
  else if i < 2 * p then bit col (f * p + (i - p))
  else signal nonrail f (i - 2 * p)
def productValue {A : _root_.Nat} (factor : UniversalFactor A) (l : _root_.Nat)
    (nonrail : Data (factors l) (pins A l - 2 * railPins A l)) (row col : Bits (railCount A l)) :=
  prod (fun f : _root_.Fin (factors l) =>
    signedValue (factor l) (fun i _ => fixedPin nonrail row col f.val i.val))
def replacementValue {K A : _root_.Nat} (accelerator : AcceleratorFamily K A) (l : _root_.Nat)
    (nonrail : Data (factors l) (pins A l - 2 * railPins A l)) (row col : Bits (railCount A l)) :=
  let H := lanes K l
  let P := pins A l
  let exterior := factors l / H * P
  let acc := accelerator l
  sum (fun descriptor : Bits acc.1 =>
    let read := configRead l acc descriptor
    if read 0 then
      (2 : _root_.Rat) ^ configExponent l read *
        signedValue acc.2.2.1 (fun i lane =>
          if i.val < exterior then
            fixedPin nonrail row col (i.val / P * H + lane.val) (i.val % P)
          else read (2 + (3 * scaleH l + 1) + (i.val - exterior) * H + lane.val))
    else 0)

def controllerRun (l m : Nat) (parameters : List Nat) {yLen dLen : Nat}
    (Y : Bits yLen) (u : Bits (programBits l)) (d : Bits dLen) :=
  runSource l u #[(parameters ++ [yLen]).toArray, pack (width l) Y, pack (width l) u,
    #[dLen] ++ pack (width l) d] m none

def controllerRead {l : Nat} (memory : BitVec (width l) → BitVec (width l)) (i : Nat) :=
  memory (BitVec.ofNat (width l) i)

def controllerExponent {l : Nat} (memory : BitVec (width l) → BitVec (width l)) :=
  (controllerRead memory 0).toInt

def controllerLength {l : Nat} (memory : BitVec (width l) → BitVec (width l)) :=
  (controllerRead memory 1).toNat

def sharedStart (U nRail : Nat) := 2 + U * nRail

def auxiliaryStart (U nRail nShared : Nat) := sharedStart U nRail + nShared

def railOwner {l U nRail : Nat}
    (memory : BitVec (width l) → BitVec (width l)) (q : Fin U) (i : Fin nRail) :=
  (controllerRead memory (2 + q.val * nRail + i.val)).toNat

def sharedOwner {l : Nat} (U nRail : Nat) {nShared : Nat}
    (memory : BitVec (width l) → BitVec (width l)) (i : Fin nShared) :=
  (controllerRead memory (sharedStart U nRail + i.val)).toNat

def auxiliary {l groups H : Nat} (U nRail nShared auxWidth : Nat)
    (memory : BitVec (width l) → BitVec (width l)) : Data (groups * auxWidth) H :=
  fun v lane =>
    let f := v.val / auxWidth * H + lane.val
    let index := f * auxWidth + v.val % auxWidth
    (controllerRead memory (auxiliaryStart U nRail nShared + index / width l)).getLsbD
      (index % width l)

def legalOwners {U nRail nShared : Nat} (T r s : Nat)
    (railOwner : Fin U → Fin nRail → Nat) (sharedOwner : Fin nShared → Nat) :=
  (∀ q i, railOwner q i < T) ∧ (∀ i, sharedOwner i < T) ∧
  (∀ q (f : Fin T), Finset.card (Finset.filter (fun i : Fin nRail =>
    natEqual (railOwner q i) f.val = true) Finset.univ) = r) ∧
  (∀ f : Fin T, Finset.card (Finset.filter (fun i : Fin nShared =>
    natEqual (sharedOwner i) f.val = true) Finset.univ) = s)

def sharedData {ell nShared H : Nat} (lam : Nat) (message : Bits ell) : Data nShared H :=
  fun v lane =>
    let atBit := v.val * H + lane.val
    if atBit < 2 * lam then bit message (atBit % lam) else false

def placedPin {H nRail nShared groups auxWidth : Nat} (P p pw r s : Nat)
    (input : Data (2 * nRail + nShared + groups * auxWidth) H)
    (group pin replica : Nat) :=
  let factor := group * H + replica
  if pin < p then
    signal input (factor * r + pin / H) (pin % H)
  else if pin < 2 * p then
    let j := pin - p
    signal input (nRail + factor * r + j / H) (j % H)
  else if pin < 2 * p + pw then
    let j := pin - 2 * p
    signal input (2 * nRail + factor * s + j / H) (j % H)
  else if P - auxWidth ≤ pin then
    let j := pin - (P - auxWidth)
    signal input (2 * nRail + nShared + group * auxWidth + j) replica
  else false

def loadedFromAux {l H groups auxWidth : Nat} (aux : Data (groups * auxWidth) H)
    (group : Fin groups) (replica : Fin H) : Bits (programBits l) :=
  fun i => signal aux (group.val * auxWidth + (auxWidth - programBits l) + i.val) replica.val

theorem factorProgram_in_suffix {l P : Nat} (x : Bits P)
    (h : programBits l ≤ P) (i : Fin (programBits l)) :
    factorProgram (l := l) x i = x ⟨P - programBits l + i.val, by omega⟩ := by
  unfold factorProgram bit
  rw [dite_eq_left (by omega)]

theorem factorData_in_prefix {l P : Nat} (x : Bits P)
    (i : Fin (P - programBits l)) :
    factorData l x i = x ⟨i.val, by omega⟩ := by
  unfold factorData bit
  rw [dite_eq_left (by omega)]

theorem loadedFromAux_eq {l H groups auxWidth P : Nat}
    (aux : Data (groups * auxWidth) H) (group : Fin groups) (replica : Fin H)
    (x : Bits P) (ha : programBits l ≤ auxWidth) (hp : auxWidth ≤ P)
    (suffix : ∀ j : Fin auxWidth, x ⟨P - auxWidth + j.val, by omega⟩ =
      signal aux (group.val * auxWidth + j.val) replica.val) :
    factorProgram (l := l) x = loadedFromAux aux group replica := by
  funext i
  rw [factorProgram_in_suffix x (by omega)]
  let j : Fin auxWidth := ⟨auxWidth - programBits l + i.val, by omega⟩
  have eq : P - programBits l + i.val = P - auxWidth + j.val := by
    dsimp [j]
    omega
  have e : (⟨P - programBits l + i.val, by omega⟩ : Fin P) =
      ⟨P - auxWidth + j.val, by omega⟩ := Fin.ext eq
  rw [e, suffix j]
  simp [j, loadedFromAux, Nat.add_assoc]

/-- The deterministic controller guard called in the registered endpoint
(after the globally fixed advice and selector length bounds). Sign is not
consumed by the router's original guard. -/
def legalControllerRun {l U nRail nShared : Nat}
    (E H lam T r s : Nat)
    (result : Option Bool × (BitVec (width l) → BitVec (width l)) × Bool) : Prop :=
  result.1 = some true ∧ (controllerExponent result.2.1).natAbs ≤ 100 * E ∧
    H ∣ controllerLength result.2.1 ∧ controllerLength result.2.1 ≤ lam ∧
    legalOwners (U := U) (nRail := nRail) (nShared := nShared) T r s
      (railOwner result.2.1) (sharedOwner U nRail result.2.1)

/-- Exact planner call (the fixed parameters/description are as in the endpoint). -/
def plannerRun {U nRail nShared : Nat} (w planWork : Nat)
    (planner : Code) (parameters description : List Nat)
    (railOwner : Fin U → Fin nRail → Nat) (sharedOwner : Fin nShared → Nat) :=
  let railRecords := (List.ofFn (fun q => List.ofFn (railOwner q))).flatten.toArray
  let sharedRecords := (List.ofFn sharedOwner).toArray
  run w planner #[parameters.toArray, description.toArray, railRecords, sharedRecords] planWork

def rDest {U nRail : Nat} (read : Nat → Nat) (q : Fin U) (i : Fin nRail) :=
  read (q.val * nRail + i.val)

def sDest {nShared : Nat} (U nRail : Nat) (read : Nat → Nat) (i : Fin nShared) :=
  read (U * nRail + i.val)

def cWord (U nRail nShared : Nat) (read : Nat → Nat) (i : Nat) :=
  read (U * nRail + nShared + i)

def railControls (U Q nRail nShared cr H : Nat) (read : Nat → Nat) : Data cr H :=
  fun v lane => natEqual (lane.val % Q) 0 &&
    natEqual (cWord U nRail nShared read (v.val * U + lane.val / Q)) 1

def sharedControls (U nRail nShared cr cs H : Nat) (read : Nat → Nat) : Data cs H :=
  fun v lane => natEqual lane.val 0 && natEqual (cWord U nRail nShared read (cr * U + v.val)) 1

def placedOutput {H : Nat} (place : Fabric) (placeInputs placeOutputs P : Nat)
    (pins : Data (placeInputs + place.size) H) (group i replica : Nat) :=
  signal pins (endAt place placeInputs placeOutputs (group * P + i)) replica

/-- Exactly one routed output bit is shared by original and replacement
evaluations: no choice of a second pin assignment is made. -/
def routedNonrail {l A H : Nat} (place : Fabric) (placeInputs placeOutputs : Nat)
    (pinState : Data (placeInputs + place.size) H) :
    Data (factors l) (pins A l - 2 * railPins A l) :=
  fun f i => placedOutput place placeInputs placeOutputs (pins A l) pinState
    (f.val / H) (2 * railPins A l + i.val) (f.val % H)

theorem controllerRun_functional {l m yLen dLen : Nat} (parameters : List Nat)
    (Y : Bits yLen) (u : Bits (programBits l)) (d : Bits dLen)
    (a b : Option Bool × (BitVec (width l) → BitVec (width l)) × Bool)
    (ha : controllerRun l m parameters Y u d = a)
    (hb : controllerRun l m parameters Y u d = b) : a = b :=
  ha.symm.trans hb

#print axioms controllerRun_functional
#print axioms legalControllerRun
#print axioms plannerRun
#print axioms routedNonrail
#print axioms factorProgram_in_suffix
#print axioms factorData_in_prefix
#print axioms loadedFromAux_eq
#print axioms factorValue
#print axioms signedValue
#print axioms controllerRun
end EnePaper.UniversalControllerSourceInterface
