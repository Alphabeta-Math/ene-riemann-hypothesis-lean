import Personal.PackedPlanOrigin
import Mathlib.Tactic.FinCases

/- Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
CC BY 4.0, paper.tex §A.5 Reports and tasks (especially 7593–7605),
§A.6 Packing the small computations (7790–7800).
Only the already-assembled-key suffix is emitted here. This uses exact
registered opcodes. No complete report/phase compiler, cost preservation,
packing correctness, or paper theorem. No OpenAI source used. -/
namespace PackedTaskCodeBinding
open PackedSourceInterface
open PackedKeyDictionaryDefinitions
open PackedPlanOrigin
set_option autoImplicit false

-- Memory cells 0..5 are scratch registers, and each query takes its
-- already assembled contiguous key from memory. Sign is a parity bit:
-- 0 positive, 1 negative. Opcode 21 produces 0/1/2, not an Int.
structure QueryLayout where
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

def ins (op : Fin 25) (a b c : Nat := 0) : Instruction := (op,a,b,c)

def initSign : Code := [ins 3 0 0, ins 3 4 2]

def emitQuery (reject : Nat) (q : QueryLayout) : Code :=
  [ins 3 1 q.start, ins 3 2 q.length, ins 21 3 1 2,
   ins 19 reject 3, ins 14 5 3 4, ins 9 0 0 5]

-- If parity is zero jump to positive halt; otherwise negative halt.
def finish (pc : Nat) : Code :=
  [ins 19 (pc+2) 0, ins 2 0, ins 1 0, ins 0 0]

def emitSuffix (entry : Nat) (queries : List QueryLayout) : Code :=
  let haltPc := entry + initSign.length + 6*queries.length
  initSign ++ queries.flatMap (emitQuery (haltPc+3)) ++ finish haltPc

-- Source position order within one final task. The order needs to be
-- supplied by the earlier slot procedure, not obtained by sorting keys.
structure PositionKey where
  position : Position
  fields : List (FieldOrigin ⊕ Nat)
  nodes : List Node
  digit : Nat
  layout : QueryLayout

def keyBytes {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p)) (r : PositionKey) : List Bool :=
  serialize (taskKey p short x path t r.fields r.nodes r.digit)

def reservedLayout (w : Nat) (q : QueryLayout) : Prop :=
  6 ≤ q.start ∧ q.start + q.length ≤ 2^w ∧ q.length < 2^w

def keyReady {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p))
    (mem : BitVec short → BitVec short) (r : PositionKey) : Prop :=
  finalFieldsLinked p short x path t r.fields ∧
  reservedLayout short r.layout ∧
  (keyBytes p short x path t r).length = r.layout.length ∧
  memoryKey mem (BitVec.ofNat short r.layout.start) r.layout.length =
    keyBytes p short x path t r

-- Code equality is to this concrete suffix, in the supplied chronological
-- position order. Prefix code generation and its reachability/memory facts
-- remain separate obligations, not inferred from this partial relation.
def suffixBinding {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (t : Fin (tasksOf p)) (priorCode : Code)
    (positions : List (TaskPosition p)) (keys : List PositionKey) : Prop :=
  keys.map PositionKey.position =
      (positions.filter (fun pos => pos.task == t)).map TaskPosition.position ∧
  (∀ r ∈ keys, reservedLayout short r.layout) ∧
  (taskOf p t).1 = priorCode ++ emitSuffix priorCode.length (keys.map PositionKey.layout) ∧
  legalCode short (taskOf p t).1

theorem ready_query {H U Q : Nat} {b : Block H} (p : Plan (U := U) b)
    (short : Nat) (x : Interval (U := U) b → PackedSourceInterface.Bits Q)
    (path : Paths p short) (t : Fin (tasksOf p))
    (mem : BitVec short → BitVec short) (r : PositionKey)
    (h : keyReady p short x path t mem r) :
    querySign dictionary mem (BitVec.ofNat short r.layout.start) r.layout.length =
      taskKeySign p short x path t r.fields r.nodes r.digit := by
  unfold querySign taskKeySign
  rw [h.2.2.2]
  rfl

-- For an actual registered run, load a one-bit assembled key at address
-- 6 using opcode 3, then run the emitted suffix. A dictionary answer is
-- symbolic; no assumption about its calculation is needed.
def oneKeyCode : Code := [ins 3 6 1] ++ emitSuffix 1 [⟨6,1⟩]
def twoKeyCode : Code := [ins 3 6 1, ins 3 7 0] ++ emitSuffix 2 [⟨6,1⟩,⟨7,1⟩]

theorem one_negative :
    (run 5 1 20 0 (fun _ => 2) oneKeyCode [] (fun _ => false)).1 = 2 := by decide
theorem one_positive :
    (run 5 1 20 0 (fun _ => 1) oneKeyCode [] (fun _ => false)).1 = 1 := by decide
theorem one_reject :
    (run 5 1 20 0 (fun _ => 0) oneKeyCode [] (fun _ => false)).1 = 0 := by decide
theorem two_negative_cancel :
    (run 5 1 32 0 (fun _ => 2) twoKeyCode [] (fun _ => false)).1 = 1 := by decide
theorem query_order :
    (run 5 1 32 0 (fun key => if key = [true] then 2 else 0)
      twoKeyCode [] (fun _ => false)).1 = 0 := by decide

-- Exhaustive symbolic response check: both signs are multiplied, and
-- zero at either position rejects. The two keys differ, so both
-- dictionary answers are separately quantified.
theorem twoResponses (rTrue rFalse : Fin 3) :
    sign (run 5 1 32 0
      (fun key => if key = [true] then rTrue else rFalse)
      twoKeyCode [] (fun _ => false)).1 =
      sign rTrue.val * sign rFalse.val := by
  fin_cases rTrue <;> fin_cases rFalse <;> decide

#print axioms twoResponses
#print axioms ready_query
#print axioms one_negative
#print axioms one_positive
#print axioms one_reject
#print axioms two_negative_cancel
#print axioms query_order
end PackedTaskCodeBinding
