import Personal.ControllerSideTraceBridge
import Personal.PackedPlanOrigin
import Personal.PackedTaskCodeBinding
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/- Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
CC BY 4.0, paper.tex §§A.5, A.9, Reports and tasks, Verifying the exterior map,
Packing the instructions, A fixed program. Partial executable definitions.
Fixed-width encoding and register allocation are local design choices.
No source-compressor coverage, packed signed equivalence, resource bound,
identity decomposition or paper proof is asserted; no OpenAI proof source used. -/
namespace EnePaper.FixedControllerProgram
open UniversalControllerSourceInterface
open ControllerSideTraceBridge
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

-- A bounded setting contains one exterior exponent, one global report
-- and one local report. Each field is a fixed word, thus canonical.
structure ReportShape where
  width : Nat
  globalWords : Nat
  localWords : Nat

def payloadSize (s : ReportShape) : Nat :=
  s.width * (1+s.globalWords+s.localWords)

def settingWords (s : ReportShape) (v : Bits (payloadSize s)) : Array Nat :=
  pack s.width v

def parsePublic (s : ReportShape) (D : Nat) (sel : Selector) :
    Option (Option (Bits (payloadSize s))) :=
  if sel.1 = 1 && !bit sel.2 0 then some none
  else if sel.1 = payloadSize s + 1 && sel.1 ≤ D+1 && bit sel.2 0 then
    some (some (fun i => bit sel.2 (i.val+1)))
  else none

def parsedExponent (s : ReportShape) (v : Bits (payloadSize s)) : Int :=
  (BitVec.ofNat s.width ((settingWords s v).getD 0 0)).toInt

def xiWords (s : ReportShape) (v : Bits (payloadSize s)) : List Nat :=
  ((settingWords s v).toList.drop 1).take s.globalWords

def tauWords (s : ReportShape) (v : Bits (payloadSize s)) : List Nat :=
  ((settingWords s v).toList.drop (1+s.globalWords)).take s.localWords

theorem parseIdentity (s : ReportShape) (D : Nat) :
    parsePublic s D publicIdentity = some none := rfl

theorem parseSetting (s : ReportShape) (D : Nat)
    (v : Bits (payloadSize s)) (h : payloadSize s ≤ D) :
    parsePublic s D (publicSetting ⟨payloadSize s,v⟩) = some (some v) := by
  simp [parsePublic, publicSetting, bit, h, Nat.succ_le_succ_iff]

-- Partial global report projection: each base reports count/load/squared
-- load. Totals are calculated from local records; no supplied proposition.
def baseWords (r : PackedPlanOrigin.BaseReport) : List Nat :=
  [r.lanes,r.loadSum,r.squaredLoadSum,r.groupSize]

def localBaseWords (rs : List PackedPlanOrigin.BaseReport) : List Nat :=
  rs.flatMap baseWords

def aggregatedBaseWords (rs : List PackedPlanOrigin.BaseReport) : List Nat :=
  [(rs.map PackedPlanOrigin.BaseReport.lanes).sum,
   (rs.map PackedPlanOrigin.BaseReport.loadSum).sum,
   (rs.map PackedPlanOrigin.BaseReport.squaredLoadSum).sum]

def baseRecordChecks (s : ReportShape) (v : Bits (payloadSize s))
    (rs : List PackedPlanOrigin.BaseReport) : Bool :=
  xiWords s v == aggregatedBaseWords rs &&
    tauWords s v == localBaseWords rs &&
    rs.all (fun r => r.groupSize > 0 && r.groupSize ≤ r.lanes)

-- Forwarded message strings: padding is included once, and the second
-- copy is built from exactly the same string, not a second guess.
def paddedMessage (H : Nat) (xs : List Bool) : List Bool :=
  xs ++ List.replicate ((H-xs.length % H) % H) false

def orderedMessages (H T : Nat) (message : Nat → Nat → List Bool) : List Bool :=
  (List.range T).flatMap fun i =>
    (List.range T).flatMap fun j => paddedMessage H (message i j)

def bothCopies (lam : Nat) (xs : List Bool) : List Bool :=
  let one := xs.take lam ++ List.replicate (lam-xs.length) false
  one ++ one

theorem copiedLists (lam : Nat) (xs : List Bool) :
    bothCopies lam xs =
      (xs.take lam ++ List.replicate (lam-xs.length) false) ++
      (xs.take lam ++ List.replicate (lam-xs.length) false) := rfl

-- A wide factor's data is the prefix of its input, packed into wide
-- machine words by the registered factorValue. Read one rail bit there.
def wi (op a b c : Nat) : Instruction := (op,a,b,c)

def readInputBit (w dst index : Nat) : List Instruction :=
  [wi 3 1 0 0, wi 3 2 (index/w) 0, wi 17 dst 1 2,
    wi 3 3 (index%w) 0, wi 12 dst dst 3, wi 3 3 1 0, wi 7 dst dst 3]

def compareRail (w reject p i : Nat) : List Instruction :=
  readInputBit w 4 i ++ readInputBit w 5 (p+i) ++
  [wi 14 6 4 5, wi 19 reject 6 0]

def identityFactorCode (w p : Nat) : Code :=
  ((List.range p).flatMap (compareRail w (16*p+1) p) ++
    [wi 1 0 0 0,wi 0 0 0 0]).toArray

-- The straight-line emitter above also uses the existing generic machine
-- for small regression instances with no added interpreter.
def railRun (w p : Nat) (data : Array Nat) :=
  run w (identityFactorCode w p) #[data] (16*p+2)

theorem railSame : (railRun 8 2 #[15]).1 = some true := by decide
theorem railDisagree : (railRun 8 2 #[7]).1 = some false := by decide
theorem railAcrossWords : (railRun 10 6 #[1023,3]).1 = some true := by decide

-- A concrete wide-output allocation emitter, for already-computed factor
-- header words. Its instruction data are not a proof that the source's
-- controller computed those words. Reserved temporary cells follow output.
def emitWord (scratch address value : Nat) : List Instruction :=
  [wi 3 scratch address 0, wi 3 (scratch+1) value 0,
   wi 16 0 scratch (scratch+1)]

def emitOutput (words : List Nat) : Code :=
  ((List.range words.length).flatMap
    (fun i => emitWord words.length i (words[i]?.getD 0)) ++
    [wi 1 0 0 0]).toArray

def outputRun (w : Nat) (words : List Nat) :=
  run w (emitOutput words) #[] (3*words.length+1)

theorem generatedOutput :
    (outputRun 8 [4,0,9]).1 = some true ∧
    (outputRun 8 [4,0,9]).2 0 = 4 ∧
    (outputRun 8 [4,0,9]).2 1 = 0 ∧
    (outputRun 8 [4,0,9]).2 2 = 9 := by decide

-- Trailing reads are actual reads from the old controller's memory.
-- Sorted destinations may repeat; no deduplication is used.
structure OutputRead where
  destination : Nat
  address : Nat
  bitIndex : Nat
  deriving DecidableEq, Repr

def trailingReads {l : Nat}
    (mem : BitVec (width l) → BitVec (width l)) (reads : List OutputRead) :
    List (Nat × Bool) :=
  (reads.mergeSort (fun a b => a.destination ≤ b.destination)).map
    fun r => (r.destination,(controllerRead mem r.address).getLsbD r.bitIndex)

def sideReadTrace (l m : Nat) (parameters : List Nat) {yLen : Nat}
    (Y : Bits yLen) (u : Bits (programBits l)) (old : Selector)
    (reads : List OutputRead) : List (Nat × Bool) :=
  trailingReads (sideController l m parameters Y u old).2.1 reads

theorem repeatedRead {l : Nat} (mem : BitVec (width l) → BitVec (width l))
    (r : OutputRead) :
    trailingReads mem [r,r] =
      [(r.destination,(controllerRead mem r.address).getLsbD r.bitIndex),
       (r.destination,(controllerRead mem r.address).getLsbD r.bitIndex)] := by
  simp [trailingReads]

-- Full short task network contraction with the scalar removed. Uses
-- actual interpreter and one shared path per wire, not arbitrary values.
noncomputable def unscaledMain {H U Q : Nat} {b : PackedSourceInterface.Block H}
    (plan : PackedSourceInterface.Plan (U := U) b)
    (short keyLimit : Nat) (dict : PackedSourceInterface.Dictionary)
    (data : PackedSourceInterface.Interval (U := U) b → Bits Q) : Int := by
  classical
  exact sum (fun path : PackedSourceInterface.Paths plan short =>
    prod (fun t : Fin (PackedSourceInterface.tasksOf plan) =>
      shortTaskSign plan short keyLimit dict data path t))

-- Exact serialization of the shorter task's realized code, cap and
-- paid header. This supplies output words to the wide emitter; the
-- wide interpreter for these shorter instructions is still missing.
def serializedShortTask {H U : Nat} {b : PackedSourceInterface.Block H}
    (p : PackedSourceInterface.Plan (U := U) b)
    (t : Fin (PackedSourceInterface.tasksOf p)) : List Nat :=
  let (c,h,cap,_) := PackedSourceInterface.taskOf p t
  [c.length,h.length,cap] ++
    c.flatMap (fun (op,a,b,c) => [op.val,a,b,c]) ++ h

def serializedShortHeaders {H U : Nat} {b : PackedSourceInterface.Block H}
    (p : PackedSourceInterface.Plan (U := U) b) : List Nat :=
  (List.ofFn (fun t => serializedShortTask p t)).flatMap
    (fun xs => xs.length :: xs)

def emitShortHeaders {H U : Nat} {b : PackedSourceInterface.Block H}
    (p : PackedSourceInterface.Plan (U := U) b) : Code :=
  emitOutput (serializedShortHeaders p)

-- Replay the actual wide machine at each prefix length.  This deliberately
-- expensive reference trace checks the states observable from runMachine:
-- halt status, accumulated sign and listed memory locations at each tick.
-- It does NOT record fetch/pc or individual RAM accesses and is not the
-- article's linear-sized tile verifier.
structure Snapshot where
  tick : Nat
  halted : Option Bool
  negative : Bool
  memory : List Nat
  deriving DecidableEq, Repr

def observedRun (w : Nat) (code : Code) (inputs : Array (Array Nat))
    (steps : Nat) (addresses : List Nat) : List Snapshot :=
  let words := (code.toList.flatMap encodeInstruction).toArray
  (List.range (steps+1)).map fun tick =>
    let r := runMachine w code.size words inputs tick none
    ⟨tick,r.1,r.2.2,addresses.map (fun a => (r.2.1 (BitVec.ofNat w a)).toNat)⟩

def checkObservedRun (w : Nat) (code : Code) (inputs : Array (Array Nat))
    (steps : Nat) (addresses : List Nat) (announced : List Snapshot) : Bool :=
  announced == observedRun w code inputs steps addresses

theorem observedReplay :
    observedRun 5 #[wi 3 0 7 0, wi 1 0 0 0] #[] 2 [0] =
      [⟨0,none,false,[0]⟩,⟨1,none,false,[7]⟩,⟨2,some true,false,[7]⟩] := by decide

theorem malformedTrace :
    checkObservedRun 5 #[wi 3 0 7 0, wi 1 0 0 0] #[] 2 [0]
      [⟨0,none,false,[0]⟩,⟨1,none,false,[6]⟩,⟨2,some true,false,[7]⟩] = false :=
  by decide

#print axioms observedReplay
#print axioms malformedTrace
#print axioms emitShortHeaders
#print axioms parseSetting
#print axioms railSame
#print axioms railDisagree
#print axioms railAcrossWords
#print axioms generatedOutput
#print axioms repeatedRead
#print axioms unscaledMain
end EnePaper.FixedControllerProgram
