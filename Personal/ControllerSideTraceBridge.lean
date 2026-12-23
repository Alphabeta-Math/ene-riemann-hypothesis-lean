import Personal.UniversalControllerSourceInterface
import Personal.PackedSourceInterface
import Lean.Elab.Tactic.Omega

/-! §A.9 "A fixed program" and "Verifying the exterior map".
Partial interface of the actual registered interpreter, not a compiler or trace verifier.
The source specifies a planning algorithm, not its bit-level encoding in this
local machine. No claim that arbitrary code below implements that algorithm. -/
noncomputable section
open Classical
namespace EnePaper.ControllerSideTraceBridge
open UniversalControllerSourceInterface

/-- Actual finite code field of the deterministic machine. This serializer is
a local representation of the registered four-word instruction encoding. -/
def paddedCode (l : Nat) (c : Code) : Bits (programBits l) :=
  let words := (c.toList.flatMap encodeInstruction).toArray
  fun i => (words.getD (i.val / width l) 0).testBit (i.val % width l)

abbrev Selector := Σ n : Nat, Bits n

/-- The branch tag is a local canonical representation; the article specifies
one identity selector and a canonical selector per retained setting, not the tag. -/
def publicIdentity : Selector := ⟨1, fun _ => false⟩

def publicSetting (payload : Selector) : Selector :=
  ⟨payload.1 + 1, fun i => if i.val = 0 then true else bit payload.2 (i.val - 1)⟩

/-- These are independent choice domains, not two views of one selector. -/
structure SideChoice (descriptorBits : Nat) where
  old : Selector
  descriptor : Bits descriptorBits

def sideInitialization (l : Nat) (parameters : List Nat) {yLen : Nat}
    (Y : Bits yLen) (x : Bits (programBits l)) (old : Selector) :
    Array (Array Nat) :=
  #[(parameters ++ [yLen]).toArray, pack (width l) Y, pack (width l) x,
    #[old.1] ++ pack (width l) old.2]

/-- Specialize the independently supplied initialization code x to its own
padded code u only after constructing the planning algorithm. This executes
the controller, never a factor program emitted in its output memory. -/
def sideController (l m : Nat) (parameters : List Nat) {yLen : Nat}
    (Y : Bits yLen) (u : Bits (programBits l)) (old : Selector) :=
  runSource l u (sideInitialization l parameters Y u old) m none

theorem sideController_eq (l m : Nat) (parameters : List Nat) {yLen : Nat}
    (Y : Bits yLen) (u : Bits (programBits l)) (old : Selector) :
    sideController l m parameters Y u old = controllerRun l m parameters Y u old.2 := rfl

theorem initialized_selfCode (l : Nat) (parameters : List Nat) {yLen : Nat}
    (Y : Bits yLen) (u : Bits (programBits l)) (old : Selector) :
    (sideInitialization l parameters Y u old).getD 2 #[] = pack (width l) u := rfl

/-- Validity of the exterior summand, including exact exponent matching,
using the actual controller and configuration evaluator. Planner realization
and checking of the chronological/sorted trace are separate unproved links. -/
def sideValid {l H exterior U nRail nShared yLen : Nat}
    (D m E lam T r s : Nat) (parameters : List Nat)
    (acc : Accelerator H exterior) (Y : Bits yLen) (u : Bits (programBits l))
    (j₀ : Int) (choice : SideChoice acc.1) : Prop :=
  let run := sideController l m parameters Y u choice.old
  let read := configRead l acc choice.descriptor
  yLen ≤ D ∧ choice.old.1 ≤ m ∧
    legalControllerRun (l := l) (U := U) (nRail := nRail) (nShared := nShared)
      E H lam T r s run ∧
    read 0 = true ∧ controllerExponent run.2.1 + configExponent l read = j₀

/-- A public setting has three coordinates, distinct from the old selector.
The finite source-defined domains of xi and tau1, their validity and exponent
calculation must come from the compressed main-task generator. The following
record only preserves the coordinates; it does not create valid settings. -/
structure PublicCoordinates (Xi Tau₁ : Type) where
  j₀ : Int
  xi : Xi
  tau₁ : Tau₁

def publicAndOld {Xi Tau₁ : Type} {n : Nat}
    (v : PublicCoordinates Xi Tau₁) (choice : SideChoice n) :=
  (v, choice)

theorem publicAndOld_old {Xi Tau₁ : Type} {n : Nat}
    (v : PublicCoordinates Xi Tau₁) (choice : SideChoice n) :
    (publicAndOld v choice).2.old = choice.old := rfl

/-- Transmitted accelerator setting bits from the actual configuration
circuit; the exponent and validity outputs precede these bits. -/
def acceleratorPins {l H exterior : Nat} (acc : Accelerator H exterior)
    (descriptor : Bits acc.1) : Data acc.2.1 H :=
  fun v lane => configRead l acc descriptor
    (2 + (3 * scaleH l + 1) + v.val * H + lane.val)

/-- The actual per-factor unsigned auxiliary suffix and sparse control words
are read from the old controller run and the fixed planner run, not from
the public selector encoding. -/
def sideOutputs {l H U nRail nShared groups auxWidth yLen : Nat}
    (m Q cr cs w planWork : Nat) (planner : Code)
    (parameters description : List Nat) (Y : Bits yLen)
    (u : Bits (programBits l)) (old : Selector) :=
  let run := sideController l m parameters Y u old
  let plan := plannerRun (U := U) (nRail := nRail) (nShared := nShared) w planWork
    planner parameters description (railOwner run.2.1) (sharedOwner U nRail run.2.1)
  (controllerLength run.2.1,
    auxiliary (groups := groups) (H := H) U nRail nShared auxWidth run.2.1,
    railControls U Q nRail nShared cr H plan.2,
    sharedControls U nRail nShared cr cs H plan.2)

/-- Exact old-task signs from the short-word interpreter, retaining
its paid input and unused-guess checks. Not a lowering into runSource. -/
def shortTaskSign {H U Q : Nat} {b : PackedSourceInterface.Block H}
    (plan : PackedSourceInterface.Plan (U := U) b)
    (short keyLimit : Nat) (dict : PackedSourceInterface.Dictionary)
    (x : PackedSourceInterface.Interval (U := U) b → Bits Q)
    (path : PackedSourceInterface.Paths plan short)
    (task : Fin (PackedSourceInterface.tasksOf plan)) : Int :=
  PackedSourceInterface.taskFactor plan short keyLimit dict x path task

-- The source's exponent cut, not a compressor setting generator.
def retainedExponent (E : Nat) (j' : Int) : Prop :=
  -(30 * (E : Int)) ≤ j' ∧ j' < 20 * (E : Int)

def identityData (p : Nat) (row col : Bits p) : Rat := if row = col then 1 else 0

/-- Input-array bit at its global offset. Two copies, each lambda-padded,
followed by zero tail. The source's message strings are included in w;
message-substring padding constraints belong to the missing task generator. -/
def copiedBit {ell : Nat} (lam : Nat) (message : Bits ell) (i : Nat) :=
  if i < 2 * lam then bit message (i % lam) else false

theorem firstCopy {ell lam : Nat} (message : Bits ell) (i : Nat) (hi : i < lam) :
    copiedBit lam message i = bit message i := by
  unfold copiedBit
  rw [if_pos (by omega), Nat.mod_eq_of_lt hi]

theorem secondCopy {ell lam : Nat} (message : Bits ell) (i : Nat) (hi : i < lam) :
    copiedBit lam message (lam + i) = bit message i := by
  unfold copiedBit
  rw [if_pos (by omega)]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]

theorem copyTail {ell lam : Nat} (message : Bits ell) (i : Nat) (hi : 2 * lam ≤ i) :
    copiedBit lam message i = false := by simp [copiedBit, Nat.not_lt.mpr hi]

theorem withinCopyPadding {ell lam : Nat} (message : Bits ell) (i : Nat)
    (hi : i < lam) (hpad : ell ≤ i) : copiedBit lam message i = false := by
  rw [firstCopy message i hi]
  simp [bit, Nat.not_lt.mpr hpad]

theorem copiedData_eq {ell lam nShared H : Nat}
    (message : Bits ell) (v : Fin nShared) (lane : Fin H) :
    sharedData (lam := lam) message v lane = copiedBit lam message (v.val * H + lane.val) := rfl

/-- Original-side and shared pin coordinates from the actual planner output
record (the same row and column routing destination). -/
def railLocation (H p r : Nat) (dest lane : Nat) (col : Bool) : Nat × Nat × Nat :=
  let f := dest / r
  (f / H, (if col then p else 0) + (dest % r) * H + lane, f % H)

def sharedLocation (H p s : Nat) (dest lane : Nat) : Nat × Nat × Nat :=
  let f := dest / s
  (f / H, 2 * p + (dest % s) * H + lane, f % H)

theorem railSides (H p r dest lane : Nat) :
    (railLocation H p r dest lane true).1 = (railLocation H p r dest lane false).1 ∧
    (railLocation H p r dest lane true).2.1 =
      p + (railLocation H p r dest lane false).2.1 ∧
    (railLocation H p r dest lane true).2.2 = (railLocation H p r dest lane false).2.2 := by
  simp [railLocation, Nat.add_assoc]

def factorPins {H : Nat} (P : Nat) (place : Fabric) (placeInputs placeOutputs : Nat)
    (pinState : Data (placeInputs + place.size) H) (group replica : Nat) : Bits P :=
  fun i => placedOutput place placeInputs placeOutputs P pinState group i.val replica

/-- The original disjoint pin field zero gap in the registered placement.
This concerns the pre-output routing specification, not a proof that a
fabric realizes it. -/
theorem specifiedGap {H nRail nShared groups auxWidth : Nat}
    (P p pw r s : Nat)
    (input : Data (2 * nRail + nShared + groups * auxWidth) H)
    (g i replica : Nat) (hlo : 2 * p + pw ≤ i) (hhi : i < P - auxWidth) :
    placedPin (groups := groups) (auxWidth := auxWidth) P p pw r s input g i replica = false := by
  unfold placedPin
  simp [show ¬ i < p by omega, show ¬ i < 2 * p by omega,
    Nat.not_lt.mpr hlo, show ¬ P - auxWidth ≤ i by omega]

theorem specifiedAux {H nRail nShared groups auxWidth : Nat}
    (P p pw r s : Nat)
    (input : Data (2 * nRail + nShared + groups * auxWidth) H)
    (g j replica : Nat) (hdisj : 2 * p + pw ≤ P - auxWidth) :
    placedPin (groups := groups) (auxWidth := auxWidth) P p pw r s
      input g (P - auxWidth + j) replica =
        signal input (2 * nRail + nShared + g * auxWidth + j) replica := by
  unfold placedPin
  simp [show ¬ P - auxWidth + j < p by omega,
    show ¬ P - auxWidth + j < 2 * p by omega,
    show ¬ P - auxWidth + j < 2 * p + pw by omega,
    show P - auxWidth ≤ P - auxWidth + j by omega]

/-- Both the signed machine evaluator and the trivalent contraction consume
the same pin assignment. Their equality requires the paper's realization
theorem and is not asserted here. -/
def machineFactor (l P L : Nat) (x : Bits P) : Rat :=
  factorValue l P L (factorProgram (l := l) x) (factorData l x)

def graphFactor {P : Nat} (graph : SignedGraph 1 P) (x : Bits P) : Rat :=
  signedValue graph (fun i _ => x i)

theorem machineFactor_suffix {l H groups auxWidth P : Nat}
    (L : Nat) (aux : Data (groups * auxWidth) H) (g : Fin groups) (replica : Fin H)
    (x : Bits P) (ha : programBits l ≤ auxWidth) (hp : auxWidth ≤ P)
    (suffix : ∀ j : Fin auxWidth, x ⟨P - auxWidth + j.val, by omega⟩ =
      signal aux (g.val * auxWidth + j.val) replica.val) :
    machineFactor l P L x =
      factorValue l P L (loadedFromAux (l := l) aux g replica) (factorData l x) := by
  unfold machineFactor
  rw [loadedFromAux_eq aux g replica x ha hp suffix]

#print axioms paddedCode
#print axioms acceleratorPins
#print axioms shortTaskSign
#print axioms sideController_eq
#print axioms initialized_selfCode
#print axioms sideValid
#print axioms sideOutputs
#print axioms firstCopy
#print axioms secondCopy
#print axioms copyTail
#print axioms withinCopyPadding
#print axioms copiedData_eq
#print axioms railSides
#print axioms publicAndOld_old
#print axioms specifiedGap
#print axioms specifiedAux
#print axioms machineFactor_suffix
end EnePaper.ControllerSideTraceBridge
