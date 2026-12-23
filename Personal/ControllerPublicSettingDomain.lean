import Personal.GraphFactorBinding
import Personal.FixedControllerProgram
import Personal.PackedPhaseCompiler
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Interval

/- Antoine-Auguste Le Blanc, paper.tex §§A.5 Reports and tasks, A.9 Separating
the long sum, Packing the instructions, A fixed program (CC BY 4.0).
Partial SOURCE specification. No wide-machine realization or compression
coverage is presumed. Inspiration (OpenAI math, Apache-2.0, revision
25d68c071b4859f800ddbe07a3d51f37830104d2): inspected GridSelector
(84715a0385aac3453ea3af9be32f3c44b9c672c0, body/read/encode/decode),
GridDescription (99685adddaa4a041b1d4df9bdb86aa6580252be3, code/input/text_at),
GridDistributed (a140b8833dc42b1e1c15b6b2634acd45673ec335, cellFactor, distributed),
GridNativeDistribution (eaec0639fb54ddccb3116d66375b5d0697ff1559, native_distribution),
VPVNP/CompressorBlockProgram (548a4c271843d9e02612ddcab641d3a56569f93f,
initial/shrink/refresh/script), BorderVNP/RoutingISAEvaluator
(5e40b28f94a600dfde64f3e065837cb38acdb8f9, evaluate/route/select/assemble).
Independent use: separate tagged finite public and private indices, fixed graph
and code before choice, use occurrence-indexed contractions, ordered packing.
No imports/copied proofs; native distribution's realization hypotheses not used.
-/
namespace EnePaper.ControllerPublicSettingDomain
open UniversalControllerSourceInterface ControllerSideTraceBridge
open FixedControllerProgram RoutedGraphCompiler
set_option autoImplicit false

-- Finite selector lengths preserve the length field itself. In particular,
-- two different old encodings giving identical output pins remain two terms.
abbrev OldIndex (m descriptorBits : Nat) :=
  (Σ n : Fin (m+1), Bits n.val) × Bits descriptorBits
def oldChoice {m d : Nat} (i : OldIndex m d) : SideChoice d :=
  ⟨⟨i.1.1.val,i.1.2⟩,i.2⟩

abbrev PublicIndex (shape : ReportShape) := Bits (payloadSize shape)
def publicSelector (shape : ReportShape) (i : PublicIndex shape) : Selector :=
  publicSetting ⟨payloadSize shape,i⟩

-- Declared summaries store exactly the public quantities used to compute
-- the exponent, not the exponent as a freely chosen scalar.
structure RoundSummary where
  histogramExponents : List Int
  digitLevels : List Nat
  widths : List Nat
  deriving DecidableEq, Repr

def exponentDelta (r : RoundSummary) : Int :=
  r.histogramExponents.sum + (r.digitLevels.map Int.ofNat).sum

def computedExponent (j₀ : Int) (rs : List RoundSummary) : Int :=
  j₀ + (rs.map exponentDelta).sum

def summaryWords (w : Nat) (rs : List RoundSummary) : List Nat :=
  rs.flatMap fun r =>
    [r.histogramExponents.length] ++
    r.histogramExponents.map (fun i => (BitVec.ofInt w i).toNat) ++
    [r.digitLevels.length] ++ r.digitLevels ++ [r.widths.length] ++ r.widths

-- Canonical fixed-width global summary, including the permitted zero tail.
-- Length prefixes and unsigned levels/widths must fit before encoding.
-- Signed histograms must round-trip as signed words, not merely modulo 2^w.
def summaryEncoding (w words : Nat) (rs : List RoundSummary) : Option (List Nat) :=
  let raw := summaryWords w rs
  if w = 0 || raw.length > words ||
    !(raw.all (· < 2^w)) ||
    !(rs.all fun r => r.histogramExponents.all fun z =>
      (BitVec.ofInt w z).toInt == z) then none
  else some (raw ++ List.replicate (words - raw.length) 0)

-- Finite decoder of the aggregate exponent records. Each list is
-- length-prefixed; only a zero tail is allowed after exactly N rounds.
def takeRecord (ws : List Nat) : Option (List Nat × List Nat) := do
  let n ← ws.head?
  let tail := ws.drop 1
  if n ≤ tail.length then some (tail.take n,tail.drop n) else none

def readRound (w : Nat) (ws : List Nat) : Option (RoundSummary × List Nat) := do
  let (es,tail) ← takeRecord ws
  let (ds,tail) ← takeRecord tail
  let (ls,tail) ← takeRecord tail
  pure (⟨es.map (fun n => (BitVec.ofNat w n).toInt),ds,ls⟩,tail)

def readRounds (w : Nat) : Nat → List Nat → Option (List RoundSummary × List Nat)
  | 0, ws => some ([],ws)
  | n+1, ws => do
    let (record,rest) ← readRound w ws
    let (records,rest) ← readRounds w n rest
    pure (record::records,rest)

def decodeSummary (shape : ReportShape) (D V E N : Nat) (v : PublicIndex shape) :
    Option (Int × List RoundSummary) := do
  if shape.width = 0 || payloadSize shape > D || (parsedExponent shape v).natAbs > V^4 then none else
  let (rs,tail) ← readRounds shape.width N (xiWords shape v)
  if tail.all (· == 0) &&
    summaryEncoding shape.width shape.globalWords rs == some (xiWords shape v) then
    let j := computedExponent (parsedExponent shape v) rs
    if -(30 * (E : Int)) ≤ j ∧ j < 20 * (E : Int) then some (j,rs) else none
  else none

-- The aggregate exponent check is exactly the decoded canonical report.
-- Using the same decoder prevents a second, inconsistent padding test and
-- excludes modulo aliases of unrepresentable declared signed integers.
-- This still does not generate the missing multi-phase reports.
def exponentCheck (shape : ReportShape) (D V E N : Nat) (v : PublicIndex shape)
    (rs : List RoundSummary) : Prop :=
  decodeSummary shape D V E N v =
    some (computedExponent (parsedExponent shape v) rs, rs)

theorem decodeSummary_computed (shape : ReportShape) (D V E N : Nat)
    (v : PublicIndex shape) (rs : List RoundSummary) (j : Int)
    (h : decodeSummary shape D V E N v = some (j,rs)) :
    j = computedExponent (parsedExponent shape v) rs := by
  unfold decodeSummary at h
  split at h
  · simp at h
  · cases hr : readRounds shape.width N (xiWords shape v) with
    | none => simp [hr] at h
    | some result =>
      rcases result with ⟨records,tail⟩
      rw [hr] at h
      change (if tail.all (· == 0) &&
        summaryEncoding shape.width shape.globalWords records == some (xiWords shape v) then
          if -(30 * (E : Int)) ≤ computedExponent (parsedExponent shape v) records ∧
            computedExponent (parsedExponent shape v) records < 20 * (E : Int) then
            some (computedExponent (parsedExponent shape v) records, records)
          else none
        else none) = some (j,rs) at h
      split at h
      · split at h
        · have he := Option.some.inj h
          cases he
          rfl
        · simp at h
      · simp at h

theorem exponentCheck_decoded (shape : ReportShape) (D V E N : Nat)
    (v : PublicIndex shape) (rs : List RoundSummary) (j : Int)
    (h : decodeSummary shape D V E N v = some (j,rs)) :
    exponentCheck shape D V E N v rs := by
  unfold exponentCheck
  rw [← decodeSummary_computed shape D V E N v rs j h, h]

-- Actual finite candidate domain satisfying exponent and canonical
-- aggregate report encoding. It deliberately does not assert feasibility
-- of local reports or existence of their source plan.
noncomputable def exponentCandidates (shape : ReportShape) (D V E N : Nat) :
    Finset (PublicIndex shape) := by
  classical
  exact Finset.univ.filter fun v => (decodeSummary shape D V E N v).isSome

-- A fixed set of source intervals, ordered by the common graph. Slot number
-- is the original interval position, not a fresh port guess.
def railPairs {H U : Nat} (c : Compiled H U) : List (Nat × Nat) :=
  c.intervalOrder.filterMap fun (role,idx,iv) =>
    if role == .row then some (idx,iv.2.val) else none

-- Pay task work and all incident messages and descriptions before assigning
-- any factor. The plan is the actual registered short Plan; this routine is
-- its outer allocator only, not the compressor that constructs the Plan.
structure Load where
  work : Nat
  incident : Nat
  description : Nat
  rails : List Nat
  deriving DecidableEq, Repr

def coordinates (x : Load) : List Nat :=
  [x.work,x.incident,x.description] ++ x.rails

-- Finite exact rational bin boundaries. With ratio >1, one may supply
-- a sufficient bound; the check below rejects an insufficient bound.
def bin (num den bound x : Nat) : Option Nat :=
  if x = 0 then some 0 else
  if num ≤ den || den == 0 then none else
    ((List.range (bound+1)).find? fun j =>
      x*den^(j+1) < num^(j+1)).map (·+1)

def jointClass (num den bound : Nat) (load : Load) : Option (List Nat) :=
  (coordinates load).mapM (bin num den bound)

-- Classes in fixed lexicographic order, task IDs in their original order.
-- Restart the factor cycle for each occupied class.
def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => if a == b then lexLE as bs else a < b

def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if le x y then x::y::ys else y::insertSorted le x ys

def referenceSort {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  xs.foldr (insertSorted le) []

def cyclicAllocate (num den bound T : Nat) (loads : List Load) :
    Option (List (Nat × Nat)) := do
  if T = 0 then none else
  let classes ← loads.mapM (jointClass num den bound)
  let ordered := referenceSort (fun a b => lexLE a.1 b.1) classes.zipIdx
  let (_,_,out) := ordered.foldl
    (fun (previous,k,out) (cls,t) =>
      let j := if previous == some cls then k else 0
      (some cls,j+1,out++[(t,j%T)]))
    (none,0,[])
  pure (referenceSort (fun a b => a.1 ≤ b.1) out)

-- Every rail interval owns both ends. Move whole pairs from the first
-- currently excessive factor to the first deficient factor, without
-- moving its task. Keep original and new factor so forwarding is explicit.
structure RailAssignment where
  index : Nat
  position : Nat
  task : Nat
  original : Nat
  current : Nat
  deriving DecidableEq, Repr

def railCount (xs : List RailAssignment) (pos factor : Nat) : Nat :=
  (xs.filter fun x => x.position == pos && x.current == factor).length

def moveOne (T quota pos : Nat) (xs : List RailAssignment) :
    Option (List RailAssignment) := do
  let excess ← (List.range T).find? fun f => railCount xs pos f > quota
  let deficit ← (List.range T).find? fun f => railCount xs pos f < quota
  let rail ← xs.find? fun x => x.position == pos && x.current == excess
  pure (xs.map fun x => if x.index == rail.index && x.position == pos then
    {x with current := deficit} else x)

def balancePosition (T quota pos : Nat) (xs : List RailAssignment) :
    List RailAssignment :=
  (List.range xs.length).foldl (fun a _ => (moveOne T quota pos a).getD a) xs

def balanceRails (T quota U : Nat) (xs : List RailAssignment) :
    Option (List RailAssignment) :=
  let balanced := (List.range U).foldl (fun a j => balancePosition T quota j a) xs
  if (List.range U).all (fun j => (List.range T).all
    (fun f => railCount balanced j f == quota)) then some balanced else none

-- Message bits indexed by their occurrence, not their value; rail
-- forwarding has one message per end.
inductive MessageKind where
  | wire (wire : Nat)
  | rail (index position : Nat) (col : Bool)
  deriving DecidableEq, Repr
structure Message where
  sender : Nat
  receiver : Nat
  kind : MessageKind
  width : Nat
  deriving DecidableEq, Repr

def forwardMessages (Q : Nat) (xs : List RailAssignment) : List Message :=
  xs.flatMap fun x => if x.current == x.original then [] else
    [⟨x.current,x.original,.rail x.index x.position false,Q⟩,
     ⟨x.current,x.original,.rail x.index x.position true,Q⟩]

def pairMessageBits (xs : List Message) (i j : Nat) :
    List (Option (MessageKind × Nat)) :=
  (xs.filter fun x => x.sender == i && x.receiver == j).flatMap fun m =>
    (List.range m.width).map fun k => some (m.kind,k)

def paddedPair (H : Nat) (xs : List Message) (i j : Nat) :
    List (Option (MessageKind × Nat)) :=
  let bs := pairMessageBits xs i j
  bs ++ List.replicate ((H-bs.length%H)%H) none

def orderedWires (H T : Nat) (xs : List Message) :
    List (Option (MessageKind × Nat)) :=
  (List.range T).flatMap fun i =>
    (List.range T).flatMap fun j => paddedPair H xs i j

def incidentWidth (xs : List Message) (f : Nat) : Nat :=
  (xs.map fun m => (if m.sender == f then m.width else 0) +
    (if m.receiver == f then m.width else 0)).sum

def checkedSchedule (H T lam pw : Nat) (xs : List Message) : Prop :=
  H > 0 ∧ T > 0 ∧ (∀ m ∈ xs, m.sender < T ∧ m.receiver < T) ∧
  (orderedWires H T xs).length ≤ lam ∧
  (∀ f : Fin T, incidentWidth xs f ≤ lam/T ∧
    ((List.range T).map (fun j => (paddedPair H xs f j).length +
      (paddedPair H xs j f).length)).sum < pw)

-- A plan's physical paid header is canonical for its argument order.
def checkedPaid {H U : Nat} {b : PackedSourceInterface.Block H}
    (p : PackedSourceInterface.Plan (U := U) b) (Q short cap : Nat) : Prop :=
  short > 0 ∧ PackedPlanOrigin.wellConnected p ∧
  ∀ t : Fin (PackedSourceInterface.tasksOf p),
    let (code,header,work,args) := PackedSourceInterface.taskOf p t
    let lengths := args.map (PackedPlanOrigin.argLength p Q)
    let payload := header.drop (3+2*lengths.length)
    header = PackedSourceInterface.taskHeader short payload lengths ∧
    -- Every physical word, including counts, cost, lengths, argument
    -- offsets and arbitrary payload, must survive paidInput without truncation.
    header.all (· < 2^short) = true ∧
    PackedSourceInterface.legalCode short code ∧
    PackedSourceInterface.taskInputBits p Q short t < work ∧ work ≤ cap

-- Find the actual owner of a registered token. This may fail on a
-- malformed plan; no replacement owner is invented. wellConnected
-- (checked separately) ensures that the first match is the sole match.
noncomputable def tokenTask {H U : Nat} {b : PackedSourceInterface.Block H}
    (p : PackedSourceInterface.Plan (U := U) b)
    (token : PackedSourceInterface.Token (U := U) b (PackedSourceInterface.wiresOf p)) :
    Option (Fin (PackedSourceInterface.tasksOf p)) := by
  classical
  exact (List.ofFn id : List (Fin (PackedSourceInterface.tasksOf p))).find?
    (fun t => decide (token ∈ (PackedSourceInterface.taskOf p t).2.2.2))

def assignedFactor (owners : List (Nat × Nat)) (task : Nat) : Option Nat :=
  (owners.find? fun a => a.1 == task).map Prod.snd

-- Graph-paired row/column intervals must enter the same original task.
noncomputable def railAssignments {H U : Nat} (c : Compiled H U)
    (p : PackedSourceInterface.Plan (U := U) c.base) (owners : List (Nat × Nat)) :
    Option (List RailAssignment) := do
  let rows := c.intervalOrder.filter fun (role,_,_) => role == .row
  rows.mapM fun (_,idx,iv) => do
    let (_,_,jv) ← c.intervalOrder.find? fun (role,j,jv) =>
      role == .col && j == idx && jv.2 == iv.2
    let t ← tokenTask p (.inl iv)
    let t' ← tokenTask p (.inl jv)
    if t != t' then none else
      let f ← assignedFactor owners t.val
      pure ⟨idx,iv.2.val,t.val,f,f⟩

noncomputable def planMessages {H U : Nat} {b : PackedSourceInterface.Block H}
    (p : PackedSourceInterface.Plan (U := U) b) (owners : List (Nat × Nat)) :
    Option (List Message) :=
  (List.ofFn id : List (Fin (PackedSourceInterface.wiresOf p))).mapM fun e => do
    let a ← tokenTask p (.inr (e,false))
    let b ← tokenTask p (.inr (e,true))
    let i ← assignedFactor owners a.val
    let j ← assignedFactor owners b.val
    pure ⟨i,j,.wire e.val,PackedSourceInterface.lengthOf p e⟩

-- Count each incidence, including both endpoints at the same factor.
-- Physical code, header, argument index/offset and allowance are paid.
noncomputable def taskLoad {H U : Nat} (c : Compiled H U)
    (p : PackedSourceInterface.Plan (U := U) c.base) (short allowance : Nat)
    (t : Fin (PackedSourceInterface.tasksOf p)) : Load := by
  classical
  let (code,header,cap,args) := PackedSourceInterface.taskOf p t
  let incident := (args.map fun arg => match arg with
    | .inl _ => 0
    | .inr (e,_) => PackedSourceInterface.lengthOf p e).sum
  let rails := (List.range U).map fun j =>
    (c.intervalOrder.filter fun (role,_,iv) =>
      role == .row && iv.2.val == j && decide (.inl iv ∈ args)).length
  exact ⟨cap,incident,short*(4*code.length+header.length+2*args.length)+allowance,rails⟩

structure Packing where
  owners : List (Nat × Nat)
  rails : List RailAssignment
  messages : List Message
  wireOrder : List (Option (MessageKind × Nat))
  deriving Repr

-- Deterministic packing of a given registered main plan. When side-tile
-- tasks become available, their incident/cap/header records must enter
-- the same joint allocation, not an independent factor cycle.
noncomputable def packMain {H U Q : Nat} (c : Compiled H U)
    (p : PackedSourceInterface.Plan (U := U) c.base)
    (size : U*Q=H) (num den bound T quota short allowance lam pw taskCap : Nat) : Option Packing := by
  classical
  exact do
    if allowance = 0 ∨ ¬ checkedPaid p Q short taskCap ∨
      ¬ GraphFactorBinding.scheduleAdmissible c size p short then none else
    let loads := List.ofFn (taskLoad c p short allowance)
    let owners ← cyclicAllocate num den bound T loads
    let old ← railAssignments c p owners
    let rails ← balanceRails T quota U old
    let wires ← planMessages p owners
    let all := wires ++ forwardMessages Q rails
    if checkedSchedule H T lam pw all then
      pure ⟨owners,rails,all,orderedWires H T all⟩
    else none

-- The padded string length for each pair fixes which factor owns the
-- corresponding bundle in each physical copy. Include same-factor pairs.
def activeBundleOwners (H T : Nat) (xs : List Message) (receiverCopy : Bool) : List Nat :=
  (List.range T).flatMap fun i =>
    (List.range T).flatMap fun j =>
      List.replicate ((paddedPair H xs i j).length/H) (if receiverCopy then j else i)

-- Physical shared array: sender prefix in the first lambda-bit field,
-- receiver prefix in the second, then unused slots. A zero tail is real
-- capacity, assigned to the first factor still below quota.
def sharedBundleOwners (H T lam nShared quota : Nat) (xs : List Message) :
    Option (List Nat) := do
  if H = 0 || lam%H != 0 || 2*(lam/H) > nShared || nShared != T*quota then none else
  let left := activeBundleOwners H T xs false
  let right := activeBundleOwners H T xs true
  if left.length > lam/H || right.length > lam/H then none else
  let fixed := left.map some ++ List.replicate (lam/H-left.length) none ++
    right.map some ++ List.replicate (lam/H-right.length) none ++
    List.replicate (nShared-2*(lam/H)) none
  let used := fixed.filterMap id
  let remaining ← (List.range T).mapM fun f =>
    if used.count f > quota then none else some (List.replicate (quota-used.count f) f)
  let (result,rest) ← fixed.foldlM (fun (result,rest) a =>
    match a with
    | some f => some (result++[f],rest)
    | none => match rest with
      | [] => none
      | f::fs => some (result++[f],fs)) ([],remaining.flatten)
  if rest.isEmpty then some result else none

def packedRailOwners (nRail U : Nat) (rails : List RailAssignment) :
    Option (List Nat) :=
  ((List.range U).flatMap fun j => (List.range nRail).map fun i => (j,i)).mapM fun (j,i) =>
    (rails.find? fun r => r.index == i && r.position == j).map RailAssignment.current

-- Run the actual registered route planner on the physical ownership data
-- for a packed schedule. This computes its output order and sparse controls.
-- The input is already determined; no new public selector or routing guess.
noncomputable def packedRouter {U nRail nShared : Nat}
    (H T lam railQuota sharedQuota w cap : Nat) (planner : Code)
    (parameters description : List Nat) (pack : Packing) :
    Option (Nat → Nat) := by
  classical
  exact do
    let rail ← packedRailOwners nRail U pack.rails
    let shared ← sharedBundleOwners H T lam nShared sharedQuota pack.messages
    let ro := fun (j : Fin U) (i : Fin nRail) => rail[j.val*nRail+i.val]!
    let so := fun (i : Fin nShared) => shared[i.val]!
    if legalOwners T railQuota sharedQuota ro so then
      let result := plannerRun w cap planner parameters description ro so
      if result.1 = some true then some result.2 else none
    else none

theorem sharedOwnersExample :
    sharedBundleOwners 2 2 4 6 3 [⟨1,0,.wire 0,1⟩] =
      some [1,0,0,0,1,1] := by decide

-- Source initial phase: build all original coset tasks from the same block,
-- with one message per original arc/source-high interval. Incoming high
-- intervals are displaced by the arc's XOR shift. This is the initial
-- graph language, before regularization and N rounds, not a retained plan.
def initialWire {H U : Nat} {b : PackedSourceInterface.Block H}
    (e : Fin (PackedSourceInterface.linkCount b)) (j : Fin U) :
    Fin (PackedSourceInterface.linkCount b * U) :=
  ⟨e.val*U+j.val, by
    calc
      e.val*U+j.val < e.val*U+U := Nat.add_lt_add_left j.isLt _
      _ = (e.val+1)*U := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ PackedSourceInterface.linkCount b * U := Nat.mul_le_mul_right U e.isLt⟩

def initialTaskId {H U : Nat} {b : PackedSourceInterface.Block H}
    (v : Fin (PackedSourceInterface.baseSize b)) (j : Fin U) :
    Fin (PackedSourceInterface.baseSize b * U) :=
  ⟨v.val*U+j.val, by
    calc
      v.val*U+j.val < v.val*U+U := Nat.add_lt_add_left j.isLt _
      _ = (v.val+1)*U := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ PackedSourceInterface.baseSize b * U := Nat.mul_le_mul_right U v.isLt⟩

-- Direct initial graph-to-plan compilation is executable once the base
-- and sizes are fixed. This task order uses typed original intervals.
noncomputable def initialArguments {H U : Nat} (c : Compiled H U)
    (Q : Nat) (v : Fin (PackedSourceInterface.baseSize c.base)) (j : Fin U) :
    List (PackedSourceInterface.Token (U := U) c.base (PackedSourceInterface.linkCount c.base*U)) := by
  classical
  let openArgs : List (PackedSourceInterface.Token (U := U) c.base (PackedSourceInterface.linkCount c.base*U)) := c.intervalOrder.filterMap fun (_,_,i) =>
    if i.1.val.1 = v ∧ i.2 = j then some (.inl i) else none
  let closedArgs : List (PackedSourceInterface.Token (U := U) c.base (PackedSourceInterface.linkCount c.base*U)) := (List.finRange (PackedSourceInterface.linkCount c.base)).flatMap fun e =>
    let source := PackedSourceInterface.endAt c.base (e,false)
    let dest := PackedSourceInterface.endAt c.base (e,true)
    let shift := (c.base.2.2.2.2.1 e).toNat/Q
    let opposite := j.val ^^^ shift
    (if source.1 = v then [.inr (initialWire e j,false)] else []) ++
    (if dest.1 = v then if hj : opposite < U then
       [.inr (initialWire e ⟨opposite,hj⟩,true)] else [] else [])
  exact openArgs ++ closedArgs

noncomputable def initialSkeleton {H U : Nat} (c : Compiled H U)
    (Q short work : Nat) : PackedSourceInterface.Plan (U := U) c.base := by
  classical
  exact ⟨PackedSourceInterface.linkCount c.base*U,fun _ => Q,
    PackedSourceInterface.baseSize c.base*U,fun t =>
    if hv : t.val/U < PackedSourceInterface.baseSize c.base then
      if hj : t.val%U < U then
        let args := initialArguments c Q ⟨t.val/U,hv⟩ ⟨t.val%U,hj⟩
        ([],PackedSourceInterface.taskHeader short [t.val/U,t.val%U] (args.map fun _ => Q),
          work,args)
      else ([],[],0,[])
    else ([],[],0,[])⟩

noncomputable def initialPlan {H U : Nat} (c : Compiled H U)
    (Q short keyLimit work wide : Nat) :
    Option (PackedSourceInterface.Plan (U := U) c.base) := by
  classical
  let p := initialSkeleton c Q short work
  let compile := fun t : Fin (PackedSourceInterface.tasksOf p) =>
    if hv : t.val/U < PackedSourceInterface.baseSize c.base then
      if hj : t.val%U < U then
        PackedPhaseCompiler.compileOriginalUnitCoset p t short keyLimit Q
          initialWire recordCode wide 64 ⟨t.val/U,hv⟩ ⟨t.val%U,hj⟩
      else none
    else none
  let result : Option (PackedSourceInterface.Plan (U := U) c.base) := if all : ∀ t, (compile t).isSome = true then
      some ⟨p.1,p.2.1,p.2.2.1,fun t =>
        ((compile t).get (all t),(PackedSourceInterface.taskOf p t).2)⟩
    else none
  exact result

-- One real shrink operation on the previous slot graph: report histogram
-- counts are public; the canonical representative term list here computes
-- only their declared aggregate widths/exponents, not private lane choices.
def histogramFromCounts (xs : List Nat) : PackedPhaseCompiler.HistogramGuess :=
  ⟨(xs.zipIdx).flatMap (fun (count,i) => List.replicate count i),xs⟩

def shrinkFromReports (g : PackedPhaseCompiler.SlotGraph)
    (widths : List (List Nat)) (m : Nat)
    (catalog : List PackedPhaseCompiler.TemplateDirection)
    (histograms : List (List Nat)) :
    Option PackedPhaseCompiler.ShrinkResult := do
  let demand ← PackedPhaseCompiler.shrinkingDemands g widths
  PackedPhaseCompiler.substitute demand m catalog (histograms.map histogramFromCounts)

def shrinkSummary (r : PackedPhaseCompiler.ShrinkResult) (levels : List Nat) : RoundSummary :=
  ⟨r.substitutionReports.flatMap PackedPlanOrigin.SubstitutionReport.histogramExponents,
    levels,r.fields.map PackedPhaseCompiler.SupplyField.width⟩

-- The state before a shrink determines demands and widths; the report
-- specifies counts, not an arbitrary replacement plan or table. Level
-- bounds are checked here; level digit table checks live inside tasks.
def sourceShrink (g : PackedPhaseCompiler.SlotGraph) (widths : List (List Nat))
    (m digitBound : Nat) (catalog : List PackedPhaseCompiler.TemplateDirection)
    (histograms : List (List Nat)) (levels : List Nat) (announced : RoundSummary) : Prop :=
  ∃ result, shrinkFromReports g widths m catalog histograms = some result ∧
    (∀ level ∈ levels, level < digitBound) ∧ announced = shrinkSummary result levels

-- Actual side-valid predicate additionally requires successful planner
-- execution (the original bridge only checks legal old ownership).
def sideAdmitted {l H ext U nRail nShared yLen : Nat}
    (D m E lam T r s w planWork : Nat) (parameters description : List Nat)
    (planner : Code) (Y : Bits yLen) (u : Bits (programBits l))
    (acc : Accelerator H ext) (j₀ : Int) (i : OldIndex m acc.1) : Prop :=
  let choice := oldChoice i
  let old := sideController l m parameters Y u choice.old
  let planned := plannerRun (U := U) (nRail := nRail) (nShared := nShared)
    w planWork planner parameters description (railOwner old.2.1) (sharedOwner U nRail old.2.1)
  sideValid (U := U) (nRail := nRail) (nShared := nShared)
    D m E lam T r s parameters acc Y u j₀ choice ∧ planned.1 = some true

-- The common compiled graph fixes the actual pin interval ordering.
-- Access via the unique typed port match, with explicit coverage.
def exactPinCover {H U : Nat} (c : Compiled H U) : Prop :=
  ∀ i : PackedSourceInterface.Interval (U := U) c.base,
    (GraphFactorBinding.originalIndex c i).isSome = true

def commonInputs {H U Q : Nat} (c : Compiled H U)
    (cover : exactPinCover c)
    (size : U*Q = H) (read : Pin → Fin H → Bool)
    (iv : PackedSourceInterface.Interval (U := U) c.base) : Bits Q :=
  GraphFactorBinding.graphInput c size cover read iv

-- Indexed actual old-run exterior sum of the registered signed short
-- contraction, for this same common graph and this specified plan.
-- This is the definition of L applied to a Plan, not a proof that a Plan
-- is issued by the full compressor. There is no F from Z.
noncomputable def exteriorOnPlan {l H ext U Q nRail nShared groups auxWidth yLen : Nat}
    (c : Compiled H U) (cover : exactPinCover c) (size : U*Q = H)
    (p : PackedSourceInterface.Plan (U := U) c.base)
    (short keyLimit : Nat) (dict : PackedSourceInterface.Dictionary)
    (D m E lam T r s cr cs w planWork : Nat) (parameters description : List Nat)
    (planner : Code) (Y : Bits yLen) (u : Bits (programBits l))
    (acc : Accelerator H ext) (j₀ : Int) (row col : Data nRail H) : Rat := by
  classical
  exact sum (fun i : OldIndex m acc.1 =>
    if sideAdmitted (U := U) (nRail := nRail) (nShared := nShared)
      D m E lam T r s w planWork parameters description planner Y u acc j₀ i then
      (unscaledMain p short keyLimit dict
        (commonInputs c cover size (pinData (U := U) (nShared := nShared)
          (groups := groups) (auxWidth := auxWidth) m Q cr cs w planWork lam
          planner parameters description Y u acc (oldChoice i) row col)) : Rat)
    else 0)

-- Identity branch exact zero selector payload, exponent and shared length.
def identityBranch (p : Nat) (r c : Bits p) : Selector × Int × Nat × Rat :=
  (publicIdentity,0,0,identityData p r c)

theorem readRoundExample :
    readRounds 8 1 [2,2,255,1,7,1,12,0] =
      some ([⟨[2,-1],[7],[12]⟩],[0]) := by decide

theorem badRoundExample :
    readRounds 8 1 [3,2,255] = none := by decide

theorem oldChoiceLength {m d : Nat} (i : OldIndex m d) :
    (oldChoice i).old.1 = i.1.1.val := rfl

theorem exponentExample : computedExponent (-4) [⟨[2,-1],[7],[12]⟩] = 4 := by decide
theorem equalClassCycle : cyclicAllocate 3 2 5 2
    [⟨2,1,1,[1]⟩,⟨2,1,1,[1]⟩,⟨2,1,1,[1]⟩] =
    some [(0,0),(1,1),(2,0)] := by decide
theorem bothEndsAndPadding :
    orderedWires 4 2 (forwardMessages 1 [⟨0,0,0,0,1⟩]) =
      [some (.rail 0 0 false,0),some (.rail 0 0 true,0),none,none] := by decide
theorem sameFactorWire :
    orderedWires 2 1 [⟨0,0,.wire 4,1⟩] = [some (.wire 4,0),none] := by decide
theorem balancedExample :
    balanceRails 2 1 1 [⟨0,0,0,0,0⟩,⟨1,0,1,0,0⟩] =
      some [⟨0,0,0,0,1⟩,⟨1,0,1,0,0⟩] := by decide

-- Both independent reviewers' zero-tail examples now agree.
def zeroPadded3 : PublicIndex ⟨3,4,0⟩ := fun _ => false
def zeroPadded4 : PublicIndex ⟨4,4,0⟩ := fun _ => false
theorem zeroPadded3Accepted :
    decodeSummary ⟨3,4,0⟩ 15 1 1 1 zeroPadded3 = some (0,[⟨[],[],[]⟩]) ∧
    exponentCheck ⟨3,4,0⟩ 15 1 1 1 zeroPadded3 [⟨[],[],[]⟩] := by unfold exponentCheck; decide
theorem zeroPadded4Accepted :
    decodeSummary ⟨4,4,0⟩ 20 1 1 1 zeroPadded4 = some (0,[⟨[],[],[]⟩]) ∧
    exponentCheck ⟨4,4,0⟩ 20 1 1 1 zeroPadded4 [⟨[],[],[]⟩] := by unfold exponentCheck; decide

def signedFixture : PublicIndex ⟨4,5,0⟩ :=
  fun i => ([0,1,15,0,0,0] : List Nat)[i.val/4]!.testBit (i.val%4)
def nonzeroTailFixture : PublicIndex ⟨4,5,0⟩ :=
  fun i => ([0,1,15,0,0,1] : List Nat)[i.val/4]!.testBit (i.val%4)
theorem signedFixtureAccepted :
    decodeSummary ⟨4,5,0⟩ 24 1 1 1 signedFixture = some (-1,[⟨[-1],[],[]⟩]) ∧
    exponentCheck ⟨4,5,0⟩ 24 1 1 1 signedFixture [⟨[-1],[],[]⟩] := by unfold exponentCheck; decide
theorem signedAliasRejected :
    summaryEncoding 4 5 [⟨[15],[],[]⟩] = none ∧
    ¬ exponentCheck ⟨4,5,0⟩ 24 1 1 1 signedFixture [⟨[15],[],[]⟩] := by unfold exponentCheck; decide
theorem nonzeroTailRejected :
    decodeSummary ⟨4,5,0⟩ 24 1 1 1 nonzeroTailFixture = none := by decide
theorem zeroWidthRejected :
    decodeSummary ⟨0,4,0⟩ 0 1 1 1 (fun _ => false) = none := by decide

def zeroPortBlock : PackedSourceInterface.Block 2 :=
  ⟨0,Fin.elim0,0,fun e => Fin.elim0 e.1,Fin.elim0,Fin.elim0⟩
def headerFixture (short payload work : Nat) :
    PackedSourceInterface.Plan (U := 0) zeroPortBlock :=
  ⟨0,Fin.elim0,1,fun _ =>
    ([],PackedSourceInterface.taskHeader short [payload] [],work,[])⟩

theorem malformedHeader2Rejected : ¬ checkedPaid (headerFixture 2 4 17) 0 2 17 := by
  intro h
  have a := (h.2.2 ⟨0,by decide⟩).2.1
  revert a
  decide
theorem malformedHeader3Rejected : ¬ checkedPaid (headerFixture 3 8 13) 1 3 13 := by
  intro h
  have a := (h.2.2 ⟨0,by decide⟩).2.1
  revert a
  decide
theorem fittingHeaderAccepted : checkedPaid (headerFixture 5 4 21) 0 5 21 := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [PackedPlanOrigin.wellConnected, headerFixture, zeroPortBlock,
      PackedSourceInterface.tasksOf, PackedSourceInterface.wiresOf,
      PackedSourceInterface.taskOf, PackedSourceInterface.OpenPort]
  · intro t
    fin_cases t
    simp [headerFixture, PackedSourceInterface.taskHeader,
      PackedSourceInterface.legalCode, PackedSourceInterface.taskInputBits]
theorem inadequateCapRejected : ¬ checkedPaid (headerFixture 5 4 21) 0 5 20 := by
  intro h
  have a := (h.2.2 ⟨0,by decide⟩).2.2.2.2
  revert a
  decide

-- Here the cost and count fields fit; only a raw payload word overflows.
theorem payloadOverflowRejected : ¬ checkedPaid (headerFixture 5 32 21) 0 5 21 := by
  intro h
  have a := (h.2.2 ⟨0,by decide⟩).2.1
  revert a
  decide
theorem zeroShortRejected : ¬ checkedPaid (headerFixture 0 0 1) 0 0 1 := by
  intro h
  exact (by decide : ¬ 0 > 0) h.1

#print axioms summaryEncoding
#print axioms decodeSummary
#print axioms exponentCheck
#print axioms decodeSummary_computed
#print axioms exponentCheck_decoded
#print axioms zeroPadded3Accepted
#print axioms zeroPadded4Accepted
#print axioms signedFixtureAccepted
#print axioms signedAliasRejected
#print axioms nonzeroTailRejected
#print axioms zeroWidthRejected
#print axioms malformedHeader2Rejected
#print axioms malformedHeader3Rejected
#print axioms fittingHeaderAccepted
#print axioms inadequateCapRejected
#print axioms payloadOverflowRejected
#print axioms zeroShortRejected
#print axioms initialPlan
#print axioms sourceShrink
#print axioms packMain
#print axioms packedRouter
#print axioms exponentCandidates
#print axioms sharedOwnersExample
#print axioms computedExponent
#print axioms cyclicAllocate
#print axioms balanceRails
#print axioms checkedPaid
#print axioms sideAdmitted
#print axioms exteriorOnPlan
#print axioms bothEndsAndPadding
#print axioms sameFactorWire
#print axioms balancedExample
end EnePaper.ControllerPublicSettingDomain
