import Personal.RoutedGraphCompiler

/- Source: Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
   Sources/paper.tex, §A.5 Compression; §A.9 Verifying the exterior map and
   Packing the instructions. CC BY 4.0.
   Independently written adaptation of design ideas of OpenAI/math, Apache-2.0,
   pinned revision 25d68c071b4859f800ddbe07a3d51f37830104d2:
   Hierarchy/GridWiringNetwork.lean c67720db8961fde7986b245c540224f329bb5cbe
     source/copyRow/edgeRow: typed source addresses and original row records;
   Hierarchy/FactorPinIntervals.lean 4b6c1fbc070088a97d067a7d8e5a9dc122e655a2
     intervalBits/stream/Layout/slot: ordered original bits and paid offsets;
   Hierarchy/ProbeRouteOccurrences.lean 1e7266d029f69a7f6d5b47e5034ebaff440c1052
     RouteOccurrence: dependent occurrence position, not edge set;
   Computability/VPVNP/SlotGraph.lean 83249abceb571b7792fe0f9d1fcd84db95add586
     actualGraph: paired typed edge endpoints, here with XOR lane shift.
   Also inspected GridDescription (99685adddaa4a041b1d4df9bdb86aa6580252be3),
   GridSelector (84715a0385aac3453ea3af9be32f3c44b9c672c0),
   GridNativeDistribution (eaec0639fb54ddccb3116d66375b5d0697ff1559),
   GridDistributed (a140b8833dc42b1e1c15b6b2634acd45673ec335):
   their tape mounting, canonical history and native execution/factor
   correspondence require further implementation and proof. None imported,
   no theorem assumed. This module binds a supplied compression plan and
   factor assignment to a compiled common graph; not a compression planner. -/
namespace EnePaper.GraphFactorBinding
open PackedSourceInterface
open RoutedGraphCompiler
set_option autoImplicit false

abbrev LanePort {H : Nat} (b : Block H) := PackedSourceInterface.Port b × Fin H

def shiftedLane {H : Nat} (pow : H = 2 ^ Nat.log2 H)
    (lane : Fin H) (d : BitVec (Nat.log2 H)) : Fin H :=
  ⟨((BitVec.ofNat (Nat.log2 H) lane.val) ^^^ d).toNat,
    lt_of_lt_of_eq ((BitVec.ofNat (Nat.log2 H) lane.val) ^^^ d).isLt pow.symm⟩

def firstEnd {H : Nat} (b : Block H) (e : Fin (linkCount b)) (lane : Fin H) :
    LanePort b := (endAt b (e,false),lane)

def secondEnd {H : Nat} (b : Block H) (pow : H = 2 ^ Nat.log2 H)
    (e : Fin (linkCount b)) (lane : Fin H) : LanePort b :=
  (endAt b (e,true), shiftedLane pow lane (b.2.2.2.2.1 e))

abbrev OriginalBit {H U : Nat} (c : Compiled H U) := Fin c.pinOrder.size × Fin H

def originalPort {H U : Nat} (c : Compiled H U) (a : OriginalBit c) : LanePort c.base :=
  ((c.pinOrder[a.1.val]'a.1.isLt).2.val,a.2)

def originalAddress {H U : Nat} (c : Compiled H U) (a : OriginalBit c) : Nat :=
  a.1.val * H + a.2.val

def intervalOf {H U : Nat} (c : Compiled H U) (i : Fin c.pinOrder.size) (j : Fin U) :
    Interval (U := U) c.base := ((c.pinOrder[i.val]'i.isLt).2,j)

def intervalBits {H U Q : Nat} (c : Compiled H U) (size : U*Q=H)
    (i : Fin c.pinOrder.size) (j : Fin U) : List (OriginalBit c) :=
  List.ofFn fun k : Fin Q => (i,⟨j.val*Q+k.val,by
    calc
      j.val*Q+k.val < j.val*Q+Q := Nat.add_lt_add_left k.isLt _
      _ = (j.val+1)*Q := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ U*Q := Nat.mul_le_mul_right Q j.isLt
      _ = H := size⟩)

-- Signed row records are evaluated by exactly the registered table machine.
def rowRecord {H U : Nat} (c : Compiled H U)
    (wide : Nat) (v : Fin (baseSize c.base)) (lane : Fin H) : List Nat :=
  PackedPlanOrigin.rowTable c.base recordCode wide 64 v lane.val

-- Every wire and original bit has a distinct address, even where its values
-- agree with another address. No arbitrary constants substituted for pins.
abbrev SourceBit {H U : Nat} (c : Compiled H U) :=
  (Fin (linkCount c.base) × Fin H) ⊕ OriginalBit c

def uses {H U : Nat} (c : Compiled H U) (pow : H = 2 ^ Nat.log2 H)
    (a : SourceBit c) : List (LanePort c.base) :=
  match a with
  | .inl (e,l) => [firstEnd c.base e l,secondEnd c.base pow e l]
  | .inr b => [originalPort c b]

def sources {H U : Nat} (c : Compiled H U) : List (SourceBit c) :=
  ((List.finRange (linkCount c.base)).flatMap fun e =>
    (List.finRange H).map fun l => Sum.inl (e,l)) ++
  ((List.finRange c.pinOrder.size).flatMap fun i =>
    (List.finRange H).map fun l => Sum.inr (i,l))

def sourceHits {H U : Nat} (c : Compiled H U) (pow : H = 2 ^ Nat.log2 H)
    (p : LanePort c.base) : List (SourceBit c) :=
  (sources c).filter fun a => (uses c pow a).contains p

def rowSources {H U : Nat} (c : Compiled H U) (pow : H = 2 ^ Nat.log2 H)
    (v : Fin (baseSize c.base)) (lane : Fin H) : Option (List (SourceBit c)) :=
  (List.finRange (valence c.base v)).mapM fun j => match sourceHits c pow (⟨v,j⟩,lane) with
    | [a] => some a
    | _ => none

-- The original interval lookup must match the block's actual typed port.
-- Invalid or duplicated pin table entries are rejected.
def originalIndex {H U : Nat} (c : Compiled H U)
    (i : Interval (U := U) c.base) : Option (Fin c.pinOrder.size) :=
  match (List.finRange c.pinOrder.size).filter
    (fun j => decide (intervalOf c j i.2 = i)) with
  | [j] => some j
  | _ => none

abbrev Occurrence {H U : Nat} {b : Block H} (p : Plan (U := U) b) :=
  Σ t : Fin (tasksOf p), Fin (taskOf p t).2.2.2.length

def tokenAt {H U : Nat} {b : Block H} {p : Plan (U := U) b} (o : Occurrence p) :
    Token (U := U) b (wiresOf p) := (taskOf p o.1).2.2.2.get o.2

def occurrences {H U : Nat} {b : Block H} (p : Plan (U := U) b) :
    List (Occurrence p) :=
  (List.finRange (tasksOf p)).flatMap fun t =>
    (List.finRange (taskOf p t).2.2.2.length).map fun j => ⟨t,j⟩

def paidStart {H U : Nat} {b : Block H} {p : Plan (U := U) b}
    (Q short : Nat) (o : Occurrence p) : Nat :=
  PackedPlanOrigin.argumentStart p Q short o.1 o.2.val

def paidWidth {H U : Nat} {b : Block H} {p : Plan (U := U) b}
    (Q : Nat) (o : Occurrence p) : Nat := PackedPlanOrigin.argLength p Q (tokenAt o)

def occurrenceBits {H U Q : Nat} (c : Compiled H U) (size : U*Q=H)
    {p : Plan (U := U) c.base} (o : Occurrence p) : Option (List (OriginalBit c)) :=
  match tokenAt o with
  | .inl i => (originalIndex c i).map fun j => intervalBits c size j i.2
  | .inr _ => some []

def paidBitMap {H U Q : Nat} (c : Compiled H U) (size : U*Q=H)
    {p : Plan (U := U) c.base} (short : Nat) (o : Occurrence p) :
    Option (List (OriginalBit c × Nat)) :=
  (occurrenceBits c size o).map fun bs =>
    bs.zipIdx.map fun (b,k) => (b,paidStart Q short o+k)

-- One chosen owner per actual task, with order determined by the finite
-- source task order. Scheduling cannot substitute other task tensors.
def factorTasks {H U T : Nat} {b : Block H} {p : Plan (U := U) b}
    (owner : Fin (tasksOf p) → Fin T) (f : Fin T) : List (Fin (tasksOf p)) :=
  (List.finRange (tasksOf p)).filter fun t => owner t == f

def factorOccurrences {H U T : Nat} {b : Block H} {p : Plan (U := U) b}
    (owner : Fin (tasksOf p) → Fin T) (f : Fin T) : List (Occurrence p) :=
  (occurrences p).filter fun o => owner o.1 == f

def factorBits {H U Q T : Nat} (c : Compiled H U) (size : U*Q=H)
    {p : Plan (U := U) c.base} (owner : Fin (tasksOf p) → Fin T) (f : Fin T) :
    Option (List (OriginalBit c)) :=
  ((factorOccurrences owner f).mapM (occurrenceBits c size)).map List.flatten

def factorLoad {H U Q T : Nat} (c : Compiled H U)
    {p : Plan (U := U) c.base} (owner : Fin (tasksOf p) → Fin T)
    (short : Nat) (f : Fin T) : Nat × Nat × Nat :=
  let ts := factorTasks owner f
  ((ts.map fun t => (taskOf p t).2.2.1).sum,
   ((factorOccurrences owner f).map fun o => match tokenAt o with
      | .inl _ => 0 | .inr _ => paidWidth Q o).sum,
   (ts.map fun t => (taskOf p t).2.1.length*short).sum)

-- Registered paid input and task arguments are used without rebuilding a
-- path. Header cells precede every ordered occurrence.
def paidData {H U Q : Nat} {b : Block H} (p : Plan (U := U) b) (short : Nat)
    (x : Interval (U := U) b → Bits Q) (path : Paths p short)
    (o : Occurrence p) : List Bool :=
  ((paidInput p short x path o.1).drop (paidStart Q short o)).take (paidWidth Q o)

-- The input is read from the *original* graph pin table. A successful
-- lookup is required on every interval; there is no fabricated zero input.
def graphInput {H U Q : Nat} (c : Compiled H U) (size : U*Q=H)
    (covered : ∀ i : Interval (U := U) c.base, (originalIndex c i).isSome = true)
    (data : Pin → Fin H → Bool) (i : Interval (U := U) c.base) : Bits Q :=
  orderedIntervalData c size data ((originalIndex c i).get (covered i)) i.2

-- A field's original source data and paid address are recorded separately.
-- The same wire can occur at two ends; each has its own occurrence ordinal.
structure PaidField {H U : Nat} {b : Block H} (p : Plan (U := U) b) where
  occurrence : Occurrence p
  start : Nat
  width : Nat
  token : Token (U := U) b (wiresOf p)

def fields {H U : Nat} {b : Block H} (p : Plan (U := U) b)
    (Q short : Nat) (t : Fin (tasksOf p)) : List (PaidField p) :=
  (List.finRange (taskOf p t).2.2.2.length).map fun i =>
    let o : Occurrence p := ⟨t,i⟩
    ⟨o,paidStart Q short o,paidWidth Q o,tokenAt o⟩

def occurrencePin {H U : Nat} (c : Compiled H U)
    {p : Plan (U := U) c.base} (o : Occurrence p) : Option (Pin × Fin U) :=
  match tokenAt o with
  | .inr _ => none
  | .inl i => (originalIndex c i).map fun j => ((c.pinOrder[j.val]'j.isLt).1,i.2)

def railsAt {H U Q T : Nat} (c : Compiled H U)
    {p : Plan (U := U) c.base} (owner : Fin (tasksOf p) → Fin T)
    (f : Fin T) (j : Fin U) : Nat :=
  ((factorOccurrences owner f).filter fun o =>
    match occurrencePin c o with
    | some (pin,k) => pin.role == .row && k == j
    | none => false).length * Q

-- Before forwarding, row/column intervals at one rail paired source vertex
-- are assigned to the same task by wellConnected. The quotas below describe
-- the required final allocation if no forwarding is needed. They do not
-- implement redistribution of excess or deficient intervals. headerCap
-- counts only paid headers, not the full source description/cap overhead.
def finalQuotas {H U Q T : Nat} (c : Compiled H U)
    {p : Plan (U := U) c.base} (owner : Fin (tasksOf p) → Fin T)
    (pRail short workCap messageCap headerCap : Nat) : Prop :=
  pRail % H = 0 ∧
  (∀ f j, railsAt (Q := Q) c owner f j = (pRail/H)*Q) ∧
  (∀ f, let (w,m,d) := factorLoad (Q := Q) c owner short f
        w ≤ workCap ∧ m ≤ messageCap ∧ d ≤ headerCap)

-- Public validity is checked separately from evaluating a task; these are
-- necessary structural checks, not an assumed plan realization theorem.
def scheduleAdmissible {H U Q : Nat} (c : Compiled H U) (size : U*Q=H)
    (p : Plan (U := U) c.base) (short : Nat) : Prop :=
  PackedPlanOrigin.wellConnected p ∧
  (∀ i : Interval (U := U) c.base, (originalIndex c i).isSome = true) ∧
  (∀ o : Occurrence p, (occurrenceBits c size o).isSome = true) ∧
  (∀ t, legalCode short (taskOf p t).1 ∧
      taskInputBits p Q short t ≤ (taskOf p t).2.2.1)

def tinyNet : Net :=
  let (n,s) := exterior {} .row 0
  let (n,v) := n.vertex 2 equalityTable
  let n := n.consume s (v,0) 1
  let n := n.pin .col 0 (v,1)
  closeSignals n

def tinyTest : Bool :=
  match compileCommon (H := 2) 2 tinyNet with
  | none => false
  | some c =>
    (sources c).length == 6 &&
    (List.finRange (baseSize c.base)).all fun v =>
      (List.finRange 2).all fun lane =>
        (rowSources c (by decide) v lane).isSome

#eval tinyTest
example : tinyTest = true := by decide
example : (shiftedLane (H := 2) (by decide) 0 (1 : BitVec 1)).val = 1 := by decide

-- Concrete original-interval schedule on the exact shifted graph.
-- This tests indexing, not whether the all-in-one task computes a contraction.
def graphScheduleTest : Bool :=
  match compileCommon (H := 2) 2 tinyNet with
  | none => false
  | some c =>
    let p : Plan (U := 2) c.base :=
      ⟨0,Fin.elim0,1,fun _ => ([],[7],32,
        c.intervalOrder.map fun i => Sum.inl i.2.2)⟩
    let os := occurrences p
    let bs := factorBits (Q := 1) c (by decide) (p := p)
      (T := 1) (fun _ => 0) 0
    let ads := bs.map (List.map (originalAddress c))
    let starts := os.map (paidStart 1 4)
    let maps := os.mapM (paidBitMap (Q := 1) c (by decide) 4)
    ads == some [0,1,2,3] && starts == [4,5,6,7] &&
      (maps.map fun l => l.flatten.map (fun (b,k) => (originalAddress c b,k))) ==
        some [(0,4),(1,5),(2,6),(3,7)]

def graphRowTest : Bool :=
  match compileCommon (H := 2) 2 tinyNet with
  | none => false
  | some c => (List.finRange (baseSize c.base)).all fun v =>
    (List.finRange 2).all fun l => rowRecord c 8 v l == [1,0,0,1]

#eval graphRowTest
example : graphRowTest = true := by decide
#eval graphScheduleTest
example : graphScheduleTest = true := by decide

-- Separate fixture with repeated message token to test the occurrence
-- model itself. It is deliberately not an admissible plan.
def repeatedPlan : Plan (U := 1) (H := 2) (⟨0,Fin.elim0,0,fun e => Fin.elim0 e.1,
  Fin.elim0,Fin.elim0⟩) :=
  ⟨1,fun _ => 3,1,fun _ => ([],[9,8],64,[.inr (0,false),.inr (0,false)])⟩

def repeatTest : Bool :=
  (occurrences repeatedPlan).map (paidStart 2 4) == [8,11] &&
    (occurrences repeatedPlan).map (paidWidth 2) == [3,3]

def repeatPaidTest : Bool :=
  let path : Paths repeatedPlan 4 :=
    (fun _ j => j.val != 1, fun _ _ => false)
  (occurrences repeatedPlan).map
    (paidData repeatedPlan (Q := 2) 4 (fun _ _ => false) path) ==
      [[true,false,true],[true,false,true]]

example : repeatPaidTest = true := by decide
#eval repeatPaidTest
#eval repeatTest
example : repeatTest = true := by decide
#print axioms shiftedLane
#print axioms rowSources
#print axioms paidBitMap
#print axioms factorBits
#print axioms paidData
#print axioms scheduleAdmissible
#print axioms graphInput
#print axioms fields
#print axioms finalQuotas
end EnePaper.GraphFactorBinding
