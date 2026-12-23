import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/- Partial §A.7 definition interface. Generic parameters specialize to the literal
   registered BoundedRoutingRoundsAndCost Point g, Column g, Bits g and Slot g.
   No existence, deterministic history generation, or paper theorem is supplied. -/
namespace EnePaper.RoutingControlInterface

abbrev LinkKind := Sum Bool Bool
def columnKind : LinkKind := .inl false
def fixedKind : LinkKind := .inl true
def tileKind : LinkKind := .inr false
def probeKind : LinkKind := .inr true
abbrev Channel (Point : Type) := Point × Point × LinkKind
abbrev Traffic (Point : Type) := Channel Point → Nat
abbrev Round (Point : Type) := Traffic Point × Traffic Point × Traffic Point
abbrev Event (Point : Type) := Sum (Round Point) (Sum (Traffic Point) (Traffic Point))
abbrev State (Demand Column Point : Type) :=
  (Demand → Nat) × (Column → Nat) × Int × List (Event Point)

def roundTraffic {P : Type} (r : Round P) : Traffic P := r.1 + r.2.1 + r.2.2
def purchaseOf {P : Type} : Event P → Option (Traffic P)
  | .inr (.inl p) => some p
  | _ => none
def load {P : Type} : Event P → Traffic P
  | .inl r => roundTraffic r
  | .inr (.inr b) => b
  | .inr (.inl _) => 0
def purchaseIndex {P : Type} (history : List (Event P)) (i : Nat) : Nat :=
  (history.take i |>.filterMap purchaseOf).length
def tagRound {P : Type} (history : List (Event P)) (i : Nat) (c : Channel P) : Nat :=
  if c.2.2 = probeKind then purchaseIndex history i else 0

-- Ordered ordinary, high and low bundles, including explicit event and channel keys.
structure Bundle (P : Type) where
  eventIndex : Nat
  component : Nat
  channel : Channel P
  width : Nat

def eventBundles {P : Type} (channels : List (Channel P)) (i : Nat)
    (e : Event P) : List (Bundle P) :=
  channels.flatMap fun c =>
    if c.2.2 = tileKind || c.2.2 = probeKind then
      match e with
      | .inl (b,h,l) => [⟨i,0,c,b c⟩,⟨i,1,c,h c⟩,⟨i,2,c,l c⟩]
      | .inr (.inr b) => [⟨i,0,c,b c⟩]
      | .inr (.inl _) => []
    else []
def historyBundles {P : Type} (channels : List (Channel P))
    (history : List (Event P)) : List (Bundle P) :=
  (history.zipIdx).flatMap fun (e,i) => eventBundles channels i e

-- Per-tag-round channel ordering is an explicit encoding choice. Completeness
-- of the supplied channel enumeration and source slot allocation is separate.
def linkBundles {P : Type} [DecidableEq P] (history : List (Event P))
    (bs : List (Bundle P)) (r : Nat) (c : Channel P) : List (Bundle P) :=
  bs.filter fun b => b.channel = c && tagRound history b.eventIndex c = r

abbrev BitRef := Nat × Nat × Nat -- event, component, bit within that bundle
def bundleBits {P : Type} (b : Bundle P) : List BitRef :=
  (List.range b.width).map fun k => (b.eventIndex,b.component,k)

def concatBits {P : Type} (bs : List (Bundle P)) : List BitRef :=
  bs.flatMap bundleBits
def wordCount (w n : Nat) : Nat := (n + w - 1) / w
def paidLength (w n : Nat) : Nat := wordCount w n * w
def paddedBits (w : Nat) (xs : List BitRef) : List (Option BitRef) :=
  xs.map some ++ List.replicate (paidLength w xs.length - xs.length) none

def slotWords (w : Nat) (xs : List BitRef) : List (List (Option BitRef)) :=
  (List.range (wordCount w xs.length)).map fun i =>
    ((paddedBits w xs).drop (i*w)).take w

-- The literal occupiesSlots existential has this witness type/properties.
-- This projection takes the existing witness explicitly, never selects one.
def validSlotEnds {P Slot TagRound : Type} (links : Finset (Channel P))
    (r : TagRound) (round : Slot → TagRound) (point : Bool → Slot → P)
    (ends : ↥links → Slot × Slot) : Prop :=
  Function.Injective (fun c => (ends c).1) ∧
  Function.Injective (fun c => (ends c).2) ∧
  ∀ c, round (ends c).1 = r ∧ round (ends c).2 = r ∧
    point false (ends c).1 = c.val.1 ∧ point true (ends c).2 = c.val.2.1

-- Realization of a word is contextual in its link; none is paid zero padding.
def wordValue (payload : BitRef → Bool) (word : List (Option BitRef)) (i : Nat) : Bool :=
  ((word[i]?).join.map payload).getD false

structure Transport where
  sourceSlot : Nat
  targetSlot : Nat
  payload : List (Option BitRef)
-- Explicit allocations on the two sides, not inferred from existential occupiesSlots.
structure SlotList where
  sourceSlots : List Nat
  targetSlots : List Nat
  transports : List Transport

def largerSide (s : SlotList) : Nat := max s.sourceSlots.length s.targetSlots.length
def binLoad (bin : List SlotList) : Nat := (bin.map largerSide).sum
def nextFitStep (capacity : Nat) (acc : List (List SlotList) × List SlotList)
    (s : SlotList) : List (List SlotList) × List SlotList :=
  if binLoad acc.2 + largerSide s ≤ capacity then (acc.1,acc.2 ++ [s])
  else if acc.2.isEmpty then (acc.1,[s])
  else (acc.1 ++ [acc.2],[s])
def nextFit (capacity : Nat) (ss : List SlotList) : List (List SlotList) :=
  let (done,current) := ss.foldl (nextFitStep capacity) ([],[])
  if current.isEmpty then done else done ++ [current]
def listFits (capacity : Nat) (ss : List SlotList) : Prop :=
  ∀ s ∈ ss, largerSide s * 2 ≤ capacity
def actualTransports (bin : List SlotList) : List Transport :=
  bin.flatMap SlotList.transports
def batchSize (g : Nat) : Nat := 2 ^ (g-1)
def batch (g : Nat) (ts : List Transport) (i : Nat) : List Transport :=
  (ts.drop (i*batchSize g)).take (batchSize g)
def batches (g reserved : Nat) (bin : List SlotList) : List (List Transport) :=
  (List.range reserved).map (batch g (actualTransports bin))
def enabled (ts : List Transport) : Bool := !ts.isEmpty
def enabledCount (bs : List (List Transport)) : Nat := (bs.filter enabled).length

-- Both compacted lists use the agreed transport order; original slot numbers
-- are retained as explicit outputs of each side's compaction.
def sourceOrder (ts : List Transport) := ts.map Transport.sourceSlot
def targetOrder (ts : List Transport) := ts.map Transport.targetSlot
def sourceCompaction (ts : List Transport) (i : Nat) := (sourceOrder ts)[i]?
def targetCompaction (ts : List Transport) (i : Nat) := (targetOrder ts)[i]?
def matchingAddress (_ts : List Transport) (i : Nat) : Nat := i
-- In compacted order the same transport supplies both ends, and unused
-- indices are zero and matched in order. The child ID selects link payload.
def childWord (payload : Transport → BitRef → Bool) (ts : List Transport)
    (i bit : Nat) : Bool :=
  match ts[i]? with
  | none => false
  | some t => wordValue (payload t) t.payload bit
abbrev TagPins (g w : Nat) :=
  (Fin (2 ^ g) × Fin w) ⊕ ((Fin (2 ^ g) × Fin w) ⊕ (Fin (2 ^ g) × Fin g))
def childPins (g w : Nat) (payload : Transport → BitRef → Bool)
    (ts : List Transport) : TagPins g w → Bool
  | .inl (i,j) => childWord payload ts i.val j.val
  | .inr (.inl (i,j)) => childWord payload ts i.val j.val
  | .inr (.inr (i,j)) => Nat.testBit (matchingAddress ts i.val) j.val

-- Explicit source link allocations: source/target slot lists are supplied,
-- checked against the number of padded words. No existential slot selection.
def compileLink {P : Type} (w : Nat) (bs : List (Bundle P))
    (src dst : List Nat) : Option SlotList :=
  let words := slotWords w (concatBits bs)
  if src.length = words.length && dst.length = words.length then
    some ⟨src,dst, (src.zip (dst.zip words)).map (fun (a,b,z) => ⟨a,b,z⟩)⟩
  else none
-- Specialization to a selected registered link: choose a fixed actual
-- word-slot allocator (two sides) for the witnessed slot pair.
def compileSelectedLink {P Slot : Type} [DecidableEq P]
    (w r : Nat) (history : List (Event P)) (channels : List (Channel P))
    (c : Channel P) (ends : Slot × Slot)
    (alloc : Bool → Slot → List Nat) : Option SlotList :=
  compileLink w (linkBundles history (historyBundles channels history) r c)
    (alloc false ends.1) (alloc true ends.2)
def bundleOffset {P : Type} (bs : List (Bundle P)) (i : Nat) : Nat :=
  ((bs.take i).map Bundle.width).sum

-- Sparse compaction (source lemma): cheapest advised neighbor, index tie-break,
-- raise price, displace owner and append the displaced input to FIFO queue.
-- Output capacities, degree/expansion, fuel bound and successful completion
-- are not proved. Failure is explicit, not an assigned fallback.
structure CompactionState where
  owners : Nat → Option Nat
  price : Nat → Nat
  queue : List Nat

def cheapest (price : Nat → Nat) (ns : List Nat) : Option Nat :=
  ns.foldl (fun best x =>
    match best with
    | none => some x
    | some b => if (price x < price b) || (price x == price b && x < b)
                then some x else some b) none

def compactStep (adj : Nat → List Nat) (s : CompactionState) :
    Option CompactionState :=
  match s.queue with
  | [] => some s
  | x :: rest => do
    let y ← cheapest s.price (adj x)
    pure ⟨fun o => if o=y then some x else s.owners o,
          fun o => if o=y then s.price o+1 else s.price o,
          rest ++ (s.owners y).toList⟩
def compactRun (adj : Nat → List Nat) : Nat → CompactionState → Option CompactionState
  | 0, s => if s.queue.isEmpty then some s else none
  | k+1, s => (compactStep adj s).bind (compactRun adj k)
def compact (adj : Nat → List Nat) (fuel : Nat) (active : List Nat) :
    Option CompactionState :=
  compactRun adj fuel ⟨fun _ => none,fun _ => 0,active⟩
-- An output index with the source/target's active input owner determines the
-- actual word. Unused output indices are matched in increasing index order.
def activeAt (side : Transport → Nat) (ts : List Transport)
    (s : CompactionState) (i : Nat) : Option Transport := do
  let owner ← s.owners i
  ts.find? (fun t => side t == owner)
def unused (capacity : Nat) (s : CompactionState) : List Nat :=
  (List.range capacity).filter (fun i => (s.owners i).isNone)
def compactedAddress (capacity : Nat) (ts : List Transport)
    (src dst : CompactionState) (i : Nat) : Option Nat :=
  match activeAt Transport.targetSlot ts dst i with
  | some t => (List.range capacity).find? (fun j =>
      src.owners j == some t.sourceSlot)
  | none => do
      let k ← (unused capacity dst).idxOf? i
      (unused capacity src)[k]?
def compactedWord (side : Transport → Nat) (payload : Transport → BitRef → Bool)
    (ts : List Transport) (s : CompactionState) (i j : Nat) : Bool :=
  match activeAt side ts s i with
  | none => false
  | some t => wordValue (payload t) t.payload j

-- Option-valued tag settings reject missing address rather than silently
-- interpreting it as a valid permutation. Graph and layout are parameters.
def compactedPins (g w : Nat) (payload : Transport → BitRef → Bool)
    (ts : List Transport) (src dst : CompactionState) :
    TagPins g w → Option Bool
  | .inl (i,j) => some (compactedWord Transport.sourceSlot payload ts src i.val j.val)
  | .inr (.inl (i,j)) => some (compactedWord Transport.targetSlot payload ts dst i.val j.val)
  | .inr (.inr (i,j)) =>
      (compactedAddress (2^g) ts src dst i.val).map (fun a => a.testBit j.val)

structure Descriptor where
  exponentIncrements : List Int
  highWidths : List Nat
  lowWidths : List Nat
  totalWeightedLength : Nat
  crossLength : Nat
  tileProbeLength : Nat
  enabledChildren : Nat

def flagCheck (d : Descriptor) (bs : List (List Transport)) : Bool :=
  enabledCount bs == d.enabledChildren

-- Exact projections of the registered final state. Routed high/low code
-- widths below are NOT the pre-routing corrected widths in the descriptor.
def historyOf {D C P : Type} (v : State D C P) := v.2.2.2
def scalarOf {D C P : Type} (v : State D C P) := v.2.2.1
def inventoryOf {D C P : Type} (v : State D C P) := v.2.1
def channelLoad {P : Type} (history : List (Event P)) (c : Channel P) : Nat :=
  (history.map (fun e => load e c)).sum
def eventWeighted {P : Type} (M : Nat) (cs : List (Channel P))
    (e : Event P) : Nat :=
  (cs.map (fun c => load e c *
    (if c.2.2 = columnKind then M else if c.2.2 = fixedKind then 0 else 1))).sum
def historyWeighted {P : Type} (M : Nat) (cs : List (Channel P))
    (history : List (Event P)) : Nat :=
  (history.map (eventWeighted M cs)).sum
def fixedBins (capacity count : Nat) (ss : List SlotList) :
    Option (List (List SlotList)) :=
  let bins := nextFit capacity ss
  if bins.length ≤ count then some (bins ++ List.replicate (count-bins.length) [])
  else none

-- First-child call-port settings with the exact registered TagPins + flag
-- shape. This is not a constructed Block.Socket-to-wire layout.
def childCall (g w : Nat) (payload : Transport → BitRef → Bool)
    (ts : List Transport) (src dst : CompactionState) :
    TagPins g w ⊕ Unit → Option Bool
  | .inr () => some (enabled ts)
  | .inl p => if enabled ts then compactedPins g w payload ts src dst p
              else some (childPins g w payload [] p)

theorem childCall_flag (g w : Nat) (payload : Transport → BitRef → Bool)
    (ts : List Transport) (src dst : CompactionState) :
    childCall g w payload ts src dst (.inr ()) = some (enabled ts) := rfl

-- Registered trace memory access record, preserving serial gaps. This is a
-- literal chronological record view, not a compiler from the above control.
abbrev RAMEvent (w : Nat) := BitVec w × BitVec w × Option (BitVec w)
def recordMatches {w timeWidth : Nat} (a : BitVec (2+3*w+timeWidth))
    (serial : Nat) (e : RAMEvent w) : Prop :=
  a.getLsbD 0 = true ∧ a.getLsbD 1 = e.2.2.isSome ∧
  BitVec.extractLsb' 2 w a = e.1 ∧
  (BitVec.extractLsb' (2+w) timeWidth a).toNat = serial ∧
  BitVec.extractLsb' (2+w+timeWidth) w a = e.2.1 ∧
  BitVec.extractLsb' (2+2*w+timeWidth) w a = e.2.2.getD e.2.1
def serial (initCount slots row slot : Nat) : Nat := initCount + row*slots + slot
def chronRecords {w : Nat} (slots : Nat) (init : List (RAMEvent w))
    (rows : List (List (RAMEvent w))) : List (Nat × RAMEvent w) :=
  init.zipIdx.map (fun (e,i) => (i,e)) ++
  rows.zipIdx.flatMap (fun (es,i) => es.zipIdx.map (fun (e,j) =>
    (serial init.length slots i j,e)))

theorem enabled_nil : enabled [] = false := rfl
theorem enabled_cons (t : Transport) (ts : List Transport) :
    enabled (t::ts) = true := rfl
theorem childWord_empty (payload : Transport → BitRef → Bool) (i j : Nat) :
    childWord payload [] i j = false := rfl
theorem child_data_equal (g w : Nat) (payload : Transport → BitRef → Bool)
    (ts : List Transport) (i : Fin (2^g)) (j : Fin w) :
    childPins g w payload ts (.inl (i,j)) =
    childPins g w payload ts (.inr (.inl (i,j))) := rfl
theorem disabled_address (g w : Nat) (payload : Transport → BitRef → Bool)
    (i : Fin (2^g)) (j : Fin g) :
    childPins g w payload [] (.inr (.inr (i,j))) = i.val.testBit j.val := rfl
theorem flagCheck_iff (d : Descriptor) (bs : List (List Transport)) :
    flagCheck d bs = true ↔ enabledCount bs = d.enabledChildren := by
  simp [flagCheck]
#print axioms childCall_flag
#print axioms compact
#print axioms compactedPins
#print axioms compileLink
#print axioms historyBundles
#print axioms chronRecords
#print axioms recordMatches
#print axioms fixedBins
#print axioms enabled_nil
#print axioms enabled_cons
#print axioms childWord_empty
#print axioms child_data_equal
#print axioms disabled_address
#print axioms flagCheck_iff
end EnePaper.RoutingControlInterface
