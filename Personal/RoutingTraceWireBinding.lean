import Personal.RoutingControlInterface
import Mathlib.Data.Finset.Card

/- §A.7, Antoine-Auguste Le Blanc, The eñe product and the Riemann hypothesis,
   hexagon:2612.02867v1 (CC BY 4.0), archived paper.tex 8540–8655.
   Registered ReductionOfTaggedPermutations and TaggedCallTraceVerification
   use anonymous let-bound types. The aliases below lift their literal finite
   signatures, not an independently designed incidence model.
   This is only a partial layout checker, not a constructed retained block. -/
namespace EnePaper.RoutingTraceWireBinding
open RoutingControlInterface

abbrev BitsOf (n : Nat) := Fin n → Bool
abbrev CellPin (m g w N : Nat) :=
  (Fin m × TagPins g w) ⊕ ((Fin m × Fin N) × Bool)
abbrev CallSocket (a b g₁ w₁ g₂ w₂ : Nat) :=
  (Fin a × (TagPins g₁ w₁ ⊕ Unit)) ⊕ (Fin b × TagPins g₂ w₂)
abbrev GateSocket (gates : Nat) (arity : Fin gates → Fin 4) :=
  (i : Fin gates) × Fin (arity i).val
abbrev Socket (gates : Nat) (arity : Fin gates → Fin 4)
    (a b g₁ w₁ g₂ w₂ : Nat) :=
  GateSocket gates arity ⊕ CallSocket a b g₁ w₁ g₂ w₂
abbrev Block (m g w N a b g₁ w₁ g₂ w₂ : Nat) :=
  Σ gates : Nat, Σ arity : Fin gates → Fin 4,
    Σ wires : Nat, Σ config : Nat,
      (Socket gates arity a b g₁ w₁ g₂ w₂ →
        (CellPin m g w N ⊕ ((Bool ⊕ Fin config) ⊕ (Fin wires × Bool)))) ×
      ((i : Fin gates) → BitsOf (arity i).val → Fin 3)

variable {m g w N a b g₁ w₁ g₂ w₂ : Nat}
abbrev Port (C : Block m g w N a b g₁ w₁ g₂ w₂) :=
  Socket C.1 C.2.1 a b g₁ w₁ g₂ w₂
def portValue (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) (p : Port C) : Bool :=
  match C.2.2.2.2.1 p with
  | .inl p => x p
  | .inr (.inl (.inl z)) => z
  | .inr (.inl (.inr z)) => setting z
  | .inr (.inr (z,_)) => internal z

def firstSocket (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (i : Fin a) (p : TagPins g₁ w₁ ⊕ Unit) : Port C := .inr (.inl (i,p))
def firstBit (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) (i : Fin a) (p : TagPins g₁ w₁ ⊕ Unit) : Bool :=
  portValue C x setting internal (firstSocket C i p)

/-- Use the actual child sockets of the same block; none rejects an absent
    compaction address. Fin-indexed batches identify all reserved children. -/
def childCheck (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1)
    (ts : Fin a → List Transport) (payload : Fin a → Transport → BitRef → Bool)
    (src dst : Fin a → CompactionState) : Prop :=
  ∀ i p, some (firstBit C x setting internal i p) =
    childCall g₁ w₁ (payload i) (ts i) (src i) (dst i) p

theorem flag_eq (C : Block m g w N a b g₁ w₁ g₂ w₂) x setting internal
    ts payload src dst (h : childCheck C x setting internal ts payload src dst)
    (i : Fin a) :
    firstBit C x setting internal i (.inr ()) = enabled (ts i) := by
  have hh := h i (.inr ())
  rw [childCall_flag] at hh
  exact Option.some.inj hh

/-- The registered countEnabled expression: exact actual first flags,
    not a count of a different circuit's calls. -/
def countEnabled (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (x : CellPin m g w N → Bool) (setting : BitsOf C.2.2.2.1)
    (internal : BitsOf C.2.2.1) : Nat :=
  (Finset.univ.filter (fun i : Fin a =>
    firstBit C x setting internal i (.inr ()) = true)).card

theorem countEnabled_eq (C : Block m g w N a b g₁ w₁ g₂ w₂) x setting internal
    ts payload src dst (h : childCheck C x setting internal ts payload src dst) :
    countEnabled C x setting internal =
      (Finset.univ.filter (fun i : Fin a => enabled (ts i) = true)).card := by
  unfold countEnabled
  congr 1
  ext i
  simp [flag_eq C x setting internal ts payload src dst h i]

theorem activePin_eq (C : Block m g w N a b g₁ w₁ g₂ w₂) x setting internal
    ts payload src dst (h : childCheck C x setting internal ts payload src dst)
    (i : Fin a) (p : TagPins g₁ w₁) (hi : enabled (ts i) = true) :
    some (firstBit C x setting internal i (.inl p)) =
      compactedPins g₁ w₁ (payload i) (ts i) (src i) (dst i) p := by
  simpa [childCall, hi] using h i (.inl p)

theorem inactivePin_eq (C : Block m g w N a b g₁ w₁ g₂ w₂) x setting internal
    ts payload src dst (h : childCheck C x setting internal ts payload src dst)
    (i : Fin a) (p : TagPins g₁ w₁) (hi : enabled (ts i) = false) :
    firstBit C x setting internal i (.inl p) =
      childPins g₁ w₁ (payload i) [] p := by
  simpa [childCall, hi] using h i (.inl p)

/-- An actual internal flag incidence with an ordinary gate on the opposite
    wire end. This checks connectivity only, not the gate truth table. -/
def attachedFlag (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (i : Fin a) (gate : GateSocket C.1 C.2.1) : Prop :=
  ∃ (j : Fin C.2.2.1) (side : Bool),
    C.2.2.2.2.1 (firstSocket C i (.inr ())) = .inr (.inr (j,side)) ∧
    C.2.2.2.2.1 (.inl gate) = .inr (.inr (j,!side))

theorem attachedFlag_value (C : Block m g w N a b g₁ w₁ g₂ w₂)
    x setting internal i gate (h : attachedFlag C i gate) :
    firstBit C x setting internal i (.inr ()) =
      portValue C x setting internal (.inl gate) := by
  obtain ⟨j,side,h₁,h₂⟩ := h
  simp [firstBit, portValue, h₁, h₂]

/-- Exact chronological fields from the registered trace checker. The injection
    is into the actual retained block's internal wires, and both socket
    incidences (ordinary or call) are checked. -/
abbrev TraceBit (initCount cap accessWidth rowWidth : Nat) :=
  (Fin initCount × Fin accessWidth) ⊕ (Fin cap × Fin rowWidth)
structure TraceLayout (C : Block m g w N a b g₁ w₁ g₂ w₂)
    (initCount cap accessWidth rowWidth : Nat) where
  index : TraceBit initCount cap accessWidth rowWidth ↪ Fin C.2.2.1
  endpoints : TraceBit initCount cap accessWidth rowWidth →
    Bool → Port C
  attached : ∀ t side,
    C.2.2.2.2.1 (endpoints t side) = .inr (.inr (index t,side))

def pack {n : Nat} (bit : Fin n → Bool) : BitVec n :=
  BitVec.ofNat n (List.foldl (fun x i => x + if bit i then 2 ^ i.val else 0)
    0 (List.ofFn (fun i : Fin n => i)))
def readTrace {C : Block m g w N a b g₁ w₁ g₂ w₂} {initCount cap aw rw : Nat}
    (L : TraceLayout C initCount cap aw rw) (internal : BitsOf C.2.2.1) :
    (Fin initCount → BitVec aw) × (Fin cap → BitVec rw) :=
  (fun i => pack (fun k => internal (L.index (.inl (i,k)))),
   fun i => pack (fun k => internal (L.index (.inr (i,k)))))

theorem traceSocket_value {C : Block m g w N a b g₁ w₁ g₂ w₂}
    {initCount cap aw rw : Nat} (L : TraceLayout C initCount cap aw rw)
    x setting internal t side :
    portValue C x setting internal (L.endpoints t side) =
      internal (L.index t) := by
  simp [portValue, L.attached]

/-- Exact access tiles, including canonical zero for a missing row-slot.
    Does not reconstruct the processor state or prove these accesses are
    those of the paper's routing algorithm. -/
def accessTiles {C : Block m g w N a b g₁ w₁ g₂ w₂}
    {wordWidth timeWidth initCount cap slots stateWidth : Nat}
    (L : TraceLayout C initCount cap (2+3*wordWidth+timeWidth)
      (4+wordWidth+2*stateWidth+slots*(2+3*wordWidth+timeWidth)))
    (internal : BitsOf C.2.2.1)
    (init : List (RAMEvent wordWidth)) (rows : List (List (RAMEvent wordWidth))) : Prop :=
  let t := readTrace L internal
  init.length = initCount ∧ rows.length ≤ cap ∧
  (∀ i : Fin initCount, match init[i.val]? with
    | none => False
    | some e => recordMatches (t.1 i) i.val e) ∧
  (∀ i : Fin cap, match rows[i.val]? with
    | none => t.2 i = 0
    | some es => es.length ≤ slots ∧
      ∀ j : Fin slots,
        let tile := BitVec.extractLsb'
          (4+wordWidth+2*stateWidth+j.val*(2+3*wordWidth+timeWidth))
          (2+3*wordWidth+timeWidth) (t.2 i)
        match es[j.val]? with
        | none => tile = 0
        | some e => recordMatches tile (serial initCount slots i.val j.val) e)

/-- A deterministic chronological memory access interpreter for fixed address
    and write requests. Read values are generated, not supplied. The requests
    themselves still require the actual routing program. -/
abbrev Request (n : Nat) := BitVec n × Option (BitVec n)
def accessStep {n : Nat} (mem : BitVec n → BitVec n) (r : Request n) :
    (BitVec n → BitVec n) × RAMEvent n :=
  (fun a => if a = r.1 then r.2.getD (mem a) else mem a,
    (r.1,mem r.1,r.2))
def accesses {n : Nat} (mem : BitVec n → BitVec n) :
    List (Request n) → (BitVec n → BitVec n) × List (RAMEvent n)
  | [] => (mem,[])
  | r::rs =>
    let (mid,event) := accessStep mem r
    let (out,events) := accesses mid rs
    (out,event::events)
theorem readRecorded {n : Nat} (mem : BitVec n → BitVec n) (r : Request n) :
    (accessStep mem r).2.2.1 = mem r.1 := rfl
theorem accesses_cons {n : Nat} (mem : BitVec n → BitVec n) (r : Request n)
    (rs : List (Request n)) :
    (accesses mem (r::rs)).2 =
      (r.1,mem r.1,r.2) :: (accesses (accessStep mem r).1 rs).2 := rfl

def accessRows {n : Nat} (mem : BitVec n → BitVec n) :
    List (List (Request n)) → (BitVec n → BitVec n) × List (List (RAMEvent n))
  | [] => (mem,[])
  | row::rows =>
    let (mid,events) := accesses mem row
    let (out,eventRows) := accessRows mid rows
    (out,events::eventRows)
theorem accessRows_cons {n : Nat} (mem : BitVec n → BitVec n)
    (row : List (Request n)) (rows : List (List (Request n))) :
    (accessRows mem (row::rows)).2 =
      (accesses mem row).2 :: (accessRows (accesses mem row).1 rows).2 := rfl

/-- Generate every access tile record's expected read/write value from
    the initial writes and fixed chronological requests. The input operations
    are not generated by this checker. -/
def generatedAccessTiles {C : Block m g w N a b g₁ w₁ g₂ w₂}
    {wordWidth timeWidth initCount cap slots stateWidth : Nat}
    (L : TraceLayout C initCount cap (2+3*wordWidth+timeWidth)
      (4+wordWidth+2*stateWidth+slots*(2+3*wordWidth+timeWidth)))
    (internal : BitsOf C.2.2.1)
    (initialWrites : List (BitVec wordWidth × BitVec wordWidth))
    (requests : List (List (Request wordWidth))) : Prop :=
  let initial := accesses (fun _ => 0)
    (initialWrites.map fun (a,v) => (a,some v))
  let run := accessRows initial.1 requests
  accessTiles L (slots := slots) (stateWidth := stateWidth) internal initial.2 run.2

#print axioms generatedAccessTiles
#print axioms countEnabled_eq
#print axioms activePin_eq
#print axioms inactivePin_eq
#print axioms accessRows_cons
#print axioms flag_eq
#print axioms attachedFlag_value
#print axioms traceSocket_value
#print axioms accessTiles
#print axioms readRecorded
#print axioms accesses_cons
end EnePaper.RoutingTraceWireBinding
