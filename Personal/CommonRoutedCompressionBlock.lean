import Personal.PackedPlanOrigin
import Personal.ControllerSideTraceBridge
import Lean.Elab.Tactic.Omega

/- §A.9 "The two computations", "Separating the long sum from the short records",
"Verifying the exterior map", "A fixed program". Partial data conversion only.
No source network generation, side compiler, or paper result is inferred.
The two-bit base-record truth-table encoding is a local choice; the paper
does not give the evaluator's instruction listing. No OpenAI code consulted. -/
noncomputable section
open Classical
namespace EnePaper.CommonRoutedCompressionBlock
open UniversalControllerSourceInterface
open ControllerSideTraceBridge

/-- Existing accelerator graph: vertices, ordered ports, wire endpoints,
XOR offsets and signed table entries all come from the same graph. -/
def graphBlock {H pins : Nat} (g : SignedGraph H pins) : PackedSourceInterface.Block H :=
  ⟨g.1, fun v => (g.2.1 v).val, g.2.2.1,
    fun e => if e.2 then (g.2.2.2.1 e.1).2.1 else (g.2.2.2.1 e.1).1,
    (fun e => BitVec.ofNat (Nat.log2 H) (g.2.2.2.1 e).2.2.val),
    fun v => (List.range (2^(g.2.1 v).val)).flatMap (fun row =>
      let entry := (g.2.2.2.2.2 v (fun p => row.testBit p.val)).val
      [entry.testBit 0, entry.testBit 1])⟩

theorem graphBlock_firstEnd {H pins : Nat} (g : SignedGraph H pins)
    (e : Fin g.2.2.1) :
    PackedSourceInterface.endAt (graphBlock g) (e, false) = (g.2.2.2.1 e).1 := rfl

theorem graphBlock_secondEnd {H pins : Nat} (g : SignedGraph H pins)
    (e : Fin g.2.2.1) :
    PackedSourceInterface.endAt (graphBlock g) (e, true) = (g.2.2.2.1 e).2.1 := rfl

theorem graphBlock_shift {H pins : Nat} (g : SignedGraph H pins)
    (e : Fin g.2.2.1) :
    ((graphBlock g).2.2.2.2.1 e).toNat =
      (g.2.2.2.1 e).2.2.val % 2^(Nat.log2 H) := rfl

/-- The graph's actual pin has no internal wire attached when signedOK holds. -/
def graphPin {H pins : Nat} (g : SignedGraph H pins) (ok : signedOK g)
    (i : Fin pins) : PackedSourceInterface.OpenPort (graphBlock g) :=
  ⟨g.2.2.2.2.1 i, by
    intro e eq
    have h : (Sum.inl e : (Fin g.2.2.1 × Bool) ⊕ Fin pins) = Sum.inr i :=
      ok.1 (by
        change (if e.2 then (g.2.2.2.1 e.1).2.1 else (g.2.2.2.1 e.1).1) =
          g.2.2.2.2.1 i
        exact eq)
    cases h⟩

/-- Registered evaluator is evaluated on the generated base records and
original ordered ports. Code generation for these records is not supplied. -/
def graphTableAgreement {H pins : Nat} (g : SignedGraph H pins)
    (code : PackedSourceInterface.Code) (wide cap : Nat) : Prop :=
  ∀ v (lane : Fin H) x,
    PackedPlanOrigin.originalTable (graphBlock g) code wide cap v lane.val x =
      (g.2.2.2.2.2 v x).val

/-- Rail endpoints, accelerator setting pins, dense auxiliary pins, sparse
rail and shared switches and activity bits are disjoint labelled roles. -/
inductive Role (nRail nAux nSetting cr cs nShared : Nat) where
  | row : Fin nRail → Role nRail nAux nSetting cr cs nShared
  | col : Fin nRail → Role nRail nAux nSetting cr cs nShared
  | aux : Fin nAux → Role nRail nAux nSetting cr cs nShared
  | setting : Fin nSetting → Role nRail nAux nSetting cr cs nShared
  | railControl : Fin cr → Role nRail nAux nSetting cr cs nShared
  | sharedControl : Fin cs → Role nRail nAux nSetting cr cs nShared
  | activity : Fin nShared → Role nRail nAux nSetting cr cs nShared

def activityData (H nShared lam ell : Nat) : Data nShared H :=
  fun i lane => decide (lane.val = 0 ∧ i.val * H < 2 * lam ∧ i.val * H % lam < ell)

/-- For multiples-of-H active and padding lengths, flag the active bundles
in each copy of the shared array, with no activity in its zero tail.
An inactive shared bit is forced zero.
The broadcast/control realization in a routed graph is not asserted. -/
def sharedActivity (free active copy₁ copy₂ : Bool) : Bool :=
  (free == copy₁) && (free == copy₂) && (active || !free)

def railPair (a b x y : Bool) : Bool := (a == x) && (b == y)

theorem inactiveShared (b c₁ c₂ : Bool) :
    sharedActivity b false c₁ c₂ = true ↔ b = false ∧ c₁ = false ∧ c₂ = false := by
  cases b <;> cases c₁ <;> cases c₂ <;> decide

theorem activeShared (b : Bool) : sharedActivity b true b b = true := by
  cases b <;> decide

theorem railPair_copies (a b : Bool) : railPair a b a b = true := by
  cases a <;> cases b <;> decide

/-- The actual dense and sparse data from the existing old-side controller
and planner, and actual accelerator configuration, at each labelled pin.
Rail inputs are supplied separately; the free shared message is not here. -/
def roleData {l H exterior U nRail nShared groups auxWidth yLen : Nat}
    (m Q cr cs w planWork lam : Nat) (planner : Code)
    (parameters description : List Nat) (Y : Bits yLen)
    (u : Bits (programBits l)) (old : Selector)
    (acc : Accelerator H exterior) (descriptor : Bits acc.1)
    (row col : Data nRail H) :
    Role nRail (groups * auxWidth) acc.2.1 cr cs nShared → Bits H :=
  let outputs := sideOutputs (H := H) (U := U) (nRail := nRail)
    (nShared := nShared) (groups := groups) (auxWidth := auxWidth)
    m Q cr cs w planWork planner parameters description Y u old
  fun role => match role with
    | .row i => row i
    | .col i => col i
    | .aux i => outputs.2.1 i
    | .setting i => acceleratorPins (l := l) acc descriptor i
    | .railControl i => outputs.2.2.1 i
    | .sharedControl i => outputs.2.2.2 i
    | .activity i => activityData H nShared lam outputs.1 i

/-- One fixed bijective base-pin ordering, independent of the side selector.
Only registered original intervals are returned, with lane j*Q+k.
No separately selected assignment or padded dummy exterior tensor. -/
def intervalData {H U Q nRail nAux nSetting cr cs nShared : Nat}
    {b : PackedSourceInterface.Block H} (order : PackedSourceInterface.OpenPort b ≃ Role nRail nAux nSetting cr cs nShared)
    (data : Role nRail nAux nSetting cr cs nShared → Bits H)
    (size : U * Q = H) (i : PackedSourceInterface.Interval (U := U) b) : Bits Q :=
  fun k => data (order i.1) ⟨i.2.val * Q + k.val, by
    calc
      i.2.val * Q + k.val < i.2.val * Q + Q := Nat.add_lt_add_left k.isLt _
      _ = (i.2.val + 1) * Q := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ U * Q := Nat.mul_le_mul_right Q i.2.isLt
      _ = H := size⟩

theorem intervalData_pin {H U Q nRail nAux nSetting cr cs nShared : Nat}
    {b : PackedSourceInterface.Block H} (order : PackedSourceInterface.OpenPort b ≃ Role nRail nAux nSetting cr cs nShared)
    (data : Role nRail nAux nSetting cr cs nShared → Bits H)
    (size : U * Q = H) (role : Role nRail nAux nSetting cr cs nShared)
    (j : Fin U) (k : Fin Q) :
    intervalData order data size (order.symm role, j) k =
      data role ⟨j.val * Q + k.val, by
        rw [← size]
        calc
          j.val * Q + k.val < j.val * Q + Q := Nat.add_lt_add_left k.isLt _
          _ = (j.val+1)*Q := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ U*Q := Nat.mul_le_mul_right Q j.isLt⟩ := by
  simp [intervalData]

/-- An actually supplied assembled block is checked against the fixed
accelerator graph, including both oriented endpoints and XOR offsets.
This predicate is not a constructor of the source router. In particular
the accepted Fabric type has no incidence expansion into these vertices. -/
def acceleratorSubgraph {H exterior : Nat} (acc : Accelerator H exterior)
    (b : PackedSourceInterface.Block H) (code : PackedSourceInterface.Code)
    (wide cap : Nat)
    (vertices : Fin acc.2.2.1.1 → Fin (PackedSourceInterface.baseSize b))
    (wires : Fin acc.2.2.1.2.2.1 → Fin (PackedSourceInterface.linkCount b)) : Prop :=
  let g := acc.2.2.1
  Function.Injective vertices ∧ Function.Injective wires ∧
  (∀ v, PackedSourceInterface.valence b (vertices v) = (g.2.1 v).val) ∧
  (∀ e side, let p := if side then (g.2.2.2.1 e).2.1 else (g.2.2.2.1 e).1
    let q := PackedSourceInterface.endAt b (wires e, side)
    q.1 = vertices p.1 ∧ q.2.val = p.2.val) ∧
  (∀ e, (b.2.2.2.2.1 (wires e)).toNat = (g.2.2.2.1 e).2.2.val) ∧
  (∀ v (lane : Fin H) (x : Bits (PackedSourceInterface.valence b (vertices v))),
    PackedPlanOrigin.originalTable b code wide cap (vertices v) lane.val x =
      (g.2.2.2.2.2 v (fun p => bit x p.val)).val)

/-- Pair order, arity and evaluated table on the actual common block.
A continuation is required at each of the two remaining ordered ports.
The source's concrete continuation destinations still need graph synthesis. -/
def railPairLayout {H nRail nAux nSetting cr cs nShared : Nat}
    {b : PackedSourceInterface.Block H}
    (order : PackedSourceInterface.OpenPort b ≃ Role nRail nAux nSetting cr cs nShared)
    (code : PackedSourceInterface.Code) (wide cap : Nat) : Prop :=
  ∀ i : Fin nRail,
    let a := (order.symm (.row i)).val
    let c := (order.symm (.col i)).val
    a.1 = c.1 ∧ a.2.val = 0 ∧ c.2.val = 1 ∧
    PackedSourceInterface.valence b a.1 = 4 ∧
    (∀ j : Fin 2, ∃ e, let p := PackedSourceInterface.endAt b e
      p.1 = a.1 ∧ p.2.val = 2 + j.val) ∧
    (∀ (lane : Fin H) x,
      PackedPlanOrigin.originalTable b code wide cap a.1 lane.val x =
        if railPair (bit x 0) (bit x 1) (bit x 2) (bit x 3) then 1 else 0)

/-- Exact local table checks on specified shared copy/flag and zero vertices.
Pin 0 is the free bit, 1 the activity flag, 2/3 the two copies.
The flag broadcast and copy/tail incidence data are not synthesized here. -/
def sharedVertexLayout {H : Nat} (b : PackedSourceInterface.Block H)
    (code : PackedSourceInterface.Code) (wide cap : Nat)
    (v : Fin (PackedSourceInterface.baseSize b)) : Prop :=
  PackedSourceInterface.valence b v = 4 ∧
  ∀ (lane : Fin H) x,
    PackedPlanOrigin.originalTable b code wide cap v lane.val x =
      if sharedActivity (bit x 0) (bit x 1) (bit x 2) (bit x 3) then 1 else 0

def zeroVertexLayout {H : Nat} (b : PackedSourceInterface.Block H)
    (code : PackedSourceInterface.Code) (wide cap : Nat)
    (v : Fin (PackedSourceInterface.baseSize b)) : Prop :=
  PackedSourceInterface.valence b v = 1 ∧
  ∀ (lane : Fin H) x,
    PackedPlanOrigin.originalTable b code wide cap v lane.val x =
      if bit x 0 then 0 else 1

theorem activityData_sparse (H nShared lam ell : Nat)
    (i : Fin nShared) (lane : Fin H) (h : lane.val ≠ 0) :
    activityData H nShared lam ell i lane = false := by
  simp [activityData, h]

#print axioms acceleratorSubgraph
#print axioms railPairLayout
#print axioms sharedVertexLayout
#print axioms zeroVertexLayout
#print axioms activityData_sparse
#print axioms graphBlock
#print axioms graphBlock_firstEnd
#print axioms graphBlock_secondEnd
#print axioms graphBlock_shift
#print axioms graphPin
#print axioms graphTableAgreement
#print axioms inactiveShared
#print axioms activeShared
#print axioms railPair_copies
#print axioms roleData
#print axioms intervalData
#print axioms intervalData_pin
end EnePaper.CommonRoutedCompressionBlock
