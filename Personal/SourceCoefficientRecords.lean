import Personal.SourceLaneProducer

/-! Observations of the existing integer traversal of Hexagon 2612.02867v1,
§15.3, with the §15.6–15.7 implementation inherited through `SourceLaneProducer`.
Each call record and terminal expression share the same result of `compute`.
The article credits OpenAI §§19–20 for the angular clock and ordered factorization.
This module adds local functional proofs. The inherited finite-read View
interface in `Personal.FiniteReadDefinitions` retains its OpenAI/math attribution
(revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0, documented
in the project's INSPIRATION.md). No additional OpenAI code is adapted here. -/

noncomputable section

namespace EnePaper.SourcePath.CoefficientRecords

open HighDigitInputs (slotCount)

structure CallKey where
  packet : Nat
  entry : Entry
  bit : BitIndex
  degree : Nat
deriving DecidableEq

structure Call (q n m : Nat) (xi : Real) where
  key : CallKey
  grid : Grid
  alpha : Count m xi
  inputRun : Run q n
  outputRun : Run q n
  table : Table q n m xi
  terminal : Expr q n

/-- The article's end-cell sum at `(αᵢ, r)`. The summands retain the table's
expression syntax, and evaluation still takes a joint assignment and a lane.
The same end-cell indices annotate the summands as in `compute`. -/
def Call.coefficient {q n m : Nat} {xi : Real} (call : Call q n m xi)
    (r : Fin (slotCount m xi + 1)) : Expr q n :=
  .sum (call.grid.endCells.map fun d =>
    .atIndex ⟨call.key.packet, .endCell call.key.degree, countList call.alpha, 0,
      countDegree call.alpha, r.val, some d, none, none⟩ (call.table call.alpha d r.val))

structure Recorded (q n m : Nat) (xi : Real) where
  erase : LaneProgram q n
  calls : List (Call q n m xi)

/-- A position in the actual call list gives a record by total lookup. -/
def Recorded.callAt {q n m : Nat} {xi : Real} (recorded : Recorded q n m xi)
    (i : Fin recorded.calls.length) : Call q n m xi :=
  recorded.calls.get i

/-- Keyed lookup explicitly reports an absent call. -/
def Recorded.findCall {q n m : Nat} {xi : Real} (recorded : Recorded q n m xi)
    (key : CallKey) : Option (Call q n m xi) :=
  recorded.calls.find? fun call => decide (call.key = key)

/-- All joint assignments of the completed original tensor. The destination
copies in the extended tensor add legs on this same center. -/
abbrev Recorded.Center {q n m : Nat} {xi : Real} (recorded : Recorded q n m xi) :=
  planCenter (q := q) (n := n) false recorded.erase.run.plan.1

def Recorded.originalView {q n m : Nat} {xi : Real} (recorded : Recorded q n m xi)
    (hq : Nat.Prime q) : FiniteRead.View recorded.Center :=
  SeedViewBridge.ofIntegerLegs (recorded.erase.run.plan.2.map (fun (site, value) =>
    (site, fun c => value (environment hq false recorded.erase.run.plan.1 c))))

def Recorded.extendedView {q n m : Nat} {xi : Real} (recorded : Recorded q n m xi)
    (hq : Nat.Prime q) : FiniteRead.View recorded.Center :=
  recorded.erase.retainedView hq

/-- Evaluate the recorded end-cell sum on a lane of the completed joint center. -/
def Recorded.coefficientAt {q n m : Nat} {xi : Real} (recorded : Recorded q n m xi)
    (hq : Nat.Prime q) (i : Fin recorded.calls.length) (r : Fin (slotCount m xi + 1))
    (assignment : recorded.Center) (lane : Fin n) : Int :=
  ((recorded.callAt i).coefficient r).erase.2.2
    (environment hq false recorded.erase.run.plan.1 assignment) lane 0

theorem Recorded.findCall_isSome {q n m : Nat} {xi : Real} (recorded : Recorded q n m xi)
    (key : CallKey) :
    (recorded.findCall key).isSome ↔ key ∈ recorded.calls.map Call.key := by
  simp only [findCall, List.find?_isSome, List.mem_map, decide_eq_true_eq]

private abbrev Acc (q n m : Nat) (xi : Real) (α : Type) :=
  (Run q n × List α) × List (Call q n m xi)

private def degreeStep {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (bit : BitIndex)
    (anchor : Nat → Expr q n) (state : Acc q n p.m p.xi (Expr q n)) (i : Nat) :
    Acc q n p.m p.xi (Expr q n) :=
  let out := compute p g prep entry bit state.1.1 anchor i
  let call : Call q n p.m p.xi :=
    ⟨⟨g.packet, entry, bit, i⟩, g, p.alpha i, state.1.1, out.1, out.2.1, out.2.2⟩
  ((out.1, state.1.2 ++ [out.2.2]), state.2 ++ [call])

private def bitStep {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (anchor : Nat → Expr q n)
    (state : Acc q n p.m p.xi (Expr q n)) (bit : BitIndex) :
    Acc q n p.m p.xi (Expr q n) :=
  let k := slotCount p.m p.xi
  let terms := (Finset.Icc k (2 * k - 1)).toList.foldl
    (degreeStep p g prep entry bit anchor) ((state.1.1, []), state.2)
  ((terms.1.1, state.1.2 ++ [.scale (bitCoefficient bit) (.sum terms.1.2)]), terms.2)

private def packetStep {q n : Nat} (p : Input q n) (seed : SeedInputs q n)
    (prep : Prepared q n p.m p.xi) (state : Acc q n p.m p.xi (PacketResult q n))
    (id : Fin seed.2.1.length) : Acc q n p.m p.xi (PacketResult q n) :=
  let (_, packets, edge, sector) := seed
  let packet := packets.get id
  let (side, ix, iy, iw, _, _, y, _, ws, _) := packet
  let entry := packetEntry packet
  let g := mkGrid p edge sector id.val ix iy iw
  let anchor := mainFan p g state.1.1 ⟨id.val, .anchor, [], 0, 0, 0, none, none, none⟩
    (.atom (.anchor id.val) y)
  let terms := (bitIndices (prep.localized entry).value.erase).foldl
    (bitStep p g prep entry anchor.2.1) ((anchor.1, []), state.2)
  let k := slotCount p.m p.xi
  let correction : Expr q n := .sum terms.1.2
  let w : Expr q n := .atom (.seedW id.val) (ws iw)
  let replacement : Expr q n := .sum [.scale ((q : Int) ^ p.j) w,
    .scale (-((q : Int) ^ (p.j - k * p.r₀))) correction]
  let restored := if side then Expr.permute replacement else .scale (-1) replacement
  let result : PacketResult q n :=
    ⟨id.val, entry, g, y.2.1, (ws iw).2.1, correction, replacement, restored⟩
  ((terms.1.1, state.1.2 ++ [result]), terms.2)

/-- Run the canonical steps while keeping their coefficient tables. -/
def build {q n : Nat} (p : Input q n) (seed : SeedInputs q n) :
    Recorded q n p.m p.xi :=
  let prep := prepare p seed
  let result := (List.ofFn (fun id : Fin seed.2.1.length => id)).foldl
    (packetStep p seed prep) ((prep.run, []), [])
  ⟨⟨seed.1, result.1.1, result.1.2, .sum (result.1.2.map PacketResult.restored),
    prep.residueCopies, prep.seedMagnitudes, seed⟩, result.2⟩

private theorem degreeFold_erase {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (bit : BitIndex)
    (anchor : Nat → Expr q n) (degrees : List Nat) (state : Acc q n p.m p.xi (Expr q n)) :
    (degrees.foldl (degreeStep p g prep entry bit anchor) state).1 =
      degrees.foldl (fun s i =>
        let out := compute p g prep entry bit s.1 anchor i
        (out.1, s.2 ++ [out.2.2])) state.1 := by
  symm
  apply List.foldl_hom Prod.fst (g₁ := degreeStep p g prep entry bit anchor)
  intro s i
  rfl

private theorem bitFold_erase {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (anchor : Nat → Expr q n)
    (bits : List BitIndex) (state : Acc q n p.m p.xi (Expr q n)) :
    (bits.foldl (bitStep p g prep entry anchor) state).1 =
      bits.foldl (fun s bit =>
        let k := slotCount p.m p.xi
        let terms := (Finset.Icc k (2 * k - 1)).toList.foldl (fun s i =>
          let out := compute p g prep entry bit s.1 anchor i
          (out.1, s.2 ++ [out.2.2])) (s.1, [])
        (terms.1, s.2 ++ [.scale (bitCoefficient bit) (.sum terms.2)])) state.1 := by
  symm
  apply List.foldl_hom Prod.fst (g₁ := bitStep p g prep entry anchor)
  intro s bit
  simp only [bitStep, degreeFold_erase]

private theorem packetFold_erase {q n : Nat} (p : Input q n) (seed : SeedInputs q n)
    (prep : Prepared q n p.m p.xi) (ids : List (Fin seed.2.1.length))
    (state : Acc q n p.m p.xi (PacketResult q n)) :
    (ids.foldl (packetStep p seed prep) state).1 =
      ids.foldl (fun s id =>
        let (_, packets, edge, sector) := seed
        let packet := packets.get id
        let (side, ix, iy, iw, _, _, y, _, ws, _) := packet
        let entry := packetEntry packet
        let g := mkGrid p edge sector id.val ix iy iw
        let anchor := mainFan p g s.1 ⟨id.val, .anchor, [], 0, 0, 0, none, none, none⟩
          (.atom (.anchor id.val) y)
        let k := slotCount p.m p.xi
        let (next, corrections) := (bitIndices (prep.localized entry).value.erase).foldl
          (fun (s : Run q n × List (Expr q n)) b =>
            let (next, terms) := (Finset.Icc k (2 * k - 1)).toList.foldl
              (fun (s : Run q n × List (Expr q n)) i =>
                let coefficient := compute p g prep entry b s.1 anchor.2.1 i
                (coefficient.1, s.2 ++ [coefficient.2.2])) (s.1, [])
            (next, s.2 ++ [.scale (bitCoefficient b) (.sum terms)])) (anchor.1, [])
        let correction : Expr q n := .sum corrections
        let w : Expr q n := .atom (.seedW id.val) (ws iw)
        let replacement : Expr q n := .sum [.scale ((q : Int) ^ p.j) w,
          .scale (-((q : Int) ^ (p.j - k * p.r₀))) correction]
        let restored := if side then Expr.permute replacement else .scale (-1) replacement
        (next, s.2 ++ [⟨id.val, entry, g, y.2.1, (ws iw).2.1, correction, replacement, restored⟩]))
      state.1 := by
  symm
  apply List.foldl_hom Prod.fst (g₁ := packetStep p seed prep)
  intro s id
  rcases seed with ⟨plan, packets, edge, sector⟩
  rcases h : packets.get id with ⟨side, ix, iy, iw, x, hx, y, hy, ws, hws⟩
  simp only [packetStep, h, bitFold_erase]

/-- Projection of the whole `LaneProgram`, including its joint plan and
emissions, original seed, packet outputs, restored sum and destination legs. -/
theorem build_erase {q n : Nat} (p : Input q n) (seed : SeedInputs q n) :
    (build p seed).erase = SourcePath.build p seed := by
  simp only [build, SourcePath.build, packetFold_erase]

private def keys {q n m : Nat} {xi : Real} {α : Type} (state : Acc q n m xi α) :
    List CallKey :=
  state.2.map Call.key

private theorem foldl_keys {α β : Type} (items : List β)
    (step : α → β → α) (project : α → List CallKey) (schedule : β → List CallKey)
    (h : ∀ s item, project (step s item) = project s ++ schedule item) (state : α) :
    project (items.foldl step state) = project state ++ items.flatMap schedule := by
  induction items generalizing state with
  | nil => simp
  | cons item rest ih => simp only [List.foldl_cons, List.flatMap_cons, ih, h, List.append_assoc]

private theorem degreeFold_keys {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (bit : BitIndex)
    (anchor : Nat → Expr q n) (degrees : List Nat) (state : Acc q n p.m p.xi (Expr q n)) :
    keys (degrees.foldl (degreeStep p g prep entry bit anchor) state) =
      keys state ++ degrees.map (fun i => ⟨g.packet, entry, bit, i⟩) := by
  rw [List.map_eq_flatMap]
  apply foldl_keys
  intro s i
  simp [keys, degreeStep]

private def bitKeys {q n : Nat} (p : Input q n) (packet : Nat) (entry : Entry)
    (bit : BitIndex) : List CallKey :=
  let k := slotCount p.m p.xi
  (Finset.Icc k (2 * k - 1)).toList.map (fun i => ⟨packet, entry, bit, i⟩)

private theorem bitFold_keys {q n : Nat} (p : Input q n) (g : Grid)
    (prep : Prepared q n p.m p.xi) (entry : Entry) (anchor : Nat → Expr q n)
    (bits : List BitIndex) (state : Acc q n p.m p.xi (Expr q n)) :
    keys (bits.foldl (bitStep p g prep entry anchor) state) =
      keys state ++ bits.flatMap (bitKeys p g.packet entry) := by
  apply foldl_keys
  intro s bit
  change keys ((Finset.Icc _ _).toList.foldl (degreeStep p g prep entry bit anchor)
    ((s.1.1, []), s.2)) = keys s ++ bitKeys p g.packet entry bit
  rw [degreeFold_keys]
  rfl

private def packetKeys {q n : Nat} (p : Input q n) (seed : SeedInputs q n)
    (prep : Prepared q n p.m p.xi) (id : Fin seed.2.1.length) : List CallKey :=
  let entry := packetEntry (seed.2.1.get id)
  (bitIndices (prep.localized entry).value.erase).flatMap (bitKeys p id.val entry)

/-- The canonical packet, decoded-bit and degree schedule, used only for
coverage checks. The bit positions are those specified by canonical
preparation. The schedule is independent of the recorder's execution. -/
def scheduledKeys {q n : Nat} (p : Input q n) (seed : SeedInputs q n) : List CallKey :=
  (List.ofFn (fun id : Fin seed.2.1.length => id)).flatMap (packetKeys p seed (prepare p seed))

private theorem packetFold_keys {q n : Nat} (p : Input q n) (seed : SeedInputs q n)
    (prep : Prepared q n p.m p.xi) (ids : List (Fin seed.2.1.length))
    (state : Acc q n p.m p.xi (PacketResult q n)) :
    keys (ids.foldl (packetStep p seed prep) state) =
      keys state ++ ids.flatMap (packetKeys p seed prep) := by
  apply foldl_keys
  intro s id
  rcases seed with ⟨plan, packets, edge, sector⟩
  rcases h : packets.get id with ⟨side, ix, iy, iw, x, hx, y, hy, ws, hws⟩
  have stepKeys : ∀ (g : Grid) (run : Run q n) (anchor : Nat → Expr q n) (entry : Entry),
      keys ((bitIndices (prep.localized entry).value.erase).foldl
        (bitStep p g prep entry anchor) ((run, []), s.2)) =
        keys s ++ (bitIndices (prep.localized entry).value.erase).flatMap
          (bitKeys p g.packet entry) := by
    intros
    exact bitFold_keys p _ prep _ _ _ _
  simp only [packetStep, h, packetKeys]
  simp only [keys] at stepKeys ⊢
  rw [stepKeys]
  rfl

theorem build_callKeys {q n : Nat} (p : Input q n) (seed : SeedInputs q n) :
    (build p seed).calls.map Call.key = scheduledKeys p seed := by
  change keys (_ : Acc q n p.m p.xi (PacketResult q n)) = _
  rw [packetFold_keys]
  rfl

theorem build_findCall_isSome {q n : Nat} (p : Input q n) (seed : SeedInputs q n) (key : CallKey) :
    ((build p seed).findCall key).isSome ↔ key ∈ scheduledKeys p seed := by
  rw [Recorded.findCall_isSome, build_callKeys]

def runFromLive {q n : Nat} (hq : Nat.Prime q) (m r₀ j N : Nat) (xi Rstar Cf Cs : Real)
    (phase : Nat → Real) (fraction : Nat → Nat → Set.Icc (0 : Real) 1) :
    Recorded q n m xi :=
  let B := Real.rpow (Rstar * ((N - j : Nat) : Real) ^ (4 : Nat)) Cf
  let p : Input q n := ⟨m, xi, r₀, j, B, SourceFanConstruction.exponent q hq, Cs, phase, fraction⟩
  build p (highSeed q hq n B).inputs

theorem runFromLive_erase {q n : Nat} (hq : Nat.Prime q) (m r₀ j N : Nat)
    (xi Rstar Cf Cs : Real) (phase : Nat → Real)
    (fraction : Nat → Nat → Set.Icc (0 : Real) 1) :
    (runFromLive (n := n) hq m r₀ j N xi Rstar Cf Cs phase fraction).erase =
      SourcePath.runFromLive hq m r₀ j N xi Rstar Cf Cs phase fraction := by
  exact build_erase _ _

#print axioms Call.coefficient
#print axioms Recorded.coefficientAt
#print axioms degreeFold_erase
#print axioms bitFold_erase
#print axioms packetFold_erase
#print axioms build_erase
#print axioms runFromLive_erase
#print axioms build_callKeys
#print axioms build_findCall_isSome

end EnePaper.SourcePath.CoefficientRecords
