import Personal.SourceLaneProducer
import Personal.FixedContext

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
noncomputable section
namespace EnePaper.SourcePath
section
local instance (I : Type) : DecidableEq I := Classical.decEq I
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- The angular fan copied from Fewer v5, prior to metadata. -/
private def originalAngularFan {q n : Nat} (plan : Plan q n) (holding : Finset Point)
    (x : Signal q n) (start : Real) (cutAngles : List Real)
    (Z₀ Afan ε : Real) :=
  let cells := cutAngles.length - 1
  let antipodal := (cutAngles.filter (fun theta => theta < start + _root_.Real.pi)).length
  let h := _root_.Real.log x.2.1
  let Q := (2 + h) * (cells : _root_.Real) * Z₀ / ε
  let wallSize := _root_.Real.rpow Q Afan
  let far := _root_.Real.rpow Q (4 * Afan)
  let slack := 8 * Afan * _root_.Real.log Q
  let base := holding.image _root_.EnePaper.SeedViewBridge.toPlane
  let binarySites (axis : _root_.Real) : _root_.Finset Point :=
    holding ∪ (((_root_.EnePaper.HighDigitFanPolicy.binaryWall wallSize far).image
      (_root_.EnePaper.HighDigitFanPolicy.rotate axis)).image
        (fun P => (P 0, P 1)))
  let first := binary plan x slack
    (binarySites (start + _root_.Real.pi / 2))
    (binarySites (start + 3 * _root_.Real.pi / 2))
  let commonHalfBound := first.2.2.2.1
  let L := modulus q commonHalfBound slack
  let output (c : _root_.Nat) : Signal q n :=
    (x.1, (L : _root_.Real) + commonHalfBound, fun env lane e =>
      _root_.EnePaper.FiniteRead.IntegerSplit.successiveDifference (x.2.2 env lane e)
        (fun t => if t = 0 then first.2.1.2.2 env lane e
          else env.2.2.2 (first.1.1.length + (t - 1) * (x.1 + 1) + e) lane)
        antipodal cells c)
  let sites (c : _root_.Fin cells) : _root_.Finset Point :=
    (_root_.EnePaper.HighDigitFanPolicy.holding start antipodal
      (fun c => cutAngles[c.val]'(_root_.Nat.lt_of_lt_of_le c.isLt (_root_.Nat.sub_le _ _)))
      (fun c => cutAngles[c.val + 1]'(_root_.Nat.add_lt_of_lt_sub c.isLt))
      base wallSize far Z₀ c).image (fun P => (P 0, P 1))
  let copies := (_root_.List.ofFn (fun c : _root_.Fin cells =>
    signalCopies (sites c) (output c.val))).flatten
  let next : Plan q n :=
    (first.1.1 ++ _root_.List.replicate ((cells - 2) * (x.1 + 1)) L,
      first.1.2 ++ copies)
  (next, output, sites)

/-- Erasing a recorded emission recovers the original extended plan, including
both half copies, the cell copies, and the two actual moduli. -/
theorem emit_erases_to_inline_fan {q n : Nat} (run : Run q n) (index : Index)
    (holding : Finset Point) (x : Expr q n) (start : Real) (cuts : List Real)
    (wall exponent epsilon : Real) :
    let actual := emit run index holding x start cuts wall exponent epsilon
    let baseline := originalAngularFan run.plan holding x.erase start cuts wall exponent epsilon
    actual.1.plan = baseline.1 ∧
      (∀ c, (actual.2.1 c).erase = baseline.2.1 c) ∧
      actual.2.2 = List.ofFn baseline.2.2 := by
  simp only [emit, originalAngularFan, eraseFan, fanSignal, binary, implies_true, and_self]

/-- Each emission contributes one event. Every output of this invocation
uses that event's fresh-coordinate address. -/
theorem emit_records_its_outputs {q n : Nat} (run : Run q n) (index : Index)
    (holding : Finset Point) (x : Expr q n) (start : Real) (cuts : List Real)
    (wall exponent epsilon : Real) :
    let actual := emit run index holding x start cuts wall exponent epsilon
    ∃ event : Emission q n,
      actual.1.emissions = run.emissions ++ [event] ∧
      event.ref.offset = run.plan.1.length ∧
      (∀ c, actual.2.1 c = .fan event.ref c x) := by
  unfold emit
  exact ⟨_, rfl, rfl, fun _ => rfl⟩

private theorem foldl_length_increments {A B : Type} (length : A → Nat)
    (step : A → B → A) (inc : ∀ a b, length (step a b) = length a + 1)
    (items : List B) (start : A) :
    length (items.foldl step start) = length start + items.length := by
  induction items generalizing start with
  | nil => simp
  | cons b items ih =>
    rw [List.foldl_cons, ih, inc]
    simp only [List.length_cons]
    omega

/-- The split loop emits exactly one event for each visited marker, including
markers whose expressions evaluate to zero. -/
theorem split_records_one_per_marker {q n : Nat} (p : Input q n) (g : Grid)
    (run : Run q n) (index : Index) (limit : Nat) (input : Nat → Expr q n) :
    (split p g run index limit input).1.emissions.length = run.emissions.length + (limit + 1) := by
  let step (acc : Run q n × Vector q n) (r : Nat) : Run q n × Vector q n :=
    let out := mainFan p g acc.1 { index with marker := r } (input r)
    (out.1, fun d s => if s = r then out.2.1 d else acc.2 d s)
  have inc (acc : Run q n × Vector q n) (r : Nat) :
      (step acc r).1.emissions.length = acc.1.emissions.length + 1 := by
    obtain ⟨event, h, _, _⟩ := emit_records_its_outputs acc.1 { index with marker := r }
      {origin} (input r) g.start g.cuts p.wall p.exponent p.tolerance
    change (emit acc.1 { index with marker := r } {origin}
      (input r) g.start g.cuts p.wall p.exponent p.tolerance).1.emissions.length =
        acc.1.emissions.length + 1
    rw [h]
    simp
  unfold split
  simpa only [List.length_range] using
    foldl_length_increments (fun acc : Run q n × Vector q n => acc.1.emissions.length)
      step inc (List.range (limit + 1)) (run, emptyVector)

end

#print axioms split_records_one_per_marker
#print axioms emit_records_its_outputs
#print axioms emit_erases_to_inline_fan
#print axioms eraseScale
#print axioms eraseSum
#print axioms Expr.paths
#print axioms emit
#print axioms highSeed
#print axioms prepare
#print axioms fastTable
#print axioms inverseTable
#print axioms composeWindow
#print axioms compute
#print axioms runFromLive
#print axioms runFromFewer
#print axioms LaneProgram.retainedView
#print axioms LaneProgram.value

end EnePaper.SourcePath
