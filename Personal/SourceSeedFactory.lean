import Personal.HighDigitPacketDefinitions
import Personal.HighDigitFanPolicyDefinitions
import Personal.SeedViewBridgeDefinitions
import Personal.SourceFanConstructionDefinitions

/-! Factored §13.4 program from the live HighSeedPacketBounds translation.
The circuit returns its source data and its admissibility proposition as data. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
noncomputable section
namespace EnePaper.SourcePath

abbrev Point := Real × Real
abbrev Word (q n : Nat) := Fin n → Fin q
abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
abbrev Env (q n : Nat) := Word q n × Perm n × Word q n × (Nat → Fin n → Int)
abbrev Signal (q n : Nat) := Nat × Real × (Env q n → Fin n → Nat → Int)
abbrev Leg (q n : Nat) := Point × (Env q n → Int)
abbrev Plan (q n : Nat) := List Nat × List (Leg q n)
abbrev Packet (q n : Nat) := Bool × Nat × Nat × Nat ×
  Signal q n × Finset Point × Signal q n × Finset Point ×
  (Nat → Signal q n) × (Nat → Finset Point)

abbrev Seed (q n : Nat) := Plan q n × Signal q n × List (Packet q n) × Prop ×
  Finset Point × (Nat → Real) × (Nat → Set Real) × Nat × Real × Real

def liveSeed (q : Nat) (hq : Nat.Prime q) (n : Nat) (B A : Real)
    (k : Nat) (low : Bool) : Seed q n :=
  letI : ∀ I : Type _, _root_.DecidableEq I := _root_.Classical.decEq
  let Plane := _root_.EuclideanSpace _root_.Real (_root_.Fin 2)
  let width (B : _root_.Finset Plane) : _root_.Real :=
    if h : B.Nonempty then
      (1 / 2 : _root_.Real) * _root_.intervalIntegral
        (fun θ : _root_.Real => B.sup' h (fun x =>
          _root_.Real.cos θ * x 0 + _root_.Real.sin θ * x 1))
        0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
    else 0
  let Tensor (k I : Type) := Σ d : I → _root_.Nat, ((i : I) → _root_.Fin (d i)) → k
  let Values (k : Type) := (B : _root_.Finset Plane) → Tensor k ↥B → _root_.EReal
  let unit {k : Type} [_root_.Field k] (I : Type _) : Tensor k I := ⟨fun _ => 1, fun _ => 1⟩
  let inside (B C : _root_.Finset Plane) (h : B ⊆ C) : ↥B → ↥C :=
    fun x => ⟨x.val, h x.property⟩
  let extend {k : Type} [_root_.Field k] (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Tensor k ↥B) : Tensor k ↥C :=
    let d (x : ↥C) := if hx : x.val ∈ B then T.1 ⟨x.val, hx⟩ else 1
    ⟨d, fun a => T.2 (fun x =>
      _root_.Fin.cast (_root_.dite_eq_left x.property) (a (inside B C h x)))⟩
  let tensorProduct {k : Type} [_root_.Field k] (I : Type _) (T U : Tensor k I) : Tensor k I :=
    ⟨fun i => T.1 i * U.1 i, fun a =>
      T.2 (fun i => (_root_.finProdFinEquiv.symm (a i)).1) *
      U.2 (fun i => (_root_.finProdFinEquiv.symm (a i)).2)⟩
  let directSum {k : Type} [_root_.Field k] (B : _root_.Finset Plane) (T U : Tensor k ↥B) : Tensor k ↥B :=
    ⟨fun i => T.1 i + U.1 i, fun a =>
      if h : ∀ i : ↥B, (a i).val < T.1 i then
        T.2 (fun i => _root_.Fin.castLT (a i) (h i))
      else if h : ∀ i : ↥B, T.1 i ≤ (a i).val then
        U.2 (fun i => _root_.Fin.subNat (T.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (a i)) (h i))
      else 0⟩
  let coord {k I : Type} (T : Tensor k I) (p : I → Plane) (x : Plane) :=
    (i : {i : I // p i = x}) → _root_.Fin (T.1 i.val)
  let group {k I : Type} [_root_.Fintype I] (T : Tensor k I)
      (p : I → Plane) (B : _root_.Finset Plane) (h : ∀ i, p i ∈ B) :
      Tensor k ↥B :=
    letI (x : ↥B) : _root_.Fintype (coord T p x.val) := _root_.inferInstanceAs
      (_root_.Fintype ((i : {i : I // p i = x.val}) → _root_.Fin (T.1 i.val)))
    ⟨fun x => _root_.Fintype.card (coord T p x.val), fun a =>
      T.2 (fun i => (_root_.Fintype.equivFin (coord T p (p i))).symm
        (a ⟨p i, h i⟩) ⟨i, _root_.rfl⟩)⟩
  let placed {k I : Type} [_root_.Fintype I] (Q : Values k) (T : Tensor k I)
      (p : I → Plane) : _root_.EReal :=
    let B := _root_.Finset.image p (_root_.Finset.univ : _root_.Finset I)
    Q B (group T p B
      (fun i => _root_.Finset.mem_image.mpr ⟨i, _root_.Finset.mem_univ i, _root_.rfl⟩))
  let applyMaps {k : Type} [_root_.Field k] (B : _root_.Finset Plane) (T : Tensor k ↥B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) k) :
      Tensor k ↥B :=
    ⟨d, fun b => _root_.Finset.sum _root_.Finset.univ (fun a : (x : ↥B) → _root_.Fin (T.1 x) =>
      T.2 a * _root_.Finset.prod _root_.Finset.univ (fun x => M x (b x) (a x)))⟩
  let monotoneMaps {k : Type} [_root_.Field k] (Q : Values k) (allowed : k → Prop) : Prop :=
    ∀ (B : _root_.Finset Plane) (T : Tensor k ↥B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) k),
      (∀ x j i, allowed (M x j i)) → Q B (applyMaps B T d M) ≤ Q B T
  let rules {k : Type} [_root_.Field k] (Q : Values k) : Prop :=
    Q ∅ (@unit k _ ↥(∅ : _root_.Finset Plane)) = 0 ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor k ↥B),
      (T.2 = 0 → Q B T = ⊥) ∧ (T.2 ≠ 0 → ∃ a : _root_.Real, Q B T = (a : _root_.EReal))) ∧
    (∀ (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Tensor k ↥B),
      Q C (extend B C h T) = Q B T) ∧
    (∀ (B C : _root_.Finset Plane) (T : Tensor k ↥B) (U : Tensor k ↥C),
      Q (B ∪ C) (tensorProduct ↥(B ∪ C)
        (extend B (B ∪ C) _root_.Finset.subset_union_left T)
        (extend C (B ∪ C) _root_.Finset.subset_union_right U)) = Q B T + Q C U) ∧
    (∀ (B : _root_.Finset Plane), B.Nonempty → ∀ T U : Tensor k ↥B,
      let w := width B
      (0 < w → _root_.EReal.exp (Q B (directSum B T U) / (w : _root_.EReal)) =
        _root_.EReal.exp (Q B T / (w : _root_.EReal)) +
          _root_.EReal.exp (Q B U / (w : _root_.EReal))) ∧
      (w = 0 → Q B (directSum B T U) = _root_.Max.max (Q B T) (Q B U)))
  let geometric {k : Type} [_root_.Field k] (Q : Values k) : Prop :=
    rules Q ∧ monotoneMaps Q (fun _ => _root_.True) ∧
    ∀ (B : _root_.Finset Plane) (T : Tensor k ↥B) (c : _root_.Real), 0 < c →
      placed Q T (fun x => c • x.val) = (c : _root_.EReal) * Q B T
  let maxPadicNorm (p : _root_.Nat) (B : _root_.Finset Plane)
      (T : Tensor _root_.Rat ↥B) : _root_.Real :=
    let magnitudes := _root_.Finset.image
      (fun a : (x : ↥B) → _root_.Fin (T.1 x) =>
        (_root_.padicNorm p (T.2 a) : _root_.Real)) _root_.Finset.univ
    (_root_.Insert.insert 0 magnitudes).sup'
      ⟨0, _root_.Finset.mem_insert_self 0 magnitudes⟩ (fun s => s)
  let admissible (H : Values _root_.Rat) (p : _root_.Nat) (parameter : _root_.Real)
      (L : Values _root_.Rat) : Prop :=
    rules L ∧ monotoneMaps L (fun c => _root_.padicNorm p c ≤ 1) ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B)
        (c : _root_.Rat), c ≠ 0 →
      L B ⟨T.1, fun a => c * T.2 a⟩ =
        L B T + ((parameter * _root_.Real.log (_root_.padicNorm p c : _root_.Real)) : _root_.EReal)) ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B), T.2 ≠ 0 →
      L B T ≤ H B T + ((parameter * _root_.Real.log (maxPadicNorm p B T)) : _root_.EReal))
  let inducedReduction (q : _root_.Nat) [_root_.Fact (_root_.Nat.Prime q)]
      (L : Values _root_.Rat) (J : Values (_root_.ZMod q)) : Prop :=
    geometric J ∧
      ∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B), maxPadicNorm q B T ≤ 1 →
        let residue : Tensor (_root_.ZMod q) ↥B :=
          ⟨T.1, fun a => ((T.2 a).num : _root_.ZMod q) / ((T.2 a).den : _root_.ZMod q)⟩
        let w := width B
        (0 < w →
          _root_.Filter.Tendsto (fun n : _root_.Nat =>
            let a := ((n + 1 : _root_.Nat) : _root_.Real)
            _root_.EReal.exp (((a : _root_.EReal) *
              placed L T (fun x => (1 / a) • x.val)) / (w : _root_.EReal)))
            _root_.Filter.atTop (_root_.nhds (_root_.EReal.exp (J B residue / (w : _root_.EReal))))) ∧
        (w = 0 → residue.2 ≠ 0 → J B residue = 0)
  let H : Values _root_.Rat := _root_.EnePaper.FixedContext.H
  let selectedLocal (q : _root_.Nat) : Values _root_.Rat :=
    @_root_.Classical.epsilon (Values _root_.Rat) ⟨fun _ _ => 0⟩
      (fun L => admissible H q 1 L)
  let selectedReduction (q : _root_.Nat) (hq : _root_.Nat.Prime q) : Values (_root_.ZMod q) :=
    letI : _root_.Fact (_root_.Nat.Prime q) := ⟨hq⟩
    @_root_.Classical.epsilon (Values (_root_.ZMod q)) ⟨fun _ _ => 0⟩
      (fun J => inducedReduction q (selectedLocal q) J)
  let Alphabet := Σ A : Type, _root_.Fintype A
  let Legs := Σ I : Alphabet, (I.1 → Alphabet) × (I.1 → Plane)
  let Coordinates (L : Legs) := (i : L.1.1) → (L.2.1 i).1
  let Context (Base : Alphabet) :=
    Σ C : Alphabet, Σ L : Legs, (C.1 → Base.1) × (C.1 → Coordinates L)
  let logValue {k : Type} [_root_.Field k] {Base : Alphabet}
      (Q : Values k) (T : Context Base) : _root_.Real :=
    let C := T.1
    let L := T.2.1
    let Leg := _root_.Unit ⊕ L.1.1
    let Label : Leg → Type := _root_.Sum.elim (fun _ => C.1) (fun i => (L.2.1 i).1)
    letI : _root_.Fintype C.1 := C.2
    letI : _root_.Fintype L.1.1 := L.1.2
    letI (j : Leg) : _root_.Fintype (Label j) :=
      @_root_.Sum.rec _ _ (fun j => _root_.Fintype (Label j))
        (fun _ => C.2) (fun i => (L.2.1 i).2) j
    let U : Tensor k Leg :=
      ⟨fun j => _root_.Fintype.card (Label j), fun a =>
        let label (j : Leg) := (_root_.Fintype.equivFin (Label j)).symm (a j)
        let compatible : Prop :=
          ∀ i : L.1.1, label (_root_.Sum.inr i) = T.2.2.2 (label (_root_.Sum.inl ())) i
        @_root_.ite k compatible (_root_.Classical.propDecidable compatible) 1 0⟩
    (placed Q U (_root_.Sum.elim (fun _ => 0) L.2.2)).toReal
  let appendSignals {Base : Alphabet} (T : Context Base) (Choices : Alphabet)
      (n : _root_.Nat) (sites : _root_.Fin n → _root_.List Plane)
      (signal : T.1.1 → Choices.1 → _root_.Fin n → _root_.Int)
      (next : T.1.1 → Choices.1 → Base.1) : Context Base :=
    let C := T.1
    let L := T.2.1
    letI : _root_.Fintype C.1 := C.2
    letI : _root_.Fintype Choices.1 := Choices.2
    letI : _root_.Fintype L.1.1 := L.1.2
    let NewCenter := C.1 × Choices.1
    let Copy := Σ j : _root_.Fin n, _root_.Fin (sites j).length
    letI : _root_.Fintype NewCenter := _root_.inferInstanceAs (_root_.Fintype (C.1 × Choices.1))
    letI : _root_.Fintype Copy :=
      _root_.inferInstanceAs (_root_.Fintype (Σ j : _root_.Fin n, _root_.Fin (sites j).length))
    let labels (j : _root_.Fin n) : _root_.Finset _root_.Int :=
      _root_.Finset.image (fun cu : NewCenter => signal cu.1 cu.2 j) _root_.Finset.univ
    let newC : Alphabet := ⟨NewCenter, _root_.inferInstance⟩
    let newL : Legs := ⟨⟨L.1.1 ⊕ Copy, _root_.inferInstance⟩,
      _root_.Sum.elim L.2.1 (fun v => ⟨↥(labels v.1), _root_.inferInstance⟩),
      _root_.Sum.elim L.2.2 (fun v => _root_.List.get (sites v.1) v.2)⟩
    ⟨newC, newL, fun cu => next cu.1 cu.2, fun cu j =>
      @_root_.Sum.rec _ _ (fun i => (newL.2.1 i).1) (T.2.2.2 cu.1)
        (fun v => ⟨signal cu.1 cu.2 v.1,
          _root_.Finset.mem_image.mpr ⟨cu, _root_.Finset.mem_univ cu, _root_.rfl⟩⟩) j⟩
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  let J := selectedReduction q hq
  letI := _root_.Classical.propDecidable
  let Point := _root_.Real × _root_.Real
  let O : Point := (0, 0)
  let toPlane (p : Point) : Plane :=
    _root_.WithLp.toLp 2 (fun i : _root_.Fin 2 => if i = 0 then p.1 else p.2)
  let dot (x P : Point) : _root_.Real := x.1 * P.1 + x.2 * P.2
  let support (B : _root_.Finset Point) (P : Point) : _root_.Real :=
    if h : _root_.Finset.Nonempty B then _root_.Finset.sup' B h (fun x => dot x P) else 0
  let integral (f : _root_.Real → _root_.Real) : _root_.Real :=
    (1 / 2) * _root_.intervalIntegral f 0 (2 * _root_.Real.pi)
      _root_.MeasureTheory.MeasureSpace.volume
  let direction (θ : _root_.Real) : Point := (_root_.Real.cos θ, _root_.Real.sin θ)
  let vertices (points : _root_.Finset Point) :=
    points.filter (fun p => p ∈ _root_.Set.extremePoints _root_.Real
      (_root_.convexHull _root_.Real (points : _root_.Set Point)))
  let positivePart (x : _root_.Real) := _root_.Max.max x 0
  let ceilNat (x : _root_.Real) := (_root_.Int.ceil x).toNat
  let logq := _root_.Real.log (q : _root_.Real)
  let modulus (magnitude slack : _root_.Real) :=
    q ^ ceilNat ((_root_.Real.log magnitude + slack) / logq)
  let Word (n : _root_.Nat) := _root_.Fin n → _root_.Fin q
  let Perm (n : _root_.Nat) := _root_.Equiv.Perm (_root_.Fin n)
  let Env (n : _root_.Nat) :=
    Word n × Perm n × Word n × (_root_.Nat → _root_.Fin n → _root_.Int)
  let Signal (n : _root_.Nat) :=
    _root_.Nat × _root_.Real × (Env n → _root_.Fin n → _root_.Nat → _root_.Int)
  let Leg (n : _root_.Nat) := Point × (Env n → _root_.Int)
  let Plan (n : _root_.Nat) := _root_.List _root_.Nat × _root_.List (Leg n)
  let atSites {n : _root_.Nat} (points : _root_.Finset Point) (x : Env n → _root_.Int) :=
    points.toList.map (fun p => (p, x))
  let vectorCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Env n → _root_.Fin n → _root_.Int) : _root_.List (Leg n) :=
    (_root_.List.ofFn fun i : _root_.Fin n => atSites points (fun c => x c i)).flatten
  let signalCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Signal n) : _root_.List (Leg n) :=
    ((_root_.List.range (x.1 + 1)).map
      (fun e => vectorCopies (vertices points) (fun c i => x.2.2 c i e))).flatten
  let planCenter {n : _root_.Nat} (low : _root_.Bool)
      (moduli : _root_.List _root_.Nat) : Type :=
    let A := _root_.Fin n → _root_.Fin (if low then q else 1)
    let Fresh := (d : _root_.Fin moduli.length) → _root_.Fin n →
      _root_.Fin (moduli.get d)
    let Center := Word n × Perm n × A × Fresh
    Center
  let environment {n : _root_.Nat} (low : _root_.Bool) (moduli : _root_.List _root_.Nat)
      (c : planCenter (n := n) low moduli) : Env n :=
    (c.1, c.2.1, (fun i => ⟨(c.2.2.1 i).val % q, _root_.Nat.mod_lt _ hq.pos⟩), fun d i =>
      if h : d < moduli.length then ((c.2.2.2 ⟨d, h⟩ i).val : _root_.Int) else 0)
  let heldOn {n : _root_.Nat} (low : _root_.Bool) (plan : Plan n)
      (K : _root_.Finset Point) {L : Type} (x : Env n → L) : Prop :=
    ∀ p ∈ vertices K, p = O ∨
      ∃ decode : ({i : _root_.Fin plan.2.length // (plan.2.get i).1 = p} → _root_.Int) → L,
        ∀ c : planCenter (n := n) low plan.1,
          let env := environment low plan.1 c
          decode (fun i => (plan.2.get i.val).2 env) = x env
  let norm (p : Point) : _root_.Real := _root_.Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  let fanAdmissible (holding positive negative : _root_.Finset Point)
      (d m₀ m₁ : _root_.Nat) (hd : 0 < d) (sites : _root_.Fin d → _root_.Finset Point)
      (h ε : _root_.Real) : Prop :=
    let Polar := _root_.Fin d
    let nominal :=
      _root_.Real.log (m₀ : _root_.Real) *
        integral (fun θ => support (positive ∪ negative) (direction θ)) +
      _root_.Real.log (m₁ : _root_.Real) * integral (fun θ =>
        let f (i : Polar) := support (sites i) (direction θ)
        _root_.Finset.sum _root_.Finset.univ f -
          _root_.Finset.inf' _root_.Finset.univ
          ⟨⟨0, hd⟩, _root_.Finset.mem_univ _⟩ f)
    ∀ (Base : Alphabet) (T : Context Base) (x : T.1.1 → _root_.Int),
      _root_.Nonempty T.1.1 →
      (∀ c, |(x c : _root_.Real)| ≤ _root_.Real.exp h) →
      (∀ p ∈ vertices holding, p = O ∨
        ∃ decode : ((i : {i : T.2.1.1.1 // T.2.1.2.2 i = toPlane p}) →
            (T.2.1.2.1 i.val).1) → _root_.Int,
          ∀ c, decode (fun i => T.2.2.2 c i.val) = x c) →
      let atSites (K : _root_.Finset Point) := (vertices K).toList.map toPlane
      let half := appendSignals T ⟨_root_.Fin m₀, _root_.inferInstance⟩ 2
        (fun j => atSites (if j.val = 0 then positive else negative))
        (fun c u j => if j.val = 0 then (u.val : _root_.Int) else x c - u.val)
        (fun c _ => T.2.2.1 c)
      let extended := appendSignals half
        ⟨_root_.Fin (d - 1) → _root_.Fin m₁, _root_.inferInstance⟩ d
        (fun j => atSites (sites j))
        (fun cu cuts j =>
          let partialSum (i : _root_.Nat) : _root_.Int :=
            if i = 0 then 0 else if hi : i - 1 < d - 1 then
              (cuts ⟨i - 1, hi⟩).val else cu.2.val
          partialSum (j.val + 1) - partialSum j.val)
        (fun c _ => half.2.2.1 c)
      logValue H extended - logValue H T ∈ _root_.Set.Icc nominal (nominal + ε) ∧
      logValue J extended - logValue J T ∈ _root_.Set.Icc nominal (nominal + ε)
  let append {n : _root_.Nat} (plan : Plan n) (legs : _root_.List (Leg n)) : Plan n :=
    (plan.1, plan.2 ++ legs)
  let binary {n : _root_.Nat} (plan : Plan n) (x : Signal n) (slack : _root_.Real)
      (positive negative : _root_.Finset Point) : Plan n × Signal n × Signal n :=
    let L := modulus x.2.1 slack
    let u : Signal n := (x.1, (L : _root_.Real), fun c i e => c.2.2.2 (plan.1.length + e) i)
    let v : Signal n :=
      (x.1, x.2.1 + (L : _root_.Real), fun c i e => x.2.2 c i e - u.2.2 c i e)
    ((plan.1 ++ _root_.List.replicate (x.1 + 1) L,
      plan.2 ++ signalCopies positive u ++ signalCopies negative v), u, v)
  let permCode {n : _root_.Nat} (c : Env n) : _root_.Int :=
    (_root_.Fintype.equivFin (Perm n) c.2.1).val
  let permute {n : _root_.Nat} (inverse : _root_.Bool) (x : Signal n) : Signal n :=
    (x.1, x.2.1, fun c i e =>
      x.2.2 c (if inverse then c.2.1 i else (_root_.Equiv.symm c.2.1) i) e)
  let permutationGate {n : _root_.Nat} (plan : Plan n) (inverse : _root_.Bool)
      (points : _root_.Finset Point) (x : Signal n) : Plan n × Signal n :=
    let output := permute inverse x
    (append plan (atSites (vertices points) (permCode (n := n)) ++
      signalCopies points x ++ signalCopies points output), output)
  let multiply {n : _root_.Nat} (x y : Signal n) : Signal n :=
    (x.1 + y.1, (x.1 + 1 : _root_.Nat) * x.2.1 * y.2.1, fun c i e =>
      _root_.Finset.sum (_root_.Finset.Icc 0 x.1) (fun a =>
        if a ≤ e ∧ e - a ≤ y.1 then x.2.2 c i a * y.2.2 c i (e - a) else 0))
  let sumSignals {n : _root_.Nat} (degree : _root_.Nat) (xs : _root_.List (Signal n)) : Signal n :=
    (degree, 1 + (xs.map (fun x => x.2.1)).sum, fun c i e =>
      (xs.map (fun x => x.2.2 c i e)).sum)
  let subtract {n : _root_.Nat} (x y : Signal n) : Signal n :=
    (x.1, x.2.1 + y.2.1, fun c i e => x.2.2 c i e - y.2.2 c i e)
  let circuit {n : _root_.Nat} (B A : _root_.Real) (k : _root_.Nat) (low : _root_.Bool) :=
    let T₀ := B ^ (120 : _root_.Nat)
    let U := B ^ (130 : _root_.Nat)
    let g := B ^ (-200 : _root_.Int)
    let wf := B ^ (-250 : _root_.Int)
    let W₀ := B ^ (5000 : _root_.Nat)
    let χ := B ^ (-12 : _root_.Int)
    let p := B ^ (6000 : _root_.Nat)
    let Kcom : _root_.Finset Point := {O, (-W₀, 0), (-W₀ * T₀, -W₀)}
    let K₀ : _root_.Finset Point := {O, (-W₀, 0), (W₀, W₀)}
    let Kin := K₀ ∪ Kcom
    let S : _root_.Finset Point := {O, (-p, 0), (p, 0), (-p, -p), (p, -p)}
    let Kup : _root_.Finset Point := _root_.Insert.insert (B ^ 210 * (3 * g), -(B ^ 210)) Kcom
    let Kdown : _root_.Finset Point := _root_.Insert.insert (B ^ 210 * (3 * g), B ^ 210) Kcom
    let gap (plan : Plan n) (x : Signal n) := binary plan x (500 * _root_.Real.log B) Kup Kdown
    let initial : Plan n :=
      ([], vectorCopies (n := n) Kin (fun c i => (c.1 i).val) ++
        atSites (n := n) S (permCode (n := n)) ++
        if low then vectorCopies (n := n) Kin (fun c i => (c.2.2.1 i).val) else [])
    let Y : Signal n := (if low then 1 else 0, q, fun c i e =>
      if low && e == 0 then (c.2.2.1 i).val else (c.1 i).val)
    let regularCount := ceilNat (2 * U / wf)
    let edge (t : _root_.Nat) := -U + 2 * U * t / regularCount
    let regular := _root_.Finset.Icc 1 regularCount
    let interval (i : _root_.Nat) : _root_.Set _root_.Real :=
      _root_.Set.Icc (edge (i - 1)) (edge i)
    let normal (t : _root_.Real) : Point :=
      let d := _root_.Max.max |t| 1
      (-t / d, 1 / d)
    let corners : _root_.Finset Point := {(1, 1), (-1, 1)}
    let rightNormals (t : _root_.Real) : _root_.Finset Point :=
      {(-1, 0), normal t} ∪ corners.filter (fun p => t ≤ -p.1)
    let leftNormals (t : _root_.Real) : _root_.Finset Point :=
      {(1, 0), normal t} ∪ corners.filter (fun p => -p.1 ≤ t)
    let square : _root_.Finset Point := {(-W₀, -W₀), (-W₀, W₀), (W₀, -W₀), (W₀, W₀)}
    let wall (M : _root_.Real) (normals : _root_.Finset Point) : _root_.Finset Point :=
      _root_.Insert.insert O (normals.biUnion (fun p =>
        square.image (fun z => (M * p.1 + z.1, M * p.2 + z.2))))
    let ε := B ^ (-900 : _root_.Int)
    let d := regularCount + 2
    let fan (plan : Plan n) (holding : _root_.Finset Point) (x : Signal n) :=
      let h := _root_.Real.log x.2.1
      let Q := (2 + h) * ((d + 1 : _root_.Nat) : _root_.Real) * W₀ / ε
      let M := _root_.Real.rpow Q A
      let M' := _root_.Real.rpow Q (4 * A)
      let slack := 8 * A * _root_.Real.log Q
      let positive : _root_.Finset Point := holding ∪ {(-M', 20 * M), (-M', -20 * M)}
      let negative : _root_.Finset Point := holding ∪ {(M', 20 * M), (M', -20 * M)}
      let first := binary plan x slack positive negative
      let x' := first.2.1
      let L := modulus (x'.2.1 + _root_.Real.exp h) slack
      let part (j : _root_.Nat) (c : Env n) (i : _root_.Fin n) (e : _root_.Nat) :=
        if j = 0 then 0 else if j = d then x'.2.2 c i e else
          c.2.2.2 (first.1.1.length + (j - 1) * (x.1 + 1) + e) i
      let packets (j : _root_.Nat) : Signal n :=
        if j = d then first.2.2 else
          (x.1, (L : _root_.Real) + x'.2.1, fun c i e => part (j + 1) c i e - part j c i e)
      let packetSites (j : _root_.Nat) :=
        if j = d then negative else
          positive ∪ (if j = 0 then {O} else wall (-M) (leftNormals (edge (j - 1)))) ∪
            (if j + 1 = d then {O} else wall M (rightNormals (edge j)))
      let legs := ((_root_.List.range d).map (fun j => signalCopies (packetSites j) (packets j))).flatten
      let nextPlan : Plan n :=
        (first.1.1 ++ _root_.List.replicate ((d - 1) * (x.1 + 1)) L, first.1.2 ++ legs)
      let certificate : Prop :=
        0 ≤ h ∧ h ≤ B ^ (4 : _root_.Nat) ∧ 1 ≤ W₀ ∧ 0 < ε ∧ ε ≤ 1 ∧
        (∀ (i : _root_.Fin n) (e : _root_.Nat), e ≤ x.1 →
          heldOn low plan holding (fun c => x.2.2 c i e)) ∧
        (∀ (c : planCenter (n := n) low plan.1) (i : _root_.Fin n) (e : _root_.Nat),
          e ≤ x.1 → |(x.2.2 (environment low plan.1 c) i e : _root_.Real)| ≤ _root_.Real.exp h) ∧
        fanAdmissible holding positive negative d (modulus x.2.1 slack) L (_root_.Nat.zero_lt_succ (regularCount + 1)) (fun j => packetSites j.val) h ε
      (nextPlan, packets, packetSites, certificate)
    let acceptedLeft := regular.filter (fun i => interval i ⊆ _root_.Set.Icc (-U) (-g))
    let acceptedRight := regular.filter (fun i => interval i ⊆ _root_.Set.Icc g U)
    let pairs := acceptedLeft.toList.flatMap (fun i => acceptedRight.toList.map (fun j => (i, j)))
    let Packet := _root_.Bool × _root_.Nat × _root_.Nat × _root_.Nat ×
      Signal n × _root_.Finset Point × Signal n × _root_.Finset Point ×
      (_root_.Nat → Signal n) × (_root_.Nat → _root_.Finset Point)
    let branch (plan : Plan n) (stage degree : _root_.Nat) (side : _root_.Bool) (x y : Signal n)
        (Kx Ky : _root_.Finset Point) :=
      let xs := fan plan Kx x
      let ys := fan xs.1 Ky y
      let result := pairs.foldl
        (fun (acc : Plan n × _root_.List Packet × Prop) (ij : _root_.Nat × _root_.Nat) =>
          let x := xs.2.1 ij.1
          let y := ys.2.1 ij.2
          let xy := multiply x y
          let productPlan := append acc.1
            (signalCopies Kcom x ++ signalCopies Kcom y ++ signalCopies Kcom xy)
          let ws := fan productPlan Kcom xy
          let keep := regular.filter (fun w =>
            ∃ ax ∈ interval ij.1, ∃ ay ∈ interval ij.2, ∃ aw ∈ interval w,
              |(ay - aw) / (ay - ax) - 1 / (stage : _root_.Real)| ≤ χ)
          (ws.1, acc.2.1 ++ keep.toList.map (fun w =>
            (side, ij.1, ij.2, w, x, xs.2.2.1 ij.1, y, ys.2.2.1 ij.2, ws.2.1, ws.2.2.1)),
            acc.2.2 ∧ ws.2.2.2)) (ys.1, [], xs.2.2.2 ∧ ys.2.2.2)
      let selected := result.2.1.map (fun p : Packet =>
        let (_, _, _, w, _, _, _, _, ws, _) := p
        ws w)
      let total := sumSignals degree selected
      (append result.1 ((selected.map (signalCopies Kcom)).flatten ++ signalCopies Kcom total),
        total, result.2.1, result.2.2)
    let b := permutationGate initial false Kcom Y
    let first := gap b.1 b.2
    let stageStep (plan : Plan n) (prior : Signal n) (stage : _root_.Nat) :=
      let degree := if low then stage else 0
      let inverse := permutationGate plan true Kup prior
      let left := branch inverse.1 stage degree true Y inverse.2 Kin Kup
      let right := branch left.1 stage degree false first.2.2 prior Kdown Kup
      let forward := permutationGate right.1 false Kcom left.2.1
      let output := subtract forward.2 right.2.1
      let computed := append forward.1 (signalCopies Kcom output)
      (computed, output, left.2.2.1 ++ right.2.2.1, left.2.2.2 ∧ right.2.2.2)
    let beforeLast := (_root_.List.range (k - 2)).foldl
      (fun (acc : Plan n × Signal n × Prop) i =>
        let step := stageStep acc.1 acc.2.1 (i + 2)
        let next := gap step.1 step.2.1
        (next.1, next.2.1, acc.2.2 ∧ step.2.2.2)) (first.1, first.2.1, _root_.True)
    let last := stageStep beforeLast.1 beforeLast.2.1 k
    (last.1, last.2.1, last.2.2.1, beforeLast.2.2 ∧ last.2.2.2, S, edge, interval, d, wf, W₀)
  circuit (n := n) B A k low

abbrev SeedInputs (q n : Nat) := Plan q n × List (Packet q n) ×
  (Nat → Real) × (Nat → Set Real)

def fewerSeed (q : Nat) (hq : Nat.Prime q) (n : Nat) (B A : Real)
    (k : Nat) (low : Bool) : SeedInputs q n :=
  letI : ∀ I : Type, _root_.DecidableEq I := _root_.Classical.decEq
  letI : ∀ P : Prop, _root_.Decidable P := _root_.Classical.propDecidable
  let Point := _root_.Real × _root_.Real
  let O : Point := (0, 0)
  let direction (θ : _root_.Real) : Point := (_root_.Real.cos θ, _root_.Real.sin θ)
  let vertices (points : _root_.Finset Point) :=
    points.filter (fun p => p ∈ _root_.Set.extremePoints _root_.Real
      (_root_.convexHull _root_.Real (points : _root_.Set Point)))
  let ceilNat (x : _root_.Real) := (_root_.Int.ceil x).toNat
  let logq := _root_.Real.log (q : _root_.Real)
  let modulus (magnitude slack : _root_.Real) :=
    q ^ ceilNat ((_root_.Real.log magnitude + slack) / logq)
  let Word (n : _root_.Nat) := _root_.Fin n → _root_.Fin q
  let Perm (n : _root_.Nat) := _root_.Equiv.Perm (_root_.Fin n)
  let Env (n : _root_.Nat) :=
    Word n × Perm n × Word n × (_root_.Nat → _root_.Fin n → _root_.Int)
  let Signal (n : _root_.Nat) :=
    _root_.Nat × _root_.Real × (Env n → _root_.Fin n → _root_.Nat → _root_.Int)
  let Leg (n : _root_.Nat) := Point × (Env n → _root_.Int)
  let Plan (n : _root_.Nat) := _root_.List _root_.Nat × _root_.List (Leg n)
  let atSites {n : _root_.Nat} (points : _root_.Finset Point) (x : Env n → _root_.Int) :=
    points.toList.map (fun p => (p, x))
  let vectorCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Env n → _root_.Fin n → _root_.Int) : _root_.List (Leg n) :=
    (_root_.List.ofFn fun i : _root_.Fin n => atSites points (fun c => x c i)).flatten
  let signalCopies {n : _root_.Nat} (points : _root_.Finset Point)
      (x : Signal n) : _root_.List (Leg n) :=
    ((_root_.List.range (x.1 + 1)).map
      (fun e => vectorCopies (vertices points) (fun c i => x.2.2 c i e))).flatten
  let planCenter {n : _root_.Nat} (low : _root_.Bool)
      (moduli : _root_.List _root_.Nat) : Type :=
    let A := _root_.Fin n → _root_.Fin (if low then q else 1)
    let Fresh := (d : _root_.Fin moduli.length) → _root_.Fin n →
      _root_.Fin (moduli.get d)
    let Center := Word n × Perm n × A × Fresh
    Center
  let environment {n : _root_.Nat} (low : _root_.Bool) (moduli : _root_.List _root_.Nat)
      (c : planCenter (n := n) low moduli) : Env n :=
    (c.1, c.2.1, (fun i => ⟨(c.2.2.1 i).val % q, _root_.Nat.mod_lt _ hq.pos⟩), fun d i =>
      if h : d < moduli.length then ((c.2.2.2 ⟨d, h⟩ i).val : _root_.Int) else 0)
  let norm (p : Point) : _root_.Real := _root_.Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  let append {n : _root_.Nat} (plan : Plan n) (legs : _root_.List (Leg n)) : Plan n :=
    (plan.1, plan.2 ++ legs)
  let binary {n : _root_.Nat} (plan : Plan n) (x : Signal n) (slack : _root_.Real)
      (positive negative : _root_.Finset Point) : Plan n × Signal n × Signal n :=
    let L := modulus x.2.1 slack
    let u : Signal n := (x.1, (L : _root_.Real), fun c i e => c.2.2.2 (plan.1.length + e) i)
    let v : Signal n :=
      (x.1, x.2.1 + (L : _root_.Real), fun c i e => x.2.2 c i e - u.2.2 c i e)
    ((plan.1 ++ _root_.List.replicate (x.1 + 1) L,
      plan.2 ++ signalCopies positive u ++ signalCopies negative v), u, v)
  let permCode {n : _root_.Nat} (c : Env n) : _root_.Int :=
    (_root_.Fintype.equivFin (Perm n) c.2.1).val
  let permute {n : _root_.Nat} (inverse : _root_.Bool) (x : Signal n) : Signal n :=
    (x.1, x.2.1, fun c i e =>
      x.2.2 c (if inverse then c.2.1 i else (_root_.Equiv.symm c.2.1) i) e)
  let permutationGate {n : _root_.Nat} (plan : Plan n) (inverse : _root_.Bool)
      (points : _root_.Finset Point) (x : Signal n) : Plan n × Signal n :=
    let output := permute inverse x
    (append plan (atSites (vertices points) (permCode (n := n)) ++
      signalCopies points x ++ signalCopies points output), output)
  let multiply {n : _root_.Nat} (x y : Signal n) : Signal n :=
    (x.1 + y.1, (x.1 + 1 : _root_.Nat) * x.2.1 * y.2.1, fun c i e =>
      _root_.Finset.sum (_root_.Finset.Icc 0 x.1) (fun a =>
        if a ≤ e ∧ e - a ≤ y.1 then x.2.2 c i a * y.2.2 c i (e - a) else 0))
  let sumSignals {n : _root_.Nat} (degree : _root_.Nat) (xs : _root_.List (Signal n)) : Signal n :=
    (degree, 1 + (xs.map (fun x => x.2.1)).sum, fun c i e =>
      (xs.map (fun x => x.2.2 c i e)).sum)
  let subtract {n : _root_.Nat} (x y : Signal n) : Signal n :=
    (x.1, x.2.1 + y.2.1, fun c i e => x.2.2 c i e - y.2.2 c i e)
  let circuit {n : _root_.Nat} (B A : _root_.Real) (k : _root_.Nat) (low : _root_.Bool) :=
    let T₀ := B ^ (120 : _root_.Nat)
    let U := B ^ (130 : _root_.Nat)
    let g := B ^ (-200 : _root_.Int)
    let wf := B ^ (-250 : _root_.Int)
    let W₀ := B ^ (5000 : _root_.Nat)
    let χ := B ^ (-12 : _root_.Int)
    let p := B ^ (6000 : _root_.Nat)
    let Kcom : _root_.Finset Point := {O, (-W₀, 0), (-W₀ * T₀, -W₀)}
    let K₀ : _root_.Finset Point := {O, (-W₀, 0), (W₀, W₀)}
    let Kin := K₀ ∪ Kcom
    let S : _root_.Finset Point := {O, (-p, 0), (p, 0), (-p, -p), (p, -p)}
    let Kup : _root_.Finset Point := _root_.Insert.insert (B ^ 210 * (3 * g), -(B ^ 210)) Kcom
    let Kdown : _root_.Finset Point := _root_.Insert.insert (B ^ 210 * (3 * g), B ^ 210) Kcom
    let gap (plan : Plan n) (x : Signal n) := binary plan x (500 * _root_.Real.log B) Kup Kdown
    let initial : Plan n :=
      ([], vectorCopies (n := n) Kin (fun c i => (c.1 i).val) ++
        atSites (n := n) S (permCode (n := n)) ++
        if low then vectorCopies (n := n) Kin (fun c i => (c.2.2.1 i).val) else [])
    let Y : Signal n := (if low then 1 else 0, q, fun c i e =>
      if low && e == 0 then (c.2.2.1 i).val else (c.1 i).val)
    let regularCount := ceilNat (2 * U / wf)
    let edge (t : _root_.Nat) := -U + 2 * U * t / regularCount
    let regular := _root_.Finset.Icc 1 regularCount
    let interval (i : _root_.Nat) : _root_.Set _root_.Real :=
      _root_.Set.Icc (edge (i - 1)) (edge i)
    let normal (t : _root_.Real) : Point :=
      let d := _root_.Max.max |t| 1
      (-t / d, 1 / d)
    let corners : _root_.Finset Point := {(1, 1), (-1, 1)}
    let rightNormals (t : _root_.Real) : _root_.Finset Point :=
      {(-1, 0), normal t} ∪ corners.filter (fun p => t ≤ -p.1)
    let leftNormals (t : _root_.Real) : _root_.Finset Point :=
      {(1, 0), normal t} ∪ corners.filter (fun p => -p.1 ≤ t)
    let square : _root_.Finset Point := {(-W₀, -W₀), (-W₀, W₀), (W₀, -W₀), (W₀, W₀)}
    let wall (M : _root_.Real) (normals : _root_.Finset Point) : _root_.Finset Point :=
      _root_.Insert.insert O (normals.biUnion (fun p =>
        square.image (fun z => (M * p.1 + z.1, M * p.2 + z.2))))
    let ε := B ^ (-900 : _root_.Int)
    let d := regularCount + 2
    let fan (plan : Plan n) (holding : _root_.Finset Point) (x : Signal n) :=
      let h := _root_.Real.log x.2.1
      let Q := (2 + h) * ((d + 1 : _root_.Nat) : _root_.Real) * W₀ / ε
      let M := _root_.Real.rpow Q A
      let M' := _root_.Real.rpow Q (4 * A)
      let slack := 8 * A * _root_.Real.log Q
      let positive : _root_.Finset Point := holding ∪ {(-M', 20 * M), (-M', -20 * M)}
      let negative : _root_.Finset Point := holding ∪ {(M', 20 * M), (M', -20 * M)}
      let first := binary plan x slack positive negative
      let x' := first.2.1
      let L := modulus (x'.2.1 + _root_.Real.exp h) slack
      let part (j : _root_.Nat) (c : Env n) (i : _root_.Fin n) (e : _root_.Nat) :=
        if j = 0 then 0 else if j = d then x'.2.2 c i e else
          c.2.2.2 (first.1.1.length + (j - 1) * (x.1 + 1) + e) i
      let packets (j : _root_.Nat) : Signal n :=
        if j = d then first.2.2 else
          (x.1, (L : _root_.Real) + x'.2.1, fun c i e => part (j + 1) c i e - part j c i e)
      let packetSites (j : _root_.Nat) :=
        if j = d then negative else
          positive ∪ (if j = 0 then {O} else wall (-M) (leftNormals (edge (j - 1)))) ∪
            (if j + 1 = d then {O} else wall M (rightNormals (edge j)))
      let legs := ((_root_.List.range d).map (fun j => signalCopies (packetSites j) (packets j))).flatten
      let nextPlan : Plan n :=
        (first.1.1 ++ _root_.List.replicate ((d - 1) * (x.1 + 1)) L, first.1.2 ++ legs)
      (nextPlan, packets, packetSites)
    let acceptedLeft := regular.filter (fun i => interval i ⊆ _root_.Set.Icc (-U) (-g))
    let acceptedRight := regular.filter (fun i => interval i ⊆ _root_.Set.Icc g U)
    let pairs := acceptedLeft.toList.flatMap (fun i => acceptedRight.toList.map (fun j => (i, j)))
    let Packet := _root_.Bool × _root_.Nat × _root_.Nat × _root_.Nat ×
      Signal n × _root_.Finset Point × Signal n × _root_.Finset Point ×
      (_root_.Nat → Signal n) × (_root_.Nat → _root_.Finset Point)
    let branch (plan : Plan n) (stage degree : _root_.Nat) (side : _root_.Bool) (x y : Signal n)
        (Kx Ky : _root_.Finset Point) :=
      let xs := fan plan Kx x
      let ys := fan xs.1 Ky y
      let result := pairs.foldl
        (fun (acc : Plan n × _root_.List Packet) (ij : _root_.Nat × _root_.Nat) =>
          let x := xs.2.1 ij.1
          let y := ys.2.1 ij.2
          let xy := multiply x y
          let productPlan := append acc.1
            (signalCopies Kcom x ++ signalCopies Kcom y ++ signalCopies Kcom xy)
          let ws := fan productPlan Kcom xy
          let keep := regular.filter (fun w =>
            ∃ ax ∈ interval ij.1, ∃ ay ∈ interval ij.2, ∃ aw ∈ interval w,
              |(ay - aw) / (ay - ax) - 1 / (stage : _root_.Real)| ≤ χ)
          (ws.1, acc.2 ++ keep.toList.map (fun w =>
            (side, ij.1, ij.2, w, x, xs.2.2 ij.1, y, ys.2.2 ij.2, ws.2.1, ws.2.2))) ) (ys.1, [])
      let selected := result.2.map (fun p : Packet =>
        let (_, _, _, w, _, _, _, _, ws, _) := p
        ws w)
      let total := sumSignals degree selected
      (append result.1 ((selected.map (signalCopies Kcom)).flatten ++ signalCopies Kcom total),
        total, result.2)
    let b := permutationGate initial false Kcom Y
    let first := gap b.1 b.2
    let stageStep (plan : Plan n) (prior : Signal n) (stage : _root_.Nat) :=
      let degree := if low then stage else 0
      let inverse := permutationGate plan true Kup prior
      let left := branch inverse.1 stage degree true Y inverse.2 Kin Kup
      let right := branch left.1 stage degree false first.2.2 prior Kdown Kup
      let forward := permutationGate right.1 false Kcom left.2.1
      let output := subtract forward.2 right.2.1
      let computed := append forward.1 (signalCopies Kcom output)
      (computed, output, left.2.2 ++ right.2.2)
    let beforeLast := (_root_.List.range (k - 2)).foldl
      (fun (acc : Plan n × Signal n) i =>
        let step := stageStep acc.1 acc.2 (i + 2)
        let next := gap step.1 step.2.1
        (next.1, next.2.1)) (first.1, first.2.1)
    let last := stageStep beforeLast.1 beforeLast.2 k
    (last.1, last.2.2, edge, interval)
  circuit (n := n) B A k low
def Seed.inputs {q n : Nat} (s : Seed q n) : SeedInputs q n :=
  let (plan, _, packets, _, _, edge, interval, _, _, _) := s
  (plan, packets, edge, interval)

def highSeed (q : Nat) (hq : Nat.Prime q) (n : Nat) (B : Real) : Seed q n :=
  liveSeed q hq n B (SourceFanConstruction.exponent q hq) q false

section
local instance (I : Type) : DecidableEq I := Classical.decEq I
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def origin : Point := (0, 0)
def direction (θ : _root_.Real) : Point := (_root_.Real.cos θ, _root_.Real.sin θ)
def vertices (points : _root_.Finset Point) :=
  points.filter (fun p => p ∈ _root_.Set.extremePoints _root_.Real
    (_root_.convexHull _root_.Real (points : _root_.Set Point)))
def ceilNat (x : _root_.Real) := (_root_.Int.ceil x).toNat
def modulus (q : Nat) (magnitude slack : _root_.Real) :=
  q ^ ceilNat ((_root_.Real.log magnitude + slack) / Real.log (q : Real))
def atSites {q n : Nat} (points : _root_.Finset Point) (x : Env q n → _root_.Int) :=
  points.toList.map (fun p => (p, x))
def vectorCopies {q n : Nat} (points : _root_.Finset Point)
    (x : Env q n → _root_.Fin n → _root_.Int) : _root_.List (Leg q n) :=
  (_root_.List.ofFn fun i : _root_.Fin n => atSites points (fun c => x c i)).flatten
def signalCopies {q n : Nat} (points : _root_.Finset Point)
    (x : Signal q n) : _root_.List (Leg q n) :=
  ((_root_.List.range (x.1 + 1)).map
    (fun e => vectorCopies (vertices points) (fun c i => x.2.2 c i e))).flatten
def planCenter {q n : Nat} (low : _root_.Bool)
    (moduli : _root_.List _root_.Nat) : Type :=
  let A := _root_.Fin n → _root_.Fin (if low then q else 1)
  let Fresh := (d : _root_.Fin moduli.length) → _root_.Fin n →
    _root_.Fin (moduli.get d)
  let Center := Word q n × Perm n × A × Fresh
  Center
def environment {q n : _root_.Nat} (hq : Nat.Prime q) (low : _root_.Bool) (moduli : _root_.List _root_.Nat)
    (c : planCenter (q := q) (n := n) low moduli) : Env q n :=
  (c.1, c.2.1, (fun i => ⟨(c.2.2.1 i).val % q, _root_.Nat.mod_lt _ hq.pos⟩), fun d i =>
    if h : d < moduli.length then ((c.2.2.2 ⟨d, h⟩ i).val : _root_.Int) else 0)
def norm (p : Point) : _root_.Real := _root_.Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
def append {q n : Nat} (plan : Plan q n) (legs : _root_.List (Leg q n)) : Plan q n :=
  (plan.1, plan.2 ++ legs)
def binary {q n : _root_.Nat} (plan : Plan q n) (x : Signal q n) (slack : _root_.Real)
    (positive negative : _root_.Finset Point) : Plan q n × Signal q n × Signal q n :=
  let L := modulus q x.2.1 slack
  let u : Signal q n := (x.1, (L : _root_.Real), fun c i e => c.2.2.2 (plan.1.length + e) i)
  let v : Signal q n :=
    (x.1, x.2.1 + (L : _root_.Real), fun c i e => x.2.2 c i e - u.2.2 c i e)
  ((plan.1 ++ _root_.List.replicate (x.1 + 1) L,
    plan.2 ++ signalCopies positive u ++ signalCopies negative v), u, v)
def permCode {q n : Nat} (c : Env q n) : _root_.Int :=
  (_root_.Fintype.equivFin (Perm n) c.2.1).val
def permute {q n : Nat} (inverse : _root_.Bool) (x : Signal q n) : Signal q n :=
  (x.1, x.2.1, fun c i e =>
    x.2.2 c (if inverse then c.2.1 i else (_root_.Equiv.symm c.2.1) i) e)
def permutationGate {q n : Nat} (plan : Plan q n) (inverse : _root_.Bool)
    (points : _root_.Finset Point) (x : Signal q n) : Plan q n × Signal q n :=
  let output := permute inverse x
  (append plan (atSites (vertices points) (permCode (n := n)) ++
    signalCopies points x ++ signalCopies points output), output)
def multiply {q n : Nat} (x y : Signal q n) : Signal q n :=
  (x.1 + y.1, (x.1 + 1 : _root_.Nat) * x.2.1 * y.2.1, fun c i e =>
    _root_.Finset.sum (_root_.Finset.Icc 0 x.1) (fun a =>
      if a ≤ e ∧ e - a ≤ y.1 then x.2.2 c i a * y.2.2 c i (e - a) else 0))
def sumSignals {q n : Nat} (degree : _root_.Nat) (xs : _root_.List (Signal q n)) : Signal q n :=
  (degree, 1 + (xs.map (fun x => x.2.1)).sum, fun c i e =>
    (xs.map (fun x => x.2.2 c i e)).sum)
def subtract {q n : Nat} (x y : Signal q n) : Signal q n :=
  (x.1, x.2.1 + y.2.1, fun c i e => x.2.2 c i e - y.2.2 c i e)
end

end EnePaper.SourcePath
