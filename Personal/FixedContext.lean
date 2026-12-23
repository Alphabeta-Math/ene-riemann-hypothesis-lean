import Mathlib

/- Shared source definitions only. Existence/specification properties of the
chosen objects are NOT assumed or proved here. They must be supplied by the
corresponding checked manuscript theorems. Source: §§4.4–4.5 and LemmaB.4.
No OpenAI code is adapted; only pinned Mathlib is imported. -/
noncomputable section
namespace EnePaper.FixedContext

abbrev Plane := EuclideanSpace Real (Fin 2)
abbrev Point := Real × Real
abbrev Tensor (k I : Type) := Σ d : I → Nat, ((i : I) → Fin (d i)) → k
abbrev Values (k : Type) := (B : Finset Plane) → Tensor k ↥B → EReal

noncomputable def minimumSpec (selected : Values Rat) : Prop :=
  letI : ∀ I : Type, _root_.DecidableEq I := _root_.Classical.decEq
  let Plane := _root_.EuclideanSpace _root_.Real (_root_.Fin 2)
  let Coordinates (B : _root_.Finset Plane) (d : ↥B → _root_.Nat) :=
    (x : ↥B) → _root_.Fin (d x)
  let Array (k : Type) (B : _root_.Finset Plane) :=
    Σ d : ↥B → _root_.Nat, Coordinates B d → k
  let Values := (B : _root_.Finset Plane) → Array _root_.Rat B → _root_.EReal
  let width (B : _root_.Finset Plane) : _root_.Real :=
    if h : _root_.Finset.Nonempty B then
      (1 / 2 : _root_.Real) * _root_.intervalIntegral
        (fun θ : _root_.Real => _root_.Finset.sup' B h
          (fun x => x 0 * _root_.Real.cos θ + x 1 * _root_.Real.sin θ))
        0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
    else 0
  let extend (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Array _root_.Rat B) :
      Array _root_.Rat C :=
    let d (x : ↥C) := if hx : x.val ∈ B then T.1 ⟨x.val, hx⟩ else 1
    ⟨d, fun a => T.2 (fun x =>
      _root_.Fin.cast (_root_.dite_eq_left x.property) (a ⟨x.val, h x.property⟩))⟩
  let tensorProduct (B : _root_.Finset Plane) (T U : Array _root_.Rat B) :
      Array _root_.Rat B :=
    ⟨fun x => T.1 x * U.1 x, fun a =>
      T.2 (fun x => (_root_.Equiv.symm _root_.finProdFinEquiv (a x)).1) *
      U.2 (fun x => (_root_.Equiv.symm _root_.finProdFinEquiv (a x)).2)⟩
  let directSum (B : _root_.Finset Plane) (T U : Array _root_.Rat B) :
      Array _root_.Rat B :=
    ⟨fun x => T.1 x + U.1 x, fun a =>
      if h : ∀ x : ↥B, (a x).val < T.1 x then
        T.2 (fun x => _root_.Fin.castLT (a x) (h x))
      else if h : ∀ x : ↥B, T.1 x ≤ (a x).val then
        U.2 (fun x => _root_.Fin.subNat (T.1 x)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (a x)) (h x))
      else 0⟩
  let applyMaps (B : _root_.Finset Plane) (T : Array _root_.Rat B)
      (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) _root_.Rat) :
      Array _root_.Rat B :=
    ⟨d, fun b => _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (Coordinates B T.1))
      (fun a => T.2 a * _root_.Finset.prod _root_.Finset.univ (fun x : ↥B => M x (b x) (a x)))⟩
  let monotoneMaps (Q : Values) (allowed : _root_.Rat → Prop) : Prop :=
    ∀ (B : _root_.Finset Plane) (T : Array _root_.Rat B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) _root_.Rat),
      (∀ x j i, allowed (M x j i)) → Q B (applyMaps B T d M) ≤ Q B T
  let commonRules (Q : Values) : Prop :=
    Q ∅ ⟨fun _ => 1, fun _ => 1⟩ = 0 ∧
    (∀ (B : _root_.Finset Plane) (T : Array _root_.Rat B),
      (T.2 = 0 → Q B T = ⊥) ∧
      (T.2 ≠ 0 → ∃ a : _root_.Real, Q B T = (a : _root_.EReal))) ∧
    (∀ (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Array _root_.Rat B),
      Q C (extend B C h T) = Q B T) ∧
    (∀ (B C : _root_.Finset Plane) (T : Array _root_.Rat B) (U : Array _root_.Rat C),
      Q (B ∪ C) (tensorProduct (B ∪ C)
        (extend B (B ∪ C) _root_.Finset.subset_union_left T)
        (extend C (B ∪ C) _root_.Finset.subset_union_right U)) = Q B T + Q C U) ∧
    (∀ (B : _root_.Finset Plane), _root_.Finset.Nonempty B → ∀ T U : Array _root_.Rat B,
      let w := width B
      (0 < w → _root_.EReal.exp (Q B (directSum B T U) / (w : _root_.EReal)) =
        _root_.EReal.exp (Q B T / (w : _root_.EReal)) +
          _root_.EReal.exp (Q B U / (w : _root_.EReal))) ∧
      (w = 0 → Q B (directSum B T U) = _root_.Max.max (Q B T) (Q B U)))
  let geometric (Q : Values) : Prop :=
    commonRules Q ∧ monotoneMaps Q (fun _ => _root_.True) ∧
    (∀ (B : _root_.Finset Plane) (T : Array _root_.Rat B)
        (c : _root_.Real) (hc : 0 < c),
      let e : Plane ↪ Plane := ⟨fun x => c • x, _root_.smul_right_injective Plane (_root_.ne_of_gt hc)⟩
      let site := _root_.Finset.equivMap e B
      Q (_root_.Finset.map e B) ⟨fun y => T.1 (_root_.Equiv.symm site y), fun a =>
        T.2 (fun x => _root_.Fin.cast (_root_.congrArg T.1 (_root_.Equiv.symm_apply_apply site x))
          (a (site x)))⟩ =
        (c : _root_.EReal) * Q B T)
  let localEvaluation (p : _root_.Nat) (lam : _root_.Real) (Q : Values) : Prop :=
    commonRules Q ∧ monotoneMaps Q (fun a => _root_.padicNorm p a ≤ 1) ∧
    (∀ (B : _root_.Finset Plane) (T : Array _root_.Rat B) (c : _root_.Rat), c ≠ 0 →
      Q B ⟨T.1, fun a => c * T.2 a⟩ =
        Q B T + ((lam * _root_.Real.log (_root_.padicNorm p c : _root_.Real)) : _root_.EReal))
  let primeNorm (p : _root_.Nat) (B : _root_.Finset Plane) (X : Array _root_.Rat B) :
      _root_.Real :=
    let maximum : _root_.NNReal :=
      _root_.Finset.sup (_root_.Finset.univ : _root_.Finset (Coordinates B X.1))
        (fun a => _root_.Real.toNNReal (_root_.padicNorm p (X.2 a) : _root_.Real))
    (maximum : _root_.Real)
  let euclideanNorm (B : _root_.Finset Plane) (T : Array _root_.Int B) : _root_.Real :=
    _root_.Real.sqrt (_root_.Finset.sum (_root_.Finset.univ : _root_.Finset (Coordinates B T.1))
      (fun a => (T.2 a : _root_.Real) ^ (2 : _root_.Nat)))
  let blockedOrder {I : Type} [_root_.Fintype I]
      (X Y : Σ dims : I → _root_.Nat, ((i : I) → _root_.Fin (dims i)) → _root_.Rat) : Prop :=
    let Coordinates {I : Type _} (dims : I → _root_.Nat) :=
      ∀ i : I, _root_.Fin (dims i)
    let Tensor (I : Type _) := Σ dims : I → _root_.Nat, Coordinates dims → _root_.Rat
    let scale {I : Type _} (a : _root_.Rat) (U : Tensor I) : Tensor I :=
      ⟨U.1, fun x => a * U.2 x⟩
    let integral {I : Type _} (U : Tensor I) : Prop :=
      ∀ x : Coordinates U.1, ∃ z : _root_.Int, U.2 x = (z : _root_.Rat)
    let dyadicHeight (height : _root_.Nat) (q : _root_.Rat) : Prop :=
      (∃ d : _root_.Nat, _root_.Rat.den q = 2 ^ d) ∧
        _root_.Rat.den q ≤ 2 ^ height ∧ |q| ≤ (2 : _root_.Rat) ^ height
    let Blocks (n : _root_.Nat) := _root_.Finset (_root_.Finset (_root_.Fin n))
    let Partition {n : _root_.Nat} (parts : Blocks n) : Prop :=
      (∀ D ∈ parts, _root_.Finset.Nonempty D) ∧
        (∀ t : _root_.Fin n, ∃! D : _root_.Finset (_root_.Fin n), D ∈ parts ∧ t ∈ D)
    let Coarsens {n : _root_.Nat} (seeds parts : Blocks n) (B : _root_.Nat) : Prop :=
      Partition parts ∧ (∀ D ∈ parts, _root_.Finset.card D ≤ B) ∧
        (∀ S ∈ seeds, ∃ D ∈ parts, S ⊆ D)
    let PowerCoordinates {I : Type _} (dims : I → _root_.Nat) (b : _root_.Nat) :=
      ∀ v : I, _root_.Fin b → _root_.Fin (dims v)
    let powerEntry {I : Type _} (U : Tensor I) {b : _root_.Nat}
        (x : PowerCoordinates U.1 b) : _root_.Rat :=
      _root_.Finset.prod _root_.Finset.univ (fun t : _root_.Fin b => U.2 (fun v => x v t))
    let BlockMap {I : Type _} (X Y : Tensor I) (v : I) (b : _root_.Nat) :=
      _root_.Matrix (_root_.Fin b → _root_.Fin (X.1 v))
        (_root_.Fin b → _root_.Fin (Y.1 v)) _root_.Int
    let MapFormat {I : Type _} (X Y : Tensor I) :=
      Σ v : I, Σ b : _root_.Nat, BlockMap X Y v b
    let blockEntry {I : Type _} [_root_.Fintype I] {X Y : Tensor I}
        {n : _root_.Nat} (D : _root_.Finset (_root_.Fin n))
        (A : ∀ v : I, BlockMap X Y v (_root_.Finset.card D))
        (x : PowerCoordinates X.1 n) : _root_.Rat :=
      let order := _root_.Finset.orderIsoOfFin D rfl
      _root_.Finset.sum _root_.Finset.univ
        (fun u : PowerCoordinates Y.1 (_root_.Finset.card D) =>
          powerEntry Y u * _root_.Finset.prod _root_.Finset.univ (fun v : I =>
            (A v (fun t => x v (order t).val) (u v) : _root_.Rat)))
    let blockedTest {I : Type _} [_root_.Fintype I] (X Y : Tensor I) : Prop :=
      ∀ (ε : _root_.Real), 0 < ε → ∀ (c s : _root_.Nat), 1 ≤ c → 1 ≤ s →
        ∃ (B C threshold : _root_.Nat) (allowed : _root_.Finset (MapFormat X Y)),
          ∀ n : _root_.Nat, threshold ≤ n →
          ∀ seeds : Blocks n, Partition seeds → (∀ S ∈ seeds, _root_.Finset.card S ≤ s) →
            ∃ (N : _root_.Nat) (parts : _root_.Fin N → Blocks n)
              (A : ∀ ν : _root_.Fin N, ∀ D : ↥(parts ν), ∀ v : I,
                BlockMap X Y v (_root_.Finset.card D.val))
              (coeff : _root_.Fin N → _root_.Rat) (g : PowerCoordinates X.1 n → _root_.Int)
              (L : PowerCoordinates X.1 n → _root_.Rat),
              (N : _root_.Real) ≤ _root_.Real.exp (ε * (n : _root_.Real)) ∧
              (∀ ν, Coarsens seeds (parts ν) B) ∧
              (∀ ν D v, (⟨v, _root_.Finset.card D.val, A ν D v⟩ : MapFormat X Y) ∈ allowed) ∧
              (∀ ν, dyadicHeight (C * n) (coeff ν)) ∧
              ∀ x : PowerCoordinates X.1 n,
                |L x| ≤ ((2 : _root_.Rat) ^ (c * n))⁻¹ ∧
                powerEntry X x =
                  _root_.Finset.sum _root_.Finset.univ (fun ν : _root_.Fin N =>
                    coeff ν * _root_.Finset.prod _root_.Finset.univ (fun D : ↥(parts ν) =>
                      blockEntry D.val (A ν D) x)) +
                  (2 : _root_.Rat) ^ (c * n) * (g x : _root_.Rat) + L x
    let blocked {I : Type _} [_root_.Fintype I] (X Y : Tensor I) : Prop :=
      ∃ a b : _root_.Rat, a ≠ 0 ∧ b ≠ 0 ∧ integral (scale a X) ∧
        integral (scale b Y) ∧ blockedTest (scale a X) (scale b Y)
    blocked X Y
  let blockedFunctional (Q : Values) : Prop :=
    commonRules Q ∧ monotoneMaps Q (fun _ => _root_.True) ∧
    ∀ (B : _root_.Finset Plane) (X Y : Array _root_.Rat B),
      blockedOrder X Y → Q B X ≤ Q B Y
  let minimalBlocked (H : Values) : Prop :=
    ∀ Psi : Values, blockedFunctional Psi →
      (∀ (B : _root_.Finset Plane) (X : Array _root_.Rat B), Psi B X ≤ H B X) →
      Psi = H
  geometric selected ∧ blockedFunctional selected ∧ minimalBlocked selected

noncomputable def H : Values Rat :=
  @Classical.epsilon (Values Rat) ⟨fun _ _ => 0⟩ minimumSpec

noncomputable def localSpec (q : Nat) (selected : Values Rat) : Prop :=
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
  let euclideanNorm (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B) : _root_.Real :=
    _root_.Real.sqrt (_root_.Finset.sum _root_.Finset.univ
      (fun a : (x : ↥B) → _root_.Fin (T.1 x) => (T.2 a : _root_.Real) ^ (2 : _root_.Nat)))
  let admissible (H : Values _root_.Rat) (p : _root_.Nat) (parameter : _root_.Real)
      (L : Values _root_.Rat) : Prop :=
    rules L ∧ monotoneMaps L (fun c => _root_.padicNorm p c ≤ 1) ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B)
        (c : _root_.Rat), c ≠ 0 →
      L B ⟨T.1, fun a => c * T.2 a⟩ =
        L B T + ((parameter * _root_.Real.log (_root_.padicNorm p c : _root_.Real)) : _root_.EReal)) ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B), T.2 ≠ 0 →
      L B T ≤ H B T + ((parameter * _root_.Real.log (maxPadicNorm p B T)) : _root_.EReal))
  let comparisonWitness (H : Values _root_.Rat) : Prop :=
    geometric H ∧
      ∀ (P : _root_.Finset _root_.Nat), (∀ p ∈ P, _root_.Nat.Prime p) →
        ∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B), T.2 ≠ 0 →
          (∀ a, ∃ z : _root_.Int, T.2 a = (z : _root_.Rat)) →
          ∀ (parameter : _root_.Real), 0 < parameter →
            ∃ L : ↥P → Values _root_.Rat,
              (∀ p : ↥P, admissible H p.val parameter (L p)) ∧
              _root_.Finset.sum (_root_.Finset.univ : _root_.Finset ↥P)
                (fun p => (H B T).toReal - (L p B T).toReal) ≤
                parameter * _root_.Real.log (euclideanNorm B T)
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
  admissible H q 1 selected

noncomputable def localValue (q : Nat) : Values Rat :=
  @Classical.epsilon (Values Rat) ⟨fun _ _ => 0⟩ (localSpec q)

noncomputable def reductionSpec (q : Nat) (hq : Nat.Prime q)
    (selected : Values (ZMod q)) : Prop :=
  letI : Fact (Nat.Prime q) := ⟨hq⟩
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
  let euclideanNorm (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B) : _root_.Real :=
    _root_.Real.sqrt (_root_.Finset.sum _root_.Finset.univ
      (fun a : (x : ↥B) → _root_.Fin (T.1 x) => (T.2 a : _root_.Real) ^ (2 : _root_.Nat)))
  let admissible (H : Values _root_.Rat) (p : _root_.Nat) (parameter : _root_.Real)
      (L : Values _root_.Rat) : Prop :=
    rules L ∧ monotoneMaps L (fun c => _root_.padicNorm p c ≤ 1) ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B)
        (c : _root_.Rat), c ≠ 0 →
      L B ⟨T.1, fun a => c * T.2 a⟩ =
        L B T + ((parameter * _root_.Real.log (_root_.padicNorm p c : _root_.Real)) : _root_.EReal)) ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B), T.2 ≠ 0 →
      L B T ≤ H B T + ((parameter * _root_.Real.log (maxPadicNorm p B T)) : _root_.EReal))
  let comparisonWitness (H : Values _root_.Rat) : Prop :=
    geometric H ∧
      ∀ (P : _root_.Finset _root_.Nat), (∀ p ∈ P, _root_.Nat.Prime p) →
        ∀ (B : _root_.Finset Plane) (T : Tensor _root_.Rat ↥B), T.2 ≠ 0 →
          (∀ a, ∃ z : _root_.Int, T.2 a = (z : _root_.Rat)) →
          ∀ (parameter : _root_.Real), 0 < parameter →
            ∃ L : ↥P → Values _root_.Rat,
              (∀ p : ↥P, admissible H p.val parameter (L p)) ∧
              _root_.Finset.sum (_root_.Finset.univ : _root_.Finset ↥P)
                (fun p => (H B T).toReal - (L p B T).toReal) ≤
                parameter * _root_.Real.log (euclideanNorm B T)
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
  inducedReduction q (localValue q) selected

noncomputable def J (q : Nat) (hq : Nat.Prime q) : Values (ZMod q) :=
  @Classical.epsilon (Values (ZMod q)) ⟨fun _ _ => 0⟩ (reductionSpec q hq)

noncomputable def placedValue {k I : Type} [Fintype I] (Q : Values k)
    (place : I → Point) (T : Tensor k I) : EReal :=
  letI : ∀ X : Type, DecidableEq X := Classical.decEq
  let position (i : I) : Plane :=
    WithLp.toLp 2 (fun j : Fin 2 => if j.val = 0 then (place i).1 else (place i).2)
  let B : Finset Plane := Finset.image position Finset.univ
  let member (i : I) : position i ∈ B :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let Coordinate (x : ↥B) := (i : {i : I // position i = x.val}) → Fin (T.1 i.val)
  letI (x : ↥B) : Fintype (Coordinate x) := Fintype.ofFinite _
  let decode (x : ↥B) := (Fintype.equivFin (Coordinate x)).symm
  Q B ⟨fun x => Fintype.card (Coordinate x), fun a =>
    T.2 (fun i => decode ⟨position i, member i⟩ (a ⟨position i, member i⟩) ⟨i, rfl⟩)⟩

noncomputable def placedH {I : Type} [Fintype I]
    (place : I → Point) (T : Tensor Rat I) : EReal := placedValue H place T

noncomputable def placedJ (q : Nat) (hq : Nat.Prime q) {I : Type} [Fintype I]
    (place : I → Point) (T : Tensor (ZMod q) I) : EReal := placedValue (J q hq) place T

#print axioms H
#print axioms J
#print axioms placedValue
end EnePaper.FixedContext
