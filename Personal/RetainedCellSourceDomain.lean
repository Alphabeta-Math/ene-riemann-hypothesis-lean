import Personal.SharedGeometry
import Personal.RoutingGeometryGlobalBinding
import Personal.PrimitiveRoutingTrace
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace EnePaper.RoutingGeometryDomain
open RoutingControlInterface RoutingControlCompiler
/-- Finite signed trits with explicit local edge-bit order. A bit
    position denotes a particular edge and bit, not an arbitrary index
    map supplied by the native compiler. -/
structure NativeSignedTable where
  format : RoutingGeometryGlobalBinding.BallFormat
  menu : Nat
  choice : Nat
  site : Nat
  targetOrder : List (Nat × Nat)
  supplyOrder : List (Nat × Nat)
  entries : List Int
  deriving Repr

def signedRead (tables : List NativeSignedTable)
    (format : RoutingGeometryGlobalBinding.BallFormat) (menu choice site : Nat) :
    Option NativeSignedTable :=
  match tables.filter (fun t => t.format == format && t.menu == menu &&
      t.choice == choice && t.site == site) with
  | [t] => some t
  | _ => none

def signedEntryRead (t : NativeSignedTable) (row col : Nat) : Option Int :=
  if row < 2^t.targetOrder.length && col < 2^t.supplyOrder.length &&
    t.entries.length == 2^t.targetOrder.length * 2^t.supplyOrder.length then
    t.entries[row*2^t.supplyOrder.length+col]?.bind (fun z =>
      if z == -1 || z == 0 || z == 1 then some z else none)
  else none

noncomputable def sharedGeometryNative (S : Shape) (scan : Scan)
    (joins : Nat → List (Pos × Pos)) (base : Advice) (α : Real)
    (nativeQ nativeBound nativeWidth : Nat)
    (nativeRows : List RoutingGeometryGlobalBinding.LocalRow)
    (nativeTemplates : List RoutingGeometryGlobalBinding.LocalTemplate)
    (nativeTables : List NativeSignedTable)
    (queries : Advice → Input → TestEntry → Rat → Control → List (Nat → List (Pos × Pos)) → Prop) : Prop :=
  let W := S.W
  let M := base.M
  let g := S.g
  let SiteType := Type
  letI (p : Prop) : _root_.Decidable p := _root_.Classical.propDecidable p
  letI (I : SiteType) : _root_.DecidableEq I := _root_.Classical.decEq I
  let Coordinates {I : SiteType} (dims : I → _root_.Nat) :=
    ∀ i : I, _root_.Fin (dims i)
  let Tensor (I : SiteType) := Σ dims : I → _root_.Nat, Coordinates dims → _root_.Rat
  let applyMaps {I : SiteType} [_root_.Fintype I] {source target : I → _root_.Nat}
      (entries : Coordinates source → _root_.Rat)
      (maps : ∀ i : I, _root_.Matrix (_root_.Fin (target i)) (_root_.Fin (source i)) _root_.Rat)
      (y : Coordinates target) :=
    _root_.Finset.sum _root_.Finset.univ (fun x : Coordinates source =>
      entries x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let restricts {I : SiteType} [_root_.Fintype I] (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) _root_.Rat,
      ∀ y : Coordinates V.1, V.2 y = applyMaps U.2 maps y
  let equivalent {I : SiteType} [_root_.Fintype I] (U V : Tensor I) :=
    restricts U V ∧ restricts V U
  let tensorClass (I : SiteType) [_root_.Fintype I] :=
    _root_.Quot.mk (equivalent (I := I))
  let zero (I : SiteType) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : SiteType) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum {I : SiteType} (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct {I : SiteType} (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let tensorPower {I : SiteType} (U : Tensor I) (n : _root_.Nat) :=
    _root_.Nat.rec (one I) (fun _ power => tensorProduct power U) n
  let copies {I : SiteType} (r : _root_.Nat) (U : Tensor I) : Tensor I :=
    ⟨fun i => r * U.1 i, fun x =>
      let labels : ∀ i : I, _root_.Fin r × _root_.Fin (U.1 i) :=
        fun i => _root_.Equiv.symm _root_.finProdFinEquiv (x i)
      if ∀ i j : I, (labels i).1 = (labels j).1 then
        U.2 (fun i => (labels i).2)
      else 0⟩
  let scale {I : SiteType} (a : _root_.Rat) (U : Tensor I) : Tensor I :=
    ⟨U.1, fun x => a * U.2 x⟩
  let integral {I : SiteType} (U : Tensor I) : Prop :=
    ∀ x : Coordinates U.1, ∃ z : _root_.Int, U.2 x = (z : _root_.Rat)
  let dyadicHeight (height : _root_.Nat) (q : _root_.Rat) : Prop :=
    (∃ d : _root_.Nat, _root_.Rat.den q = 2 ^ d) ∧
      _root_.Rat.den q ≤ 2 ^ height ∧ _root_.abs q ≤ (2 : _root_.Rat) ^ height
  let test {I : SiteType} [_root_.Fintype I] (X Y : Tensor I) : Prop :=
    ∀ (ε : _root_.Real), 0 < ε → ∀ c : _root_.Nat, 0 < c →
      ∃ C N : _root_.Nat, ∀ n : _root_.Nat, N ≤ n →
        let Xn := tensorPower X n
        ∃ r : _root_.Nat, (r : _root_.Real) ≤ _root_.Real.rpow 2 (ε * (n : _root_.Real)) ∧
          let supply := copies r (tensorPower Y n)
          ∃ A : ∀ i : I, _root_.Matrix (_root_.Fin (Xn.1 i))
              (_root_.Fin (supply.1 i)) _root_.Rat,
            (∀ i row col, dyadicHeight (C * n) (A i row col)) ∧
            ∃ G L : Coordinates Xn.1 → _root_.Rat,
              (∀ x, ∃ z : _root_.Int, G x = (2 : _root_.Rat) ^ (c * n) * (z : _root_.Rat)) ∧
              (∀ x, _root_.abs (L x) ≤ ((2 : _root_.Rat) ^ (c * n))⁻¹) ∧
              (∀ x, Xn.2 x = applyMaps supply.2 A x + G x + L x)
  let modular {I : SiteType} [_root_.Fintype I] (X Y : Tensor I) : Prop :=
    2 ≤ _root_.Fintype.card I ∧
    ∃ a b : _root_.Rat, a ≠ 0 ∧ b ≠ 0 ∧ integral (scale a X) ∧
      integral (scale b Y) ∧ test (scale a X) (scale b Y)
  let isModularSpectralPoint (I : SiteType) [_root_.Fintype I]
      (F : _root_.Quot (equivalent (I := I)) → _root_.NNReal) : Prop :=
    F (tensorClass I (zero I)) = 0 ∧
    F (tensorClass I (one I)) = 1 ∧
    (∀ U V : Tensor I,
      F (tensorClass I (directSum U V)) = F (tensorClass I U) + F (tensorClass I V)) ∧
    (∀ U V : Tensor I,
      F (tensorClass I (tensorProduct U V)) = F (tensorClass I U) * F (tensorClass I V)) ∧
    (∀ U V : Tensor I, restricts U V → F (tensorClass I V) ≤ F (tensorClass I U)) ∧
    (∀ U V : Tensor I, modular U V → F (tensorClass I U) ≤ F (tensorClass I V))
  let SpectralFunction (I : SiteType) [_root_.Fintype I] :=
    _root_.Quot (equivalent (I := I)) → _root_.NNReal
  let wire {I : SiteType} (p : I × I) : Tensor I :=
    if p.1 = p.2 then one I else
      ⟨fun i => if i = p.1 ∨ i = p.2 then 2 else 1,
        fun x => if (x p.1).val = (x p.2).val then 1 else 0⟩
  let wireDistance {I : SiteType} [_root_.Fintype I]
      (F : SpectralFunction I) (p : I × I) : _root_.Real :=
    _root_.Real.logb 2 (F (tensorClass I (wire p)) : _root_.Real)
  let Values (S : SiteType) := (B : _root_.Finset S) → Tensor ↥B → _root_.Real
  let adjoinTrivial (I S : SiteType) (X : Tensor I)
      (pick : S → _root_.Option I) (site : I → S)
      (h : ∀ i, pick (site i) = _root_.Option.some i) : Tensor S :=
    let dim (s : S) : _root_.Nat := _root_.Option.elim (pick s) 1 X.1
    ⟨dim, fun a =>
      X.2 (fun i => _root_.Fin.cast
        (_root_.congrArg (fun o => _root_.Option.elim o 1 X.1) (h i)) (a (site i)))⟩
  let includeSubset (S : SiteType) (B C : _root_.Finset S) (hBC : B ⊆ C)
      (X : Tensor ↥B) : Tensor ↥C :=
    adjoinTrivial ↥B ↥C X
      (fun j => if h : j.val ∈ B then _root_.Option.some ⟨j.val, h⟩ else _root_.Option.none)
      (fun j => ⟨j.val, hBC j.property⟩)
      (fun j => _root_.dite_eq_left j.property)
  let diagonal (I : SiteType) : Tensor I :=
    ⟨fun _ => 2, fun a => if ∀ i j : I, (a i).val = (a j).val then 1 else 0⟩
  let width (S : SiteType) (H : Values S) (B : _root_.Finset S) : _root_.Real :=
    H B (diagonal ↥B)
  let pair (S : SiteType) (x y : S) : _root_.Finset S :=
    _root_.Insert.insert x (_root_.Insert.insert y ∅)
  let isModularSpace (S : SiteType) (m : _root_.MetricSpace S) (H : Values S) : Prop :=
    letI : _root_.MetricSpace S := m
    (∀ (B C : _root_.Finset S) (hBC : B ⊆ C) (T : Tensor ↥B), T.2 ≠ 0 →
      H C (includeSubset S B C hBC T) = H B T) ∧
    (∀ B : _root_.Finset S, 0 < _root_.Metric.diam (↑B : _root_.Set S) →
      0 < width S H B ∧
        ∃ F : _root_.Quot (equivalent (I := ↥B)) → _root_.NNReal,
          isModularSpectralPoint ↥B F ∧
          ∀ T : Tensor ↥B, T.2 ≠ 0 →
            H B T = width S H B * _root_.Real.logb 2 (F (tensorClass ↥B T) : _root_.Real)) ∧
    (∀ x y : S, _root_.Dist.dist x y = width S H (pair S x y)) ∧
    (∀ (x : S) (T : Tensor ↥({x} : _root_.Finset S)), T.2 ≠ 0 → H {x} T = 0) ∧
    (∀ (B : _root_.Finset S) (T : Tensor ↥B), B.Nonempty →
      width S H B = 0 → T.2 ≠ 0 → H B T = 0)
  let hasModularMetric (A : Type) (mA : _root_.MetricSpace A) : Prop :=
    letI : _root_.MetricSpace A := mA
    ∃ (S : SiteType) (mS : _root_.MetricSpace S),
      letI : _root_.MetricSpace S := mS
      _root_.Nonempty (_root_.IsometryEquiv A S) ∧
        ∃ H : Values S, isModularSpace S mS H
  let d : _root_.Nat := 2 ^ W
  let t : _root_.Real := 1 / (d : _root_.Real)
  let splitRounds := 6 * (d - 1)
  let hops := 12 * (d - 1)
  let N := hops + 1
  let Stage := _root_.Fin N
  let Hop := _root_.Fin hops
  let T₀ := t ^ 2
  let H₀ := _root_.Int.toNat (_root_.Int.ceil (32 / T₀))
  let size (g : _root_.Nat) : _root_.Nat := 2 ^ g
  let Word (g : _root_.Nat) := _root_.Fin (size g)
  let D (g : _root_.Nat) : _root_.Nat := 2 ^ (g / (6 * d))
  let blockSize (g : _root_.Nat) := D g ^ 6
  let allotment (g : _root_.Nat) := 4 * D g ^ 5
  let blocks (g length : _root_.Nat) :=
    (length + blockSize g - 1) / blockSize g
  let listLength (g : _root_.Nat) : _root_.Nat → _root_.Nat :=
    _root_.Nat.rec (size g) (fun _ len => allotment g * blocks g len)
  let depth (s : Stage) :=
    if s.val ≤ splitRounds then s.val else hops - s.val
  let groupBlocks (g j : _root_.Nat) :=
    if j = splitRounds then 1 else blocks g (listLength g j)
  let groupLength (g : _root_.Nat) (s : Stage) :=
    if s.val = splitRounds then listLength g splitRounds else 4 * blockSize g
  let groupCount (g : _root_.Nat) (s : Stage) :=
    D g ^ depth s * groupBlocks g (depth s)
  let Position (g : _root_.Nat) (s : Stage) :=
    _root_.Fin (groupCount g s) × _root_.Fin (groupLength g s)
  let groupOf (g j list index : _root_.Nat) :=
    list * groupBlocks g j + (if j = splitRounds then 0 else index / blockSize g)
  let localOf (g j index : _root_.Nat) :=
    if j = splitRounds then index else index % blockSize g
  let splitLink (g j : _root_.Nat) (outer inner : _root_.Nat × _root_.Nat) : Prop :=
    let list := outer.1 / groupBlocks g j
    let block := outer.1 % groupBlocks g j
    let color := outer.2 / allotment g
    let slot := outer.2 % allotment g
    let newList := list * D g + color
    let newIndex := block * allotment g + slot
    inner = (groupOf g (j + 1) newList newIndex, localOf g (j + 1) newIndex)
  let positionCode {g : _root_.Nat} {s : Stage} (p : Position g s) :
      _root_.Nat × _root_.Nat := (p.1.val, p.2.val)
  let atHop (g : _root_.Nat) (s : Hop)
      (p : Position g (_root_.Fin.castSucc s)) (q : Position g (_root_.Fin.succ s)) : Prop :=
    if s.val < splitRounds then splitLink g s.val (positionCode p) (positionCode q)
    else splitLink g (hops - (s.val + 1)) (positionCode q) (positionCode p)
  let Tiles (g : _root_.Nat) :=
    (s : Stage) → _root_.Function.Embedding (Word g) (Position g s)
  let Color (g : _root_.Nat) := _root_.Fin (D g)
  let StringIndex (g : _root_.Nat) := _root_.Fin (D g ^ 4)
  let positivePart (x : _root_.Real) := _root_.Max.max x 0
  ∃ stringFactor : Real, 0 < stringFactor ∧
  let stringLength (g : _root_.Nat) := _root_.Int.toNat
    (_root_.Int.ceil (stringFactor * (g : _root_.Real)))
  ∃ (testString : (g : Nat) → StringIndex g → Fin (stringLength g) → Color g)
    (scanKey : Nat → Nat → Nat → (Nat × Nat) → Nat)
    (fallbackOrder : (g : Nat) → Equiv (Color g) (Color g)),
    (∀ j l, Function.Injective (scanKey g j l)) ∧
    (∀ j l p, scan.key j l p = scanKey g j l p) ∧
    (∀ k : StringIndex g, scan.strings[k.val]? = some (List.ofFn (fun a => (testString g k a).val))) ∧
    (∀ c : Color g, scan.fallbackRank c.val = (fallbackOrder g c).val) ∧
    (∀ forbidden : Finset (Color g), 4 * forbidden.card ≤ D g →
      (Finset.filter (fun k : StringIndex g =>
        stringLength g ≤ 2 * (Finset.filter
          (fun a : Fin (stringLength g) => testString g k a ∈ forbidden)
          Finset.univ).card) Finset.univ).card < D g) ∧
  let constructedTiles (g : _root_.Nat) (π : _root_.Equiv (Word g) (Word g))
      (tileIn tileOut : Tiles g) : Prop :=
    ∃ (list left right : _root_.Nat → Word g → _root_.Nat)
      (color : _root_.Nat → Word g → Color g),
      (∀ i, list 0 i = 0 ∧ left 0 i = (π i).val ∧ right 0 i = i.val) ∧
      (∀ (j : _root_.Nat), j ≤ splitRounds → ∀ i,
        list j i < D g ^ j ∧ left j i < listLength g j ∧ right j i < listLength g j) ∧
      (∀ (j : _root_.Nat), j < splitRounds → ∀ i,
        let key (k : Word g) := scanKey g j (list j i) (left j k, right j k)
        let earlier (k : Word g) := list j k = list j i ∧ key k < key i
        let used (side : _root_.Nat → Word g → _root_.Nat) (c : Color g) :=
          (_root_.Finset.filter (fun k : Word g =>
            earlier k ∧ side j k / blockSize g = side j i / blockSize g ∧ color j k = c)
            _root_.Finset.univ).card
        let free (c : Color g) := used left c < allotment g ∧ used right c < allotment g
        let which := ((left j i % (D g ^ 2)) * (D g ^ 2) + right j i % (D g ^ 2))
        (∃ k : StringIndex g, k.val = which ∧
          ((∃ a : _root_.Fin (stringLength g),
            color j i = testString g k a ∧ free (color j i) ∧
              ∀ b : _root_.Fin (stringLength g), b < a → ¬ free (testString g k b)) ∨
          ((∀ a : _root_.Fin (stringLength g), ¬ free (testString g k a)) ∧
            free (color j i) ∧
              ∀ c : Color g, fallbackOrder g c < fallbackOrder g (color j i) → ¬ free c))) ∧
        list (j + 1) i = list j i * D g + (color j i).val ∧
        left (j + 1) i = left j i / blockSize g * allotment g + used left (color j i) ∧
        right (j + 1) i = right j i / blockSize g * allotment g + used right (color j i)) ∧
      ∀ (s : Stage) i,
        let j := depth s
        let leftGroup := groupOf g j (list j i) (left j i)
        let rightGroup := groupOf g j (list j i) (right j i)
        let packed (side : _root_.Nat → Word g → _root_.Nat) :=
          (color j i).val * allotment g + side (j + 1) i % allotment g
        if s.val < splitRounds then
          positionCode (tileIn s i) = (leftGroup, localOf g j (left j i)) ∧
          positionCode (tileOut s i) = (leftGroup, packed left)
        else if s.val = splitRounds then
          positionCode (tileIn s i) = (leftGroup, localOf g j (left j i)) ∧
          positionCode (tileOut s i) = (rightGroup, localOf g j (right j i))
        else
          positionCode (tileIn s i) = (rightGroup, packed right) ∧
          positionCode (tileOut s i) = (rightGroup, localOf g j (right j i))
  ∃ (δ : Real) (joinDegree C_W : Nat)
    (joinsAtSize : (g : Nat) → (s : Stage) → Finset (Position g s × Position g s)),
    0 < δ ∧ 4*(H₀ : Real)*δ*(C_W : Real) < T₀^2/8 ∧
    (∀ s, groupCount g s * groupLength g s ≤ C_W * size g) ∧
    (∀ s, (joins s.val).Nodup ∧ ∀ e ∈ joins s.val,
      ∃ a b : Position g s, e = (positionCode a,positionCode b)) ∧
    (∀ s (a b : Position g s), (a,b) ∈ joinsAtSize g s → a.1 = b.1) ∧
    (∀ s (a : Position g s),
      (Finset.filter (fun e => e.1 = a) (joinsAtSize g s)).card ≤ joinDegree ∧
      (Finset.filter (fun e => e.2 = a) (joinsAtSize g s)).card ≤ joinDegree) ∧
    (∀ (s : Stage) (a : Fin (groupCount g s))
      (B C : Finset (Fin (groupLength g s))),
      δ*(groupLength g s : Real) ≤ (B.card : Real) →
      δ*(groupLength g s : Real) ≤ (C.card : Real) →
      ∃ i ∈ B, ∃ j ∈ C, ((a,i),(a,j)) ∈ joinsAtSize g s) ∧
    (∀ s (a b : Position g s), (a,b) ∈ joinsAtSize g s ↔
      (positionCode a,positionCode b) ∈ joins s.val) ∧
  let Signed (g : _root_.Nat) := Stage × Word g × _root_.Bool
  let Demand (g : _root_.Nat) := _root_.Sum (Word g) (Signed g)
  let ArrayAt (g : _root_.Nat) := Demand g → _root_.Real
  let ProbesAt (g : _root_.Nat) :=
    (s : Stage) → _root_.Finset (Position g s × Position g s)
  let isProbeMatching (g : _root_.Nat) (probes : ProbesAt g) : Prop :=
    (∀ s a b, (a, b) ∈ probes s → a.1 = b.1) ∧
    (∀ (s : Stage) (a : Position g s),
      (_root_.Finset.filter (fun e => e.1 = a) (probes s)).card ≤ 1 ∧
      (_root_.Finset.filter (fun e => e.2 = a) (probes s)).card ≤ 1)
  let Layout (g : _root_.Nat) := Tiles g × Tiles g × ProbesAt g
  let Column (g : _root_.Nat) :=
    _root_.Sum (_root_.Sigma (fun s : Stage => _root_.Bool × Position g s))
      (_root_.Bool × Word g)
  let inside {g : _root_.Nat} (s : Stage) (out : _root_.Bool) (p : Position g s) :
      Column g := _root_.Sum.inl ⟨s, out, p⟩
  let outside {g : _root_.Nat} (out : _root_.Bool) (i : Word g) : Column g :=
    _root_.Sum.inr (out, i)
  let input {g : _root_.Nat} (layout : Layout g) (s : Stage) (i : Word g) :=
    inside s false (layout.1 s i)
  let output {g : _root_.Nat} (layout : Layout g) (s : Stage) (i : Word g) :=
    inside s true (layout.2.1 s i)
  let Level := _root_.Option _root_.Bool
  let Point (g : _root_.Nat) := Column g × Level
  let center {g : _root_.Nat} (col : Column g) : Point g :=
    (col, _root_.Option.none)
  let outer {g : _root_.Nat} (col : Column g) (plus : _root_.Bool) : Point g :=
    (col, _root_.Option.some plus)
  let fixedLink {g : _root_.Nat} (a b : Column g) : Prop :=
    (∃ (s : Hop) (p : Position g (_root_.Fin.castSucc s))
        (q : Position g (_root_.Fin.succ s)), atHop g s p q ∧
      a = inside (_root_.Fin.castSucc s) true p ∧
      b = inside (_root_.Fin.succ s) false q) ∨
    (∃ (i : Word g) (p : Position g 0),
      positionCode p = (groupOf g 0 0 i.val, localOf g 0 i.val) ∧
      a = outside false i ∧ b = inside 0 false p) ∨
    (∃ (i : Word g) (p : Position g (_root_.Fin.last hops)),
      positionCode p = (groupOf g 0 0 i.val, localOf g 0 i.val) ∧
      a = inside (_root_.Fin.last hops) true p ∧ b = outside true i) ∨
    (∃ s p q, (p, q) ∈ joinsAtSize g s ∧ a = inside s true p ∧ b = inside s false q)
  let tileLink {g : _root_.Nat} (layout : Layout g) (a b : Column g) : Prop :=
    ∃ s i, a = input layout s i ∧ b = output layout s i
  let probeLink {g : _root_.Nat} (layout : Layout g) (a b : Column g) : Prop :=
    ∃ s p q, (p, q) ∈ layout.2.2 s ∧ a = inside s false p ∧ b = inside s true q
  let columnLink {g : _root_.Nat} (a b : Point g) : Prop :=
    ∃ col plus, a = center col ∧ b = outer col plus
  let atLevel {g : _root_.Nat} (link : Column g → Column g → Prop) (a b : Point g) : Prop :=
    a.2 = b.2 ∧ link a.1 b.1
  let inCore {g : _root_.Nat} (layout : Layout g) (a b : Point g) : Prop :=
    columnLink a b ∨ atLevel fixedLink a b ∨ atLevel (tileLink layout) a b
  let inBall {g : _root_.Nat} (layout : Layout g) (origin : Point g) : Point g → Prop :=
    _root_.Nat.rec (fun b => origin = b)
      (fun _ reached b => reached b ∨ ∃ a, reached a ∧ (inCore layout a b ∨ inCore layout b a))
      (4 * (N + H₀ + 2))
  let demandEndpoints {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g))
      (layout : Layout g) (i : Demand g) : Point g × Point g :=
    match i with
    | _root_.Sum.inl word => (center (outside false (π word)), center (outside true word))
    | _root_.Sum.inr (s, word, plus) => (center (input layout s word), outer (output layout s word) plus)
  let signedDemand {g : _root_.Nat} (i : Demand g) : _root_.Bool :=
    match i with
    | _root_.Sum.inl _ => false
    | _root_.Sum.inr _ => true
  let LinkKind := _root_.Sum _root_.Bool _root_.Bool
  let columnKind : LinkKind := _root_.Sum.inl false
  let fixedKind : LinkKind := _root_.Sum.inl true
  let tileKind : LinkKind := _root_.Sum.inr false
  let probeKind : LinkKind := _root_.Sum.inr true
  let Kind := _root_.Sum _root_.Bool (_root_.Sum _root_.Unit LinkKind)
  let reserveKind : Kind := _root_.Sum.inr (_root_.Sum.inl ())
  let isSupply {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g))
      (layout : Layout g) (a b : Point g) (kind : Kind) : Prop :=
    match kind with
    | _root_.Sum.inl signed =>
      ∃ i : Demand g, signedDemand i = signed ∧ demandEndpoints π layout i = (a, b)
    | _root_.Sum.inr (_root_.Sum.inl _) =>
      ∃ col, a = outer col false ∧ b = outer col true
    | _root_.Sum.inr (_root_.Sum.inr link) =>
      (link = columnKind ∧ columnLink a b) ∨
      (link = fixedKind ∧ atLevel fixedLink a b) ∨
      (link = tileKind ∧ atLevel (tileLink layout) a b) ∨
      (link = probeKind ∧ a.2 = _root_.Option.none ∧ b.2 = _root_.Option.none ∧
        probeLink layout a.1 b.1)
  let corePath {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g)) (layout : Layout g) (i : Demand g) : _root_.List (Point g × Point g) :=
    match i with
    | _root_.Sum.inl j =>
      (center (outside false (π j)), center (input layout 0 j)) ::
        _root_.List.flatMap (fun s : Stage =>
          let tile : Point g × Point g := (center (input layout s j), center (output layout s j))
          if hs : s.val < hops then
            [tile, (tile.2, center (input layout (_root_.Fin.succ (⟨s.val, hs⟩ : Hop)) j))]
          else [tile, (tile.2, center (outside true j))]) (_root_.List.ofFn (fun s : Stage => s))
    | _root_.Sum.inr (s, j, sign) =>
      [(center (input layout s j), center (output layout s j)),
        (center (output layout s j), outer (output layout s j) sign)]
  let followsCore {g : _root_.Nat} (layout : Layout g) (target : Point g) :
      _root_.List (Point g × Point g) → Point g → Prop :=
    _root_.List.rec (fun p => p = target) (fun e _ rest p =>
      e.1 = p ∧ inCore layout e.1 e.2 ∧ rest e.2)
  let pathLengthAt (M : _root_.Nat) {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g)) (layout : Layout g) (i : Demand g) : _root_.Nat :=
    _root_.List.sum (_root_.List.map
      (fun e => if columnLink e.1 e.2 then M else if atLevel (tileLink layout) e.1 e.2 then 1 else 0) (corePath π layout i))
  let ballDiscrepancy {g : _root_.Nat} (π : _root_.Equiv (Word g) (Word g))
      (layout : Layout g) (M : _root_.Nat) (x : ArrayAt g) (origin : Point g) : _root_.Real :=
    _root_.InfSet.sInf { ε : _root_.Real | 0 ≤ ε ∧
      ∃ (S : SiteType) (m : _root_.MetricSpace S) (H : Values S) (place : Point g → S),
        letI : _root_.MetricSpace S := m
        let ball := inBall layout origin
        isModularSpace S m H ∧
        ∀ (a b : Point g) (kind : Kind), ball a → ball b → isSupply π layout a b kind →
          let distance := _root_.Dist.dist (place a) (place b)
          match kind with
          | _root_.Sum.inl signed =>
            ∀ i : Demand g, signedDemand i = signed → demandEndpoints π layout i = (a, b) →
              _root_.abs (distance - x i) ≤ ε
          | _root_.Sum.inr (_root_.Sum.inl _) => _root_.abs (distance - 2 * (M : _root_.Real)) ≤ ε
          | _root_.Sum.inr (_root_.Sum.inr link) =>
            distance ≤ (if link = columnKind then (M : _root_.Real)
              else if link = fixedKind then 0 else 1) + ε }
  let a (g : _root_.Nat) : ArrayAt g :=
    fun i => match i with
      | _root_.Sum.inl _ => (N : _root_.Real)
      | _root_.Sum.inr _ => (M : _root_.Real) + 1
  let inBox (g : _root_.Nat) (x : ArrayAt g) : Prop :=
    ∀ i, 0 ≤ x i ∧ x i ≤ a g i
  let c₀ := base.c0
  let inner (g : _root_.Nat) (x y : ArrayAt g) : _root_.Real :=
    _root_.Finset.sum _root_.Finset.univ (fun i => x i * y i) /
      (size g : _root_.Real)
  let signedExcess (g : _root_.Nat) (x : ArrayAt g) (i : Signed g) :=
    positivePart (x (_root_.Sum.inr i) - (M : _root_.Real))
  let f (g : _root_.Nat) (x : ArrayAt g) : _root_.Real :=
    (c₀ : _root_.Real) * inner g x x +
      (_root_.Finset.sum _root_.Finset.univ
        (fun i => (signedExcess g x i / T₀) ^ 2)) /
        ((W : _root_.Real) ^ 4 * (size g : _root_.Real) * (N : _root_.Real))
  let jBound (s : _root_.Rat) : _root_.Real :=
    ((W : _root_.Real) ^ 2)⁻¹ * _root_.Min.min ((s : _root_.Real)⁻¹) ((t ^ 8)⁻¹)
  let excess (g : _root_.Nat) (s : _root_.Rat) (x : ArrayAt g) : _root_.Real :=
    if s = 1 then
      _root_.Max.max (f g x - jBound s)
        (_root_.Finset.sum _root_.Finset.univ
          (fun i : Word g => x (_root_.Sum.inl i)) / (size g : _root_.Real) - 1)
    else f g x - jBound s
  let gradient (g : _root_.Nat) (x : ArrayAt g) : ArrayAt g :=
    fun i => 2 * (c₀ : _root_.Real) * x i +
      match i with
      | _root_.Sum.inl _ => 0
      | _root_.Sum.inr k =>
        2 * signedExcess g x k / ((W : _root_.Real) ^ 4 * (N : _root_.Real) * T₀ ^ 2)
  let noProbes (g : _root_.Nat) : ProbesAt g := fun _ => ∅
  let chooseFromRounded (g : _root_.Nat) (tileIn tileOut : Tiles g)
      (s : _root_.Rat) (r : ArrayAt g) (probes : ProbesAt g) : Prop :=
    isProbeMatching g probes ∧
    ∃ hH : 0 < H₀,
      ∀ stage : Stage,
        let Chain := _root_.Fin H₀ → Word g
        let qualifies (i : Word g) (sign : _root_.Bool) :=
          (1 : _root_.Real) / 4 ≤
            (s : _root_.Real) * (signedExcess g r (stage, i, sign) / T₀) ^ 2
        let marked (i : Word g) (sign : _root_.Bool) :=
          qualifies i sign ∧ (sign = false ∨ ¬ qualifies i false)
        let good (chain : Chain) : Prop :=
          _root_.Function.Injective chain ∧
          (∃ sign : _root_.Bool, ∀ k, marked (chain k) sign) ∧
          ∀ (k : _root_.Nat) (hk : k + 1 < H₀),
            (tileOut stage (chain ⟨k, _root_.Nat.lt_of_succ_lt hk⟩),
              tileIn stage (chain ⟨k + 1, hk⟩)) ∈ joinsAtSize g stage
        let first : _root_.Fin H₀ := ⟨0, hH⟩
        let last : _root_.Fin H₀ := ⟨H₀ - 1, _root_.Nat.sub_lt hH (_root_.Nat.zero_lt_succ 0)⟩
        ∃ chains : _root_.Finset Chain,
          (∀ c ∈ chains, good c) ∧
          (∀ c ∈ chains, ∀ c' ∈ chains, c ≠ c' → ∀ k l, c k ≠ c' l) ∧
          (∀ c : Chain, good c → ∃ c' ∈ chains, ∃ k l, c k = c' l) ∧
          ∀ e, e ∈ probes stage ↔
            ∃ c ∈ chains, e = (tileIn stage (c first), tileOut stage (c last))

  let coordinatePenalty : _root_.Real := ((W : _root_.Real) ^ 4 * (N : _root_.Real) * T₀ ^ 2)⁻¹
  let maximizer (g : _root_.Nat) (s : _root_.Real) (z : ArrayAt g) : ArrayAt g :=
    fun i =>
      let u :=
        match i with
        | _root_.Sum.inl _ => z i / (2 * s * (c₀ : _root_.Real))
        | _root_.Sum.inr _ =>
          if z i ≤ 2 * s * (c₀ : _root_.Real) * (M : _root_.Real) then
            z i / (2 * s * (c₀ : _root_.Real))
          else
            (z i + 2 * s * coordinatePenalty * (M : _root_.Real)) /
              (2 * s * ((c₀ : _root_.Real) + coordinatePenalty))
      _root_.Max.max 0 (_root_.Min.min (a g i) u)
  ∃ (vertexBound pointBound : Nat), 0 < vertexBound ∧ 0 < pointBound ∧ pointBound = nativeBound ∧
  let Format :=
    Σ sites : _root_.Finset (_root_.Fin vertexBound),
      _root_.Finset (↥sites × ↥sites × Kind)
  let Site (k : Format) := ↥k.1
  let Pair (k : Format) := Site k × Site k
  let Supply (k : Format) := ↥k.2
  let endpoints (k : Format) (e : Supply k) : Pair k := (e.val.1, e.val.2.1)
  let kindOf (k : Format) (e : Supply k) : Kind := e.val.2.2
  let isDemand (kind : Kind) : Prop :=
    match kind with
    | _root_.Sum.inl _ => _root_.True
    | _root_.Sum.inr _ => _root_.False
  let InternalDemand (k : Format) := {e : Supply k // isDemand (kindOf k e)}
  let Profile (k : Format) := InternalDemand k → _root_.Real
  let profileInBox (k : Format) (x : Profile k) : Prop :=
    ∀ e, 0 ≤ x e ∧ x e ≤
      if kindOf k e.val = _root_.Sum.inl true then (M : _root_.Real) + 1 else (N : _root_.Real)
  let edgeCap (k : Format) (x : Profile k) (e : Supply k) : _root_.Real :=
    if h : isDemand (kindOf k e) then x ⟨e, h⟩
    else if kindOf k e = reserveKind then 2 * (M : _root_.Real)
    else if kindOf k e = _root_.Sum.inr (_root_.Sum.inr columnKind) then (M : _root_.Real)
    else if kindOf k e = _root_.Sum.inr (_root_.Sum.inr fixedKind) then 0
    else 1
  let selected (k : Format) (x : Profile k) : _root_.Finset (Supply k) :=
    _root_.Finset.filter (fun e =>
      (isDemand (kindOf k e) ∧ 0 < edgeCap k x e) ∨ kindOf k e = reserveKind)
      _root_.Finset.univ
  let hasExactTarget (k : Format) (e : Supply k) : Prop :=
    isDemand (kindOf k e) ∨ kindOf k e = reserveKind
  let feasible (k : Format) (x : Profile k) (tolerance : _root_.Real) : Prop :=
    ∃ d : Pair k → _root_.Real,
      (d = (fun _ => 0) ∨
        (2 ≤ k.1.card ∧
          ∃ F : SpectralFunction (Site k), isModularSpectralPoint (Site k) F ∧
            ∃ scale : _root_.Real, 0 < scale ∧
              ∀ p, d p = scale * wireDistance F p)) ∧
      ∀ e : Supply k, if hasExactTarget k e then
        _root_.abs (d (endpoints k e) - edgeCap k x e) ≤ tolerance
      else d (endpoints k e) ≤ edgeCap k x e + tolerance
  let profileDiscrepancy (k : Format) (x : Profile k) : _root_.Real :=
    _root_.InfSet.sInf { t : _root_.Real | 0 ≤ t ∧ feasible k x t }
  let sumCap (k : Format) (s : _root_.Finset (Supply k)) (x : Profile k) :=
    _root_.Finset.sum s (edgeCap k x)
  let returnedDemandLength (k : Format) (x : Profile k) (e : Supply k) : _root_.Real :=
    if isDemand (kindOf k e) then edgeCap k x e else 0
  let installedLength (k : Format) (x : Profile k) (e : Supply k) : _root_.Real :=
    if isDemand (kindOf k e) then 0
    else if kindOf k e = reserveKind then (M : _root_.Real) + (M : _root_.Real)
    else edgeCap k x e
  let chargedLength (k : Format) (x : Profile k) (e : Supply k) : _root_.Real :=
    returnedDemandLength k x e + installedLength k x e
  let Reserve (k : Format) := {e : Supply k // kindOf k e = reserveKind}
  let ReserveRoutes (k : Format) := Reserve k → Site k × Supply k × Supply k
  let routesThroughCenter (k : Format) (route : ReserveRoutes k) : Prop :=
    ∀ e : Reserve k,
      let (mid, first, second) := route e
      kindOf k first = _root_.Sum.inr (_root_.Sum.inr columnKind) ∧
      kindOf k second = _root_.Sum.inr (_root_.Sum.inr columnKind) ∧
      endpoints k first = (mid, (endpoints k e.val).1) ∧
      endpoints k second = (mid, (endpoints k e.val).2)
  let routedLength (k : Format) (route : ReserveRoutes k) (x : Profile k)
      (e : Supply k) : _root_.Real :=
    if h : kindOf k e = reserveKind then
      let (_, first, second) := route ⟨e, h⟩
      chargedLength k x first + chargedLength k x second
    else chargedLength k x e
  let alternativeBits (k : Format) (l : Supply k → _root_.Rat)
      (L : _root_.Rat) (q : _root_.Nat) (e : Supply k) : _root_.Nat :=
    _root_.Nat.floor ((q : _root_.Rat) * L / l e)
  let separates (k : Format) (x : Profile k) (l : Supply k → _root_.Rat)
      (L : _root_.Rat) : Prop :=
    let s := selected k x
    0 < L ∧ (L : _root_.Real) < sumCap k s x ∧
    (∀ e, 0 < l e ∧ edgeCap k x e < (l e : _root_.Real)) ∧
    (∀ F : SpectralFunction (Site k), isModularSpectralPoint (Site k) F →
      ∃ e : Supply k,
        _root_.Finset.sum s (fun i => wireDistance F (endpoints k i)) <
          (L : _root_.Real) * (wireDistance F (endpoints k e) / (l e : _root_.Real)))
  let roundedComparison (k : Format) (s : _root_.Finset (Supply k))
      (l : Supply k → _root_.Rat) (L : _root_.Rat) (q : _root_.Nat) : Prop :=
    let demandProduct := _root_.List.foldl
      (fun U e => tensorProduct U (wire (endpoints k e)))
      (one (Site k)) (_root_.Finset.toList s)
    let X := tensorPower demandProduct q
    let Y (e : Supply k) := tensorPower (wire (endpoints k e)) (alternativeBits k l L q e)
    ∀ F : SpectralFunction (Site k), isModularSpectralPoint (Site k) F →
      ∃ e : Supply k, F (tensorClass (Site k) X) < F (tensorClass (Site k) (Y e))
  let saving (k : Format) (s : _root_.Finset (Supply k))
      (l : Supply k → _root_.Rat) (L : _root_.Rat) (q : _root_.Nat)
      (x : Profile k) (e : Supply k) : _root_.Real :=
    (q : _root_.Real) * sumCap k s x -
      (alternativeBits k l L q e : _root_.Real) * chargedLength k x e
  let near (k : Format) (x y : Profile k) (r : _root_.Real) : Prop :=
    ∀ i, _root_.abs (x i - y i) < r
  let Histogram (k : Format) :=
    (Supply k → _root_.Nat) × (Supply k → _root_.Nat) × _root_.Int ×
      (Supply k → _root_.Nat) × (Supply k → _root_.Nat) ×
      (_root_.List _root_.Nat × _root_.List _root_.Nat × _root_.List _root_.Nat)
  let ChoiceCounts := _root_.Nat × _root_.Nat × _root_.Nat
  let BlockChoice (counts : ChoiceCounts) :=
    _root_.Sum (_root_.Fin counts.1) (_root_.Sum (_root_.Fin counts.2.1) (_root_.Fin counts.2.2))
  let BlockCharge (k : Format) :=
    (Supply k → _root_.Nat) × (Supply k → _root_.Nat) × _root_.Int ×
      (Supply k → _root_.Nat) × (Supply k → _root_.Nat)
  let BlockAccounting (k : Format) := Σ counts : ChoiceCounts, BlockChoice counts → BlockCharge k
  let wireBundle (k : Format) (widths : Supply k → _root_.Nat) : Tensor (Site k) :=
    _root_.List.foldl
      (fun U e => tensorProduct U (tensorPower (wire (endpoints k e)) (widths e)))
      (one (Site k)) (_root_.Finset.toList (_root_.Finset.univ : _root_.Finset (Supply k)))
  let targetBundle (k : Format) (s : _root_.Finset (Supply k)) (b : _root_.Nat) :=
    wireBundle k (fun e => if e ∈ s then b else 0)
  let ordinarySupply (k : Format) (account : BlockAccounting k) (j : _root_.Fin account.1.1) :=
    wireBundle k (account.2 (_root_.Sum.inl j)).1
  let BlockTerms (k : Format) (s : _root_.Finset (Supply k)) (b : _root_.Nat)
      (account : BlockAccounting k) :=
    let X := targetBundle k s b
    ((j : _root_.Fin account.1.1) → (i : Site k) →
      _root_.Matrix (_root_.Fin (X.1 i))
        (_root_.Fin ((ordinarySupply k account j).1 i)) _root_.Rat) ×
    (_root_.Fin account.1.2.1 → (i : Site k) → _root_.Fin (X.1 i) → _root_.Rat) ×
    (_root_.Fin account.1.2.2 → (i : Site k) → _root_.Fin (X.1 i) → _root_.Rat)
  let signedEntry (x : _root_.Rat) : Prop := x = 0 ∨ x = 1 ∨ x = -1
  let realizesBlock (k : Format) (s : _root_.Finset (Supply k))
      (b cL cH : _root_.Nat) (account : BlockAccounting k)
      (terms : BlockTerms k s b account) : Prop :=
    let X := targetBundle k s b
    let scalar (c : BlockChoice account.1) : _root_.Rat :=
      (2 : _root_.Rat) ^ (account.2 c).2.2.1
    let Z (y : Coordinates X.1) :=
      _root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin account.1.1 =>
        scalar (_root_.Sum.inl j) * applyMaps (ordinarySupply k account j).2 (terms.1 j) y)
    let G (y : Coordinates X.1) :=
      _root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin account.1.2.1 =>
        scalar (_root_.Sum.inr (_root_.Sum.inl j)) *
          _root_.Finset.prod _root_.Finset.univ (fun i : Site k => terms.2.1 j i (y i)))
    let L (y : Coordinates X.1) :=
      _root_.Finset.sum _root_.Finset.univ (fun j : _root_.Fin account.1.2.2 =>
        scalar (_root_.Sum.inr (_root_.Sum.inr j)) *
          _root_.Finset.prod _root_.Finset.univ (fun i : Site k => terms.2.2 j i (y i)))
    (∀ j i row col, signedEntry (terms.1 j i row col)) ∧
    (∀ j i row, signedEntry (terms.2.1 j i row)) ∧
    (∀ j i row, signedEntry (terms.2.2 j i row)) ∧
    ∀ y : Coordinates X.1,
      X.2 y = Z y + G y + L y ∧
      (∃ z : _root_.Int, G y = (2 : _root_.Rat) ^ (cH * b) * (z : _root_.Rat)) ∧
      _root_.abs (L y) ≤ ((2 : _root_.Rat) ^ (cL * b))⁻¹
  let recordsOf (k : Format) (account : BlockAccounting k) (n : _root_.Nat) :
      _root_.Set (Histogram k) :=
    let Choice := BlockChoice account.1
    { record : Histogram k | ∃ ordered : _root_.Fin n → Choice,
      let count (c : Choice) :=
        (_root_.Finset.filter (fun i => ordered i = c) _root_.Finset.univ).card
      let total (width : BlockCharge k → Supply k → _root_.Nat) (e : Supply k) :=
        _root_.Finset.sum _root_.Finset.univ (fun a : Choice => count a * width (account.2 a) e)
      let scalar := _root_.Finset.sum _root_.Finset.univ
        (fun a : Choice => (count a : _root_.Int) * (account.2 a).2.2.1)
      record = (total (fun a => a.1), total (fun a => a.2.1), scalar,
        total (fun a => a.2.2.2.1), total (fun a => a.2.2.2.2),
        (_root_.List.ofFn (fun j : _root_.Fin account.1.1 => count (_root_.Sum.inl j)),
          _root_.List.ofFn (fun j : _root_.Fin account.1.2.1 => count (_root_.Sum.inr (_root_.Sum.inl j))),
          _root_.List.ofFn (fun j : _root_.Fin account.1.2.2 => count (_root_.Sum.inr (_root_.Sum.inr j))))) }
  let isCoreKind (kind : Kind) : Prop :=
    kind = _root_.Sum.inr (_root_.Sum.inr columnKind) ∨
    kind = _root_.Sum.inr (_root_.Sum.inr fixedKind) ∨
    kind = _root_.Sum.inr (_root_.Sum.inr tileKind)
  let isCoreTree (k : Format) (root : Site k) (parent : Site k → Site k)
      (depth : Site k → _root_.Nat) (edge : Site k → Supply k) : Prop :=
    depth root = 0 ∧
    ∀ i, i ≠ root → depth (parent i) < depth i ∧
      isCoreKind (kindOf k (edge i)) ∧
      (endpoints k (edge i) = (i, parent i) ∨ endpoints k (edge i) = (parent i, i))
  let accountsForBlock
      (k : Format) (seed : Profile k) (radius : _root_.Real)
      (l : Supply k → _root_.Rat) (L : _root_.Rat)
      (q m b margin cL cH : _root_.Nat)
      (ρ minSaving correctionCost : _root_.Real)
      (account : BlockAccounting k)
      (terms : BlockTerms k (selected k seed) b account) : Prop :=
    let s := selected k seed
    realizesBlock k s b cL cH account terms ∧
    let ordinaryCount := account.1.1
    let highCount := account.1.2.1
    let lowCount := account.1.2.2
    let low : _root_.Int := -((cL : _root_.Int) * (b : _root_.Int))
    let high : _root_.Int := (cH : _root_.Int) * (b : _root_.Int)
    let slack : _root_.Int := (margin : _root_.Int) * (m : _root_.Int)
    ∃ (ordinaryCode highCode lowCode : _root_.Nat)
      (route : ReserveRoutes k)
      (root : Site k) (parent : Site k → Site k) (depth : Site k → _root_.Nat)
      (edge : Site k → Supply k),
      routesThroughCenter k route ∧
      (∀ x : Profile k, ∀ e : Supply k, routedLength k route x e = chargedLength k x e) ∧
      isCoreTree k root parent depth edge ∧
      let treeEdges := _root_.Finset.filter (fun i : Site k => i ≠ root) _root_.Finset.univ
      let treeLength := _root_.Finset.sum treeEdges
        (fun i => chargedLength k seed (edge i))
      (ordinaryCount : _root_.Real) ≤ _root_.Real.rpow 2 (ρ * (b : _root_.Real)) ∧
      0 < ordinaryCount + highCount + lowCount ∧
      ordinaryCount ≤ 2 ^ ordinaryCode ∧
      (ordinaryCode : _root_.Real) ≤ ρ * (b : _root_.Real) + 1 ∧
      highCount ≤ 2 ^ (margin * m) ∧ lowCount ≤ 2 ^ (margin * m) ∧
      highCount ≤ 2 ^ highCode ∧ highCode ≤ margin * m ∧
      lowCount ≤ 2 ^ lowCode ∧ lowCode ≤ margin * m ∧
      treeLength * ((ordinaryCode : _root_.Real) + 2) <
        minSaving * (b : _root_.Real) * (s.card : _root_.Real) / 2 ∧
      treeLength * (highCode : _root_.Real) ≤ correctionCost * (b : _root_.Real) ∧
      treeLength * (lowCode : _root_.Real) ≤ correctionCost * (b : _root_.Real) ∧
      let Ordinary := _root_.Fin ordinaryCount
      let High := _root_.Fin highCount
      let Low := _root_.Fin lowCount
      let Choice := BlockChoice account.1
      ∃ choices : Ordinary → _root_.List (Supply k),
      let ordinaryWidth (j : Ordinary) (e : Supply k) :=
        _root_.List.count e (choices j) * alternativeBits k l L q e
      ∃ (exponent : Choice → _root_.Int),
        (∀ j : Ordinary,
          (choices j).length ≤ m ∧
          low - slack ≤ exponent (_root_.Sum.inl j) ∧ exponent (_root_.Sum.inl j) < high) ∧
        (∀ j : High,
          high ≤ exponent (_root_.Sum.inr (_root_.Sum.inl j)) ∧
          exponent (_root_.Sum.inr (_root_.Sum.inl j)) ≤ high + slack) ∧
        (∀ j : Low,
          low - slack ≤ exponent (_root_.Sum.inr (_root_.Sum.inr j)) ∧
          exponent (_root_.Sum.inr (_root_.Sum.inr j)) ≤ low) ∧
        let supplyWidth (a : Choice) (e : Supply k) : _root_.Nat :=
          match a with
          | _root_.Sum.inl j => ordinaryWidth j e
          | _root_.Sum.inr _ => 0
        let copiesOn (e : Supply k) := (_root_.Finset.filter (fun i => edge i = e) treeEdges).card
        ∀ choice : Choice,
          let (shared, hi, lo) :=
            match choice with
            | _root_.Sum.inl _ => (2 + ordinaryCode, 0, 0)
            | _root_.Sum.inr (_root_.Sum.inl _) => (2, highCode, 0)
            | _root_.Sum.inr (_root_.Sum.inr _) => (2, 0, lowCode)
          account.2 choice = (supplyWidth choice, (fun e => copiesOn e * shared),
            exponent choice, (fun e => copiesOn e * hi), (fun e => copiesOn e * lo)) ∧
          ∀ x : Profile k, profileInBox k x → near k x seed radius →
            (minSaving / 2) * (b * s.card : _root_.Nat) ≤
              (b : _root_.Real) * sumCap k s x -
                _root_.Finset.sum _root_.Finset.univ
                  (fun e => (supplyWidth choice e : _root_.Real) * routedLength k route x e) -
                treeLength * (shared : _root_.Real)
  ∃ (Q : Nat), 0 < Q ∧ Q = nativeQ ∧
  let Grid := _root_.Fin (Q * _root_.Nat.max N (M + 1) + 1)
  let grid (x : _root_.Real) : Grid :=
    _root_.Fin.ofNat _ (_root_.Nat.floor ((Q : _root_.Real) * x))
  ∃ (table : (k : Format) → (InternalDemand k → Grid) → Rat),
          ∃ (minimumDistance minimumSaving correctionCost β ρ : Real)
            (menuSize : Format → Nat)
            (seed : (k : Format) → Fin (menuSize k) → Profile k)
            (radius : (k : Format) → Fin (menuSize k) → Real)
            (lengths : (k : Format) → Fin (menuSize k) → Supply k → Rat)
            (budget : (k : Format) → Fin (menuSize k) → Rat)
            (power margin : (k : Format) → Fin (menuSize k) → Nat)
            (commonMultiple b cL cH : Nat),
            0 < minimumDistance ∧ 0 < minimumSaving ∧ 0 ≤ correctionCost ∧
            0 < β ∧ 0 < ρ ∧ ρ ≤ 1 ∧
            0 < commonMultiple ∧ 0 < b ∧ b = nativeWidth ∧ 0 < cL ∧ 0 < cH ∧ commonMultiple ∣ b ∧
  let menuEntry (k : Format) (j : _root_.Fin (menuSize k)) :=
    let picked := selected k (seed k j)
    profileInBox k (seed k j) ∧ ¬ feasible k (seed k j) 0 ∧ picked.Nonempty ∧
    0 < radius k j ∧ 0 < power k j ∧ power k j ∣ commonMultiple ∧
    separates k (seed k j) (lengths k j) (budget k j) ∧
    roundedComparison k picked (lengths k j) (budget k j) (power k j) ∧
    ∀ x : Profile k, profileInBox k x → near k x (seed k j) (radius k j) →
      (∀ e ∈ picked, minimumDistance ≤ edgeCap k x e) ∧
      ∀ e : Supply k,
        minimumSaving * ((power k j : _root_.Real) * (picked.card : _root_.Real)) ≤
          saving k picked (lengths k j) (budget k j) (power k j) x e

  let Records (block : Nat) :=
          (k : Format) → (j : Fin (menuSize k)) →
            Σ account : BlockAccounting k, BlockTerms k (selected k (seed k j)) block account
  ∃ (records : Records b),

  ∀ (A : Advice) (I : Input) (entry : TestEntry) (sParam : Rat) (v : Control) (probeLists : List (Nat → List (Pos × Pos))),
    queries A I entry sParam v probeLists →
    A.M = base.M ∧ A.c0 = base.c0 ∧ A.width = base.width ∧ A.tolerance = base.tolerance ∧
  ∃ (π : Equiv (Word g) (Word g)) (tileIn tileOut : Tiles g)
      (probeSets : List (ProbesAt g)) (x : ArrayAt g)
      (ts : List Tile),
    I.addresses = List.ofFn (fun i : Word g => (π i).val) ∧
    constructedTiles g π tileIn tileOut ∧
    tiles S scan I = some ts ∧
    (∀ st i, ⟨st.val,i.val,positionCode (tileIn st i),positionCode (tileOut st i)⟩ ∈ ts) ∧
    ts.length = size g * N ∧
    probeLists.length = probeSets.length ∧
    (∀ (p : Nat → List (Pos × Pos)), p ∈ probeLists →
      ∀ s : Stage, (p s.val).Nodup ∧ ∀ e ∈ p s.val,
        ∃ a b : Position g s, e = (positionCode a,positionCode b)) ∧
    (∀ (k : Nat) (pr : ProbesAt g), probeSets[k]? = some pr → isProbeMatching g pr ∧
      ∀ st (a b : Position g st), (a,b) ∈ pr st ↔
        ∃ p : Nat → List (Pos × Pos), probeLists[k]? = some p ∧ (positionCode a,positionCode b) ∈ p st.val) ∧
    let demandCode : Demand g → Nat := fun i =>
      match i with
      | .inl j => j.val
      | .inr (st,j,sg) => size g + 2*(st.val*size g+j.val)+(if sg then 1 else 0)
    (∀ i, x i = ((entry.rounded[demandCode i]?.getD 0 : Rat) : Real)) ∧
    let y := maximizer g (sParam : Real) (fun i => (valueAt v.z (demandCode i) : Real)/(A.width : Real))
    (∀ i, x i = (Int.floor ((g : Real)^2 * y i + 1/2) : Real)/(g : Real)^2) ∧
    inBox g x ∧
    ∃ pr : ProbesAt g,
      (if entry.probe = 0 then pr = noProbes g else probeSets[entry.probe-1]? = some pr) ∧
      let layout : Layout g := (tileIn,tileOut,pr)
      (∀ i, let e := demandEndpoints π layout i
         followsCore layout e.2 (corePath π layout i) e.1 ∧ (pathLengthAt M π layout i : Real) = a g i) ∧
      |(entry.discrepancy : Real) - (Finset.univ.sum (fun o => ballDiscrepancy π layout M x o) / (size g : Real))| ≤
          (A.tolerance : Real)/16 ∧
      (entry.probe = 0 ∧ entry.discrepancy ≤ A.tolerance/2 ∧ excess g sParam x > 3/8 →
        ∃ q, probeSets[entry.purchase]? = some q ∧ chooseFromRounded g tileIn tileOut sParam x q) ∧
      entry.rounded = roundedMax A sParam v ∧
        ∃ (format : Point g → Format)
          (label : (o : Point g) → Equiv (Site (format o)) {u : Point g // inBall layout o u})
          (demandAt : (o : Point g) → InternalDemand (format o) → Demand g)
          (reserveAt : (o : Point g) → Reserve (format o) → Column g),
        let profile (o : Point g) : Profile (format o) := fun e => x (demandAt o e)
        let estimate (o : Point g) : Rat := table (format o) (fun e => grid (profile o e))
        let localTolerance : Real := (A.tolerance : Real) / (16 * (pointBound : Real))
        let colCode : Column g → ColumnCode := fun c =>
          match c with
          | .inl ⟨st,out,p⟩ => ins st.val out (positionCode p)
          | .inr (out,i) => ext out i.val
        let ptIndex (p : Point g) := (points S).idxOf (colCode p.1,p.2)
        let active := if entry.probe = 0 then some (zeroes A.channels.length)
          else A.probes[entry.probe-1]?
        let nativeBall (o : Point g) : Option RoutingGeometryGlobalBinding.Ball := do
          let ends ← RoutingGeometryGlobalBinding.demandEndpoints S scan I
          let acts ← active
          RoutingGeometryGlobalBinding.makeBall A acts ends
            (RoutingGeometryGlobalBinding.ballRadius S) (ptIndex o)
        let edgeIndex (o : Point g) (nb : RoutingGeometryGlobalBinding.Ball)
            (e : Supply (format o)) :=
          nb.format.edges.idxOf
            (nb.points.idxOf (ptIndex (label o (endpoints (format o) e).1).val),
             nb.points.idxOf (ptIndex (label o (endpoints (format o) e).2).val),
             kindOf (format o) e)
        (∀ o, ∃ nb, nativeBall o = some nb ∧
          nb.points.Nodup ∧ nb.points.length = (format o).1.card ∧
          (∀ j, j ∈ nb.points ↔ ∃ u : Site (format o), j = ptIndex (label o u).val) ∧
          nb.format.edges.Nodup ∧ nb.format.edges.length = (format o).2.card ∧
          (∀ e : Supply (format o), edgeIndex o nb e < nb.format.edges.length) ∧
          (∀ e : InternalDemand (format o),
            nb.demands[edgeIndex o nb e.val]? = some (demandCode (demandAt o e))) ∧
          ∃ key row, RoutingGeometryGlobalBinding.localKey A Q v.z sParam nb = some key ∧
            RoutingGeometryGlobalBinding.localRead nativeRows key = some row ∧
            row.discrepancy = estimate o ∧
            (∀ e : InternalDemand (format o),
              key.grid[edgeIndex o nb e.val]? = some (grid (profile o e)).val) ∧
            row.menu.Nodup ∧
            (∀ j, j ∈ row.menu ↔ ∃ jj : Fin (menuSize (format o)), jj.val = j ∧
              menuEntry (format o) jj ∧
              near (format o) (profile o) (seed (format o) jj) (radius (format o) jj / 2))) ∧
        (Fintype.card (Point g) ≤ pointBound * size g) ∧
        (∀ o,
          let k := format o
          (∀ (u v : Site k) (kind : Kind), (u,v,kind) ∈ k.2 ↔
            isSupply π layout (label o u).val (label o v).val kind) ∧
          (∀ e : InternalDemand k,
            let (u,v) := endpoints k e.val
            let i := demandAt o e
            kindOf k e.val = .inl (signedDemand i) ∧
            demandEndpoints π layout i = ((label o u).val,(label o v).val)) ∧
          (∀ e : Reserve k, let (u,v) := endpoints k e.val
            (label o u).val = outer (reserveAt o e) false ∧
            (label o v).val = outer (reserveAt o e) true) ∧
          (∀ y : Profile k, profileInBox k y →
            |(table k (fun e => grid (y e)) : Real) - profileDiscrepancy k y| ≤ localTolerance) ∧
          profileDiscrepancy k (profile o) = ballDiscrepancy π layout M x o) ∧
        entry.discrepancy = (Finset.univ.sum estimate) / (size g : Rat) ∧
        (entry.discrepancy > A.tolerance/2 →
        let blockCount := Nat.floor (α * (A.width : Real)/(b : Real))
        let widthUsed := blockCount * b
        0 < blockCount ∧
        ∃ (batch : Finset (Point g)) (choice : (o : ↥batch) → Fin (menuSize (format o.val)))
          (hist : (o : ↥batch) → Histogram (format o.val)),
        β * (size g : Real) ≤ (batch.card : Real) ∧
        (∀ o o' : ↥batch, o ≠ o' → ∀ u : Point g,
          inBall layout o.val u → ¬ inBall layout o'.val u) ∧
        (∀ o : ↥batch,
          let k := format o.val
          let j := choice o
          let template := records k j
          2 * localTolerance < (estimate o.val : Real) ∧
          menuEntry k j ∧
          near k (profile o.val) (seed k j) (radius k j / 2) ∧
          near k (fun e => y (demandAt o.val e)) (seed k j) (radius k j) ∧
          (∃ repetitions : Nat, 0 < repetitions ∧ b = power k j * repetitions ∧
            accountsForBlock k (seed k j) (radius k j) (lengths k j) (budget k j)
              (power k j) repetitions b (margin k j) cL cH ρ minimumSaving correctionCost template.1 template.2) ∧
          hist o ∈ recordsOf k template.1 blockCount) ∧
        let colCode : Column g → ColumnCode := fun c =>
          match c with
          | .inl ⟨st,out,p⟩ => ins st.val out (positionCode p)
          | .inr (out,i) => ext out i.val
        let ptCode (p : Point g) : PointCode := (colCode p.1,p.2)
        let channelCodeAt (u v : Point g) (kind : LinkKind) :=
          channelCode (points S) (ptCode u,ptCode v,kind)
        let routeOn (o : Point g) (e : Supply (format o)) (c : C) : Nat :=
          let k := format o
          let u := (label o (endpoints k e).1).val
          let v := (label o (endpoints k e).2).val
          match kindOf k e with
          | .inl _ => 0
          | .inr (.inl _) =>
            if c = channelCodeAt (center u.1) u columnKind ∨ c = channelCodeAt (center u.1) v columnKind then 1 else 0
          | .inr (.inr kind) => if c = channelCodeAt u v kind then 1 else 0
        let demandVec (f : Demand g → Nat) := (List.range A.caps.length).map fun j =>
          Finset.univ.sum (fun i : Demand g => if demandCode i = j then f i else 0)
        let reserveVec (f : Column g → Nat) := (List.range A.initialReserve.length).map fun j =>
          Finset.univ.sum (fun col : Column g => if (columns S).idxOf (colCode col) = j then f col else 0)
        let removed (i : Demand g) :=
          Finset.univ.sum (fun o : ↥batch => widthUsed *
            (Finset.filter (fun e : InternalDemand (format o.val) =>
              e.val ∈ selected (format o.val) (seed (format o.val) (choice o)) ∧ demandAt o.val e = i) Finset.univ).card)
        let debited (col : Column g) :=
          Finset.univ.sum (fun o : ↥batch => widthUsed *
            (Finset.filter (fun e : Reserve (format o.val) =>
              e.val ∈ selected (format o.val) (seed (format o.val) (choice o)) ∧ reserveAt o.val e = col) Finset.univ).card)
        let term (o : ↥batch) (charge : BlockCharge (format o.val)) : Vec × Vec × Vec × Vec × Int :=
          let k := format o.val
          let ret := demandVec (fun i => Finset.univ.sum (fun e : InternalDemand k =>
            if demandAt o.val e = i then charge.1 e.val else 0))
          let send (width : Supply k → Nat) := A.channels.map fun c =>
            Finset.univ.sum (fun e => width e * routeOn o.val e c)
          (ret,send (fun e => charge.1 e + charge.2.1 e),send charge.2.2.2.1,
            send charge.2.2.2.2,charge.2.2.1)
        let counts (o : ↥batch) : Vec := (hist o).2.2.2.2.2.1 ++
          (hist o).2.2.2.2.2.2.1 ++ (hist o).2.2.2.2.2.2.2
        let ballTerms (o : ↥batch) :=
          let acc := (records (format o.val) (choice o)).1
          (List.ofFn (fun j : Fin acc.1.1 => term o (acc.2 (.inl j)))) ++
          (List.ofFn (fun j : Fin acc.1.2.1 => term o (acc.2 (.inr (.inl j))))) ++
          (List.ofFn (fun j : Fin acc.1.2.2 => term o (acc.2 (.inr (.inr j)))))
        let ballWidths (o : ↥batch) : List (Nat × Nat) :=
          geometryWidths b (records (format o.val) (choice o)).1.1
        ∃ (menu : Menu) (ballOrder : List ↥batch),
          ballOrder.Nodup ∧ (∀ o : ↥batch, o ∈ ballOrder) ∧
          (∃ decision, RoutingGeometryGlobalBinding.localDecision S A scan I Q pointBound
             nativeRows v sParam entry.probe = some decision ∧
             decision.mean = entry.discrepancy ∧
             (ballOrder.mapM (fun o => do
               let nb ← nativeBall o.val
               pure (nb.origin,(choice o).val))) =
               some (decision.batch.map (fun (nb,j) => (nb.origin,j))) ∧
             RoutingGeometryGlobalBinding.localLookupBinding A b blockCount
               nativeTemplates decision entry) ∧
          (∀ o : ↥batch, ∃ nb tpl, nativeBall o.val = some nb ∧
            RoutingGeometryGlobalBinding.localTemplateRead nativeTemplates nb (choice o).val = some tpl ∧
            tpl.blockWidth = b ∧
            let acc := (records (format o.val) (choice o)).1
            let picked := selected (format o.val) (seed (format o.val) (choice o))
            (∀ e : Supply (format o.val), edgeIndex o.val nb e ∈ tpl.selected ↔ e ∈ picked) ∧
            let chargeMatches (ch : BlockChoice acc.1)
                (branch : RoutingGeometryGlobalBinding.Branch)
                (lc : RoutingGeometryGlobalBinding.LocalCharge) :=
              let z := acc.2 ch
              lc.branch = branch ∧ lc.scalar = z.2.2.1 ∧
              (∀ e : Supply (format o.val),
                lc.ordinary[edgeIndex o.val nb e]? = some (z.1 e) ∧
                lc.common[edgeIndex o.val nb e]? = some (z.2.1 e) ∧
                lc.high[edgeIndex o.val nb e]? = some (z.2.2.2.1 e) ∧
                lc.low[edgeIndex o.val nb e]? = some (z.2.2.2.2 e))
            let k := format o.val
            let terms := (records k (choice o)).2
            let X := targetBundle k picked b
            let edgeOrder (i : Site k) (ws : Supply k → Nat) : List (Nat × Nat) :=
              (Finset.univ : Finset (Supply k)).toList.flatMap (fun e =>
                if ((endpoints k e).1 = i ∨ (endpoints k e).2 = i) ∧
                  (endpoints k e).1 ≠ (endpoints k e).2 then
                  (List.range (ws e)).map (fun bit => (edgeIndex o.val nb e,bit))
                else [])
            let targetOrder (i : Site k) := edgeOrder i (fun e => if e ∈ picked then b else 0)
            let tableBase (j : Nat) (i : Site k) (ws : Supply k → Nat)
                (z : NativeSignedTable) :=
              signedRead nativeTables nb.format (choice o).val j
                (nb.points.idxOf (ptIndex (label o.val i).val)) = some z ∧
              z.targetOrder = targetOrder i ∧ z.supplyOrder = edgeOrder i ws ∧
              2^z.targetOrder.length = X.1 i ∧
              z.entries.length = 2^z.targetOrder.length * 2^z.supplyOrder.length
            (∀ j : Fin acc.1.1, ∀ i : Site k, ∃ z,
              tableBase j.val i (acc.2 (.inl j)).1 z ∧
              2^z.supplyOrder.length = (ordinarySupply k acc j).1 i ∧
              ∀ row col, ∃ n, signedEntryRead z row.val col.val = some n ∧
                (n : Rat) = terms.1 j i row col) ∧
            (∀ j : Fin acc.1.2.1, ∀ i : Site k, ∃ z,
              tableBase (acc.1.1+j.val) i (fun _ => 0) z ∧
              z.supplyOrder = [] ∧
              ∀ row, ∃ n, signedEntryRead z row.val 0 = some n ∧
                (n : Rat) = terms.2.1 j i row) ∧
            (∀ j : Fin acc.1.2.2, ∀ i : Site k, ∃ z,
              tableBase (acc.1.1+acc.1.2.1+j.val) i (fun _ => 0) z ∧
              z.supplyOrder = [] ∧
              ∀ row, ∃ n, signedEntryRead z row.val 0 = some n ∧
                (n : Rat) = terms.2.2 j i row) ∧
            tpl.charges.length = acc.1.1 + acc.1.2.1 + acc.1.2.2 ∧
            (∀ j : Fin acc.1.1, ∃ lc, tpl.charges[j.val]? = some lc ∧
              chargeMatches (.inl j) .ordinary lc) ∧
            (∀ j : Fin acc.1.2.1, ∃ lc, tpl.charges[acc.1.1+j.val]? = some lc ∧
              chargeMatches (.inr (.inl j)) .high lc) ∧
            (∀ j : Fin acc.1.2.2, ∃ lc, tpl.charges[acc.1.1+acc.1.2.1+j.val]? = some lc ∧
              chargeMatches (.inr (.inr j)) .low lc)) ∧
          A.menus[entry.menu]? = some menu ∧
          menu.removed = demandVec removed ∧ menu.debited = reserveVec debited ∧
          menu.multiplicity = batch.card * blockCount ∧
          menu.terms.map (fun t => (t.returned,t.sent,t.high,t.low,t.exponent)) =
            ballOrder.flatMap ballTerms ∧
          menu.terms.map (fun t => (t.highWidth,t.lowWidth)) = ballOrder.flatMap ballWidths ∧
          I.histograms[v.nextHist]? = some (ballOrder.flatMap counts))

#print axioms sharedGeometryNative
end EnePaper.RoutingGeometryDomain

/- Source: Le Blanc, paper.tex §A.7 pp. 112–114, "From local identities
   to the sum over cells", "First children", "Checking the control".
   The above is the checked SharedGeometry definition with explicit
   bindings to the visited native local rows, ball order, and templates.
   Additional source inspection at OpenAI math revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
   OAI/Hierarchy/TaggedRadixChainCalls.lean, git blob
   eae4aacdca174b2a7a06ee4c79cc73c8a0d1f8b4, install_chain;
   OAI/Computability/VPVNP/RAMSuccessor.lean, git blob
   bcde56cb0b057f0c3583e854779a2b7959734334, SiteCheck/Cut.advance.
   Stable bank order and chronology-before-acceptance inspire the split
   between the source replay and physical realization relation below.
   No outside code is imported and no existence or size theorem is claimed. -/
namespace EnePaper.RetainedCellSourceDomain

open RoutingControlInterface RoutingControlCompiler RoutingTraceWireBinding
open RoutingGeometryDomain RoutingGeometryGlobalBinding
open RoutingProcessorSemantics PrimitiveRoutingTrace ParentBlockDomain
open DelayedLiftCompiler DelayedRadixVerifier
set_option autoImplicit false

/-- One finite candidate population; the unknown native compiler does not
    appear as a premise of source admissibility. A case stores the
    deterministic geometry's native projections; these are checked against
    finiteBinding and actual replayed queries, not trusted outputs. -/
structure Case where
  addresses : Vec
  P : Parameters
  probes : List (List (List (Pos × Pos)))

def caseProbes (c : Case) : List (Nat → List (Pos × Pos)) :=
  c.probes.map fun p s => p[s]?.getD []

structure Public where
  shape : Shape
  scan : Scan
  joins : Nat → List (Pos × Pos)
  base : Advice
  α : Real
  κ : Real
  p₀ : Rat
  D₁ : Nat
  cap : Nat
  Q : Nat
  pointBound : Nat
  blockWidth : Nat
  rounds : Nat
  slotsPerPosition : Nat
  localRows : List LocalRow
  templates : List LocalTemplate
  signedTables : List NativeSignedTable
  cases : List Case
  keys : List BufferKey

def lookupCase (P : Public) (addresses : Vec) : Option Case :=
  match P.cases.filter (fun c => c.addresses == addresses) with
  | [c] => some c
  | _ => none

/-- Semantic cache coverage, not an assumed efficient table compiler.
    Each permitted permutation reaches precisely one case of the same
    fixed public geometry. The native compiler must realize the local
    rules rather than materialize the semantic per-permutation cache. -/
def publicCoverage (P : Public) : Prop :=
  (P.cases.map Case.addresses).Nodup ∧ P.keys.Nodup ∧
  ∀ pi : Equiv (Fin (2^P.shape.g)) (Fin (2^P.shape.g)),
    (lookupCase P (List.ofFn (fun i => (pi i).val))).isSome

/-- Rows of a finite source field: one length word followed by its data
    and a prescribed all-zero suffix. No arbitrary value on an invalid
    read, and no silent truncation of data. -/
def decodeRow {width slots : Nat} (row : Fin (slots+1) → BitVec width) : Option Vec := do
  let words := (List.ofFn row).map BitVec.toNat
  let len ← words.head?
  if len > slots || !(words.tail.drop len).all (· == 0) then none
  else some (words.tail.take len)

/-- Finite bit-bearing data. Histograms and ordered term strings are
    separate original source fields. Both have the same active step
    count. Source/destination payloads use distinct keys in one fixed
    list. Unused rows and payload bits must be zero. -/
structure Fields (steps width slots keyCount : Nat) where
  count : BitVec width
  histRows : Fin steps → Fin (slots+1) → BitVec width
  choiceRows : Fin steps → Fin (slots+1) → BitVec width
  coordinateRows : Fin steps → Fin (slots+1) → BitVec width
  payload : Fin keyCount → Bool

def decodeRows {steps width slots : Nat}
    (count : BitVec width) (rows : Fin steps → Fin (slots+1) → BitVec width) :
    Option (List Vec) := do
  if count.toNat > steps then none else
    let xs ← (List.ofFn rows).mapM decodeRow
    if (xs.drop count.toNat).all List.isEmpty then
      some (xs.take count.toNat) else none

def sourceInput {steps width slots keyCount : Nat}
    (addresses : Vec) (F : Fields steps width slots keyCount) : Option Input := do
  let hs ← decodeRows F.count F.histRows
  pure ⟨addresses,hs⟩

def sourceChoices {steps width slots keyCount : Nat}
    (F : Fields steps width slots keyCount) : Option (List Vec) :=
  decodeRows F.count F.choiceRows

def sourceCoordinates {steps width slots keyCount : Nat}
    (F : Fields steps width slots keyCount) : Option (List Vec) :=
  decodeRows F.count F.coordinateRows

def sourcePayload {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (k : BufferKey) : Option Bool := do
  if h : P.keys.idxOf k < P.keys.length then
    some (F.payload ⟨P.keys.idxOf k,h⟩) else none

/-- Read the exact before-states of the actual compound chronology. -/
def visited (P : Parameters) (m : RoutingProcessorSemantics.Machine) :
    List SourceRow → Option (List RoutingProcessorSemantics.Machine)
  | [] => some []
  | r::rs => do
    let (n,s) ← executeRow P m
    if s != r then none else
      let tail ← visited P n rs
      pure (m::tail)

/-- Ordered term strings: in each selected ball there are exactly
    blockCount choices of local term index. Counting these actual choices,
    rather than multiplying by a multinomial factor, gives the histogram. -/
def choiceCounts (terms : Nat) (choices : Vec) : Option Vec :=
  if choices.all (· < terms) then
    some ((List.range terms).map (fun j => choices.count j))
  else none

def batchCounts (P : Public) (blockCount : Nat) :
    List (Ball × Nat) → Vec → Option Vec
  | [], xs => if xs.isEmpty then some [] else none
  | (b,j)::bs, xs => do
    let t ← localTemplateRead P.templates b j
    if xs.length < blockCount then none else
      let cs ← choiceCounts t.charges.length (xs.take blockCount)
      let tail ← batchCounts P blockCount bs (xs.drop blockCount)
      pure (cs++tail)

/-- A decoded signed local block: every coordinate is read from the
    actual finite coordinate field, in site order. The selected term is
    read from the same ordered choice string that produced the histogram. -/
structure SiteFrame where
  table : NativeSignedTable
  target : Nat
  supply : Nat
  value : Int

structure LocalFrame where
  ball : Ball
  menu : Nat
  choice : Nat
  charge : LocalCharge
  branchIndex : Nat
  sites : List SiteFrame

def decodeFrame (P : Public) (b : Ball) (menu choice : Nat) (words : Vec) :
    Option (LocalFrame × Vec) := do
  let template ← localTemplateRead P.templates b menu
  let ch ← template.charges[choice]?
  let branchIndex := ((template.charges.take choice).filter (fun c => c.branch == ch.branch)).length
  let sites ← (List.range b.format.sites).mapM fun i => do
    let table ← signedRead P.signedTables b.format menu choice i
    let row ← words[2*i]?
    let col ← words[2*i+1]?
    let value ← signedEntryRead table row col
    pure (SiteFrame.mk table row col value)
  pure (⟨b,menu,choice,ch,branchIndex,sites⟩,words.drop (2*b.format.sites))

def decodeFrames (P : Public) (blocks : Nat)
    (batch : List (Ball × Nat)) (choices coords : Vec) : Option (List LocalFrame) := do
  let order := batch.flatMap fun p => List.replicate blocks p
  if order.length != choices.length then none else
    let (frames,tail) ← (order.zip choices).foldlM
      (fun (acc,words) ((b,j),k) => do
        let (f,remaining) ← decodeFrame P b j k words
        pure (acc++[f],remaining)) ([],coords)
    if tail.isEmpty then some frames else none

def frameSign (f : LocalFrame) : Int :=
  (f.sites.map SiteFrame.value).prod

def signOf (fs : List LocalFrame) : Int :=
  (fs.map frameSign).prod

def coordinateBit (order : List (Nat × Nat)) (value edge bit : Nat) : Option Bool :=
  if h : order.idxOf (edge,bit) < order.length then
    some (value.testBit (order.length-1-order.idxOf (edge,bit))) else none

def targetBit (f : LocalFrame) (site edge bit : Nat) : Option Bool := do
  let sf ← f.sites[site]?
  coordinateBit sf.table.targetOrder sf.target edge bit

def suppliedBit (f : LocalFrame) (site edge bit : Nat) : Option Bool := do
  let sf ← f.sites[site]?
  coordinateBit sf.table.supplyOrder sf.supply edge bit

/-- A center splice can carry its own bit, but the two occurrences of
    that same local splice must agree. No equality between cut child
    endpoints is assumed. -/
inductive EndBit
  | actual (value : Bool)
  | center (block edge bit : Nat)
  deriving DecidableEq

structure Atom where
  channel : C
  component : Nat
  source : EndBit
  target : EndBit

def codeWord (ch : LocalFrame) (component width : Nat) : Option (List Bool) := do
  if width == 0 then some [] else
  if component == 0 then
    let flag : Nat := match ch.charge.branch with
      | .ordinary => 0
      | .high => 1
      | .low => 2
    if width < 2 then none else
      let idx := if ch.charge.branch == .ordinary then ch.branchIndex else 0
      if idx ≥ 2^(width-2) then none else
      pure ([flag.testBit 0,flag.testBit 1] ++ (List.range (width-2)).map idx.testBit)
  else if ch.branchIndex ≥ 2^width then none else
    some ((List.range width).map ch.branchIndex.testBit)

def edgeAtoms (f : LocalFrame) (index edge : Nat) (e : EdgeCode) : Option (List Atom) := do
  let (a,b,k) := e
  let u ← f.ball.points[a]?
  let v ← f.ball.points[b]?
  let ordinary ← f.charge.ordinary[edge]?
  let common ← f.charge.common[edge]?
  let hi ← f.charge.high[edge]?
  let lo ← f.charge.low[edge]?
  match k with
  | .inl _ => if common+hi+lo == 0 then some [] else none
  | .inr (.inl ()) =>
    if common+hi+lo != 0 then none else
    (List.range ordinary).flatMapM fun j => do
      let x ← suppliedBit f a edge j
      let y ← suppliedBit f b edge j
      let mid := EndBit.center index edge j
      pure [⟨(u-u%3,u,columnKind),0,mid,.actual x⟩,
            ⟨(u-u%3,v,columnKind),0,mid,.actual y⟩]
  | .inr (.inr kind) => do
    let channel := (u,v,kind)
    let data ← (List.range ordinary).mapM fun j => do
      let x ← suppliedBit f a edge j
      let y ← suppliedBit f b edge j
      pure (Atom.mk channel 0 (.actual x) (.actual y))
    let codes ← ([0,1,2].zip [common,hi,lo]).flatMapM fun (component,width) => do
      let bits ← codeWord f component width
      pure (bits.map fun bit => Atom.mk channel component (.actual bit) (.actual bit))
    pure (data++codes)

def frameAtoms (fs : List LocalFrame) : Option (List Atom) :=
  fs.zipIdx |>.flatMapM fun (f,i) =>
    f.ball.format.edges.zipIdx |>.flatMapM fun (e,j) => edgeAtoms f i j e

def atomCount (atoms : List Atom) (c : C) (component : Nat) : Nat :=
  (atoms.filter fun a => a.channel == c && a.component == component).length

def allEventBundles (A : Advice) (i : Nat) (e : Event Nat) : List (Bundle Nat) :=
  A.channels.flatMap fun c => match e with
  | .inl (z,h,l) => [⟨i,0,c,z c⟩,⟨i,1,c,h c⟩,⟨i,2,c,l c⟩]
  | .inr (.inr z) => [⟨i,0,c,z c⟩]
  | .inr (.inl _) => []

/-- Local fixed and column wires are stored in the same finite source
    payload namespace as cut tile/probe wires. Only the latter are
    extracted by child transport. -/
def allActiveKeys (A : Advice) (v : Control) : List BufferKey :=
  (v.history.zipIdx.flatMap fun (e,i) => allEventBundles A i e).flatMap fun b =>
    [false,true].flatMap fun side => (bundleBits b).map fun ref => ⟨side,b.channel,ref⟩

def readAtom {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (event : Nat)
    (atoms : List Atom) (j : Nat) (side : Bool) : Option (EndBit × Bool) := do
  let a ← atoms[j]?
  let offset := atomCount (atoms.take j) a.channel a.component
  let bit ← sourcePayload P F ⟨side,a.channel,(event,a.component,offset)⟩
  pure (if side then a.target else a.source,bit)

/-- Exact raw payload check for the local substitution prefix of each
    history event, including the three independent component banks.
    The suffix is the separately routed direct-overflow traffic. -/
def atomsCheck {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (event : Nat) (atoms : List Atom) :
    Bool :=
  let ends := (List.range atoms.length).flatMap (fun j => [false,true].map (readAtom P F event atoms j))
  let actuals := ends.filterMap id
  ends.length == actuals.length &&
    actuals.all (fun (ref,bit) => match ref with
      | .actual v => bit == v
      | .center _ _ _ => true) &&
    actuals.all (fun (ref,bit) => match ref with
      | .actual _ => true
      | .center _ _ _ => actuals.all fun (r,b) => r != ref || b == bit)

noncomputable def blockCount (P : Public) (A : Advice) : Nat :=
  Nat.floor (P.α * (A.width : Real)/(P.blockWidth : Real))

/-- All query data come from the pre-transition state of the same traced
    machine. The actual probe list used for a purchase is exactly the
    canonical greedy result, and actual ordered choices generate its
    histogram at the very source row accessed by substitute. -/
noncomputable def queryBinding (P : Public) (c : Case) (I : Input)
    (choices : List Vec) (m : RoutingProcessorSemantics.Machine) : Prop :=
  ∀ q, issuedQuery c.P m = some q →
  ∃ e decision,
    lookupQuery c.P.advice q = some e ∧
    localDecision P.shape c.P.advice P.scan I P.Q P.pointBound P.localRows
      m.memory.control q.parameter q.probe = some decision ∧
    localLookupBinding c.P.advice P.blockWidth (blockCount P c.P.advice)
      P.templates decision e ∧
    (decision.mean > c.P.advice.tolerance/2 →
      ∃ hs ts, I.histograms[m.memory.control.nextHist]? = some hs ∧
        choices[m.memory.control.nextHist]? = some ts ∧
        batchCounts P (blockCount P c.P.advice) decision.batch ts = some hs) ∧
    (q.probe = 0 ∧ decision.mean ≤ c.P.advice.tolerance/2 ∧
      excess c.P.advice q.parameter q.rounded = true →
      ∃ pr stored, greedyProbe P.shape P.scan I c.P.advice q P.joins = some pr ∧
        c.probes[e.purchase]? = some stored ∧
        stored.length = stages P.shape ∧
        (∀ s : Fin (stages P.shape), stored[s.val]? = some (pr s.val)))

/-- Bounded fixed copies of each physical word slot. The copied
    indices are globally unique; the endpoint and installed round do not
    depend on the source history. -/
def expandedSlots (S : Shape) (rounds copies : Nat) (side : Bool) : List WordSlot :=
  ((slotRows S rounds side).flatMap (fun r => List.replicate copies r)).zipIdx |>.map
    (fun (r,j) => {r with index := j})

noncomputable def layoutBinding (P : Public) (c : Case) (I : Input) : Prop :=
  c.addresses = I.addresses ∧
  (P.cases.map Case.addresses).Nodup ∧
  P.keys.Nodup ∧
  (∀ p ∈ c.probes, p.length = stages P.shape) ∧
  finiteBinding P.shape P.scan P.joins (caseProbes c) c.P.advice I ∧
  sourceScheduleBinding P.shape c.P.advice c.P.schedule P.κ P.p₀ P.α P.D₁ P.cap ∧
  0 < P.slotsPerPosition ∧
  c.P.advice.sourceSlots = expandedSlots P.shape P.rounds P.slotsPerPosition false ∧
  c.P.advice.targetSlots = expandedSlots P.shape P.rounds P.slotsPerPosition true ∧
  c.P.advice.M = P.base.M ∧ c.P.advice.c0 = P.base.c0 ∧
  c.P.advice.tolerance = P.base.tolerance ∧ c.P.advice.width = P.base.width

/-- Semantic witness only. No native gates, call banks or acceptance in
    this definition. All resources that bound representations are public. -/
structure Run where
  case : Case
  input : Input
  choiceStrings : List Vec
  coordinates : List Vec
  rows : List SourceRow
  states : List RoutingProcessorSemantics.Machine
  final : RoutingProcessorSemantics.Machine
  output : Output

def getRun {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (fuel : Nat) (addresses : Vec) :
    Option Run := do
  let c ← lookupCase P addresses
  let I ← sourceInput addresses F
  let cs ← sourceChoices F
  let coords ← sourceCoordinates F
  let mi := initial c.P I
  let rs ← collect c.P fuel mi
  let ms ← visited c.P mi rs
  let f ← sourceReplay c.P mi rs
  let out ← f.memory.output
  if f.pc.phase != .halt then none else
    some ⟨c,I,cs,coords,rs,ms,f,out⟩

/-- Actual signed coefficient, excluding the separately recorded scalar
    power of two. It is a concrete product over decoded signed table
    entries, not an arbitrary sign oracle. A zero coefficient is allowed. -/
noncomputable def queryFactor {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (r : Run)
    (m : RoutingProcessorSemantics.Machine) : Option Int := do
  match issuedQuery r.case.P m with
  | none => pure 1
  | some q => do
    let e ← lookupQuery r.case.P.advice q
    let decision ← localDecision P.shape r.case.P.advice P.scan r.input P.Q
      P.pointBound P.localRows m.memory.control q.parameter q.probe
    if decision.mean ≤ r.case.P.advice.tolerance/2 then pure 1 else
    let hs ← r.input.histograms[m.memory.control.nextHist]?
    let terms ← r.choiceStrings[m.memory.control.nextHist]?
    let coords ← r.coordinates[m.memory.control.nextHist]?
    let menu ← r.case.P.advice.menus[e.menu]?
    let h ← histogram r.case.P.advice menu hs
    let fs ← decodeFrames P (blockCount P r.case.P.advice) decision.batch terms coords
    let atoms ← frameAtoms fs
    let A := r.case.P.advice
    if A.channels.map (fun c => atomCount atoms c 0) != h.sent ||
       A.channels.map (fun c => atomCount atoms c 1) != h.high ||
       A.channels.map (fun c => atomCount atoms c 2) != h.low ||
       !(atomsCheck P F m.memory.control.history.length atoms) then none
    else pure (signOf fs)

noncomputable def sourceFactor {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (r : Run) : Option Int :=
  (r.states.mapM (queryFactor P F r)).map List.prod

noncomputable def controlAdmissible (P : Public) (r : Run) : Prop :=
  layoutBinding P r.case r.input ∧
  queryTableBinding r.case.P r.states ∧
  (∀ m ∈ r.states, queryBinding P r.case r.input r.choiceStrings m) ∧
  exactBatchBinding r.case.P r.final.memory.control r.output.children

noncomputable def runAdmissible {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (r : Run) : Prop :=
  controlAdmissible P r ∧
  (sourceFactor P F r).isSome ∧
  let aks := allActiveKeys r.case.P.advice r.final.memory.control
  aks.Nodup ∧
  (∀ k ∈ aks, (sourcePayload P F k).isSome) ∧
  (∀ j : Fin P.keys.length, P.keys[j] ∉ aks → F.payload j = false)

/-- Quantifies over exactly the native queries reached from finite raw
    source fields, not a caller-selected predicate. No circuit output or
    witness is used to select which histories enter the shared geometry. -/
noncomputable def VisitedQuery (P : Public) (steps width slots fuel : Nat)
    (A : Advice) (I : Input) (entry : TestEntry) (s : Rat) (v : Control)
    (ps : List (Nat → List (Pos × Pos))) : Prop :=
  ∃ (F : Fields steps width slots P.keys.length) (addresses : Vec) (r : Run),
    getRun P F fuel addresses = some r ∧
    controlAdmissible P r ∧
    r.case.P.advice = A ∧ r.input = I ∧ ps = caseProbes r.case ∧
    ∃ m ∈ r.states, ∃ q, issuedQuery r.case.P m = some q ∧
      lookupQuery A q = some entry ∧ q.parameter = s ∧ m.memory.control = v

noncomputable def sharedAdmissible (P : Public) (steps width slots fuel : Nat) : Prop :=
  publicCoverage P ∧
  sharedGeometryNative P.shape P.scan P.joins P.base P.α P.Q P.pointBound
    P.blockWidth P.localRows P.templates P.signedTables (VisitedQuery P steps width slots fuel)

/-- A finite descriptor is the actual padded ordered record. Signed
    increments use the exact existing zigzag representation. -/
def decodeSigned (n : Nat) : Int :=
  if n % 2 == 0 then (n/2 : Nat) else -((n/2+1 : Nat) : Int)

def decodeDescriptor {D width : Nat} (raw : Fin (3*D+4) → BitVec width) : Descriptor :=
  let ws := (List.ofFn raw).map BitVec.toNat
  ⟨(ws.take D).map decodeSigned,(ws.drop D).take D,(ws.drop (2*D)).take D,
    valueAt ws (3*D),valueAt ws (3*D+1),valueAt ws (3*D+2),valueAt ws (3*D+3)⟩

def sourceDescriptor {D width : Nat} (r : Run) (raw : Fin (3*D+4) → BitVec width) : Prop :=
  descriptorBinding D r.case.P r.final.memory.control r.output.children
    (decodeDescriptor raw)

def aggregate {m : Nat} (D : Nat) (ds : Fin m → Descriptor) : Descriptor :=
  let ls := List.ofFn ds
  ⟨(List.range D).map fun j => (ls.map (fun d => d.exponentIncrements[j]?.getD 0)).sum,
    (List.range D).map fun j => (ls.map (fun d => valueAt d.highWidths j)).sum,
    (List.range D).map fun j => (ls.map (fun d => valueAt d.lowWidths j)).sum,
    (ls.map Descriptor.totalWeightedLength).sum,
    (ls.map Descriptor.crossLength).sum,
    (ls.map Descriptor.tileProbeLength).sum,
    (ls.map Descriptor.enabledChildren).sum⟩

structure DescriptorLimits where
  widthLimit : Nat
  exponentLimit : Nat
  baseline : Nat
  U : Nat
  childVolume : Nat

/-- Global record selection, over the sum of all r prescribed cell
    records (paper.tex 8494–8524). Neither the signed exponent nor the
    crossing lower bound is a condition on a parent or an isolated cell. -/
def descriptorRetained (D : Nat) (limits : DescriptorLimits) (d : Descriptor) : Prop :=
  d.exponentIncrements.length = D ∧ d.highWidths.length = D ∧ d.lowWidths.length = D ∧
  d.highWidths.all (· ≤ limits.widthLimit) ∧
  d.lowWidths.all (· ≤ limits.widthLimit) ∧
  (d.exponentIncrements.sum).natAbs ≤ limits.exponentLimit ∧
  limits.baseline ≤ d.crossLength + limits.U ∧
  d.totalWeightedLength ≤ limits.baseline+11*limits.U ∧
  d.tileProbeLength ≤ 12*limits.U ∧
  d.enabledChildren*limits.childVolume ≤ 100*limits.U

/-- Bit-level counterpart of the count processor. Outstanding pairs
    and spare reserve pairs retain their two independent endpoint bits.
    These lists are calculated from exterior pins and earlier supplied
    coordinates; consumed target coordinates cannot be freely guessed. -/
abbrev PairBits := Bool × Bool
abbrev PairQueues := List (List PairBits)
structure BitFlow where
  demand : PairQueues
  reserve : PairQueues
  held : PairQueues
  factor : Int

def queueLengths (qs : PairQueues) : Vec := qs.map List.length
def emptyQueues (n : Nat) : PairQueues := List.replicate n []
def joinQueues (as bs : PairQueues) : PairQueues := (as.zip bs).map (fun (a,b) => a++b)
def takeQueues (as : PairQueues) (counts : Vec) : PairQueues :=
  (as.zip counts).map (fun (a,n) => a.take n)
def dropQueues (as : PairQueues) (counts : Vec) : PairQueues :=
  (as.zip counts).map (fun (a,n) => a.drop n)

def pairSlice (data : PairQueues) (offset count : Vec) : PairQueues :=
  takeQueues (dropQueues data offset) count

def initialData {m g w N : Nat} (x : CellPin m g w N → Bool)
    (p : Fin m) (A : Advice) (I : Input) : Option PairQueues :=
  (List.range A.caps.length).mapM fun j => do
    let signed ← A.signed[j]?
    if signed then pure [] else
      let left ← I.addresses[j]?
      if h : left < 2^g then
        if k : j < 2^g then
          pure ((List.ofFn fun b : Fin w =>
            (x (.inl (p,.inl (⟨left,h⟩,b))),
             x (.inl (p,.inr (.inl (⟨j,k⟩,b)))))))
        else none
      else none

def initialReservePairs {m g w N : Nat} (x : CellPin m g w N → Bool)
    (p : Fin m) (A : Advice) : Option PairQueues :=
  (A.initialReserve.zipIdx).mapM fun (count,col) => do
    let start := (A.initialReserve.take col).sum
    (List.range count).mapM fun j =>
      if h : start+j < N then
        some (x (.inr ((p,⟨start+j,h⟩),false)),x (.inr ((p,⟨start+j,h⟩),true)))
      else none

def sameTargets (f : LocalFrame) (edge width : Nat) (qs : List PairBits)
    (left right : Nat) : Bool :=
  qs.length == width && ((qs.zipIdx).all fun ((a,b),j) =>
    targetBit f left edge j == some a && targetBit f right edge j == some b)

def updateQueue (qs : PairQueues) (idx : Nat) (v : List PairBits) : Option PairQueues :=
  if idx < qs.length then some (qs.set idx v) else none

def consumeFrame (P : Public) (d r returned : PairQueues) (f : LocalFrame) :
    Option (PairQueues × PairQueues × PairQueues) := do
  let template ← localTemplateRead P.templates f.ball f.menu
  (f.ball.format.edges.zipIdx).foldlM (fun (ds,rs,ret) (e,j) => do
    let (a,b,k) := e
    let supply ← f.charge.ordinary[j]?
    let consume := template.selected.contains j
    match k with
    | .inl _ => do
      let i ← f.ball.demands[j]?
      let old ← ds[i]?
      let retOld ← ret[i]?
      let new ← (List.range supply).mapM fun bit => do
        let x ← suppliedBit f a j bit
        let y ← suppliedBit f b j bit
        pure (x,y)
      let retNew ← updateQueue ret i (retOld++new)
      if consume then
        if sameTargets f j P.blockWidth (old.take P.blockWidth) a b then
          let ds' ← updateQueue ds i (old.drop P.blockWidth)
          pure (ds',rs,retNew)
        else none
      else pure (ds,rs,retNew)
    | .inr (.inl ()) =>
      if consume then do
        let pt ← f.ball.points[a]?
        let i := pt/3
        let old ← rs[i]?
        if sameTargets f j P.blockWidth (old.take P.blockWidth) a b then
          let rs' ← updateQueue rs i (old.drop P.blockWidth)
          pure (ds,rs',ret)
        else none
      else pure (ds,rs,ret)
    | .inr (.inr _) => if consume then none else pure (ds,rs,ret))
    (d,r,returned)

def consumeFrames (P : Public) (flow : BitFlow) (fs : List LocalFrame) :
    Option (PairQueues × PairQueues) := do
  let (ds,rs,ret) ← fs.foldlM (fun (d,r,t) f => consumeFrame P d r t f)
    (flow.demand,flow.reserve,emptyQueues flow.demand.length)
  pure (joinQueues ds ret,rs)

/-- Route every remaining endpoint pair along its exact ordered core
    path. Splice names are fresh after the local frames. At intermediate
    vertices equality is local, even when a tile call is physically cut. -/
def directAtoms (paths : List (List C)) (offset : Nat) (pairs : PairQueues) :
    Option (List Atom) := do
  if paths.length != pairs.length then none else
    (paths.zip pairs).zipIdx |>.flatMapM fun ((path,qs),i) =>
      qs.zipIdx |>.flatMapM fun ((a,b),j) =>
        if path.isEmpty then none else
        some (path.zipIdx |>.map fun (c,k) =>
          ⟨c,0,if k == 0 then .actual a else .center (offset+i) j k,
            if k+1 == path.length then .actual b else .center (offset+i) j (k+1)⟩)

def fixedFactor {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (event : Nat)
    (atoms : List Atom) : Option Int :=
  (List.range atoms.length).foldlM (fun acc j => do
    let a ← atoms[j]?
    if a.channel.2.2 == fixedKind || a.channel.2.2 == columnKind then
      let (_,s) ← readAtom P F event atoms j false
      let (_,t) ← readAtom P F event atoms j true
      pure (if s == t then acc else 0)
    else pure acc) 1

/-- Check the exact complete event against the native count trace. -/
def eventCheck {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (A : Advice)
    (old next : Control) (atoms : List Atom) : Option Int := do
  let i := old.history.length
  if next.history.length == i then
    if atoms.isEmpty then some 1 else none
  else if next.history.length != i+1 then none else
    let e ← next.history[i]?
    let load := fun (component : Nat) (c : C) => match e with
      | .inl (z,h,l) => if component == 0 then z c else if component == 1 then h c else l c
      | .inr (.inr z) => if component == 0 then z c else 0
      | .inr (.inl _) => 0
    if !(A.channels.all fun c =>
        [0,1,2].all fun k => atomCount atoms c k == load k c) ||
        !(atoms.all fun a => A.channels.contains a.channel) ||
        !(atomsCheck P F i atoms) then none
    else fixedFactor P F i atoms

/-- Reuse the exact selected native batch, choice field, and coordinate
    field at this state's substitution index. -/
noncomputable def framesAt (P : Public) (r : Run)
    (m : RoutingProcessorSemantics.Machine) : Option (List LocalFrame) := do
  let q ← issuedQuery r.case.P m
  let d ← localDecision P.shape r.case.P.advice P.scan r.input P.Q P.pointBound
    P.localRows m.memory.control q.parameter q.probe
  let j := m.memory.control.nextHist
  let choices ← r.choiceStrings[j]?
  let coords ← r.coordinates[j]?
  decodeFrames P (blockCount P r.case.P.advice) d.batch choices coords

noncomputable def flowStep {steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (r : Run)
    (data : PairQueues) (paths : List (List C)) (flow : BitFlow)
    (m : RoutingProcessorSemantics.Machine) : Option BitFlow := do
  let next ← RoutingProcessorSemantics.step r.case.P m
  let A := r.case.P.advice
  let v := m.memory.control
  let z := next.memory.control
  if queueLengths flow.demand != v.z || queueLengths flow.reserve != v.reserve then none else
    let (pre,reserve,held,fs) ←
      if z.nextHist == v.nextHist+1 then do
        let frames ← framesAt P r m
        let (ds,rs) ← consumeFrames P flow frames
        pure (ds,rs,flow.held,frames)
      else if m.pc.phase == .outer && next.pc.phase == .inner then
        pure (takeQueues flow.demand z.z,flow.reserve,dropQueues flow.demand z.z,[])
      else if m.pc.phase == .inner && next.pc.phase == .outer then
        pure (joinQueues flow.demand flow.held,flow.reserve,emptyQueues v.z.length,[])
      else if m.pc.phase == .inner && next.pc.innerMesh == m.pc.innerMesh+1 then
        let count := minus (cumulative A m.memory.held next.pc.innerMesh)
          (cumulative A m.memory.held m.pc.innerMesh)
        pure (joinQueues flow.demand (takeQueues flow.held count),flow.reserve,
          dropQueues flow.held count,[])
      else if m.pc.phase == .outer && next.pc.phase == .pack then
        pure (joinQueues flow.demand (dropQueues data (inserted A m.pc.outerMesh)),
          flow.reserve,flow.held,[])
      else if m.pc.phase == .outer && next.pc.outerMesh == m.pc.outerMesh+1 then
        pure (joinQueues flow.demand
          (pairSlice data (inserted A m.pc.outerMesh)
            (minus (inserted A next.pc.outerMesh) (inserted A m.pc.outerMesh))),
          flow.reserve,flow.held,[])
      else pure (flow.demand,flow.reserve,flow.held,[])
    let demand := takeQueues pre z.z
    let overflow := dropQueues pre z.z
    let localAtoms ← frameAtoms fs
    let extra ← directAtoms paths fs.length overflow
    let weight ← eventCheck P F A v z (localAtoms++extra)
    if queueLengths demand != z.z || queueLengths reserve != z.reserve then none else
      pure ⟨demand,reserve,held,flow.factor*signOf fs*weight⟩

/-- The complete mathematical source coefficient uses real exterior
    data and reserve pins plus the same raw fields as the source trace.
    Both target and supply coordinates of every local signed table,
    and every direct-path splice, are grounded in these bit queues. -/
noncomputable def exteriorFactor {m g w N steps width slots : Nat} (P : Public)
    (F : Fields steps width slots P.keys.length) (x : CellPin m g w N → Bool)
    (p : Fin m) (r : Run) : Option Int := do
  let A := r.case.P.advice
  let data ← initialData x p A r.input
  let reserve ← initialReservePairs x p A
  if A.width != w || A.initialReserve.sum != N then none else
  let ts ← RoutingGeometryDomain.tiles P.shape P.scan r.input
  let paths ← orderedPaths P.shape ts r.input.addresses
  let paths := paths.map (List.map (channelCode (points P.shape)))
  let f ← r.states.foldlM (flowStep P F r data paths)
    ⟨emptyQueues A.caps.length,reserve,emptyQueues A.caps.length,1⟩
  if !(f.demand.all List.isEmpty) || !(f.held.all List.isEmpty) then none else
  pure (if f.reserve.all (fun qs => qs.all fun (a,b) => a == b) then f.factor else 0)

structure TraceShape where
  word : Nat
  tw : Nat
  extent : Nat
  initCount : Nat
  cap : Nat
  slots : Nat
  compoundInit : Nat
  compoundRow : Nat

abbrev primitiveRows (T : TraceShape) :=
  (Fin T.initCount → Access T.word T.tw) × (Fin T.cap → Row T.word T.tw T.slots)

def compound (T : TraceShape) (r : Run) :=
  compoundTrace T.word T.compoundInit T.compoundRow T.cap r.input r.rows

def primitive (T : TraceShape) (r : Run) : Option (primitiveRows T) :=
  PrimitiveRoutingTrace.trace T.word T.tw T.extent T.initCount T.cap T.slots
    r.case.P r.input r.rows

def exactRecords (T : TraceShape) (r : Run) : Option (List (Access T.word T.tw)) :=
  (primitive T r).map recordDomain

/-- Pure source record-domain membership and exact chronological image.
    The stable sort reference output is derived, not existential data. -/
def recordSource (T : TraceShape) (r : Run) : Prop :=
  (compound T r).isSome ∧ ∃ t, primitive T r = some t ∧
    let xs := recordDomain t
    chronologicalCheck T.initCount xs = true ∧
    scan none ((stableOrder key (xs.filter live)).map Prod.fst) = true

variable {m g w N first delayed g₁ w₁ g₂ w₂ : Nat}

/-- A potential implementation layout, defined before source input.
    This is NOT an existence premise for the native compiler. -/
structure Physical (B : Block m g w N (m*first) (m*delayed) g₁ w₁ g₂ w₂)
    (T : TraceShape) where
  buffers : Fin m → BufferLayout B
  chronological : Fin m → TraceLayout B T.initCount T.cap (2+3*T.word+T.tw)
    (4+T.word+2*(8*T.word)+T.slots*(2+3*T.word+T.tw))
  compoundRows : Fin m → TraceLayout B 1 T.cap (T.word*T.compoundInit)
    (T.word*T.compoundRow)
  passes : List PassLayout
  radixBits : Nat
  packSize : Nat
  enlarged : Nat
  liftFuel : Nat

def fixedPhysical {B : Block m g w N (m*first) (m*delayed) g₁ w₁ g₂ w₂}
    {T : TraceShape} (L : Physical B T) : Prop :=
  distinctParentBuffers L.buffers ∧
  (∀ i j tx ty, (i : Fin m) ≠ j →
    (L.chronological i).index tx ≠ (L.chronological j).index ty) ∧
  (∀ i j tx ty, (i : Fin m) ≠ j →
    (L.compoundRows i).index tx ≠ (L.compoundRows j).index ty) ∧
  (∀ i j tx ty, (L.chronological i).index tx ≠ (L.compoundRows j).index ty) ∧
  (∀ i j tx k p, (k,p) ∈ (L.buffers j).cells →
    writableStorage B p ≠ some (.inr ((L.chronological i).index tx))) ∧
  (∀ i j tx k p, (k,p) ∈ (L.buffers j).cells →
    writableStorage B p ≠ some (.inr ((L.compoundRows i).index tx)))

/-- Actual source declaration for all parents of one cell.
    Parent records are checked internal mathematical metadata, not public
    setting bits. Only the aggregate cell record is prescribed by the
    descriptor, as in paper.tex 8494–8523; parent histories, including
    cancelling signed increments, remain free subject to this sum. -/
structure CellFields (P : Public) (m steps width slots descriptorWidth : Nat) where
  raw : Fin m → Fields steps width slots P.keys.length
  records : Fin m → Descriptor
  prescribed : Fin (3*P.D₁+4) → BitVec descriptorWidth

/-- This check imposes exactly the prescribed aggregate, with no
    per-parent width or retention test on the internal metadata. -/
def cellRecordMatches {m D width : Nat} (records : Fin m → Descriptor)
    (prescribed : Fin (3*D+4) → BitVec width) : Prop :=
  aggregate D records = decodeDescriptor prescribed

/-- Apply retention once to the sum over all r cells, independently
    of which parent allocations realize their prescribed records. -/
def retainedDescriptor {r D width : Nat} (limits : DescriptorLimits)
    (prescribed : Fin r → Fin (3*D+4) → BitVec width) : Prop :=
  descriptorRetained D limits (aggregate D (fun i => decodeDescriptor (prescribed i)))

noncomputable def cellSource {steps width slots descriptorWidth : Nat}
    (P : Public) (T : TraceShape)
    (x : CellPin m g w N → Bool) (F : CellFields P m steps width slots descriptorWidth)
    (runs : Fin m → Run) : Prop :=
  P.shape.g = g ∧ steps = P.D₁ ∧
  (∀ i, getRun P (F.raw i) T.cap (parentAddresses x i) = some (runs i) ∧
    runAdmissible P (F.raw i) (runs i) ∧
    (exteriorFactor P (F.raw i) x i (runs i)).isSome ∧ recordSource T (runs i) ∧
    descriptorBinding P.D₁ (runs i).case.P (runs i).final.memory.control
      (runs i).output.children (F.records i)) ∧
  cellRecordMatches F.records F.prescribed

/-- The fixed prescribed descriptor selects the source cells globally;
    after that selection the local sources are independent. This does not
    assert that a matching source history exists for every prescribed
    record, nor that a physical Block realizes the source relation. -/
noncomputable def retainedCellsSource {r steps width slots descriptorWidth : Nat}
    (P : Public) (T : TraceShape) (limits : DescriptorLimits)
    (xs : Fin r → CellPin m g w N → Bool)
    (Fs : Fin r → CellFields P m steps width slots descriptorWidth)
    (runs : Fin r → Fin m → Run) : Prop :=
  retainedDescriptor limits (fun i => (Fs i).prescribed) ∧
  ∀ i, cellSource P T (xs i) (Fs i) (runs i)

/-- Actual source signed coefficient for this cell, prior to the
    native circuit realization. The dyadic scale is computed from the
    actual parent records, hence matches the prescribed cell descriptor
    on cellSource; no multinomial factor. -/
noncomputable def cellCoefficient {steps width slots descriptorWidth : Nat}
    (P : Public) (x : CellPin m g w N → Bool)
    (F : CellFields P m steps width slots descriptorWidth) (runs : Fin m → Run) :
    Option (Int × Int) := do
  let signs ← (List.ofFn (fun i => exteriorFactor P (F.raw i) x i (runs i))).mapM id
  let d := aggregate P.D₁ F.records
  pure (d.exponentIncrements.sum,signs.prod)

/-- Every raw count, histogram and ordered-choice word has its own
    actual bit index. Only the prescribed aggregate cell descriptor
    fields are fixed public configuration bits. -/
abbrev FieldBit (steps width slots : Nat) :=
  Fin width ⊕ (Fin 3 × Fin steps × Fin (slots+1) × Fin width)

def fieldValue {steps width slots keyCount : Nat} (F : Fields steps width slots keyCount) :
    FieldBit steps width slots → Bool
  | .inl j => F.count.getLsbD j.val
  | .inr (choice,i,row,j) =>
    (if choice.val == 0 then F.histRows i row else
      if choice.val == 1 then F.choiceRows i row else F.coordinateRows i row).getLsbD j.val

structure FieldLayout (B : Block m g w N (m*first) (m*delayed) g₁ w₁ g₂ w₂)
    (D steps width slots descriptorWidth : Nat) where
  bits : (Fin m × FieldBit steps width slots) ↪ Storage B
  sockets : Fin m × FieldBit steps width slots → Port B
  attached : ∀ t, writableStorage B (sockets t) = some (bits t)
  descriptor : (Fin (3*D+4) × Fin descriptorWidth) ↪ Fin B.2.2.2.1

def fieldsOnBlock {steps width slots descriptorWidth : Nat} (P : Public)
    {B : Block m g w N (m*first) (m*delayed) g₁ w₁ g₂ w₂}
    (L : FieldLayout B P.D₁ steps width slots descriptorWidth)
    (F : CellFields P m steps width slots descriptorWidth)
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (u : BitsOf B.2.2.1) : Prop :=
  (∀ i t, storageValue B x u (L.bits (i,t)) = fieldValue (F.raw i) t) ∧
  ∀ k j, setting (L.descriptor (k,j)) = (F.prescribed k).getLsbD j.val

/-- Contents of independently guessed fields are not allowed to share
    any raw payload or trace storage. The fixed descriptor configuration
    is separate by its type. -/
def fieldsDisjoint {T : TraceShape} {D steps width slots descriptorWidth : Nat}
    {B : Block m g w N (m*first) (m*delayed) g₁ w₁ g₂ w₂}
    (L : Physical B T) (F : FieldLayout B D steps width slots descriptorWidth) : Prop :=
  (∀ i t, storageParent i.val (F.bits (i,t))) ∧
  (∀ i t, ∀ j k p, (k,p) ∈ (L.buffers j).cells →
    writableStorage B p ≠ some (F.bits (i,t))) ∧
  (∀ i t j k, F.bits (i,t) ≠ .inr ((L.chronological j).index k)) ∧
  (∀ i t j k, F.bits (i,t) ≠ .inr ((L.compoundRows j).index k))

/-- Each raw payload bit, including local fixed and column traffic,
    is actual writable storage of the common native Block. The tile and
    probe buffer layouts use precisely these same resources, not a
    second Boolean assignment that happens to agree. -/
structure PayloadLayout (B : Block m g w N (m*first) (m*delayed) g₁ w₁ g₂ w₂)
    (keyCount : Nat) where
  bits : (Fin m × Fin keyCount) ↪ Storage B
  sockets : Fin m × Fin keyCount → Port B
  attached : ∀ t, writableStorage B (sockets t) = some (bits t)

def payloadOnBlock {steps width slots descriptorWidth : Nat} (P : Public)
    {B : Block m g w N (m*first) (m*delayed) g₁ w₁ g₂ w₂}
    {T : TraceShape} (L : Physical B T)
    (raw : FieldLayout B P.D₁ steps width slots descriptorWidth)
    (payload : PayloadLayout B P.keys.length)
    (F : CellFields P m steps width slots descriptorWidth)
    (x : CellPin m g w N → Bool) (u : BitsOf B.2.2.1) : Prop :=
  (∀ i j, storageParent i.val (payload.bits (i,j)) ∧
    storageValue B x u (payload.bits (i,j)) = (F.raw i).payload j) ∧
  (∀ i k p, (k,p) ∈ (L.buffers i).cells →
    ∃ j : Fin P.keys.length, P.keys[j] = k ∧
      writableStorage B p = some (payload.bits (i,j))) ∧
  (∀ i j, ∀ l t, payload.bits (i,j) ≠ raw.bits (l,t)) ∧
  (∀ i j, ∀ l t, payload.bits (i,j) ≠ .inr ((L.chronological l).index t)) ∧
  (∀ i j, ∀ l t, payload.bits (i,j) ≠ .inr ((L.compoundRows l).index t))

/-- The physical relation uses exactly the same raw source payload and the
    same exact records, genuine source/destination buffer resources, and
    exact child output sockets. There is no independent payload function
    and no free replacement record list. This is a target of native
    realization, not source admissibility or the theorem of existence. -/
def physicalSource {steps width slots descriptorWidth : Nat}
    (P : Public) (T : TraceShape)
    (B : Block m g w N (m*first) (m*delayed) g₁ w₁ g₂ w₂) (L : Physical B T)
    (rawLayout : FieldLayout B P.D₁ steps width slots descriptorWidth)
    (payloadLayout : PayloadLayout B P.keys.length)
    (x : CellPin m g w N → Bool) (F : CellFields P m steps width slots descriptorWidth)
    (setting : BitsOf B.2.2.2.1) (u : BitsOf B.2.2.1)
    (runs : Fin m → Run) : Prop :=
  fixedPhysical L ∧ fieldsDisjoint L rawLayout ∧
  fieldsOnBlock P rawLayout F x setting u ∧
  cellRecordMatches F.records F.prescribed ∧
  payloadOnBlock P L rawLayout payloadLayout F x u ∧
  allParentFirstBinding B L.buffers x setting u (fun i => (runs i).case.P)
    (fun i => (runs i).final.memory.control) (fun i => (runs i).output.children) ∧
  ∀ i,
    let r := runs i
    let d := F.records i
    let keys := activeKeys r.case.P.advice r.final.memory.control
    (∀ k ∈ keys, readBuffer (L.buffers i) x setting u k = sourcePayload P (F.raw i) k) ∧
    compound T r = some (readTrace (L.compoundRows i) u) ∧
    checkedParentChain B delayed rfl i (L.chronological i) x setting u
      r.case.P r.input T.extent r.rows L.radixBits L.packSize L.enlarged L.liftFuel L.passes ∧
    exactRecords T r = some (tiles (L.chronological i) u) ∧
    countParent B first rfl i x setting u = d.enabledChildren

def tinySignedTable : NativeSignedTable :=
  ⟨⟨2,[(0,1,.inr (.inr tileKind))]⟩,0,0,0,[(0,0),(0,1)],[(0,0)],
    [1,0,0,-1,1,1,-1,0]⟩
#guard signedEntryRead tinySignedTable 1 1 == some (-1)
#guard (signedEntryRead tinySignedTable 4 0).isNone
#guard coordinateBit [(4,0),(1,0),(4,1)] 4 4 0 == some true
#guard coordinateBit [(4,0),(1,0),(4,1)] 4 4 1 == some false
#guard (coordinateBit [(4,0),(1,0),(4,1)] 4 0 0).isNone
#guard (directAtoms [[(0,1,tileKind),(1,2,fixedKind)]] 5 [[(true,false)]]).any
  (fun xs => xs.length == 2 &&
    (xs[0]?.any fun a => a.source == .actual true && a.target == .center 5 0 1) &&
    (xs[1]?.any fun a => a.source == .center 5 0 1 && a.target == .actual false))
#guard decodeRow (slots:=2) (width:=3) (fun i => ([1,3,0] : List (BitVec 3))[i.val]!) ==
  some [3]
#guard (decodeRow (slots:=2) (width:=3) (fun i => ([1,3,1] : List (BitVec 3))[i.val]!)).isNone
#guard choiceCounts 3 [2,0,2,1] == some [1,1,2]
#guard (choiceCounts 3 [3]).isNone
#guard decodeSigned 5 == -3
#guard decodeSigned 6 == 3
#guard (ordinaryRows.bind (fun rs => visited ordinaryP (initial ordinaryP ordinaryInput) rs)).any
  (fun ms => ms.length == 6)
-- Reviewer counterexamples at the descriptor level (not claims of
-- realizability in the underlying source geometry).
def regressionLimitsA : DescriptorLimits := ⟨10,10,20,4,1⟩
def regressionCellsA (i : Fin 2) : Fin 7 → BitVec 6 :=
  fun k => if i.val == 0 then ([22,0,0,0,0,0,0] : List (BitVec 6))[k.val]!
    else ([21,0,0,20,20,0,0] : List (BitVec 6))[k.val]!
example : retainedDescriptor (D:=1) regressionLimitsA regressionCellsA := by unfold retainedDescriptor descriptorRetained; decide
example : ¬ descriptorRetained 1 regressionLimitsA
    (decodeDescriptor (D:=1) (regressionCellsA 0)) := by unfold descriptorRetained; decide

def regressionLimitsB : DescriptorLimits := ⟨0,5,10,1,1⟩
def regressionCellsB (i : Fin 2) : Fin 7 → BitVec 5 :=
  fun k => if i.val == 0 then ([12,0,0,5,4,0,0] : List (BitVec 5))[k.val]!
    else ([11,0,0,6,6,0,0] : List (BitVec 5))[k.val]!
example : retainedDescriptor (D:=1) regressionLimitsB regressionCellsB := by unfold retainedDescriptor descriptorRetained; decide
example : ¬ descriptorRetained 1 regressionLimitsB
    (decodeDescriptor (D:=1) (regressionCellsB 0)) := by unfold descriptorRetained; decide
example : ¬ descriptorRetained 1 regressionLimitsB
    (decodeDescriptor (D:=1) (regressionCellsB 1)) := by unfold descriptorRetained; decide

-- One prescribed cell record, two distinct allocations of signed
-- increments and costs amongst parents. Both meet the very same exact
-- aggregate match, without freezing per-parent metadata to setting bits.
def regressionPrescribed : Fin 7 → BitVec 5 :=
  fun k => ([0,0,0,11,10,0,0] : List (BitVec 5))[k.val]!
def regressionParentsA (i : Fin 2) : Descriptor :=
  if i.val == 0 then ⟨[6],[0],[0],5,4,0,0⟩
  else ⟨[-6],[0],[0],6,6,0,0⟩
def regressionParentsB (i : Fin 2) : Descriptor :=
  if i.val == 0 then ⟨[0],[0],[0],1,1,0,0⟩
  else ⟨[0],[0],[0],10,9,0,0⟩
example : cellRecordMatches (D:=1) regressionParentsA regressionPrescribed := rfl
example : cellRecordMatches (D:=1) regressionParentsB regressionPrescribed := rfl
example : ¬ cellRecordMatches (D:=1) regressionParentsA (regressionCellsB 0) := by
  intro h
  have hcost := congrArg Descriptor.totalWeightedLength h
  change 11 = 5 at hcost
  contradiction
example : (regressionParentsA 0).exponentIncrements ≠
    (regressionParentsB 0).exponentIncrements := by decide

#print axioms cellRecordMatches
#print axioms retainedDescriptor
#print axioms retainedCellsSource
#print axioms cellCoefficient
#print axioms publicCoverage
#print axioms exteriorFactor
#print axioms flowStep
#print axioms initialData
#print axioms payloadOnBlock
#print axioms fieldsOnBlock
#print axioms fieldsDisjoint
#print axioms expandedSlots
#print axioms sharedAdmissible
#print axioms cellSource
#print axioms physicalSource
#print axioms exactRecords
#print axioms signedEntryRead
#print axioms frameAtoms
#print axioms sourceFactor
#print axioms sourcePayload
#print axioms batchCounts
#print axioms getRun
end EnePaper.RetainedCellSourceDomain
