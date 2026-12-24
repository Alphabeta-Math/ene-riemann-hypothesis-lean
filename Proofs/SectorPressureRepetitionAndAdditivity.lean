import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.WellFounded
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

set_option maxHeartbeats 2000000

/- Original paper §6.1 (paper.tex 1771–1844), exact positive-length block repetition,
finite-sector rate supremum and separate-leg additivity. This implements the author's explicit
local block-total projections by actual finite coordinate embeddings, regrouping at coincident
placements, constant coefficient one padding, and EReal limsup/liminf estimates (including
infinite pressure). Source-inspired strategy: actual inspected cited OAI §7.1 pp.45–46,
preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf,
git rev 25d68c071b4859f800ddbe07a3d51f37830104d2 blob 6d405a2fb3399f6a47c2b7ce703a712a78b405cd;
actual inspected Price/Defs.lean blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc,
FlexPrice.val_tmul and mono_kernel inspire pure-map/repetition layout; license Apache-2.0,
lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. No OpenAI
proof imported or assumed. All code is locally checked using pinned Mathlib only.
No original-paper defect found in this proof. -/

open scoped BigOperators
open Classical

namespace Sect

noncomputable section

universe u

variable {K : Type u} [Field K]

variable {Marker : Type} [Fintype Marker]

noncomputable abbrev Point := _root_.Real × _root_.Real

noncomputable abbrev Tensor (J : Type) (C : Type _) := Σ dim : J → _root_.Nat, ((j : J) → _root_.Fin (dim j)) → C

noncomputable abbrev nonzero (J : Type) (T : Tensor J K) : Prop := ∃ i, T.2 i ≠ 0

noncomputable abbrev unit (J : Type) : Tensor J K := ⟨fun _ => 1, fun _ => 1⟩

noncomputable abbrev product (J : Type) (T U : Tensor J K) : Tensor J K :=
  ⟨fun j => T.1 j * U.1 j, fun i =>
    T.2 (fun j => (_root_.finProdFinEquiv.symm (i j)).1) *
    U.2 (fun j => (_root_.finProdFinEquiv.symm (i j)).2)⟩

noncomputable abbrev separateProduct (J L : Type) (C : Type _) [_root_.Mul C]
    (T : Tensor J C) (U : Tensor L C) : Tensor (_root_.Sum J L) C :=
  ⟨_root_.Sum.elim T.1 U.1, fun i =>
    T.2 (fun j => i (_root_.Sum.inl j)) * U.2 (fun l => i (_root_.Sum.inr l))⟩

noncomputable abbrev regroup (J L : Type) [_root_.Fintype J] (f : J → L) (T : Tensor J K) : Tensor L K :=
  let Block (l : L) := (j : {j : J // f j = l}) → _root_.Fin (T.1 j.val)
  letI (l : L) : _root_.Fintype (Block l) := _root_.Fintype.ofFinite _
  let decode (l : L) := (_root_.Fintype.equivFin (Block l)).symm
  ⟨fun l => _root_.Fintype.card (Block l),
    fun i => T.2 (fun j => decode (f j) (i (f j)) ⟨j, rfl⟩)⟩

noncomputable abbrev directSum (J : Type) [_root_.Fintype J] (T U : Tensor J K) : Tensor J K :=
  ⟨fun j => T.1 j + U.1 j, fun i =>
    if h : ∀ j, (i j).val < T.1 j then
      T.2 (fun j => _root_.Fin.castLT (i j) (h j))
    else if h : ∀ j, T.1 j ≤ (i j).val then
      U.2 (fun j => _root_.Fin.subNat (T.1 j)
        (_root_.Fin.cast (_root_.Nat.add_comm _ _) (i j)) (h j))
    else 0⟩

noncomputable abbrev scaleCoeff (J : Type) (c : K) (T : Tensor J K) : Tensor J K := ⟨T.1, fun i => c * T.2 i⟩

noncomputable abbrev scalePlace (J : Type) (a : _root_.Real) (x : J → Point) : J → Point :=
  fun j => (a * (x j).1, a * (x j).2)

noncomputable abbrev width (J : Type) [_root_.Fintype J] (x : J → Point) : _root_.Real :=
  if h : (_root_.Finset.univ : _root_.Finset J).Nonempty then
    (1 / 2) * _root_.intervalIntegral
      (fun θ => _root_.Finset.sup' (_root_.Finset.univ : _root_.Finset J) h
        (fun j => (x j).1 * _root_.Real.cos θ + (x j).2 * _root_.Real.sin θ))
      0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
  else 0

noncomputable abbrev LocalMaps (J : Type) (T U : Tensor J K) :=
  (j : J) → _root_.Matrix (_root_.Fin (U.1 j)) (_root_.Fin (T.1 j)) K

noncomputable abbrev takesTo (J : Type) [_root_.Fintype J] (T U : Tensor J K) (L : LocalMaps (K := K) J T U) : Prop :=
  letI : _root_.DecidableEq J := _root_.Classical.decEq J
  ∀ y, U.2 y = _root_.Finset.sum _root_.Finset.univ (fun x =>
    T.2 x * _root_.Finset.prod _root_.Finset.univ (fun j => L j (y j) (x j)))

noncomputable abbrev integralMaps (J : Type) (v : _root_.AbsoluteValue K _root_.Real)
    (T U : Tensor J K) (L : LocalMaps (K := K) J T U) : Prop :=
  ∀ j y x, v (L j y x) ≤ 1

noncomputable abbrev MarkExp := _root_.Finsupp Marker _root_.Nat

noncomputable abbrev Series := _root_.MvPowerSeries Marker K

noncomputable abbrev Input (J D : Type) :=
  Σ dim : J → _root_.Nat, ((j : J) → _root_.Fin (dim j)) → (D → _root_.Nat) → Series (K := K) (Marker := Marker)

noncomputable abbrev pre (J D : Type) [_root_.Fintype D] (loc : D → J) (B : Input (K := K) (Marker := Marker) J D)
    (N : _root_.Nat) (tot : D → _root_.Nat) : Tensor J (Series (K := K) (Marker := Marker)) :=
  let Index (j : J) :=
    (_root_.Fin N → _root_.Fin (B.1 j)) ×
      ((d : {d : D // loc d = j}) →
        {v : _root_.Fin N → _root_.Fin (tot d.val + 1) //
          _root_.Finset.sum _root_.Finset.univ (fun h => (v h).val) = tot d.val})
  letI (j : J) : _root_.Fintype (Index j) := _root_.Fintype.ofFinite _
  let decode (j : J) := (_root_.Fintype.equivFin (Index j)).symm
  ⟨fun j => _root_.Fintype.card (Index j), fun i =>
    _root_.Finset.prod _root_.Finset.univ (fun h : _root_.Fin N =>
      B.2 (fun j => (decode j (i j)).1 h)
        (fun d => (((decode (loc d) (i (loc d))).2 ⟨d, rfl⟩).val h).val))⟩

noncomputable abbrev extract (J : Type) (A : Tensor J (Series (K := K) (Marker := Marker))) (k : MarkExp (Marker := Marker)) : Tensor J K :=
  ⟨A.1, fun i => _root_.MvPowerSeries.coeff k (A.2 i)⟩

noncomputable abbrev score (D : Type) [_root_.Fintype D] (s : D → _root_.Real)
    (χ : Marker → _root_.Real) (tot : D → _root_.Nat) (k : MarkExp (Marker := Marker)) : _root_.Real :=
  _root_.Finset.sum _root_.Finset.univ (fun d => s d * (tot d : _root_.Real)) +
  _root_.Finset.sum _root_.Finset.univ (fun m => χ m * (k m : _root_.Real))

noncomputable abbrev lengthsPositive (n : _root_.Nat → _root_.Nat) := ∀ i, 0 < n i

noncomputable abbrev admissible (J D : Type) (P : _root_.Nat → (D → _root_.Nat) → Tensor J (Series (K := K) (Marker := Marker)))
    (n : _root_.Nat → _root_.Nat) (tot : _root_.Nat → D → _root_.Nat)
    (k : _root_.Nat → MarkExp (Marker := Marker)) : Prop :=
  lengthsPositive n ∧ _root_.StrictMono n ∧
  (∀ i, nonzero (K := K) J (extract (K := K) (Marker := Marker) J (P (n i) (tot i)) (k i))) ∧
  ∃ C : _root_.Nat, (∀ i d, tot i d ≤ C * n i) ∧ (∀ i m, k i m ≤ C * n i)

noncomputable abbrev rate (Q : ∀ (J : Type) [Fintype J], (J → Point) → Tensor J K → EReal) (J D : Type) [_root_.Fintype J] [_root_.Fintype D] (place : J → Point) (P : _root_.Nat → (D → _root_.Nat) → Tensor J (Series (K := K) (Marker := Marker)))
    (s : D → _root_.Real) (χ : Marker → _root_.Real)
    (N : _root_.Nat) (tot : D → _root_.Nat) (k : MarkExp (Marker := Marker)) : _root_.EReal :=
  (Q J place (extract (K := K) (Marker := Marker) J (P N tot) k) + (score (Marker := Marker) D s χ tot k : _root_.EReal)) /
    ((N : _root_.Real) : _root_.EReal)

noncomputable abbrev pressure (Q : ∀ (J : Type) [Fintype J], (J → Point) → Tensor J K → EReal) (J D : Type) [_root_.Fintype J] [_root_.Fintype D] (place : J → Point) (P : _root_.Nat → (D → _root_.Nat) → Tensor J (Series (K := K) (Marker := Marker)))
    (s : D → _root_.Real) (χ : Marker → _root_.Real) : _root_.EReal :=
  ⨆ (n : _root_.Nat → _root_.Nat) (tot : _root_.Nat → D → _root_.Nat)
    (k : _root_.Nat → MarkExp (Marker := Marker)) (_ : admissible (K := K) (Marker := Marker) J D P n tot k),
    _root_.Filter.limsup (fun i => rate (K := K) (Marker := Marker) Q J D place P s χ (n i) (tot i) (k i)) _root_.Filter.atTop

noncomputable abbrev monomialLinear (J D : Type) [_root_.Fintype D]
    (P : _root_.Nat → (D → _root_.Nat) → Tensor J (Series (K := K) (Marker := Marker))) : Prop :=
  ∃ L : D → Marker → _root_.Real,
    ∀ (N : _root_.Nat), 0 < N → ∀ tot,
      (∃ i, (P N tot).2 i ≠ 0) →
      ∃ k : MarkExp (Marker := Marker),
        (∀ m, (k m : _root_.Real) =
          _root_.Finset.sum _root_.Finset.univ (fun d => L d m * (tot d : _root_.Real))) ∧
        ∀ i, (P N tot).2 i =
          _root_.MvPowerSeries.monomial k (_root_.MvPowerSeries.coeff k ((P N tot).2 i))

noncomputable abbrev GhostIndex := {a : _root_.Nat // 0 < a}

noncomputable abbrev lift (Q : ∀ (J : Type) [Fintype J], (J → Point) → Tensor J K → EReal) (J : Type) [_root_.Fintype J] (place : J → Point) (w : _root_.Real)
    (A : Tensor J K) (a : GhostIndex) : _root_.Real :=
  (_root_.EReal.exp
    ((((a.val : _root_.Real) : _root_.EReal) *
      Q J (scalePlace J (1 / (a.val : _root_.Real)) place) A) / (w : _root_.EReal))).toReal

noncomputable abbrev star (F G : GhostIndex → _root_.Real) := fun a => F a * G a

noncomputable abbrev starPow (F : GhostIndex → _root_.Real) (r : _root_.Real) :=
  fun a => _root_.Real.rpow (F a) r

noncomputable abbrev gh₁ (F : GhostIndex → _root_.Real) := F ⟨1, _root_.Nat.zero_lt_succ 0⟩

noncomputable abbrev repeatable (Q : ∀ (J : Type) [Fintype J], (J → Point) → Tensor J K → EReal) (J D : Type) [_root_.Fintype J] [_root_.Fintype D] (place : J → Point)
    (P : _root_.Nat → (D → _root_.Nat) → Tensor J (Series (K := K) (Marker := Marker)))
    (s : D → _root_.Real) (χ : Marker → _root_.Real) : Prop :=
  pressure (K := K) (Marker := Marker) Q J D place P s χ =
    (⨆ (N : _root_.Nat) (tot : D → _root_.Nat) (k : MarkExp (Marker := Marker))
      (_ : 0 < N ∧ nonzero (K := K) J (extract (K := K) (Marker := Marker) J (P N tot) k)), rate (K := K) (Marker := Marker) Q J D place P s χ N tot k) ∧
  (∀ (N : _root_.Nat) (tot : D → _root_.Nat) (k : MarkExp (Marker := Marker)),
    0 < N → nonzero (K := K) J (extract (K := K) (Marker := Marker) J (P N tot) k) →
    ∃ (N₀ : _root_.Nat) (tot' : _root_.Nat → D → _root_.Nat) (k' : _root_.Nat → MarkExp (Marker := Marker)),
      admissible (K := K) (Marker := Marker) J D P (fun i => N₀ + i) tot' k' ∧
      rate (K := K) (Marker := Marker) Q J D place P s χ N tot k ≤ _root_.Filter.liminf
        (fun i => rate (K := K) (Marker := Marker) Q J D place P s χ (N₀ + i) (tot' i) (k' i)) _root_.Filter.atTop) ∧
  (∀ (L : Type) [_root_.Fintype L] (ambient : L → Point),
    (∀ j, ∃ l, ambient l = place j) →
    let w := width L ambient
    0 < w →
    _root_.EReal.exp (pressure (K := K) (Marker := Marker) Q J D place P s χ / (w : _root_.EReal)) =
      (⨆ (N : _root_.Nat) (tot : D → _root_.Nat) (k : MarkExp (Marker := Marker))
        (_ : 0 < N ∧ nonzero (K := K) J (extract (K := K) (Marker := Marker) J (P N tot) k)),
        _root_.ENNReal.ofReal (gh₁ (starPow
          (star (lift (K := K)  Q J place w (extract (K := K) (Marker := Marker) J (P N tot) k))
            (fun _ => _root_.Real.exp (score (Marker := Marker) D s χ tot k / w)))
          (1 / (N : _root_.Real))))))

noncomputable abbrev Weight (R : Type) := _root_.MvPowerSeries (_root_.Sum R Marker) K

noncomputable abbrev Tap (R : Type) := _root_.MvPolynomial (_root_.Sum R Marker) K

noncomputable abbrev family (J R F : Type) (origin : J) [_root_.Fintype R] [_root_.Fintype F]
    (dim : J → _root_.Nat) (signal : (j : J) → _root_.Fin (dim origin) → _root_.Fin (dim j))
    (weight : _root_.Fin (dim origin) → Weight (K := K) (Marker := Marker) R)
    (tap : _root_.Fin (dim origin) → F → Tap (K := K) (Marker := Marker) R) : Input (K := K) (Marker := Marker) J (_root_.Sum R F) :=
  ⟨dim, fun i deg =>
    @_root_.ite (Series (K := K) (Marker := Marker)) (∀ j, j ≠ origin → i j = signal j (i origin))
      (_root_.Classical.propDecidable _) (fun k =>
        _root_.MvPowerSeries.coeff
          (_root_.Finset.sum _root_.Finset.univ
            (fun r : R => _root_.Finsupp.single (_root_.Sum.inl r : _root_.Sum R Marker)
              (deg (_root_.Sum.inl r))) +
            _root_.Finsupp.mapDomain (fun m => (_root_.Sum.inr m : _root_.Sum R Marker)) k)
          (weight (i origin) * _root_.Finset.prod _root_.Finset.univ
            (fun f : F => (_root_.MvPolynomial.toMvPowerSeries (tap (i origin) f)) ^
              deg (_root_.Sum.inr f)))) 0⟩

noncomputable abbrev FamilyData (J R F : Type) (origin : J) :=
  Σ dim : J → _root_.Nat,
    ((j : J) → _root_.Fin (dim origin) → _root_.Fin (dim j)) ×
    (_root_.Fin (dim origin) → Weight (K := K) (Marker := Marker) R) ×
    (_root_.Fin (dim origin) → F → Tap (K := K) (Marker := Marker) R)

noncomputable abbrev valid (J R F : Type) (origin : J) (B : FamilyData (K := K) (Marker := Marker) J R F origin) : Prop :=
  (0 < B.1 origin) ∧
  ∀ l, _root_.MvPowerSeries.constantCoeff (B.2.2.1 l) = 1

noncomputable abbrev sectors (J R F : Type) [_root_.Fintype R] [_root_.Fintype F] (origin : J)
    (l : _root_.Sum R F → J) (B : FamilyData (K := K) (Marker := Marker) J R F origin) :=
  pre (K := K) (Marker := Marker) J (_root_.Sum R F) l (family (K := K) (Marker := Marker) J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2)

noncomputable abbrev legScores (R F : Type) (t : _root_.Real) (σ : R → _root_.Real) (b : F → _root_.Real) :=
  _root_.Sum.elim (fun r => -σ r / t) (fun f => b f / t)

noncomputable abbrev QType (K : Type u) := ∀ (J : Type) [Fintype J], (J → Point) → Tensor J K → EReal
noncomputable abbrev QRegroup (Q : QType K) :=
  ∀ (J L : Type) [Fintype J] [Fintype L] (x : J → Point) (y : L → Point) (f : J → L),
    (∀ j, y (f j) = x j) → ∀ T, Q L y (regroup J L f T) = Q J x T
noncomputable abbrev QProps (Q : QType K) :=
  ∀ (J : Type) [Fintype J] (x : J → Point),
    Q J x (unit J) = 0 ∧ (∀ T, (Q J x T = ⊥ ↔ ¬ nonzero J T) ∧ Q J x T < ⊤) ∧
    (∀ T U, Q J x (product J T U) = Q J x T + Q J x U) ∧
    (Function.Injective x → Nonempty J → ∀ T U, let w := width J x
      (0 < w → EReal.exp (Q J x (directSum J T U) / (w : EReal)) =
        EReal.exp (Q J x T / (w : EReal)) + EReal.exp (Q J x U / (w : EReal))) ∧
      (w = 0 → Q J x (directSum J T U) = max (Q J x T) (Q J x U)))
noncomputable abbrev QOps (Q : QType K) :=
  (∀ (J : Type) [Fintype J] (x : J → Point),
    (Function.Injective x → ∀ T U L, takesTo J T U L → Q J x U ≤ Q J x T) ∧
    (∀ (a : Real), 0 < a → ∀ T, Q J (scalePlace J a x) T = (a : EReal) * Q J x T)) ∨
  (∃ (p : Nat) (v : AbsoluteValue K Real) (parameter : Real),
    Nat.Prime p ∧ 0 < parameter ∧ IsNonarchimedean v ∧
    (∀ r : Rat, v (r : K) = (padicNorm p r : Real)) ∧
    ∀ (J : Type) [Fintype J] (x : J → Point),
      (Function.Injective x → ∀ T U L, integralMaps J v T U L → takesTo J T U L → Q J x U ≤ Q J x T) ∧
      (∀ (c : K), c ≠ 0 → ∀ T, Q J x (scaleCoeff J c T) = Q J x T + ((parameter * Real.log (v c)) : EReal)))

end
end Sect

namespace SectBlock
open Sect
open Classical
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]

def Emb {J : Type} {C : Type*} (T U : Tensor J C) : Prop :=
  ∃ e : (j : J) → Fin (T.1 j) ↪ Fin (U.1 j), ∀ x, U.2 (fun j => e j (x j)) = T.2 x

def Iso {J : Type} {C : Type*} (T U : Tensor J C) : Prop :=
  ∃ e : (j : J) → Fin (T.1 j) ≃ Fin (U.1 j), ∀ x, U.2 (fun j => e j (x j)) = T.2 x

abbrev Degree (N t : Nat) := {v : Fin N → Fin (t+1) // ∑ h, (v h).val = t}
abbrev Index {J D : Type} (loc : D → J) (dim : J → Nat) (N : Nat) (tot : D → Nat) (j : J) :=
  (Fin N → Fin (dim j)) × ((d : {d : D // loc d = j}) → Degree N (tot d.val))

def catDeg {N M a b : Nat} (x : Degree N a) (y : Degree M b) : Degree (N+M) (a+b) :=
  ⟨Fin.addCases (fun h => ⟨(x.1 h).val, by have := (x.1 h).isLt; omega⟩)
    (fun h => ⟨(y.1 h).val, by have := (y.1 h).isLt; omega⟩), by
    rw [Fin.sum_univ_add]
    simpa [Fin.addCases_left, Fin.addCases_right, x.property, y.property]⟩

@[simp] theorem catDeg_left {N M a b : Nat} (x : Degree N a) (y : Degree M b) (i : Fin N) :
  ((catDeg x y).1 (Fin.castAdd M i)).val = (x.1 i).val := by simp [catDeg]
@[simp] theorem catDeg_right {N M a b : Nat} (x : Degree N a) (y : Degree M b) (i : Fin M) :
  ((catDeg x y).1 (Fin.natAdd N i)).val = (y.1 i).val := by simp [catDeg]

def catIndex {J D : Type} (loc : D → J) (dim : J → Nat) (N M : Nat) (a b : D → Nat) (j : J) :
    Index loc dim N a j × Index loc dim M b j ↪ Index loc dim (N+M) (a+b) j where
  toFun xy := (Fin.addCases xy.1.1 xy.2.1, fun d => catDeg (xy.1.2 d) (xy.2.2 d))
  inj' := by
    intro x y h
    apply Prod.ext
    · apply Prod.ext
      · funext i
        have hh := congrArg (fun z => z.1 (Fin.castAdd M i)) h
        simpa using hh
      · funext d
        apply Subtype.ext
        funext i
        apply Fin.ext
        have hh := congrArg (fun z => ((z.2 d).1 (Fin.castAdd M i)).val) h
        simpa using hh
    · apply Prod.ext
      · funext i
        have hh := congrArg (fun z => z.1 (Fin.natAdd N i)) h
        simpa using hh
      · funext d
        apply Subtype.ext
        funext i
        apply Fin.ext
        have hh := congrArg (fun z => ((z.2 d).1 (Fin.natAdd N i)).val) h
        simpa using hh

@[simp] theorem catIndex_label_left {J D : Type} (loc : D → J) (dim : J → Nat) (N M : Nat)
    (a b : D → Nat) (j : J) (x : Index loc dim N a j) (y : Index loc dim M b j) (i : Fin N) :
    (catIndex loc dim N M a b j (x,y)).1 (Fin.castAdd M i) = x.1 i := by
  change @Fin.addCases N M (fun _ => Fin (dim j)) x.1 y.1 (Fin.castAdd M i) = _
  simp

@[simp] theorem catIndex_label_right {J D : Type} (loc : D → J) (dim : J → Nat) (N M : Nat)
    (a b : D → Nat) (j : J) (x : Index loc dim N a j) (y : Index loc dim M b j) (i : Fin M) :
    (catIndex loc dim N M a b j (x,y)).1 (Fin.natAdd N i) = y.1 i := by
  change @Fin.addCases N M (fun _ => Fin (dim j)) x.1 y.1 (Fin.natAdd N i) = _
  simp

@[simp] theorem catIndex_deg_left {J D : Type} (loc : D → J) (dim : J → Nat) (N M : Nat)
    (a b : D → Nat) (j : J) (x : Index loc dim N a j) (y : Index loc dim M b j)
    (d : {d : D // loc d = j}) (i : Fin N) :
    (((catIndex loc dim N M a b j (x,y)).2 d).1 (Fin.castAdd M i)).val = (x.2 d |>.1 i).val := by
  exact catDeg_left (x.2 d) (y.2 d) i

@[simp] theorem catIndex_deg_right {J D : Type} (loc : D → J) (dim : J → Nat) (N M : Nat)
    (a b : D → Nat) (j : J) (x : Index loc dim N a j) (y : Index loc dim M b j)
    (d : {d : D // loc d = j}) (i : Fin M) :
    (((catIndex loc dim N M a b j (x,y)).2 d).1 (Fin.natAdd N i)).val = (y.2 d |>.1 i).val := by
  exact catDeg_right (x.2 d) (y.2 d) i

def enc {J D : Type} [Fintype D] (loc : D → J) (dim : J → Nat) (N : Nat) (tot : D → Nat) (j : J) :
    Index loc dim N tot j ≃ Fin (@Fintype.card (Index loc dim N tot j) (Fintype.ofFinite _)) :=
  @Fintype.equivFin (Index loc dim N tot j) (Fintype.ofFinite _)

theorem pre_on_index {J D : Type} [Fintype D] (loc : D → J) (B : Input (K:=K) (Marker:=Marker) J D)
    (N : Nat) (tot : D → Nat) (x : (j : J) → Index loc B.1 N tot j) :
    (pre J D loc B N tot).2 (fun j => enc loc B.1 N tot j (x j)) =
      ∏ h : Fin N, B.2 (fun j => (x j).1 h) (fun d => (((x (loc d)).2 ⟨d,rfl⟩).1 h).val) := by
  simp [Sect.pre, enc]

theorem pre_concat {J D : Type} [Fintype D] (loc : D → J) (B : Input (K:=K) (Marker:=Marker) J D)
    (N M : Nat) (a b : D → Nat)
    (x : (j : J) → Index loc B.1 N a j) (y : (j : J) → Index loc B.1 M b j) :
    (pre J D loc B (N+M) (a+b)).2
      (fun j => enc loc B.1 (N+M) (a+b) j (catIndex loc B.1 N M a b j (x j,y j))) =
    (pre J D loc B N a).2 (fun j => enc loc B.1 N a j (x j)) *
    (pre J D loc B M b).2 (fun j => enc loc B.1 M b j (y j)) := by
  rw [pre_on_index, pre_on_index, pre_on_index, Fin.prod_univ_add]
  simp only [catIndex_label_left, catIndex_label_right, catIndex_deg_left, catIndex_deg_right]

theorem coeff_monomial_product (k l : MarkExp (Marker:=Marker)) (f g : Series (K:=K) (Marker:=Marker))
    (hf : f = MvPowerSeries.monomial k (MvPowerSeries.coeff k f))
    (hg : g = MvPowerSeries.monomial l (MvPowerSeries.coeff l g)) :
    MvPowerSeries.coeff (k+l) (f*g) = MvPowerSeries.coeff k f * MvPowerSeries.coeff l g := by
  conv_lhs => rw [hf,hg]
  simp [MvPowerSeries.monomial_mul_monomial]

theorem empty_monomial [IsEmpty Marker] (k : MarkExp (Marker:=Marker)) (f : Series (K:=K) (Marker:=Marker)) :
    f = MvPowerSeries.monomial k (MvPowerSeries.coeff k f) := by
  ext l
  have he : k = l := by ext m; exact isEmptyElim m
  subst l
  simp

theorem blockEmb {J D : Type} [Fintype D] (loc : D → J) (B : Input (K:=K) (Marker:=Marker) J D)
    (N M : Nat) (a b : D → Nat) (k l : MarkExp (Marker:=Marker))
    (hf : ∀ i, (pre J D loc B N a).2 i =
      MvPowerSeries.monomial k (MvPowerSeries.coeff k ((pre J D loc B N a).2 i)))
    (hg : ∀ i, (pre J D loc B M b).2 i =
      MvPowerSeries.monomial l (MvPowerSeries.coeff l ((pre J D loc B M b).2 i))) :
    Emb (product J (extract J (pre J D loc B N a) k) (extract J (pre J D loc B M b) l))
      (extract J (pre J D loc B (N+M) (a+b)) (k+l)) := by
  let e (j : J) := (finProdFinEquiv.symm.trans ((enc loc B.1 N a j).symm.prodCongr
    (enc loc B.1 M b j).symm)).toEmbedding.trans
      ((catIndex loc B.1 N M a b j).trans (enc loc B.1 (N+M) (a+b) j).toEmbedding)
  refine ⟨e, ?_⟩
  intro i
  let x (j : J) := (enc loc B.1 N a j).symm (finProdFinEquiv.symm (i j)).1
  let y (j : J) := (enc loc B.1 M b j).symm (finProdFinEquiv.symm (i j)).2
  change MvPowerSeries.coeff (k+l) ((pre J D loc B (N+M) (a+b)).2
      (fun j => enc loc B.1 (N+M) (a+b) j (catIndex loc B.1 N M a b j (x j,y j)))) = _
  rw [pre_concat, coeff_monomial_product]
  · simp [x,y, Sect.product, Sect.extract]
  · apply hf
  · apply hg

end
end SectBlock

namespace SectBlock
open Sect
open Classical
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]

def noDegIndexEquiv {J D : Type} [IsEmpty D] (loc : D → J) (dim : J → Nat)
    (N : Nat) (t : D → Nat) (j : J) : Index loc dim N t j ≃ (Fin N → Fin (dim j)) where
  toFun x := x.1
  invFun x := (x, fun d => isEmptyElim d.val)
  left_inv x := by ext; all_goals first | rfl | exact isEmptyElim ‹{d : D // loc d = j}›.val
  right_inv x := rfl

theorem catIndex_surj_empty {J D : Type} [IsEmpty D] (loc : D → J) (dim : J → Nat)
    (N M : Nat) (a b : D → Nat) (j : J) : Function.Surjective (catIndex loc dim N M a b j) := by
  intro z
  refine ⟨( (fun i => z.1 (Fin.castAdd M i), fun d => isEmptyElim d.val),
    (fun i => z.1 (Fin.natAdd N i), fun d => isEmptyElim d.val)), ?_⟩
  apply Prod.ext
  · funext i
    exact Fin.addCases_castAdd_natAdd z.1 i
  · funext d
    exact False.elim (isEmptyElim d.val)

theorem noDegBlockIso {J D : Type} [Fintype D] [IsEmpty D] [IsEmpty Marker] (loc : D → J)
    (B : Input (K:=K) (Marker:=Marker) J D)
    (N M : Nat) (a b : D → Nat) (k l : MarkExp (Marker:=Marker)) :
    Iso (product J (extract J (pre J D loc B N a) k) (extract J (pre J D loc B M b) l))
      (extract J (pre J D loc B (N+M) (a+b)) (k+l)) := by
  let e (j : J) := (finProdFinEquiv.symm.trans ((enc loc B.1 N a j).symm.prodCongr
    (enc loc B.1 M b j).symm)).trans
      ((Equiv.ofBijective (catIndex loc B.1 N M a b j)
      ⟨(catIndex loc B.1 N M a b j).injective, catIndex_surj_empty loc B.1 N M a b j⟩).trans
        (enc loc B.1 (N+M) (a+b) j))
  refine ⟨e, ?_⟩
  intro i
  let x (j : J) := (enc loc B.1 N a j).symm (finProdFinEquiv.symm (i j)).1
  let y (j : J) := (enc loc B.1 M b j).symm (finProdFinEquiv.symm (i j)).2
  change MvPowerSeries.coeff (k+l) ((pre J D loc B (N+M) (a+b)).2
      (fun j => enc loc B.1 (N+M) (a+b) j (catIndex loc B.1 N M a b j (x j,y j)))) = _
  rw [pre_concat, coeff_monomial_product]
  · simp [x,y, Sect.product, Sect.extract]
  · exact empty_monomial _ _
  · exact empty_monomial _ _

abbrev plainInput {J : Type} (T : Tensor J K) : Input (K:=K) (Marker:=Marker) J Empty :=
  ⟨T.1, fun i _ => MvPowerSeries.C (T.2 i)⟩

theorem plainOneIso {J : Type} [IsEmpty Marker] (T : Tensor J K)
    (k : MarkExp (Marker:=Marker)) (t : Empty → Nat) :
    Iso T (extract J (pre J Empty Empty.elim (plainInput (Marker:=Marker) T) 1 t) k) := by
  let e (j : J) := (Equiv.ofBijective (fun v : Fin (T.1 j) => fun _ : Fin 1 => v) (by
      constructor
      · intro x y h
        exact congrFun h 0
      · intro f
        exact ⟨f 0, by funext i; fin_cases i; rfl⟩)).trans
        ((noDegIndexEquiv Empty.elim T.1 1 t j).symm.trans (enc Empty.elim T.1 1 t j))
  refine ⟨e, ?_⟩
  intro i
  have hk : k = 0 := by ext m; exact isEmptyElim m
  subst k
  change MvPowerSeries.coeff 0 ((pre J Empty Empty.elim (plainInput (Marker:=Marker) T) 1 t).2
    (fun j => enc Empty.elim T.1 1 t j ((fun _ => i j), fun d => isEmptyElim d.val))) = _
  rw [pre_on_index]
  simp [plainInput, MvPowerSeries.coeff_zero_eq_constantCoeff]

end
end SectBlock

namespace SectBlock
open Sect Classical
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]

theorem extract_nonzero_of_emb {J : Type} {T U : Tensor J K} (e : Emb T U)
    (h : nonzero J T) : nonzero J U := by
  obtain ⟨e,he⟩ := e
  obtain ⟨i,hi⟩ := h
  exact ⟨_, by rw [he]; exact hi⟩

theorem family_zero_coeff {J R F : Type} [Fintype R] [Fintype F] (origin : J)
    (B : FamilyData (K:=K) (Marker:=Marker) J R F origin) (hv : valid J R F origin B) :
    ∃ i : (j : J) → Fin (B.1 j), MvPowerSeries.coeff (0 : MarkExp (Marker:=Marker))
      ((family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2).2 i (fun _ => 0)) = 1 := by
  let z : Fin (B.1 origin) := ⟨0,hv.1⟩
  let i (j : J) : Fin (B.1 j) :=
    if h : j = origin then Fin.cast (congrArg B.1 h.symm) z else B.2.1 j z
  have hi : i origin = z := by simp [i]
  have hcompat : ∀ j, j ≠ origin → i j = B.2.1 j (i origin) := by
    intro j h
    simp [i,h]
  refine ⟨i, ?_⟩
  let P : MvPowerSeries Marker K := fun k => MvPowerSeries.coeff
    ((∑ r : R, Finsupp.single (Sum.inl r : R ⊕ Marker) (0:Nat)) +
      Finsupp.mapDomain (fun m => (Sum.inr m : R ⊕ Marker)) k)
    (B.2.2.1 (i origin) * ∏ f : F, MvPolynomial.toMvPowerSeries (B.2.2.2 (i origin) f) ^ (0:Nat))
  change MvPowerSeries.coeff 0
    (@ite (MvPowerSeries Marker K) (∀ j, j ≠ origin → i j = B.2.1 j (i origin))
      (Classical.propDecidable _) P 0) = 1
  rw [if_pos hcompat]
  change MvPowerSeries.coeff ((∑ r : R, Finsupp.single (Sum.inl r : R ⊕ Marker) (0:Nat)) +
    Finsupp.mapDomain (fun m => (Sum.inr m : R ⊕ Marker)) (0 : MarkExp (Marker:=Marker))) (B.2.2.1 (i origin) *
    ∏ f : F, MvPolynomial.toMvPowerSeries (B.2.2.2 (i origin) f) ^ (0:Nat)) = 1
  simpa [hi, MvPowerSeries.coeff_zero_eq_constantCoeff] using hv.2 z

theorem padding_zero {J R F : Type} [Fintype R] [Fintype F] (origin : J)
    (loc : R ⊕ F → J) (B : FamilyData (K:=K) (Marker:=Marker) J R F origin)
    (hv : valid J R F origin B) (N : Nat) :
    nonzero J (extract J (sectors J R F origin loc B N (fun _ => 0)) 0) := by
  obtain ⟨i,hi⟩ := family_zero_coeff origin B hv
  let x (j : J) : Index loc B.1 N 0 j :=
    (fun _ => i j, fun _ => ⟨fun _ => 0, by simp⟩)
  refine ⟨fun j => enc loc B.1 N 0 j (x j), ?_⟩
  change MvPowerSeries.coeff 0 ((pre J (R ⊕ F) loc
    (family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2) N 0).2 (fun j => enc loc B.1 N 0 j (x j))) ≠ 0
  rw [pre_on_index]
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
  have h : MvPowerSeries.constantCoeff ((family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2).2 i (fun _ => 0)) = 1 := by
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using hi
  change (MvPowerSeries.constantCoeff (∏ _h : Fin N, (family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2).2 i (fun _ => 0))) ≠ 0
  rw [map_prod]
  simp only [h, Finset.prod_const_one]
  exact one_ne_zero

theorem monomial_at_nonzero {J D : Type} [Fintype D]
    (P : Nat → (D → Nat) → Tensor J (Series (K:=K) (Marker:=Marker))) (hP : monomialLinear J D P)
    (N : Nat) (t : D → Nat) (k : MarkExp (Marker:=Marker))
    (hN : 0 < N) (hne : nonzero J (extract J (P N t) k)) :
    ∀ i, (P N t).2 i = MvPowerSeries.monomial k (MvPowerSeries.coeff k ((P N t).2 i)) := by
  obtain ⟨i,hi⟩ := hne
  change MvPowerSeries.coeff k ((P N t).2 i) ≠ 0 at hi
  have hn : (P N t).2 i ≠ 0 := by intro h; simp [h] at hi
  obtain ⟨L,hL⟩ := hP
  obtain ⟨l,hl,hmono⟩ := hL N hN t ⟨i,hn⟩
  have he : k = l := by
    by_contra h
    have hz := congrArg (MvPowerSeries.coeff k) (hmono i)
    rw [MvPowerSeries.coeff_monomial_ne h] at hz
    exact hi hz
  subst l
  exact hmono

end
end SectBlock

namespace SectBlock
open Sect Classical
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]

theorem padding_unit_emb {J R F : Type} [Fintype R] [Fintype F] (origin : J)
    (loc : R ⊕ F → J) (B : FamilyData (K:=K) (Marker:=Marker) J R F origin)
    (hv : valid J R F origin B) (N : Nat) :
    Emb (unit J : Tensor J K) (extract J (sectors J R F origin loc B N (fun _ => 0)) 0) := by
  obtain ⟨i,hi⟩ := family_zero_coeff origin B hv
  let x (j : J) : Index loc B.1 N 0 j := (fun _ => i j, fun _ => ⟨fun _ => 0, by simp⟩)
  let e (j : J) : Fin 1 ↪ Fin ((sectors J R F origin loc B N (fun _ => 0)).1 j) :=
    ⟨fun _ => enc loc B.1 N 0 j (x j), fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨e, ?_⟩
  intro _
  change MvPowerSeries.coeff 0 ((pre J (R ⊕ F) loc
    (family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2) N 0).2 (fun j => enc loc B.1 N 0 j (x j))) = 1
  rw [pre_on_index, MvPowerSeries.coeff_zero_eq_constantCoeff]
  change MvPowerSeries.constantCoeff (∏ _h : Fin N, (family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2).2 i (fun _ => 0)) = 1
  have h : MvPowerSeries.constantCoeff ((family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2).2 i (fun _ => 0)) = 1 := by
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using hi
  rw [map_prod]
  simp only [h, Finset.prod_const_one]

theorem blockEmb_repeatable {J D : Type} [Fintype D] (loc : D → J)
    (B : Input (K:=K) (Marker:=Marker) J D)
    (h : IsEmpty Marker ∨ monomialLinear J D (pre J D loc B))
    (N M : Nat) (a b : D → Nat) (k l : MarkExp (Marker:=Marker))
    (hN : 0 < N) (hM : 0 < M)
    (hn : nonzero J (extract J (pre J D loc B N a) k))
    (hm : nonzero J (extract J (pre J D loc B M b) l)) :
    Emb (product J (extract J (pre J D loc B N a) k) (extract J (pre J D loc B M b) l))
      (extract J (pre J D loc B (N+M) (a+b)) (k+l)) := by
  rcases h with h | h
  · letI := h
    exact blockEmb loc B N M a b k l (fun _ => empty_monomial _ _) (fun _ => empty_monomial _ _)
  · exact blockEmb loc B N M a b k l (monomial_at_nonzero _ h N a k hN hn)
      (monomial_at_nonzero _ h M b l hM hm)

theorem product_nonzero {J : Type} {T U : Tensor J K} (ht : nonzero J T) (hu : nonzero J U) :
    nonzero J (product J T U) := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hu
  refine ⟨fun h => finProdFinEquiv (i h,j h), ?_⟩
  simpa [Sect.product] using mul_ne_zero hi hj

theorem block_nonzero {J D : Type} [Fintype D] (loc : D → J)
    (B : Input (K:=K) (Marker:=Marker) J D)
    (h : IsEmpty Marker ∨ monomialLinear J D (pre J D loc B))
    (N M : Nat) (a b : D → Nat) (k l : MarkExp (Marker:=Marker))
    (hN : 0 < N) (hM : 0 < M)
    (hn : nonzero J (extract J (pre J D loc B N a) k))
    (hm : nonzero J (extract J (pre J D loc B M b) l)) :
    nonzero J (extract J (pre J D loc B (N+M) (a+b)) (k+l)) :=
  extract_nonzero_of_emb (blockEmb_repeatable loc B h N M a b k l hN hM hn hm)
    (product_nonzero hn hm)

end
end SectBlock

namespace SectRestriction
open Sect
open Classical
noncomputable section
universe u
variable {K : Type u} [Field K]

def Subsample {J : Type} (T U : Tensor J K)
    (e : ∀ j, Fin (U.1 j) ↪ Fin (T.1 j)) : Prop :=
  ∀ y, U.2 y = T.2 (fun j => e j (y j))

def selection {J : Type} (T U : Tensor J K)
    (e : ∀ j, Fin (U.1 j) ↪ Fin (T.1 j)) : LocalMaps J T U :=
  fun j y x => if x = e j y then 1 else 0

theorem selection_integral {J : Type} (v : AbsoluteValue K ℝ)
    (T U : Tensor J K) (e : ∀ j, Fin (U.1 j) ↪ Fin (T.1 j)) :
    integralMaps J v T U (selection T U e) := by
  intro j y x
  unfold selection
  split <;> simp

theorem selection_takesTo {J : Type} [Fintype J] (T U : Tensor J K)
    (e : ∀ j, Fin (U.1 j) ↪ Fin (T.1 j)) (h : Subsample T U e) :
    takesTo J T U (selection T U e) := by
  intro y
  rw [h y]
  symm
  refine Finset.sum_eq_single_of_mem (fun j => e j (y j)) (Finset.mem_univ _) ?_ |>.trans ?_
  · intro x _ hx
    have he : ∃ j, x j ≠ e j (y j) := by
      by_contra! he
      exact hx (funext he)
    obtain ⟨j,hj⟩ := he
    have hz : ∏ j', selection T U e j' (y j') (x j') = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [selection,hj]
    simp [hz]
  · simp [selection]

theorem injective_subsample {Q : QType K} (hops : QOps Q)
    {J : Type} [Fintype J] (x : J → Point) (hx : Function.Injective x)
    (T U : Tensor J K) (e : ∀ j, Fin (U.1 j) ↪ Fin (T.1 j)) (h : Subsample T U e) :
    Q J x U ≤ Q J x T := by
  rcases hops with hg | ⟨p,v,parameter,hp,hpar,hv,hr,hgeom⟩
  · exact (hg J x).1 hx T U _ (selection_takesTo T U e h)
  · exact (hgeom J x).1 hx T U _ (selection_integral v T U e) (selection_takesTo T U e h)

abbrev Block (J L : Type) (f : J → L) (T : Tensor J K) (l : L) :=
  (j : {j : J // f j = l}) → Fin (T.1 j.val)

noncomputable def blockEquiv (J L : Type) [Fintype J] (f : J → L)
    (T : Tensor J K) (l : L) :
    Block J L f T l ≃ Fin ((regroup J L f T).1 l) := by
  letI : Fintype (Block J L f T l) := Fintype.ofFinite _
  exact Fintype.equivFin _

noncomputable def regroupEmbedding {J L : Type} [Fintype J] (f : J → L)
    (T U : Tensor J K) (e : ∀ j, Fin (U.1 j) ↪ Fin (T.1 j)) (l : L) :
    Fin ((regroup J L f U).1 l) ↪ Fin ((regroup J L f T).1 l) where
  toFun z := blockEquiv J L f T l (fun j => e j.val ((blockEquiv J L f U l).symm z j))
  inj' := by
    intro a b hh
    apply (blockEquiv J L f U l).symm.injective
    funext j
    exact (e j.val).injective (congrFun ((blockEquiv J L f T l).injective hh) j)

theorem regroup_subsample {J L : Type} [Fintype J] (f : J → L)
    (T U : Tensor J K) (e : ∀ j, Fin (U.1 j) ↪ Fin (T.1 j)) (h : Subsample T U e) :
    Subsample (regroup J L f T) (regroup J L f U) (regroupEmbedding f T U e) := by
  intro y
  change U.2 (fun j => (blockEquiv J L f U (f j)).symm (y (f j)) ⟨j,rfl⟩) =
    T.2 (fun j => (blockEquiv J L f T (f j)).symm (regroupEmbedding f T U e (f j) (y (f j))) ⟨j,rfl⟩)
  rw [h]
  apply congrArg T.2
  funext j
  change e j ((blockEquiv J L f U (f j)).symm (y (f j)) ⟨j,rfl⟩) =
    (blockEquiv J L f T (f j)).symm
      (blockEquiv J L f T (f j) (fun j' => e j'.val ((blockEquiv J L f U (f j)).symm (y (f j)) j'))) ⟨j,rfl⟩
  rw [Equiv.symm_apply_apply]

theorem allplace_subsample {Q : QType K} (hreg : QRegroup Q) (hops : QOps Q)
    {J : Type} [Fintype J] (x : J → Point)
    (T U : Tensor J K) (e : ∀ j, Fin (U.1 j) ↪ Fin (T.1 j)) (h : Subsample T U e) :
    Q J x U ≤ Q J x T := by
  let L := Set.range x
  letI : Finite L := (Set.finite_range x).to_subtype
  letI : Fintype L := Fintype.ofFinite _
  let f : J → L := fun j => ⟨x j,⟨j,rfl⟩⟩
  let y : L → Point := Subtype.val
  rw [← hreg J L x y f (fun _ => rfl) U, ← hreg J L x y f (fun _ => rfl) T]
  exact injective_subsample hops y Subtype.val_injective _ _ _ (regroup_subsample f T U e h)

theorem coordinate_equiv {Q : QType K} (hreg : QRegroup Q) (hops : QOps Q)
    {J : Type} [Fintype J] (x : J → Point) (T U : Tensor J K)
    (e : ∀ j, Fin (U.1 j) ≃ Fin (T.1 j)) (h : ∀ y, U.2 y = T.2 (fun j => e j (y j))) :
    Q J x U = Q J x T := by
  apply le_antisymm
  · exact allplace_subsample hreg hops x T U (fun j => (e j).toEmbedding) h
  · apply allplace_subsample hreg hops x U T (fun j => (e j).symm.toEmbedding)
    intro y
    symm
    rw [h]
    simp

theorem positive_unit_subprojection {Q : QType K} (hreg : QRegroup Q) (hprops : QProps Q)
    (hops : QOps Q) {J : Type} [Fintype J] (x : J → Point) (T : Tensor J K)
    (i : ∀ j, Fin (T.1 j)) (hi : T.2 i = 1) : 0 ≤ Q J x T := by
  rw [← (hprops J x).1]
  apply allplace_subsample hreg hops x T (unit J) (fun j => ⟨fun _ => i j, (fun _ _ _ => Subsingleton.elim _ _)⟩)
  intro y
  exact hi.symm

theorem Q_ne_top_bot {Q : QType K} (hp : QProps Q) {J : Type} [Fintype J]
    (x : J → Point) (T : Tensor J K) (h : nonzero J T) :
    Q J x T ≠ ⊤ ∧ Q J x T ≠ ⊥ :=
  ⟨ne_of_lt ((hp J x).2.1 T).2, fun hh => ((hp J x).2.1 T).1.mp hh h⟩

theorem product_nonzero {J : Type} (T U : Tensor J K)
    (hT : nonzero J T) (hU : nonzero J U) : nonzero J (product J T U) := by
  obtain ⟨a,ha⟩ := hT
  obtain ⟨b,hb⟩ := hU
  refine ⟨fun j => finProdFinEquiv (a j,b j), ?_⟩
  simpa [product] using mul_ne_zero ha hb

end
end SectRestriction

namespace SectRestriction
open Sect
open Classical
noncomputable section
universe u
variable {K : Type u} [Field K]

def singletonBlockEquiv {J L : Type} {f : J → L} (hf : Function.Injective f)
    (T : Tensor J K) (a : J) : Block J L f T (f a) ≃ Fin (T.1 a) where
  toFun w := w ⟨a,rfl⟩
  invFun v := fun j => Fin.cast (congrArg T.1 (hf j.property).symm) v
  left_inv := by
    intro w
    funext j
    have hj : j = ⟨a,rfl⟩ := Subtype.ext (hf j.property)
    subst j
    rfl
  right_inv := by intro v; rfl

def emptyBlockEquiv {J L : Type} {f : J → L} (T : Tensor J K) (l : L)
    (hl : ∀ j, f j ≠ l) : Block J L f T l ≃ Fin 1 where
  toFun _ := 0
  invFun _ := fun j => False.elim (hl j.val j.property)
  left_inv := by intro w; funext j; exact False.elim (hl j.val j.property)
  right_inv := by intro i; exact Subsingleton.elim _ _

def finTimesOne (n : ℕ) : Fin n × Fin 1 ≃ Fin n where
  toFun := Prod.fst
  invFun i := (i,0)
  left_inv := by intro p; exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv := by intro i; rfl

def finOneTimes (n : ℕ) : Fin 1 × Fin n ≃ Fin n where
  toFun := Prod.snd
  invFun i := (0,i)
  left_inv := by intro p; exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv := by intro i; rfl

noncomputable def sepCoordEquiv {J L : Type} [Fintype J] [Fintype L]
    (T : Tensor J K) (U : Tensor L K) (j : J ⊕ L) :
    Fin ((product (J ⊕ L)
      (regroup J (J ⊕ L) Sum.inl T)
      (regroup L (J ⊕ L) Sum.inr U)).1 j) ≃
      Fin ((separateProduct J L K T U).1 j) := by
  cases j with
  | inl a =>
    exact finProdFinEquiv.symm.trans ((Equiv.prodCongr
      ((blockEquiv J (J ⊕ L) Sum.inl T (.inl a)).symm.trans
        (singletonBlockEquiv Sum.inl_injective T a))
      ((blockEquiv L (J ⊕ L) Sum.inr U (.inl a)).symm.trans
        (emptyBlockEquiv (f := @Sum.inr J L) U (Sum.inl a) (fun _ h => by cases h)))).trans (finTimesOne _))
  | inr b =>
    exact finProdFinEquiv.symm.trans ((Equiv.prodCongr
      ((blockEquiv J (J ⊕ L) Sum.inl T (.inr b)).symm.trans
        (emptyBlockEquiv (f := @Sum.inl J L) T (Sum.inr b) (fun _ h => by cases h)))
      ((blockEquiv L (J ⊕ L) Sum.inr U (.inr b)).symm.trans
        (singletonBlockEquiv Sum.inr_injective U b))).trans (finOneTimes _))

theorem sepCoord_coeff {J L : Type} [Fintype J] [Fintype L]
    (T : Tensor J K) (U : Tensor L K)
    (y : ∀ j, Fin ((product (J ⊕ L)
      (regroup J (J ⊕ L) Sum.inl T)
      (regroup L (J ⊕ L) Sum.inr U)).1 j)) :
    (product (J ⊕ L) (regroup J (J ⊕ L) Sum.inl T)
      (regroup L (J ⊕ L) Sum.inr U)).2 y =
      (separateProduct J L K T U).2 (fun j => sepCoordEquiv T U j (y j)) := by
  rfl

theorem Q_separate {Q : QType K} (hreg : QRegroup Q) (hprop : QProps Q) (hops : QOps Q)
    {J L : Type} [Fintype J] [Fintype L] (x : J → Point) (y : L → Point)
    (T : Tensor J K) (U : Tensor L K) :
    Q (J ⊕ L) (Sum.elim x y) (separateProduct J L K T U) = Q J x T + Q L y U := by
  let S := separateProduct J L K T U
  let T' := regroup J (J ⊕ L) Sum.inl T
  let U' := regroup L (J ⊕ L) Sum.inr U
  let z := Sum.elim x y
  calc
    Q (J ⊕ L) z S = Q (J ⊕ L) z (product (J ⊕ L) T' U') :=
      (coordinate_equiv hreg hops z S _ (sepCoordEquiv T U) (sepCoord_coeff T U)).symm
    _ = Q (J ⊕ L) z T' + Q (J ⊕ L) z U' := (hprop (J ⊕ L) z).2.2.1 _ _
    _ = Q J x T + Q L y U := by
      rw [hreg J (J ⊕ L) x z Sum.inl (fun _ => rfl) T,
        hreg L (J ⊕ L) y z Sum.inr (fun _ => rfl) U]

end
end SectRestriction

namespace SectRestriction
open Sect
universe u
variable {K : Type u} [Field K]

theorem separate_nonzero {J L : Type} (T : Tensor J K) (U : Tensor L K)
    (hT : nonzero J T) (hU : nonzero L U) :
    nonzero (J ⊕ L) (separateProduct J L K T U) := by
  obtain ⟨a,ha⟩ := hT
  obtain ⟨b,hb⟩ := hU
  refine ⟨fun j => match j with | .inl j => a j | .inr j => b j, ?_⟩
  exact mul_ne_zero ha hb

end SectRestriction

namespace SectNumeric
open Sect Filter Topology
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {M J D : Type} [Fintype M] [Fintype J] [Fintype D]
variable (Q : Sect.QType K) (x : J → Sect.Point)
variable (P : ℕ → (D → ℕ) → Sect.Tensor J (Sect.Series (K := K) (Marker := M)))
variable (s : D → ℝ) (χ : M → ℝ)

theorem score_add (a b : D → ℕ) (k l : Sect.MarkExp (Marker := M)) :
    Sect.score D s χ (a+b) (k+l) = Sect.score D s χ a k + Sect.score D s χ b l := by
  simp only [Sect.score, Pi.add_apply, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem score_repeat (q r : ℕ) (a b : D → ℕ) (k l : Sect.MarkExp (Marker := M)) :
    Sect.score D s χ (q • a + r • b) (q • k + r • l) =
      (q : ℝ) * Sect.score D s χ a k + (r : ℝ) * Sect.score D s χ b l := by
  rw [score_add]
  simp only [Sect.score, Pi.smul_apply, Finsupp.nsmul_apply, nsmul_eq_mul, Nat.cast_mul]
  have hd (n : ℕ) (v : D → ℕ) : (∑ d, s d * ((n : ℝ) * (v d : ℝ))) =
      (n : ℝ) * ∑ d, s d * (v d : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hm (n : ℕ) (v : Sect.MarkExp (Marker := M)) :
      (∑ m, χ m * ((n : ℝ) * (v m : ℝ))) = (n : ℝ) * ∑ m, χ m * (v m : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  change (∑ d, s d * ((q : ℝ) * (a d : ℝ))) + (∑ m, χ m * ((q : ℝ) * (k m : ℝ))) +
    ((∑ d, s d * ((r : ℝ) * (b d : ℝ))) + (∑ m, χ m * ((r : ℝ) * (l m : ℝ)))) = _
  rw [hd q a,hm q k,hd r b,hm r l]
  ring

abbrev good (N : ℕ) (a : D → ℕ) (k : Sect.MarkExp (Marker := M)) :=
  0 < N ∧ Sect.nonzero J (Sect.extract J (P N a) k)

abbrev oneSup :=
  ⨆ (N : ℕ) (a : D → ℕ) (k : Sect.MarkExp (Marker := M))
    (_ : good P N a k), Sect.rate Q J D x P s χ N a k

theorem rate_le_singleSup (N : ℕ) (a : D → ℕ) (k : Sect.MarkExp (Marker := M))
    (h : good P N a k) : Sect.rate Q J D x P s χ N a k ≤ oneSup Q x P s χ :=
  le_iSup_of_le N (le_iSup_of_le a (le_iSup_of_le k (le_iSup_of_le h le_rfl)))

theorem pressure_le_singleSup : Sect.pressure Q J D x P s χ ≤ oneSup Q x P s χ := by
  unfold Sect.pressure
  refine iSup_le fun n => iSup_le fun a => iSup_le fun k => iSup_le fun h => ?_
  exact limsup_le_of_le (h := Eventually.of_forall fun i => rate_le_singleSup Q x P s χ _ _ _ ⟨h.1 i,h.2.2.1 i⟩)

theorem pressure_ge_singleSup
    (hrepeat : ∀ N a k, good P N a k →
      ∃ N₀ a' k', Sect.admissible J D P (fun i => N₀+i) a' k' ∧
        Sect.rate Q J D x P s χ N a k ≤
          liminf (fun i => Sect.rate Q J D x P s χ (N₀+i) (a' i) (k' i)) atTop) :
    oneSup Q x P s χ ≤ Sect.pressure Q J D x P s χ := by
  refine iSup_le fun N => iSup_le fun a => iSup_le fun k => iSup_le fun h => ?_
  obtain ⟨N₀,a',k',ha,hr⟩ := hrepeat N a k h
  exact hr.trans ((liminf_le_limsup (u := fun i => Sect.rate Q J D x P s χ (N₀+i) (a' i) (k' i)) (f := atTop)).trans
    (le_iSup_of_le (fun i => N₀+i) (le_iSup_of_le a' (le_iSup_of_le k' (le_iSup_of_le ha le_rfl)))))

theorem ratio_tendsto (N : ℕ) (hN : 0 < N) (a b : ℝ) :
    Tendsto (fun i : ℕ =>
      (((N+i)/N : ℕ) : ℝ)*a / ((N+i : ℕ) : ℝ) +
      (((N+i)%N : ℕ) : ℝ)*b / ((N+i : ℕ) : ℝ)) atTop (𝓝 (a/N)) := by
  have hcast : Tendsto (fun i : ℕ => ((N+i : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_add]
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun i : ℕ => (1 : ℝ) / ((N+i : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hcast)
  have hrem : Tendsto (fun i : ℕ => (((N+i)%N : ℕ) : ℝ) / ((N+i : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => by positivity) (g := fun i => (N : ℝ) / ((N+i : ℕ) : ℝ)) (fun i => ?_) ?_
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt (N+i) hN).le) (by positivity)
    · simpa [div_eq_mul_inv, one_mul] using hinv.const_mul (N : ℝ)
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hf : Tendsto (fun i : ℕ => a/(N:ℝ) +
      ((((N+i)%N : ℕ) : ℝ) / ((N+i : ℕ) : ℝ))*(b-a/N)) atTop
      (𝓝 (a/N + 0*(b-a/N))) := tendsto_const_nhds.add (hrem.mul_const _)
  simp only [zero_mul, add_zero] at hf
  refine hf.congr (fun i => ?_)
  have hmod : (N : ℝ) * (((N+i)/N : ℕ) : ℝ) + (((N+i)%N : ℕ) : ℝ) = ((N+i : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_add_mod (N+i) N
  have hden : ((N+i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N+i ≠ 0)
  field_simp
  nlinarith [congrArg (fun t : ℝ => t*a) hmod]

theorem replicate_liminf (N : ℕ) (a b : ℝ) (hN : 0 < N)
    (u : ℕ → EReal)
    (hlow : ∀ i, (( (((N+i)/N : ℕ) : ℝ)*a + (((N+i)%N : ℕ) : ℝ)*b ) : EReal) /
      (((N+i : ℕ) : ℝ) : EReal) ≤ u i) :
    ((a / (N : ℝ)) : EReal) ≤ liminf u atTop := by
  have h := EReal.tendsto_coe.mpr (ratio_tendsto N hN a b)
  change ((a / (N : ℝ) : ℝ) : EReal) ≤ _
  rw [← h.liminf_eq]
  apply liminf_le_liminf (hv := by isBoundedDefault) (hu := by isBoundedDefault)
  filter_upwards [] with i
  simpa only [← add_div, EReal.coe_div, EReal.coe_add, EReal.coe_mul] using hlow i

theorem rate_finite (qprops : Sect.QProps Q) (N : ℕ) (a : D → ℕ) (k : Sect.MarkExp (Marker := M))
    (hnz : Sect.nonzero J (Sect.extract J (P N a) k)) :
    Sect.rate Q J D x P s χ N a k =
      (((Q J x (Sect.extract J (P N a) k)).toReal + Sect.score D s χ a k) / (N : ℝ) : ℝ) := by
  have hf := (qprops J x).2.1 (Sect.extract J (P N a) k)
  have htop : Q J x (Sect.extract J (P N a) k) ≠ ⊤ := ne_of_lt hf.2
  have hbot : Q J x (Sect.extract J (P N a) k) ≠ ⊥ := fun h => (hf.1.mp h) hnz
  unfold Sect.rate
  simp only [EReal.coe_div,EReal.coe_add,EReal.coe_toReal htop hbot]

theorem repeat_of_block (qprops : Sect.QProps Q)
    (hblock : ∀ N a k, good P N a k → ∃ (C : ℕ) (b : ℝ),
      ∀ n, N ≤ n → ∃ a' : D → ℕ, ∃ k' : Sect.MarkExp (Marker := M),
        Sect.nonzero J (Sect.extract J (P n a') k') ∧
        (∀ d, a' d ≤ C*n) ∧ (∀ m, k' m ≤ C*n) ∧
        (((((n/N : ℕ) : ℝ) * ((Q J x (Sect.extract J (P N a) k)).toReal + Sect.score D s χ a k)) +
          (((n%N : ℕ) : ℝ)*b) : ℝ) : EReal) ≤
          Q J x (Sect.extract J (P n a') k') + (Sect.score D s χ a' k' : EReal)) :
    ∀ N a k, good P N a k →
      ∃ N₀ a' k', Sect.admissible J D P (fun i => N₀+i) a' k' ∧
        Sect.rate Q J D x P s χ N a k ≤
          liminf (fun i => Sect.rate Q J D x P s χ (N₀+i) (a' i) (k' i)) atTop := by
  intro N a k h
  obtain ⟨C,b,hC⟩ := hblock N a k h
  choose a' k' hnz htot hmark hl using fun i : ℕ => hC (N+i) (by omega)
  refine ⟨N,a',k',⟨fun i => by change 0 < N+i; have := h.1; omega, fun i j hij => by change N+i < N+j; omega,
    hnz, C, htot, hmark⟩, ?_⟩
  rw [rate_finite Q x P s χ qprops N a k h.2]
  change (_ : EReal) ≤ liminf _ _
  apply replicate_liminf N _ b h.1
  intro i
  exact EReal.div_le_div_right_of_nonneg (by positivity) (hl i)

end
end SectNumeric
namespace SectNumeric
open Sect Filter Topology
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {M J D : Type} [Fintype M] [Fintype J] [Fintype D]
variable (Q : Sect.QType K) (x : J → Sect.Point)
variable (P : ℕ → (D → ℕ) → Sect.Tensor J (Sect.Series (K := K) (Marker := M)))
variable (s : D → ℝ) (χ : M → ℝ)

def divIso (w : ℝ) (hw : 0 < w) : EReal ≃o EReal where
  toFun a := a / (w : EReal)
  invFun a := a * (w : EReal)
  left_inv a := EReal.div_mul_cancel (by simp) (by simp) (by simpa using hw.ne')
  right_inv a := (EReal.div_eq_iff (by simp) (by simp) (by simpa using hw.ne')).2 rfl
  map_rel_iff' := (EReal.strictMono_div_right_of_pos (by exact_mod_cast hw) (by simp)).le_iff_le

theorem gh_single (qprops : Sect.QProps Q) (w : ℝ) (hw : 0 < w)
    (N : ℕ) (a : D → ℕ) (k : Sect.MarkExp (Marker := M)) (h : good P N a k) :
    EReal.exp (Sect.rate Q J D x P s χ N a k / (w : EReal)) =
      ENNReal.ofReal (Sect.gh₁ (Sect.starPow
        (Sect.star (Sect.lift Q J x w (Sect.extract J (P N a) k))
          (fun _ => Real.exp (Sect.score D s χ a k / w))) (1 / (N : ℝ)))) := by
  have hfloat := (qprops J x).2.1 (Sect.extract J (P N a) k)
  have hQ : ((Q J x (Sect.extract J (P N a) k)).toReal : EReal) =
      Q J x (Sect.extract J (P N a) k) :=
    EReal.coe_toReal hfloat.2.ne (fun e => hfloat.1.mp e h.2)
  have hp : Sect.scalePlace J 1 x = x := by funext j; simp [Sect.scalePlace]
  simp only [Sect.gh₁, Sect.starPow, Sect.star, Sect.lift, Nat.cast_one, div_one,
    hp, EReal.coe_one, one_mul]
  rw [← hQ, ← EReal.coe_div, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [rate_finite Q x P s χ qprops N a k h.2, ← EReal.coe_div, EReal.exp_coe]
  rw [← Real.exp_add]
  change ENNReal.ofReal (Real.exp _) = ENNReal.ofReal ((Real.exp _) ^ (1 / (N : ℝ)))
  rw [← Real.exp_mul]
  congr 2
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  field_simp

theorem ghost_sup (qprops : Sect.QProps Q) (w : ℝ) (hw : 0 < w)
    (hp : Sect.pressure Q J D x P s χ = oneSup Q x P s χ) :
    EReal.exp (Sect.pressure Q J D x P s χ / (w : EReal)) =
    ⨆ N : ℕ, ⨆ a : D → ℕ, ⨆ k : Sect.MarkExp (Marker := M), ⨆ (_ : good P N a k),
      ENNReal.ofReal (Sect.gh₁ (Sect.starPow
        (Sect.star (Sect.lift Q J x w (Sect.extract J (P N a) k))
          (fun _ => Real.exp (Sect.score D s χ a k / w))) (1 / (N : ℝ)))) := by
  rw [hp]
  let iso := (divIso w hw).trans EReal.expOrderIso
  change iso (oneSup Q x P s χ) = _
  unfold oneSup
  simp only [OrderIso.map_iSup]
  refine iSup_congr fun N => iSup_congr fun a => iSup_congr fun k => iSup_congr fun h => ?_
  exact gh_single Q x P s χ qprops w hw N a k h

theorem repeatable_of_repeat (qprops : Sect.QProps Q)
    (hrepeat : ∀ N a k, good P N a k →
      ∃ N₀ a' k', Sect.admissible J D P (fun i => N₀+i) a' k' ∧
        Sect.rate Q J D x P s χ N a k ≤
          liminf (fun i => Sect.rate Q J D x P s χ (N₀+i) (a' i) (k' i)) atTop) :
    Sect.repeatable Q J D x P s χ := by
  have he := le_antisymm (pressure_le_singleSup Q x P s χ)
    (pressure_ge_singleSup Q x P s χ hrepeat)
  refine ⟨he, fun N a k hN hnz => hrepeat N a k ⟨hN,hnz⟩, ?_⟩
  intro L _ ambient _ w hw
  exact ghost_sup Q x P s χ qprops w hw he

theorem pressure_constant (z : EReal)
    (hconstant : ∀ N a k, good P N a k → Sect.rate Q J D x P s χ N a k = z)
    (hexists : ∃ n a k, Sect.admissible J D P n a k) :
    Sect.pressure Q J D x P s χ = z := by
  have hup : Sect.pressure Q J D x P s χ ≤ z := by
    unfold Sect.pressure
    refine iSup_le fun n => iSup_le fun a => iSup_le fun k => iSup_le fun h => ?_
    apply limsup_le_of_le (h := ?_)
    exact Eventually.of_forall fun i => (hconstant _ _ _ ⟨h.1 i,h.2.2.1 i⟩).le
  apply le_antisymm hup
  obtain ⟨n,a,k,h⟩ := hexists
  have he : (fun i => Sect.rate Q J D x P s χ (n i) (a i) (k i)) = fun _ => z := by
    funext i
    exact hconstant _ _ _ ⟨h.1 i,h.2.2.1 i⟩
  unfold Sect.pressure
  have hlim : limsup (fun i => Sect.rate Q J D x P s χ (n i) (a i) (k i)) atTop = z := by
    rw [he]
    exact tendsto_const_nhds.limsup_eq
  rw [← hlim]
  exact le_iSup_of_le n (le_iSup_of_le a (le_iSup_of_le k (le_iSup_of_le h le_rfl)))

end
end SectNumeric
namespace SectNumeric
open Sect Filter Topology
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {M J D : Type} [Fintype M] [Fintype J] [Fintype D]
variable (Q : Sect.QType K) (x : J → Sect.Point)
variable (P : ℕ → (D → ℕ) → Sect.Tensor J (Sect.Series (K := K) (Marker := M)))
variable (s : D → ℝ) (χ : M → ℝ)

theorem total_bound (N n : ℕ) (hN : 0 < N) (a b : D → ℕ)
    (k l : Sect.MarkExp (Marker := M)) :
    let C := (∑ d, (a d + b d)) + (∑ m, (k m + l m))
    (∀ d, ((n/N) • a + (n%N) • b) d ≤ C*n) ∧
      (∀ m, ((n/N) • k + (n%N) • l) m ≤ C*n) := by
  dsimp only
  have hq : n/N ≤ n := Nat.div_le_self _ _
  have hr : n%N ≤ n := Nat.mod_le _ _
  constructor
  · intro d
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    have hd : a d + b d ≤ (∑ d, (a d + b d)) := Finset.single_le_sum (f := fun d => a d + b d) (fun i _ => Nat.zero_le _) (Finset.mem_univ d)
    calc
      n/N*a d + n%N*b d ≤ n*a d + n*b d := Nat.add_le_add (Nat.mul_le_mul_right _ hq) (Nat.mul_le_mul_right _ hr)
      _ = (a d+b d)*n := by ring
      _ ≤ ((∑ d, (a d + b d)) + (∑ m, (k m + l m)))*n := Nat.mul_le_mul_right _ (hd.trans (Nat.le_add_right _ _))
  · intro m
    simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul]
    have hm : k m+l m ≤ (∑ m, (k m+l m)) := Finset.single_le_sum (f := fun m => k m+l m) (fun i _ => Nat.zero_le _) (Finset.mem_univ m)
    calc
      n/N*k m + n%N*l m ≤ n*k m+n*l m := Nat.add_le_add (Nat.mul_le_mul_right _ hq) (Nat.mul_le_mul_right _ hr)
      _ = (k m+l m)*n := by ring
      _ ≤ ((∑ d, (a d + b d)) + (∑ m, (k m + l m)))*n := Nat.mul_le_mul_right _ (hm.trans (Nat.le_add_left _ _))

theorem repeatable_of_product_lower (qprops : Sect.QProps Q)
    (hprod : ∀ (N : ℕ) (a : D → ℕ) (k : Sect.MarkExp (Marker := M)),
      good P N a k → ∃ (b : D → ℕ) (l : Sect.MarkExp (Marker := M)) (z : ℝ),
      ∀ n, N ≤ n →
        let a' := (n/N) • a + (n%N) • b
        let k' := (n/N) • k + (n%N) • l
        Sect.nonzero J (Sect.extract J (P n a') k') ∧
        (((((n/N : ℕ) : ℝ) * (Q J x (Sect.extract J (P N a) k)).toReal) +
              (((n%N : ℕ) : ℝ)*z) : ℝ) : EReal) ≤ Q J x (Sect.extract J (P n a') k')) :
    Sect.repeatable Q J D x P s χ := by
  apply repeatable_of_repeat Q x P s χ qprops
  apply repeat_of_block Q x P s χ qprops
  intro N a k h
  obtain ⟨b,l,z,hz⟩ := hprod N a k h
  refine ⟨(∑ d, (a d + b d)) + (∑ m, (k m + l m)), z+Sect.score D s χ b l, ?_⟩
  intro n hn
  obtain ⟨hnz,hbound⟩ := hz n hn
  obtain ⟨ha,hk⟩ := total_bound N n h.1 a b k l
  refine ⟨(n/N) • a + (n%N) • b,(n/N) • k + (n%N) • l,hnz,ha,hk,?_⟩
  rw [score_repeat s χ]
  have hc := add_le_add_right hbound ((↑(n/N : ℕ) * Sect.score D s χ a k + ↑(n%N : ℕ) * Sect.score D s χ b l : ℝ) : EReal)
  rw [← EReal.coe_add] at hc
  convert hc using 1
  · exact congrArg (fun y : ℝ => (y : EReal)) (by ring)
  · rw [add_comm]

end
end SectNumeric

namespace Sect
namespace PressureFactor
open Filter
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]
variable {J₁ J₂ D₁ D₂ : Type}
variable [Fintype J₁] [Fintype J₂] [Fintype D₁] [Fintype D₂]
abbrev joint (P₁ : Nat → (D₁ → Nat) → Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (P₂ : Nat → (D₂ → Nat) → Tensor J₂ (Series (K:=K) (Marker:=Marker)))
    (N : Nat) (tot : Sum D₁ D₂ → Nat) :=
  separateProduct J₁ J₂ (Series (K:=K) (Marker:=Marker))
    (P₁ N (tot ∘ Sum.inl)) (P₂ N (tot ∘ Sum.inr))

lemma separate_nonzero (A : Tensor J₁ K) (B : Tensor J₂ K) :
    nonzero (Sum J₁ J₂) (separateProduct J₁ J₂ K A B) ↔
    nonzero J₁ A ∧ nonzero J₂ B := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨fun j => i (Sum.inl j), left_ne_zero_of_mul hi⟩,
      ⟨fun j => i (Sum.inr j), right_ne_zero_of_mul hi⟩⟩
  · rintro ⟨⟨i, hi⟩,⟨j,hj⟩⟩
    exact ⟨fun k => Sum.rec i j k, mul_ne_zero hi hj⟩

lemma extract_left_monomial (A : Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (B : Tensor J₂ (Series (K:=K) (Marker:=Marker)))
    (k₁ k : MarkExp (Marker:=Marker))
    (hA : ∀ i, A.2 i = MvPowerSeries.monomial k₁ (MvPowerSeries.coeff k₁ (A.2 i)))
    (hk : k₁ ≤ k) :
    extract (Sum J₁ J₂) (separateProduct J₁ J₂ _ A B) k =
      separateProduct J₁ J₂ K (extract J₁ A k₁) (extract J₂ B (k-k₁)) := by
  apply congrArg (Sigma.mk (Sum.elim A.1 B.1))
  funext i
  change MvPowerSeries.coeff k (A.2 (fun j => i (Sum.inl j)) * B.2 (fun j => i (Sum.inr j))) = _
  rw [hA (fun j => i (Sum.inl j)), MvPowerSeries.coeff_monomial_mul, if_pos hk]

lemma extract_left_le (A : Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (B : Tensor J₂ (Series (K:=K) (Marker:=Marker)))
    (k₁ k : MarkExp (Marker:=Marker))
    (hA : ∀ i, A.2 i = MvPowerSeries.monomial k₁ (MvPowerSeries.coeff k₁ (A.2 i)))
    (hn : nonzero (Sum J₁ J₂) (extract (Sum J₁ J₂) (separateProduct J₁ J₂ _ A B) k)) : k₁ ≤ k := by
  obtain ⟨i, hi⟩ := hn
  by_contra! h
  apply hi
  change MvPowerSeries.coeff k (A.2 (fun j => i (Sum.inl j)) * B.2 (fun j => i (Sum.inr j))) = 0
  rw [hA (fun j => i (Sum.inl j)), MvPowerSeries.coeff_monomial_mul, if_neg h]

lemma extract_right_monomial (A : Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (B : Tensor J₂ (Series (K:=K) (Marker:=Marker)))
    (k₂ k : MarkExp (Marker:=Marker))
    (hB : ∀ i, B.2 i = MvPowerSeries.monomial k₂ (MvPowerSeries.coeff k₂ (B.2 i)))
    (hk : k₂ ≤ k) :
    extract (Sum J₁ J₂) (separateProduct J₁ J₂ _ A B) k =
      separateProduct J₁ J₂ K (extract J₁ A (k-k₂)) (extract J₂ B k₂) := by
  apply congrArg (Sigma.mk (Sum.elim A.1 B.1))
  funext i
  change MvPowerSeries.coeff k (A.2 (fun j => i (Sum.inl j)) * B.2 (fun j => i (Sum.inr j))) = _
  rw [hB (fun j => i (Sum.inr j)), MvPowerSeries.coeff_mul_monomial, if_pos hk]

lemma extract_right_le (A : Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (B : Tensor J₂ (Series (K:=K) (Marker:=Marker)))
    (k₂ k : MarkExp (Marker:=Marker))
    (hB : ∀ i, B.2 i = MvPowerSeries.monomial k₂ (MvPowerSeries.coeff k₂ (B.2 i)))
    (hn : nonzero (Sum J₁ J₂) (extract (Sum J₁ J₂) (separateProduct J₁ J₂ _ A B) k)) : k₂ ≤ k := by
  obtain ⟨i, hi⟩ := hn
  by_contra! h
  apply hi
  change MvPowerSeries.coeff k (A.2 (fun j => i (Sum.inl j)) * B.2 (fun j => i (Sum.inr j))) = 0
  rw [hB (fun j => i (Sum.inr j)), MvPowerSeries.coeff_mul_monomial, if_neg h]

lemma nonzero_exponent (A : Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (k k₀ : MarkExp (Marker:=Marker))
    (hA : ∀ i, A.2 i = MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ (A.2 i)))
    (hn : nonzero J₁ (extract J₁ A k)) : k = k₀ := by
  obtain ⟨i,hi⟩ := hn
  have hn' : MvPowerSeries.coeff k (MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ (A.2 i))) ≠ 0 := by
    rw [← hA i]
    exact hi
  exact MvPowerSeries.eq_of_coeff_monomial_ne_zero hn' 

lemma empty_monomial [IsEmpty Marker] (φ : Series (K:=K) (Marker:=Marker)) :
    φ = MvPowerSeries.monomial 0 (MvPowerSeries.coeff 0 φ) := by
  ext k
  have hk : k = 0 := by ext m; exact isEmptyElim m
  subst k
  simp

lemma mono_exists (P : Nat → (D₁ → Nat) → Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (hP : IsEmpty Marker ∨ monomialLinear J₁ D₁ P)
    (N : Nat) (tot : D₁ → Nat) (hN : 0 < N)
    (h : ∃ i, (P N tot).2 i ≠ 0) :
    ∃ k₀ : MarkExp (Marker:=Marker), ∀ i, (P N tot).2 i =
      MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ ((P N tot).2 i)) := by
  rcases hP with he | ⟨L,hL⟩
  · letI := he
    exact ⟨0,fun i => empty_monomial ((P N tot).2 i)⟩
  · obtain ⟨k,_,hk⟩ := hL N hN tot h
    exact ⟨k,hk⟩

lemma score_sum (s₁ : D₁ → ℝ) (s₂ : D₂ → ℝ) (χ : Marker → ℝ)
    (tot : Sum D₁ D₂ → Nat) (k₁ k₂ : MarkExp (Marker:=Marker)) :
    score (Sum D₁ D₂) (Sum.elim s₁ s₂) χ tot (k₁+k₂) =
      score D₁ s₁ χ (tot ∘ Sum.inl) k₁ + score D₂ s₂ χ (tot ∘ Sum.inr) k₂ := by
  unfold score
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib, Function.comp_apply]
  ring

end
end PressureFactor
end Sect

namespace Sect
namespace PressureFactor
open Filter
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]
variable {J₁ J₂ D₁ D₂ : Type}
variable [Fintype J₁] [Fintype J₂] [Fintype D₁] [Fintype D₂]

lemma split (A : Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (B : Tensor J₂ (Series (K:=K) (Marker:=Marker)))
    (k : MarkExp (Marker:=Marker))
    (hMono : (∃ k₀, ∀ i, A.2 i = MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ (A.2 i))) ∨
      (∃ k₀, ∀ i, B.2 i = MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ (B.2 i))))
    (hn : nonzero (Sum J₁ J₂) (extract (Sum J₁ J₂) (separateProduct J₁ J₂ _ A B) k)) :
    ∃ k₁ k₂, k₁+k₂=k ∧ nonzero J₁ (extract J₁ A k₁) ∧ nonzero J₂ (extract J₂ B k₂) ∧
      extract (Sum J₁ J₂) (separateProduct J₁ J₂ _ A B) k =
        separateProduct J₁ J₂ K (extract J₁ A k₁) (extract J₂ B k₂) := by
  rcases hMono with ⟨k₀,h⟩ | ⟨k₀,h⟩
  · have hk := extract_left_le A B k₀ k h hn
    have eq := extract_left_monomial A B k₀ k h hk
    rw [eq, separate_nonzero] at hn
    exact ⟨k₀,k-k₀,add_tsub_cancel_of_le hk,hn.1,hn.2,eq⟩
  · have hk := extract_right_le A B k₀ k h hn
    have eq := extract_right_monomial A B k₀ k h hk
    rw [eq, separate_nonzero] at hn
    exact ⟨k-k₀,k₀,tsub_add_cancel_of_le hk,hn.1,hn.2,eq⟩

lemma combine (A : Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (B : Tensor J₂ (Series (K:=K) (Marker:=Marker)))
    (k₁ k₂ : MarkExp (Marker:=Marker))
    (hMono : (∃ k₀, ∀ i, A.2 i = MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ (A.2 i))) ∨
      (∃ k₀, ∀ i, B.2 i = MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ (B.2 i))))
    (h₁ : nonzero J₁ (extract J₁ A k₁)) (h₂ : nonzero J₂ (extract J₂ B k₂)) :
    extract (Sum J₁ J₂) (separateProduct J₁ J₂ _ A B) (k₁+k₂) =
        separateProduct J₁ J₂ K (extract J₁ A k₁) (extract J₂ B k₂) := by
  rcases hMono with ⟨k₀,h⟩ | ⟨k₀,h⟩
  · have eq₀ := nonzero_exponent A k₁ k₀ h h₁
    subst k₀
    rw [extract_left_monomial A B k₁ (k₁+k₂) h (le_self_add), add_tsub_cancel_left]
  · have eq₀ := nonzero_exponent B k₂ k₀ h h₂
    subst k₀
    rw [extract_right_monomial A B k₂ (k₁+k₂) h (le_add_self), add_tsub_cancel_right]

lemma series_nonzero (A : Tensor J₁ (Series (K:=K) (Marker:=Marker))) (k : MarkExp (Marker:=Marker))
    (h : nonzero J₁ (extract J₁ A k)) : ∃ i, A.2 i ≠ 0 := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun he => hi (by change MvPowerSeries.coeff k (A.2 i) = 0; rw [he]; simp)⟩

lemma joint_series_nonzero (A : Tensor J₁ (Series (K:=K) (Marker:=Marker)))
    (B : Tensor J₂ (Series (K:=K) (Marker:=Marker))) (k : MarkExp (Marker:=Marker))
    (h : nonzero (Sum J₁ J₂) (extract (Sum J₁ J₂) (separateProduct J₁ J₂ _ A B) k)) :
    (∃ i, A.2 i ≠ 0) ∧ (∃ i, B.2 i ≠ 0) := by
  obtain ⟨i,hi⟩ := series_nonzero _ _ h
  exact ⟨⟨fun j => i (Sum.inl j),left_ne_zero_of_mul hi⟩,⟨fun j => i (Sum.inr j),right_ne_zero_of_mul hi⟩⟩

variable (Q : QType K)
variable (place₁ : J₁ → Point) (place₂ : J₂ → Point)
variable (P₁ : Nat → (D₁ → Nat) → Tensor J₁ (Series (K:=K) (Marker:=Marker)))
variable (P₂ : Nat → (D₂ → Nat) → Tensor J₂ (Series (K:=K) (Marker:=Marker)))
variable (s₁ : D₁ → ℝ) (s₂ : D₂ → ℝ) (χ : Marker → ℝ)
variable (hQ : QProps Q)
variable (hsep : ∀ (A : Tensor J₁ K) (B : Tensor J₂ K),
    Q (Sum J₁ J₂) (Sum.elim place₁ place₂) (separateProduct J₁ J₂ K A B) =
      Q J₁ place₁ A + Q J₂ place₂ B)

include hQ hsep in
lemma rate_sum (N : Nat) (tot : Sum D₁ D₂ → Nat) (k₁ k₂ : MarkExp (Marker:=Marker))
    (h₁ : nonzero J₁ (extract J₁ (P₁ N (tot ∘ Sum.inl)) k₁))
    (h₂ : nonzero J₂ (extract J₂ (P₂ N (tot ∘ Sum.inr)) k₂))
    (heq : extract (Sum J₁ J₂) (joint P₁ P₂ N tot) (k₁+k₂) =
      separateProduct J₁ J₂ K (extract J₁ (P₁ N (tot ∘ Sum.inl)) k₁)
        (extract J₂ (P₂ N (tot ∘ Sum.inr)) k₂)) :
    rate Q (Sum J₁ J₂) (Sum D₁ D₂) (Sum.elim place₁ place₂) (joint P₁ P₂) (Sum.elim s₁ s₂) χ N tot (k₁+k₂) =
      rate Q J₁ D₁ place₁ P₁ s₁ χ N (tot ∘ Sum.inl) k₁ + rate Q J₂ D₂ place₂ P₂ s₂ χ N (tot ∘ Sum.inr) k₂ := by
  unfold rate
  rw [heq,hsep,score_sum]
  let a := Q J₁ place₁ (extract J₁ (P₁ N (tot ∘ Sum.inl)) k₁)
  let b := Q J₂ place₂ (extract J₂ (P₂ N (tot ∘ Sum.inr)) k₂)
  have ha : a ≠ ⊤ ∧ a ≠ ⊥ := ⟨((hQ J₁ place₁).2.1 _).2.ne,fun h => (((hQ J₁ place₁).2.1 _).1.mp h) h₁⟩
  have hb : b ≠ ⊤ ∧ b ≠ ⊥ := ⟨((hQ J₂ place₂).2.1 _).2.ne,fun h => (((hQ J₂ place₂).2.1 _).1.mp h) h₂⟩
  change ((a+b)+((score D₁ s₁ χ (tot ∘ Sum.inl) k₁ + score D₂ s₂ χ (tot ∘ Sum.inr) k₂ : ℝ):EReal)) / (↑(N:ℝ) : EReal) =
    (a + ↑(score D₁ s₁ χ (tot ∘ Sum.inl) k₁)) / (↑(N:ℝ) : EReal) +
      (b + ↑(score D₂ s₂ χ (tot ∘ Sum.inr) k₂)) / (↑(N:ℝ) : EReal)
  rw [← EReal.coe_toReal ha.1 ha.2, ← EReal.coe_toReal hb.1 hb.2]
  simp only [← EReal.coe_add, ← EReal.coe_div, EReal.coe_eq_coe_iff]
  ring

end
end PressureFactor
end Sect

namespace Sect
namespace PressureFactor
open Filter
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]
variable {J₁ J₂ D₁ D₂ : Type}
variable [Fintype J₁] [Fintype J₂] [Fintype D₁] [Fintype D₂]
variable (Q : QType K)
variable (place₁ : J₁ → Point) (place₂ : J₂ → Point)
variable (P₁ : Nat → (D₁ → Nat) → Tensor J₁ (Series (K:=K) (Marker:=Marker)))
variable (P₂ : Nat → (D₂ → Nat) → Tensor J₂ (Series (K:=K) (Marker:=Marker)))
variable (s₁ : D₁ → ℝ) (s₂ : D₂ → ℝ) (χ : Marker → ℝ)
variable (hQ : QProps Q)
variable (hsep : ∀ (A : Tensor J₁ K) (B : Tensor J₂ K),
    Q (Sum J₁ J₂) (Sum.elim place₁ place₂) (separateProduct J₁ J₂ K A B) =
      Q J₁ place₁ A + Q J₂ place₂ B)
abbrev Pres₁ := pressure Q J₁ D₁ place₁ P₁ s₁ χ
abbrev Pres₂ := pressure Q J₂ D₂ place₂ P₂ s₂ χ
abbrev PresJ := pressure Q (Sum J₁ J₂) (Sum D₁ D₂) (Sum.elim place₁ place₂) (joint P₁ P₂) (Sum.elim s₁ s₂) χ
abbrev r₁ := rate Q J₁ D₁ place₁ P₁ s₁ χ
abbrev r₂ := rate Q J₂ D₂ place₂ P₂ s₂ χ
abbrev rJ := rate Q (Sum J₁ J₂) (Sum D₁ D₂) (Sum.elim place₁ place₂) (joint P₁ P₂) (Sum.elim s₁ s₂) χ

lemma mono_at
    (hMono : IsEmpty Marker ∨ monomialLinear J₁ D₁ P₁ ∨ monomialLinear J₂ D₂ P₂)
    (N : Nat) (tot : Sum D₁ D₂ → Nat) (hN : 0<N)
    (h₁ : ∃ i, (P₁ N (tot ∘ Sum.inl)).2 i ≠ 0)
    (h₂ : ∃ i, (P₂ N (tot ∘ Sum.inr)).2 i ≠ 0) :
    (∃ k₀, ∀ i, (P₁ N (tot ∘ Sum.inl)).2 i =
      MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ ((P₁ N (tot ∘ Sum.inl)).2 i))) ∨
    (∃ k₀, ∀ i, (P₂ N (tot ∘ Sum.inr)).2 i =
      MvPowerSeries.monomial k₀ (MvPowerSeries.coeff k₀ ((P₂ N (tot ∘ Sum.inr)).2 i))) := by
  rcases hMono with he | hL | hR
  · exact Or.inl (mono_exists P₁ (Or.inl he) N _ hN h₁)
  · exact Or.inl (mono_exists P₁ (Or.inr hL) N _ hN h₁)
  · exact Or.inr (mono_exists P₂ (Or.inr hR) N _ hN h₂)

include hQ hsep in
lemma pressure_upper
    (hMono : IsEmpty Marker ∨ monomialLinear J₁ D₁ P₁ ∨ monomialLinear J₂ D₂ P₂)
    (hn₁ : Pres₁ Q place₁ P₁ s₁ χ ≠ ⊥) (hn₂ : Pres₂ Q place₂ P₂ s₂ χ ≠ ⊥) :
    PresJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ ≤ Pres₁ Q place₁ P₁ s₁ χ + Pres₂ Q place₂ P₂ s₂ χ := by
  apply iSup_le; intro n
  apply iSup_le; intro tot
  apply iSup_le; intro k
  apply iSup_le; intro had
  obtain ⟨hpos,hstrict,hnonzero,C,hCt,hCk⟩ := had
  have hpoint : ∀ i, ∃ k₁ k₂, k₁+k₂=k i ∧
      nonzero J₁ (extract J₁ (P₁ (n i) (tot i ∘ Sum.inl)) k₁) ∧
      nonzero J₂ (extract J₂ (P₂ (n i) (tot i ∘ Sum.inr)) k₂) ∧
      extract (Sum J₁ J₂) (joint P₁ P₂ (n i) (tot i)) (k i) =
        separateProduct J₁ J₂ K (extract J₁ (P₁ (n i) (tot i ∘ Sum.inl)) k₁)
          (extract J₂ (P₂ (n i) (tot i ∘ Sum.inr)) k₂) := by
    intro i
    obtain ⟨h₁,h₂⟩ := joint_series_nonzero _ _ _ (hnonzero i)
    exact split _ _ _ (mono_at P₁ P₂ hMono (n i) (tot i) (hpos i) h₁ h₂) (hnonzero i)
  choose k₁ k₂ hk hnon₁ hnon₂ hfactor using hpoint
  have had₁ : admissible J₁ D₁ P₁ n (fun i => tot i ∘ Sum.inl) k₁ := by
    refine ⟨hpos,hstrict,hnon₁,C,fun i d => hCt i (Sum.inl d),?_⟩
    intro i m
    have hh := congrArg (fun z : MarkExp (Marker:=Marker) => z m) (hk i)
    simp only [Finsupp.add_apply] at hh
    exact (Nat.le_add_right _ _).trans (hh.le.trans (hCk i m))
  have had₂ : admissible J₂ D₂ P₂ n (fun i => tot i ∘ Sum.inr) k₂ := by
    refine ⟨hpos,hstrict,hnon₂,C,fun i d => hCt i (Sum.inr d),?_⟩
    intro i m
    have hh := congrArg (fun z : MarkExp (Marker:=Marker) => z m) (hk i)
    simp only [Finsupp.add_apply] at hh
    exact (Nat.le_add_left _ _).trans (hh.le.trans (hCk i m))
  have hs : ∀ i, rJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ (n i) (tot i) (k i) =
      r₁ Q place₁ P₁ s₁ χ (n i) (tot i ∘ Sum.inl) (k₁ i) +
        r₂ Q place₂ P₂ s₂ χ (n i) (tot i ∘ Sum.inr) (k₂ i) := by
    intro i
    rw [← hk i]
    apply rate_sum Q place₁ place₂ P₁ P₂ s₁ s₂ χ hQ hsep _ _ _ _ (hnon₁ i) (hnon₂ i)
    rw [hk i]
    exact hfactor i
  simp_rw [hs]
  have hL : limsup (fun i => r₁ Q place₁ P₁ s₁ χ (n i) (tot i ∘ Sum.inl) (k₁ i)) atTop ≤ Pres₁ Q place₁ P₁ s₁ χ :=
    le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le k₁ (le_iSup (fun _ : admissible J₁ D₁ P₁ n (fun i => tot i ∘ Sum.inl) k₁ => _) had₁)))
  have hR : limsup (fun i => r₂ Q place₂ P₂ s₂ χ (n i) (tot i ∘ Sum.inr) (k₂ i)) atTop ≤ Pres₂ Q place₂ P₂ s₂ χ :=
    le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le k₂ (le_iSup (fun _ : admissible J₂ D₂ P₂ n (fun i => tot i ∘ Sum.inr) k₂ => _) had₂)))
  apply EReal.le_add_of_forall_gt (Or.inl hn₁) (Or.inr hn₂)
  intro a ha b hb
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_lt_of_limsup_lt (hL.trans_lt ha),eventually_lt_of_limsup_lt (hR.trans_lt hb)] with i hi hj
  exact (add_le_add hi.le hj.le)

end
end PressureFactor
end Sect

namespace Sect
namespace PressureFactor
open Filter
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]
variable {J₁ J₂ D₁ D₂ : Type}
variable [Fintype J₁] [Fintype J₂] [Fintype D₁] [Fintype D₂]
variable (Q : QType K)
variable (place₁ : J₁ → Point) (place₂ : J₂ → Point)
variable (P₁ : Nat → (D₁ → Nat) → Tensor J₁ (Series (K:=K) (Marker:=Marker)))
variable (P₂ : Nat → (D₂ → Nat) → Tensor J₂ (Series (K:=K) (Marker:=Marker)))
variable (s₁ : D₁ → ℝ) (s₂ : D₂ → ℝ) (χ : Marker → ℝ)
variable (hQ : QProps Q)
variable (hsep : ∀ (A : Tensor J₁ K) (B : Tensor J₂ K),
    Q (Sum J₁ J₂) (Sum.elim place₁ place₂) (separateProduct J₁ J₂ K A B) =
      Q J₁ place₁ A + Q J₂ place₂ B)

lemma all_lengths_above (hRep : repeatable Q J₁ D₁ place₁ P₁ s₁ χ)
    {a : EReal} (ha : a < pressure Q J₁ D₁ place₁ P₁ s₁ χ) :
    ∃ (M C : Nat), ∀ N, M ≤ N → ∃ (tot : D₁ → Nat) (k : MarkExp (Marker:=Marker)),
      0<N ∧ nonzero J₁ (extract J₁ (P₁ N tot) k) ∧
      (∀ d, tot d ≤ C*N) ∧ (∀ m, k m ≤ C*N) ∧
      a < rate Q J₁ D₁ place₁ P₁ s₁ χ N tot k := by
  rw [hRep.1] at ha
  simp only [lt_iSup_iff] at ha
  obtain ⟨N,tot,k,hgood,hval⟩ := ha
  obtain ⟨N₀,t,k',had,hlim⟩ := hRep.2.1 N tot k hgood.1 hgood.2
  obtain ⟨hpos,_,hnon,C,hCt,hCk⟩ := had
  obtain ⟨i₀,hi₀⟩ := Filter.eventually_atTop.mp
    (eventually_lt_of_lt_liminf (hval.trans_le hlim))
  refine ⟨N₀+i₀,C,fun m hm => ?_⟩
  have heq : N₀+(m-N₀)=m := by omega
  have hle : i₀ ≤ m-N₀ := by omega
  refine ⟨t (m-N₀),k' (m-N₀),?_,?_,?_,?_,?_⟩
  · simpa only [heq] using hpos (m-N₀)
  · simpa only [heq] using hnon (m-N₀)
  · simpa only [heq] using hCt (m-N₀)
  · simpa only [heq] using hCk (m-N₀)
  · simpa only [heq] using hi₀ (m-N₀) hle

include hQ hsep in
lemma pressure_lower_left
    (hMono : IsEmpty Marker ∨ monomialLinear J₁ D₁ P₁ ∨ monomialLinear J₂ D₂ P₂)
    (hRep : repeatable Q J₁ D₁ place₁ P₁ s₁ χ) :
    Pres₁ Q place₁ P₁ s₁ χ + Pres₂ Q place₂ P₂ s₂ χ ≤ PresJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ := by
  apply EReal.add_le_of_forall_lt
  intro a ha b hb
  obtain ⟨M,C,hM⟩ := all_lengths_above Q place₁ P₁ s₁ χ hRep ha
  change b < pressure Q J₂ D₂ place₂ P₂ s₂ χ at hb
  simp only [pressure,lt_iSup_iff] at hb
  obtain ⟨n,t,k,had,hval⟩ := hb
  obtain ⟨hpos,hstrict,hnon,D,hDt,hDk⟩ := had
  let n' := fun i => n (i+M)
  have hbound : ∀ i, M ≤ n' i := by
    intro i
    exact (Nat.le_add_left _ _).trans hstrict.le_apply
  choose t₁ k₁ hp₁ hnon₁ hCt hCk hval₁ using fun i => hM (n' i) (hbound i)
  let tJ : Nat → Sum D₁ D₂ → Nat := fun i => Sum.elim (t₁ i) (t (i+M))
  let kJ : Nat → MarkExp (Marker:=Marker) := fun i => k₁ i + k (i+M)
  have hfact : ∀ i, extract (Sum J₁ J₂) (joint P₁ P₂ (n' i) (tJ i)) (kJ i) =
    separateProduct J₁ J₂ K (extract J₁ (P₁ (n' i) (t₁ i)) (k₁ i))
      (extract J₂ (P₂ (n' i) (t (i+M))) (k (i+M))) := by
    intro i
    have h₁ := series_nonzero _ _ (hnon₁ i)
    have h₂ := series_nonzero _ _ (hnon (i+M))
    exact combine _ _ _ _
      (mono_at P₁ P₂ hMono (n' i) (tJ i) (hp₁ i) h₁ h₂) (hnon₁ i) (hnon (i+M))
  have hadJ : admissible (Sum J₁ J₂) (Sum D₁ D₂) (joint P₁ P₂) n' tJ kJ := by
    refine ⟨hp₁,?_,?_,C+D,?_,?_⟩
    · exact hstrict.comp (strictMono_nat_of_lt_succ (fun i => by omega))
    · intro i; rw [hfact i,separate_nonzero]; exact ⟨hnon₁ i,hnon (i+M)⟩
    · intro i d
      cases d with
      | inl d => exact (hCt i d).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      | inr d => exact (hDt (i+M) d).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · intro i m
      change k₁ i m + k (i+M) m ≤ (C+D)*n' i
      rw [Nat.add_mul]
      exact Nat.add_le_add (hCk i m) (hDk (i+M) m)
  have hrs : ∀ i, rJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ (n' i) (tJ i) (kJ i) =
      r₁ Q place₁ P₁ s₁ χ (n' i) (t₁ i) (k₁ i) +
        r₂ Q place₂ P₂ s₂ χ (n' i) (t (i+M)) (k (i+M)) := by
    intro i
    exact rate_sum Q place₁ place₂ P₁ P₂ s₁ s₂ χ hQ hsep (n' i) (tJ i) _ _ (hnon₁ i) (hnon (i+M)) (hfact i)
  have hfreq : ∃ᶠ i : Nat in atTop, b < r₂ Q place₂ P₂ s₂ χ (n' i) (t (i+M)) (k (i+M)) := by
    have h := frequently_lt_of_lt_limsup (f := atTop) (u := fun i => r₂ Q place₂ P₂ s₂ χ (n i) (t i) (k i)) (h := hval)
    rw [Filter.frequently_atTop] at h ⊢
    intro i
    obtain ⟨j,hj,hj'⟩ := h (i+M)
    refine ⟨j-M,by omega,?_⟩
    have heq : j-M+M=j := by omega
    simpa only [n',heq] using hj'
  have hL : a+b ≤ limsup (fun i => rJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ (n' i) (tJ i) (kJ i)) atTop := by
    refine le_limsup_of_frequently_le ?_
    exact hfreq.mono (fun i hi => (add_le_add (hval₁ i).le hi.le).trans (hrs i).ge)
  exact hL.trans (le_iSup_of_le n' (le_iSup_of_le tJ (le_iSup_of_le kJ (le_iSup (fun _ : admissible (Sum J₁ J₂) (Sum D₁ D₂) (joint P₁ P₂) n' tJ kJ => _) hadJ))))

end
end PressureFactor
end Sect

namespace Sect
namespace PressureFactor
open Filter
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]
variable {J D : Type} [Fintype J] [Fintype D]

lemma pre_zero_entry (loc : D → J) (B : Input (K:=K) (Marker:=Marker) J D)
    (i₀ : (j : J) → Fin (B.1 j))
    (h : MvPowerSeries.constantCoeff (B.2 i₀ (fun _ => 0)) = 1)
    (N : Nat) :
    ∃ i, (extract J (pre J D loc B N (fun _ => 0)) 0).2 i = 1 := by
  let Index (j : J) := (Fin N → Fin (B.1 j)) ×
    ((d : {d : D // loc d = j}) →
      {v : Fin N → Fin (0+1) // Finset.sum Finset.univ (fun h => (v h).val) = 0})
  letI (j : J) : Fintype (Index j) := Fintype.ofFinite _
  let idx (j : J) : Index j :=
    ⟨fun _ => i₀ j, fun _ => ⟨fun _ => 0,by simp⟩⟩
  let i (j : J) : Fin (Fintype.card (Index j)) := Fintype.equivFin (Index j) (idx j)
  refine ⟨i,?_⟩
  change MvPowerSeries.coeff 0
    (Finset.prod Finset.univ (fun a : Fin N =>
      B.2 (fun j => ((Fintype.equivFin (Index j)).symm (i j)).1 a)
        (fun d => (((Fintype.equivFin (Index (loc d))).symm (i (loc d))).2 ⟨d,rfl⟩).val a |>.val))) = 1
  simp only [i, Equiv.symm_apply_apply, idx]
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  simp [h]

lemma pressure_nonbot_from_zero (Q : QType K) (place : J → Point)
    (P : Nat → (D → Nat) → Tensor J (Series (K:=K) (Marker:=Marker)))
    (s : D → ℝ) (χ : Marker → ℝ)
    (hw : ∀ N, 0<N → ∃ i, (extract J (P N (fun _ => 0)) 0).2 i = 1)
    (hq : ∀ A : Tensor J K, (∃ i, A.2 i = 1) → 0 ≤ Q J place A) :
    pressure Q J D place P s χ ≠ ⊥ := by
  have had : admissible J D P (fun i => i+1) (fun _ _ => 0) (fun _ => 0) := by
    refine ⟨fun i => Nat.succ_pos _,strictMono_nat_of_lt_succ (fun i => by omega),?_,0,?_,?_⟩
    · intro i
      obtain ⟨x,hx⟩ := hw (i+1) (Nat.succ_pos _)
      exact ⟨x,by rw [hx]; exact one_ne_zero⟩
    · simp
    · simp
  have hRate : ∀ i : Nat, 0 ≤ rate Q J D place P s χ (i+1) (fun _ => 0) 0 := by
    intro i
    unfold rate
    have hscore : score D s χ (fun _ => 0) 0 = 0 := by simp [score]
    rw [hscore,EReal.coe_zero,add_zero]
    exact EReal.div_nonneg (hq _ (hw (i+1) (Nat.succ_pos _))) (by positivity)
  have hL : 0 ≤ limsup (fun i : Nat => rate Q J D place P s χ (i+1) (fun _ => 0) 0) atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall hRate).frequently
  have hp : 0 ≤ pressure Q J D place P s χ := hL.trans
    (le_iSup_of_le (fun i : Nat => i+1) (le_iSup_of_le (fun _ _ => 0) (le_iSup_of_le (fun _ => 0) (le_iSup (fun _ : admissible J D P (fun i => i+1) (fun _ _ => 0) (fun _ => 0) => _) had))))
  exact ((EReal.bot_lt_coe (0 : ℝ)).trans_le hp).ne'

end
end PressureFactor
end Sect

namespace Sect
namespace PressureFactor
open Filter
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]
variable {J₁ J₂ D₁ D₂ : Type}
variable [Fintype J₁] [Fintype J₂] [Fintype D₁] [Fintype D₂]
variable (Q : QType K)
variable (place₁ : J₁ → Point) (place₂ : J₂ → Point)
variable (P₁ : Nat → (D₁ → Nat) → Tensor J₁ (Series (K:=K) (Marker:=Marker)))
variable (P₂ : Nat → (D₂ → Nat) → Tensor J₂ (Series (K:=K) (Marker:=Marker)))
variable (s₁ : D₁ → ℝ) (s₂ : D₂ → ℝ) (χ : Marker → ℝ)
variable (hQ : QProps Q)
variable (hsep : ∀ (A : Tensor J₁ K) (B : Tensor J₂ K),
    Q (Sum J₁ J₂) (Sum.elim place₁ place₂) (separateProduct J₁ J₂ K A B) =
      Q J₁ place₁ A + Q J₂ place₂ B)

include hQ hsep in
lemma pressure_lower_right
    (hMono : IsEmpty Marker ∨ monomialLinear J₁ D₁ P₁ ∨ monomialLinear J₂ D₂ P₂)
    (hRep : repeatable Q J₂ D₂ place₂ P₂ s₂ χ) :
    Pres₁ Q place₁ P₁ s₁ χ + Pres₂ Q place₂ P₂ s₂ χ ≤ PresJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ := by
  apply EReal.add_le_of_forall_lt
  intro a ha b hb
  obtain ⟨M,C,hM⟩ := all_lengths_above Q place₂ P₂ s₂ χ hRep hb
  change a < pressure Q J₁ D₁ place₁ P₁ s₁ χ at ha
  simp only [pressure,lt_iSup_iff] at ha
  obtain ⟨n,t,k,had,hval⟩ := ha
  obtain ⟨hpos,hstrict,hnon,D,hDt,hDk⟩ := had
  let n' := fun i => n (i+M)
  have hbound : ∀ i, M ≤ n' i := by
    intro i
    exact (Nat.le_add_left _ _).trans hstrict.le_apply
  choose t₂ k₂ hp₂ hnon₂ hCt hCk hval₂ using fun i => hM (n' i) (hbound i)
  let tJ : Nat → Sum D₁ D₂ → Nat := fun i => Sum.elim (t (i+M)) (t₂ i)
  let kJ : Nat → MarkExp (Marker:=Marker) := fun i => k (i+M) + k₂ i
  have hfact : ∀ i, extract (Sum J₁ J₂) (joint P₁ P₂ (n' i) (tJ i)) (kJ i) =
    separateProduct J₁ J₂ K (extract J₁ (P₁ (n' i) (t (i+M))) (k (i+M)))
      (extract J₂ (P₂ (n' i) (t₂ i)) (k₂ i)) := by
    intro i
    have h₁ := series_nonzero _ _ (hnon (i+M))
    have h₂ := series_nonzero _ _ (hnon₂ i)
    exact combine _ _ _ _
      (mono_at P₁ P₂ hMono (n' i) (tJ i) (hp₂ i) h₁ h₂) (hnon (i+M)) (hnon₂ i)
  have hadJ : admissible (Sum J₁ J₂) (Sum D₁ D₂) (joint P₁ P₂) n' tJ kJ := by
    refine ⟨hp₂,?_,?_,D+C,?_,?_⟩
    · exact hstrict.comp (strictMono_nat_of_lt_succ (fun i => by omega))
    · intro i; rw [hfact i,separate_nonzero]; exact ⟨hnon (i+M),hnon₂ i⟩
    · intro i d
      cases d with
      | inl d => exact (hDt (i+M) d).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      | inr d => exact (hCt i d).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · intro i m
      change k (i+M) m + k₂ i m ≤ (D+C)*n' i
      rw [Nat.add_mul]
      exact Nat.add_le_add (hDk (i+M) m) (hCk i m)
  have hrs : ∀ i, rJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ (n' i) (tJ i) (kJ i) =
      r₁ Q place₁ P₁ s₁ χ (n' i) (t (i+M)) (k (i+M)) +
        r₂ Q place₂ P₂ s₂ χ (n' i) (t₂ i) (k₂ i) := by
    intro i
    exact rate_sum Q place₁ place₂ P₁ P₂ s₁ s₂ χ hQ hsep (n' i) (tJ i) _ _ (hnon (i+M)) (hnon₂ i) (hfact i)
  have hfreq : ∃ᶠ i : Nat in atTop, a < r₁ Q place₁ P₁ s₁ χ (n' i) (t (i+M)) (k (i+M)) := by
    have h := frequently_lt_of_lt_limsup (f := atTop) (u := fun i => r₁ Q place₁ P₁ s₁ χ (n i) (t i) (k i)) (h := hval)
    rw [Filter.frequently_atTop] at h ⊢
    intro i
    obtain ⟨j,hj,hj'⟩ := h (i+M)
    refine ⟨j-M,by omega,?_⟩
    have heq : j-M+M=j := by omega
    simpa only [n',heq] using hj'
  have hL : a+b ≤ limsup (fun i => rJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ (n' i) (tJ i) (kJ i)) atTop := by
    refine le_limsup_of_frequently_le ?_
    exact hfreq.mono (fun i hi => (add_le_add hi.le (hval₂ i).le).trans (hrs i).ge)
  exact hL.trans (le_iSup_of_le n' (le_iSup_of_le tJ (le_iSup_of_le kJ (le_iSup (fun _ : admissible (Sum J₁ J₂) (Sum D₁ D₂) (joint P₁ P₂) n' tJ kJ => _) hadJ))))

include hQ hsep in
lemma pressure_add
    (hMono : IsEmpty Marker ∨ monomialLinear J₁ D₁ P₁ ∨ monomialLinear J₂ D₂ P₂)
    (hrep : repeatable Q J₁ D₁ place₁ P₁ s₁ χ ∨ repeatable Q J₂ D₂ place₂ P₂ s₂ χ)
    (hn₁ : Pres₁ Q place₁ P₁ s₁ χ ≠ ⊥) (hn₂ : Pres₂ Q place₂ P₂ s₂ χ ≠ ⊥) :
    PresJ Q place₁ place₂ P₁ P₂ s₁ s₂ χ = Pres₁ Q place₁ P₁ s₁ χ + Pres₂ Q place₂ P₂ s₂ χ := by
  apply le_antisymm (pressure_upper Q place₁ place₂ P₁ P₂ s₁ s₂ χ hQ hsep hMono hn₁ hn₂)
  rcases hrep with h | h
  · exact pressure_lower_left Q place₁ place₂ P₁ P₂ s₁ s₂ χ hQ hsep hMono h
  · exact pressure_lower_right Q place₁ place₂ P₁ P₂ s₁ s₂ χ hQ hsep hMono h

end
end PressureFactor
end Sect

namespace SectAssembly
open Sect SectBlock
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {Marker : Type} [Fintype Marker]
variable {Q : QType K} (hr : QRegroup Q) (hp : QProps Q) (ho : QOps Q)
variable {J : Type} [Fintype J] (x : J → Point)

include hr ho in
theorem eval_emb {T U : Tensor J K} (h : Emb T U) : Q J x T ≤ Q J x U := by
  obtain ⟨e,he⟩ := h
  exact SectRestriction.allplace_subsample hr ho x U T e (fun i => (he i).symm)

include hr ho in
theorem eval_iso {T U : Tensor J K} (h : Iso T U) : Q J x T = Q J x U := by
  obtain ⟨e,he⟩ := h
  exact (SectRestriction.coordinate_equiv hr ho x T U (fun j => (e j).symm)
    (fun i => by rw [← he (fun j => (e j).symm (i j))]; simp)).symm

include hr hp ho in
theorem plain_pressure [IsEmpty Marker] (T : Tensor J K) (hn : nonzero J T) :
    pressure Q J Empty x (pre J Empty Empty.elim (plainInput (Marker:=Marker) T))
      (fun _ => 0) (fun _ => 0) = Q J x T := by
  let P := pre J Empty Empty.elim (plainInput (Marker:=Marker) T)
  let a : Empty → Nat := fun _ => 0
  let k : MarkExp (Marker:=Marker) := 0
  let z := (Q J x T).toReal
  have hf := SectRestriction.Q_ne_top_bot hp x T hn
  have hz : (z : EReal) = Q J x T := EReal.coe_toReal hf.1 hf.2
  have hpow : ∀ n : ℕ, 0 < n →
      nonzero J (extract J (P n a) k) ∧ Q J x (extract J (P n a) k) = (((n:ℝ)*z:ℝ):EReal) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro _
      by_cases h : n = 0
      · subst n
        obtain ⟨e,he⟩ := plainOneIso T k a
        have heq := eval_iso hr ho x (plainOneIso T k a)
        refine ⟨?_,?_⟩
        · exact extract_nonzero_of_emb ⟨fun j => (e j).toEmbedding,he⟩ hn
        · simpa [P,one_mul] using heq.symm.trans hz.symm
      · have hn' : 0 < n := by omega
        obtain ⟨hne,hval⟩ := ih hn'
        have h1 := plainOneIso T k a
        have hne1 : nonzero J (extract J (P 1 a) k) := by
          obtain ⟨e,he⟩ := h1
          exact extract_nonzero_of_emb ⟨fun j => (e j).toEmbedding,he⟩ hn
        have hval1 := (eval_iso hr ho x h1).symm
        have hiso := noDegBlockIso Empty.elim (plainInput (Marker:=Marker) T) n 1 a a k k
        have ha : a+a=a := by funext d; exact isEmptyElim d
        have hk : k+k=k := by simp [k]
        rw [ha,hk] at hiso
        have heq := (eval_iso hr ho x hiso).symm
        rw [(hp J x).2.2.1, hval,hval1, ← hz,← EReal.coe_add] at heq
        obtain ⟨e,he⟩ := hiso
        refine ⟨extract_nonzero_of_emb ⟨fun j => (e j).toEmbedding,he⟩
          (SectBlock.product_nonzero hne hne1),?_⟩
        simpa [P,Nat.cast_succ,add_mul] using heq
  apply SectNumeric.pressure_constant Q x P (fun _ => 0) (fun _ => 0)
  · intro n b l h
    have hb : b=a := by funext d; exact isEmptyElim d
    have hl : l=k := by ext m; exact isEmptyElim m
    subst b; subst l
    unfold rate
    rw [(hpow n h.1).2, ← hz]
    have hs : score Empty (fun _ => 0) (fun _ => 0) a k = 0 := by simp [score]
    rw [hs,EReal.coe_zero,add_zero,← EReal.coe_div]
    congr 1
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast h.1.ne']
  · refine ⟨fun i => i+1,fun _ => a,fun _ => k,fun i => Nat.succ_pos _,
        strictMono_nat_of_lt_succ (fun i => by omega),fun i => (hpow (i+1) (by omega)).1,0,?_,?_⟩
    · intro i d; exact isEmptyElim d
    · intro i m; exact isEmptyElim m

include hr hp ho in
theorem repeat_family {R F : Type} [Fintype R] [Fintype F] (origin : J)
    (loc : R ⊕ F → J) (B : FamilyData (K:=K) (Marker:=Marker) J R F origin)
    (hv : valid J R F origin B) (s : R ⊕ F → ℝ) (χ : Marker → ℝ)
    (h : IsEmpty Marker ∨ monomialLinear J (R ⊕ F) (sectors J R F origin loc B)) :
    repeatable Q J (R ⊕ F) x (sectors J R F origin loc B) s χ := by
  let D := R ⊕ F
  let P := sectors J R F origin loc B
  let S (N : ℕ) (a : D → ℕ) (k : MarkExp (Marker:=Marker)) := extract J (P N a) k
  have hblock : ∀ N M a b k l, 0 < N → 0 < M →
      nonzero J (S N a k) → nonzero J (S M b l) →
      nonzero J (S (N+M) (a+b) (k+l)) ∧
      Q J x (S N a k) + Q J x (S M b l) ≤ Q J x (S (N+M) (a+b) (k+l)) := by
    intro N M a b k l hn hm hna hmb
    have emb := blockEmb_repeatable loc (family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2)
      h N M a b k l hn hm hna hmb
    refine ⟨extract_nonzero_of_emb emb (SectBlock.product_nonzero hna hmb),?_⟩
    simpa only [(hp J x).2.2.1] using eval_emb hr ho x emb
  apply SectNumeric.repeatable_of_product_lower Q x P s χ hp
  intro N a k hg
  let z := (Q J x (S N a k)).toReal
  have hf := SectRestriction.Q_ne_top_bot hp x _ hg.2
  have hz : (z:EReal) = Q J x (S N a k) := EReal.coe_toReal hf.1 hf.2
  have hq : ∀ q : ℕ, 0 < q → nonzero J (S (q*N) (q • a) (q • k)) ∧
      (((q:ℝ)*z:ℝ):EReal) ≤ Q J x (S (q*N) (q • a) (q • k)) := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      intro hq'
      by_cases hq0 : q = 0
      · subst q
        simp only [Nat.zero_add,Nat.one_mul,one_nsmul,Nat.cast_one,one_mul,hz]
        exact ⟨hg.2,le_rfl⟩
      · have qpos : 0 < q := by omega
        obtain ⟨hne,hval⟩ := ih qpos
        obtain ⟨hne',hval'⟩ := hblock (q*N) N (q • a) a (q • k) k
          (Nat.mul_pos qpos hg.1) hg.1 hne hg.2
        have hh := add_le_add_right hval (Q J x (S N a k))
        rw [add_comm (Q J x (S N a k)) _, add_comm (Q J x (S N a k)) _] at hh
        have hb := hh.trans hval'
        rw [← hz,← EReal.coe_add] at hb
        simp only [Nat.succ_mul,succ_nsmul,Nat.cast_succ,add_mul,one_mul]
        exact ⟨hne',hb⟩
  refine ⟨0,0,0,?_⟩
  intro n hn
  have hdiv : 0 < n/N := Nat.div_pos hn hg.1
  obtain ⟨hne,hval⟩ := hq (n/N) hdiv
  by_cases hrem : n%N = 0
  · have hn' : n/N*N = n := by simpa [hrem, Nat.mul_comm] using Nat.mod_add_div n N
    simp only [hrem, zero_nsmul, add_zero, Nat.cast_zero, zero_mul]
    rw [hn'] at hne hval
    exact ⟨hne,hval⟩
  · have hpos : 0 < n%N := by omega
    have hpad := padding_zero origin loc B hv (n%N)
    have hpadval : 0 ≤ Q J x (S (n%N) 0 0) := by
      have h := eval_emb hr ho x (padding_unit_emb origin loc B hv (n%N))
      rw [(hp J x).1] at h
      exact h
    obtain ⟨hfinal,hfinalval⟩ := hblock (n/N*N) (n%N) ((n/N) • a) 0 ((n/N) • k) 0
       (Nat.mul_pos hdiv hg.1) hpos hne hpad
    have hv' := (add_le_add hval hpadval).trans hfinalval
    have hn' : n/N*N + n%N = n := by simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n N
    simp only [nsmul_zero, add_zero, mul_zero]
    rw [hn',add_zero,add_zero] at hfinal hfinalval
    exact ⟨hfinal, by simpa only [add_zero, hn'] using hv'⟩

include hr hp ho in
theorem family_add {J₁ J₂ R₁ R₂ F₁ F₂ : Type}
    [Fintype J₁] [Fintype J₂] [Fintype R₁] [Fintype R₂] [Fintype F₁] [Fintype F₂]
    (o₁ : J₁) (o₂ : J₂) (x₁ : J₁ → Point) (x₂ : J₂ → Point)
    (l₁ : R₁ ⊕ F₁ → J₁) (l₂ : R₂ ⊕ F₂ → J₂)
    (B₁ : FamilyData (K:=K) (Marker:=Marker) J₁ R₁ F₁ o₁)
    (B₂ : FamilyData (K:=K) (Marker:=Marker) J₂ R₂ F₂ o₂)
    (hv₁ : valid J₁ R₁ F₁ o₁ B₁) (hv₂ : valid J₂ R₂ F₂ o₂ B₂)
    (s₁ : R₁ ⊕ F₁ → ℝ) (s₂ : R₂ ⊕ F₂ → ℝ) (χ : Marker → ℝ)
    (hm : IsEmpty Marker ∨ monomialLinear J₁ (R₁ ⊕ F₁) (sectors J₁ R₁ F₁ o₁ l₁ B₁) ∨
      monomialLinear J₂ (R₂ ⊕ F₂) (sectors J₂ R₂ F₂ o₂ l₂ B₂)) :
    let P₁ := sectors J₁ R₁ F₁ o₁ l₁ B₁
    let P₂ := sectors J₂ R₂ F₂ o₂ l₂ B₂
    let joint := fun n a => separateProduct J₁ J₂ _ (P₁ n (a ∘ Sum.inl)) (P₂ n (a ∘ Sum.inr))
    pressure Q (J₁ ⊕ J₂) ((R₁ ⊕ F₁) ⊕ (R₂ ⊕ F₂)) (Sum.elim x₁ x₂) joint (Sum.elim s₁ s₂) χ =
      pressure Q J₁ (R₁ ⊕ F₁) x₁ P₁ s₁ χ + pressure Q J₂ (R₂ ⊕ F₂) x₂ P₂ s₂ χ := by
  dsimp only
  apply Sect.PressureFactor.pressure_add Q x₁ x₂ _ _ s₁ s₂ χ hp (SectRestriction.Q_separate hr hp ho x₁ x₂) hm
  · rcases hm with hem | hm | hm
    · exact Or.inl (repeat_family hr hp ho x₁ o₁ l₁ B₁ hv₁ s₁ χ (Or.inl hem))
    · exact Or.inl (repeat_family hr hp ho x₁ o₁ l₁ B₁ hv₁ s₁ χ (Or.inr hm))
    · exact Or.inr (repeat_family hr hp ho x₂ o₂ l₂ B₂ hv₂ s₂ χ (Or.inr hm))
  · apply Sect.PressureFactor.pressure_nonbot_from_zero Q x₁ _ s₁ χ
    · intro N _
      obtain ⟨e,he⟩ := padding_unit_emb o₁ l₁ B₁ hv₁ N
      exact ⟨fun j => e j 0,he (fun _ => 0)⟩
    · intro T h
      obtain ⟨i,hi⟩ := h
      exact SectRestriction.positive_unit_subprojection hr hp ho x₁ T i hi
  · apply Sect.PressureFactor.pressure_nonbot_from_zero Q x₂ _ s₂ χ
    · intro N _
      obtain ⟨e,he⟩ := padding_unit_emb o₂ l₂ B₂ hv₂ N
      exact ⟨fun j => e j 0,he (fun _ => 0)⟩
    · intro T h
      obtain ⟨i,hi⟩ := h
      exact SectRestriction.positive_unit_subprojection hr hp ho x₂ T i hi

end
end SectAssembly

theorem SectorPressureRepetitionAndAdditivity : (
∀ (K : Type*) [_root_.Field K],
  let Point := _root_.Real × _root_.Real
  let Tensor (J : Type) (C : Type _) := Σ dim : J → _root_.Nat, ((j : J) → _root_.Fin (dim j)) → C
  let nonzero (J : Type) (T : Tensor J K) : Prop := ∃ i, T.2 i ≠ 0
  let unit (J : Type) : Tensor J K := ⟨fun _ => 1, fun _ => 1⟩
  let product (J : Type) (T U : Tensor J K) : Tensor J K :=
    ⟨fun j => T.1 j * U.1 j, fun i =>
      T.2 (fun j => (_root_.finProdFinEquiv.symm (i j)).1) *
      U.2 (fun j => (_root_.finProdFinEquiv.symm (i j)).2)⟩
  let separateProduct (J L : Type) (C : Type _) [_root_.Mul C]
      (T : Tensor J C) (U : Tensor L C) : Tensor (_root_.Sum J L) C :=
    ⟨_root_.Sum.elim T.1 U.1, fun i =>
      T.2 (fun j => i (_root_.Sum.inl j)) * U.2 (fun l => i (_root_.Sum.inr l))⟩
  let regroup (J L : Type) [_root_.Fintype J] (f : J → L) (T : Tensor J K) : Tensor L K :=
    let Block (l : L) := (j : {j : J // f j = l}) → _root_.Fin (T.1 j.val)
    letI (l : L) : _root_.Fintype (Block l) := _root_.Fintype.ofFinite _
    let decode (l : L) := (_root_.Fintype.equivFin (Block l)).symm
    ⟨fun l => _root_.Fintype.card (Block l),
      fun i => T.2 (fun j => decode (f j) (i (f j)) ⟨j, rfl⟩)⟩
  let directSum (J : Type) [_root_.Fintype J] (T U : Tensor J K) : Tensor J K :=
    ⟨fun j => T.1 j + U.1 j, fun i =>
      if h : ∀ j, (i j).val < T.1 j then
        T.2 (fun j => _root_.Fin.castLT (i j) (h j))
      else if h : ∀ j, T.1 j ≤ (i j).val then
        U.2 (fun j => _root_.Fin.subNat (T.1 j)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (i j)) (h j))
      else 0⟩
  let scaleCoeff (J : Type) (c : K) (T : Tensor J K) : Tensor J K := ⟨T.1, fun i => c * T.2 i⟩
  let scalePlace (J : Type) (a : _root_.Real) (x : J → Point) : J → Point :=
    fun j => (a * (x j).1, a * (x j).2)
  let width (J : Type) [_root_.Fintype J] (x : J → Point) : _root_.Real :=
    if h : (_root_.Finset.univ : _root_.Finset J).Nonempty then
      (1 / 2) * _root_.intervalIntegral
        (fun θ => _root_.Finset.sup' (_root_.Finset.univ : _root_.Finset J) h
          (fun j => (x j).1 * _root_.Real.cos θ + (x j).2 * _root_.Real.sin θ))
        0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
    else 0
  let LocalMaps (J : Type) (T U : Tensor J K) :=
    (j : J) → _root_.Matrix (_root_.Fin (U.1 j)) (_root_.Fin (T.1 j)) K
  let takesTo (J : Type) [_root_.Fintype J] (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
    letI : _root_.DecidableEq J := _root_.Classical.decEq J
    ∀ y, U.2 y = _root_.Finset.sum _root_.Finset.univ (fun x =>
      T.2 x * _root_.Finset.prod _root_.Finset.univ (fun j => L j (y j) (x j)))
  let integralMaps (J : Type) (v : _root_.AbsoluteValue K _root_.Real)
      (T U : Tensor J K) (L : LocalMaps J T U) : Prop :=
    ∀ j y x, v (L j y x) ≤ 1
  ∀ Q : ∀ (J : Type) [_root_.Fintype J], (J → Point) → Tensor J K → _root_.EReal,
    (∀ (J L : Type) [_root_.Fintype J] [_root_.Fintype L]
        (x : J → Point) (y : L → Point) (f : J → L),
      (∀ j, y (f j) = x j) → ∀ T, Q L y (regroup J L f T) = Q J x T) →
    (∀ (J : Type) [_root_.Fintype J] (x : J → Point),
      Q J x (unit J) = 0 ∧
      (∀ T, (Q J x T = ⊥ ↔ ¬ nonzero J T) ∧ Q J x T < ⊤) ∧
      (∀ T U, Q J x (product J T U) = Q J x T + Q J x U) ∧
      (_root_.Function.Injective x → _root_.Nonempty J → ∀ T U, let w := width J x
        (0 < w →
          _root_.EReal.exp (Q J x (directSum J T U) / (w : _root_.EReal)) =
            _root_.EReal.exp (Q J x T / (w : _root_.EReal)) +
              _root_.EReal.exp (Q J x U / (w : _root_.EReal))) ∧
        (w = 0 → Q J x (directSum J T U) = _root_.Max.max (Q J x T) (Q J x U)))) →
    ((∀ (J : Type) [_root_.Fintype J] (x : J → Point),
        (_root_.Function.Injective x → ∀ T U L, takesTo J T U L → Q J x U ≤ Q J x T) ∧
        (∀ (a : _root_.Real), 0 < a → ∀ T,
          Q J (scalePlace J a x) T = (a : _root_.EReal) * Q J x T)) ∨
     (∃ (p : _root_.Nat) (v : _root_.AbsoluteValue K _root_.Real) (parameter : _root_.Real),
        _root_.Nat.Prime p ∧ 0 < parameter ∧ _root_.IsNonarchimedean v ∧
        (∀ r : _root_.Rat, v (r : K) = (_root_.padicNorm p r : _root_.Real)) ∧
        ∀ (J : Type) [_root_.Fintype J] (x : J → Point),
          (_root_.Function.Injective x → ∀ T U L,
            integralMaps J v T U L → takesTo J T U L → Q J x U ≤ Q J x T) ∧
          (∀ (c : K), c ≠ 0 → ∀ T,
            Q J x (scaleCoeff J c T) = Q J x T + ((parameter * _root_.Real.log (v c)) : _root_.EReal)))) →
    ∀ (Marker : Type) [_root_.Fintype Marker],
    letI : _root_.DecidableEq Marker := _root_.Classical.decEq Marker
    let MarkExp := _root_.Finsupp Marker _root_.Nat
    let Series := _root_.MvPowerSeries Marker K
    let Input (J D : Type) :=
      Σ dim : J → _root_.Nat, ((j : J) → _root_.Fin (dim j)) → (D → _root_.Nat) → Series
    let pre (J D : Type) [_root_.Fintype D] (loc : D → J) (B : Input J D)
        (N : _root_.Nat) (tot : D → _root_.Nat) : Tensor J Series :=
      let Index (j : J) :=
        (_root_.Fin N → _root_.Fin (B.1 j)) ×
          ((d : {d : D // loc d = j}) →
            {v : _root_.Fin N → _root_.Fin (tot d.val + 1) //
              _root_.Finset.sum _root_.Finset.univ (fun h => (v h).val) = tot d.val})
      letI (j : J) : _root_.Fintype (Index j) := _root_.Fintype.ofFinite _
      let decode (j : J) := (_root_.Fintype.equivFin (Index j)).symm
      ⟨fun j => _root_.Fintype.card (Index j), fun i =>
        _root_.Finset.prod _root_.Finset.univ (fun h : _root_.Fin N =>
          B.2 (fun j => (decode j (i j)).1 h)
            (fun d => (((decode (loc d) (i (loc d))).2 ⟨d, rfl⟩).val h).val))⟩
    let extract (J : Type) (A : Tensor J Series) (k : MarkExp) : Tensor J K :=
      ⟨A.1, fun i => _root_.MvPowerSeries.coeff k (A.2 i)⟩
    let score (D : Type) [_root_.Fintype D] (s : D → _root_.Real)
        (χ : Marker → _root_.Real) (tot : D → _root_.Nat) (k : MarkExp) : _root_.Real :=
      _root_.Finset.sum _root_.Finset.univ (fun d => s d * (tot d : _root_.Real)) +
      _root_.Finset.sum _root_.Finset.univ (fun m => χ m * (k m : _root_.Real))
    let lengthsPositive (n : _root_.Nat → _root_.Nat) := ∀ i, 0 < n i
    let admissible (J D : Type) (P : _root_.Nat → (D → _root_.Nat) → Tensor J Series)
        (n : _root_.Nat → _root_.Nat) (tot : _root_.Nat → D → _root_.Nat)
        (k : _root_.Nat → MarkExp) : Prop :=
      lengthsPositive n ∧ _root_.StrictMono n ∧
      (∀ i, nonzero J (extract J (P (n i) (tot i)) (k i))) ∧
      ∃ C : _root_.Nat, (∀ i d, tot i d ≤ C * n i) ∧ (∀ i m, k i m ≤ C * n i)
    let rate (J D : Type) [_root_.Fintype J] [_root_.Fintype D] (place : J → Point) (P : _root_.Nat → (D → _root_.Nat) → Tensor J Series)
        (s : D → _root_.Real) (χ : Marker → _root_.Real)
        (N : _root_.Nat) (tot : D → _root_.Nat) (k : MarkExp) : _root_.EReal :=
      (Q J place (extract J (P N tot) k) + (score D s χ tot k : _root_.EReal)) /
        ((N : _root_.Real) : _root_.EReal)
    let pressure (J D : Type) [_root_.Fintype J] [_root_.Fintype D] (place : J → Point) (P : _root_.Nat → (D → _root_.Nat) → Tensor J Series)
        (s : D → _root_.Real) (χ : Marker → _root_.Real) : _root_.EReal :=
      ⨆ (n : _root_.Nat → _root_.Nat) (tot : _root_.Nat → D → _root_.Nat)
        (k : _root_.Nat → MarkExp) (_ : admissible J D P n tot k),
        _root_.Filter.limsup (fun i => rate J D place P s χ (n i) (tot i) (k i)) _root_.Filter.atTop
    let monomialLinear (J D : Type) [_root_.Fintype D]
        (P : _root_.Nat → (D → _root_.Nat) → Tensor J Series) : Prop :=
      ∃ L : D → Marker → _root_.Real,
        ∀ (N : _root_.Nat), 0 < N → ∀ tot,
          (∃ i, (P N tot).2 i ≠ 0) →
          ∃ k : MarkExp,
            (∀ m, (k m : _root_.Real) =
              _root_.Finset.sum _root_.Finset.univ (fun d => L d m * (tot d : _root_.Real))) ∧
            ∀ i, (P N tot).2 i =
              _root_.MvPowerSeries.monomial k (_root_.MvPowerSeries.coeff k ((P N tot).2 i))
    let GhostIndex := {a : _root_.Nat // 0 < a}
    let lift (J : Type) [_root_.Fintype J] (place : J → Point) (w : _root_.Real)
        (A : Tensor J K) (a : GhostIndex) : _root_.Real :=
      (_root_.EReal.exp
        ((((a.val : _root_.Real) : _root_.EReal) *
          Q J (scalePlace J (1 / (a.val : _root_.Real)) place) A) / (w : _root_.EReal))).toReal
    let star (F G : GhostIndex → _root_.Real) := fun a => F a * G a
    let starPow (F : GhostIndex → _root_.Real) (r : _root_.Real) :=
      fun a => _root_.Real.rpow (F a) r
    let gh₁ (F : GhostIndex → _root_.Real) := F ⟨1, _root_.Nat.zero_lt_succ 0⟩
    let repeatable (J D : Type) [_root_.Fintype J] [_root_.Fintype D] (place : J → Point)
        (P : _root_.Nat → (D → _root_.Nat) → Tensor J Series)
        (s : D → _root_.Real) (χ : Marker → _root_.Real) : Prop :=
      pressure J D place P s χ =
        (⨆ (N : _root_.Nat) (tot : D → _root_.Nat) (k : MarkExp)
          (_ : 0 < N ∧ nonzero J (extract J (P N tot) k)), rate J D place P s χ N tot k) ∧
      (∀ (N : _root_.Nat) (tot : D → _root_.Nat) (k : MarkExp),
        0 < N → nonzero J (extract J (P N tot) k) →
        ∃ (N₀ : _root_.Nat) (tot' : _root_.Nat → D → _root_.Nat) (k' : _root_.Nat → MarkExp),
          admissible J D P (fun i => N₀ + i) tot' k' ∧
          rate J D place P s χ N tot k ≤ _root_.Filter.liminf
            (fun i => rate J D place P s χ (N₀ + i) (tot' i) (k' i)) _root_.Filter.atTop) ∧
      (∀ (L : Type) [_root_.Fintype L] (ambient : L → Point),
        (∀ j, ∃ l, ambient l = place j) →
        let w := width L ambient
        0 < w →
        _root_.EReal.exp (pressure J D place P s χ / (w : _root_.EReal)) =
          (⨆ (N : _root_.Nat) (tot : D → _root_.Nat) (k : MarkExp)
            (_ : 0 < N ∧ nonzero J (extract J (P N tot) k)),
            _root_.ENNReal.ofReal (gh₁ (starPow
              (star (lift J place w (extract J (P N tot) k))
                (fun _ => _root_.Real.exp (score D s χ tot k / w)))
              (1 / (N : _root_.Real))))))
    let Weight (R : Type) := _root_.MvPowerSeries (_root_.Sum R Marker) K
    let Tap (R : Type) := _root_.MvPolynomial (_root_.Sum R Marker) K
    let family (J R F : Type) (origin : J) [_root_.Fintype R] [_root_.Fintype F]
        (dim : J → _root_.Nat) (signal : (j : J) → _root_.Fin (dim origin) → _root_.Fin (dim j))
        (weight : _root_.Fin (dim origin) → Weight R)
        (tap : _root_.Fin (dim origin) → F → Tap R) : Input J (_root_.Sum R F) :=
      ⟨dim, fun i deg =>
        @_root_.ite Series (∀ j, j ≠ origin → i j = signal j (i origin))
          (_root_.Classical.propDecidable _) (fun k =>
            _root_.MvPowerSeries.coeff
              (_root_.Finset.sum _root_.Finset.univ
                (fun r : R => _root_.Finsupp.single (_root_.Sum.inl r : _root_.Sum R Marker)
                  (deg (_root_.Sum.inl r))) +
                _root_.Finsupp.mapDomain (fun m => (_root_.Sum.inr m : _root_.Sum R Marker)) k)
              (weight (i origin) * _root_.Finset.prod _root_.Finset.univ
                (fun f : F => (_root_.MvPolynomial.toMvPowerSeries (tap (i origin) f)) ^
                  deg (_root_.Sum.inr f)))) 0⟩
    let FamilyData (J R F : Type) (origin : J) :=
      Σ dim : J → _root_.Nat,
        ((j : J) → _root_.Fin (dim origin) → _root_.Fin (dim j)) ×
        (_root_.Fin (dim origin) → Weight R) ×
        (_root_.Fin (dim origin) → F → Tap R)
    let valid (J R F : Type) (origin : J) (B : FamilyData J R F origin) : Prop :=
      (0 < B.1 origin) ∧
      ∀ l, _root_.MvPowerSeries.constantCoeff (B.2.2.1 l) = 1
    let sectors (J R F : Type) [_root_.Fintype R] [_root_.Fintype F] (origin : J)
        (l : _root_.Sum R F → J) (B : FamilyData J R F origin) :=
      pre J (_root_.Sum R F) l (family J R F origin B.1 B.2.1 B.2.2.1 B.2.2.2)
    let legScores (R F : Type) (t : _root_.Real) (σ : R → _root_.Real) (b : F → _root_.Real) :=
      _root_.Sum.elim (fun r => -σ r / t) (fun f => b f / t)
    (∀ (J : Type) [_root_.Fintype J] (place : J → Point) (T : Tensor J K),
      nonzero J T → _root_.IsEmpty Marker →
      let B : Input J _root_.Empty := ⟨T.1, fun i _ => _root_.MvPowerSeries.C (T.2 i)⟩
      pressure J _root_.Empty place (pre J _root_.Empty _root_.Empty.elim B)
        (fun _ => 0) (fun _ => 0) = Q J place T) ∧
    (∀ (J R F : Type) [_root_.Fintype J] [_root_.Fintype R] [_root_.Fintype F]
        (origin : J) (place : J → Point) (l : _root_.Sum R F → J)
        (B : FamilyData J R F origin),
      place origin = (0, 0) → valid J R F origin B →
      ∀ (t : _root_.Real), 0 < t → ∀ (σ : R → _root_.Real) (b : F → _root_.Real)
        (χ : Marker → _root_.Real),
        let D := _root_.Sum R F
        let P := sectors J R F origin l B
        (_root_.IsEmpty Marker ∨ monomialLinear J D P) →
        repeatable J D place P (legScores R F t σ b) χ) ∧
    (∀ (J₁ J₂ R₁ F₁ R₂ F₂ : Type) [_root_.Fintype J₁] [_root_.Fintype J₂]
        [_root_.Fintype R₁] [_root_.Fintype F₁] [_root_.Fintype R₂] [_root_.Fintype F₂]
        (origin₁ : J₁) (origin₂ : J₂) (place₁ : J₁ → Point) (place₂ : J₂ → Point)
        (l₁ : _root_.Sum R₁ F₁ → J₁) (l₂ : _root_.Sum R₂ F₂ → J₂)
        (B₁ : FamilyData J₁ R₁ F₁ origin₁) (B₂ : FamilyData J₂ R₂ F₂ origin₂),
      place₁ origin₁ = (0, 0) → place₂ origin₂ = (0, 0) →
      valid J₁ R₁ F₁ origin₁ B₁ → valid J₂ R₂ F₂ origin₂ B₂ →
      ∀ (t : _root_.Real), 0 < t →
      ∀ (σ₁ : R₁ → _root_.Real) (b₁ : F₁ → _root_.Real)
        (σ₂ : R₂ → _root_.Real) (b₂ : F₂ → _root_.Real) (χ : Marker → _root_.Real),
        let D₁ := _root_.Sum R₁ F₁
        let D₂ := _root_.Sum R₂ F₂
        let P₁ := sectors J₁ R₁ F₁ origin₁ l₁ B₁
        let P₂ := sectors J₂ R₂ F₂ origin₂ l₂ B₂
        let s₁ := legScores R₁ F₁ t σ₁ b₁
        let s₂ := legScores R₂ F₂ t σ₂ b₂
        let joint := fun N (tot : _root_.Sum D₁ D₂ → _root_.Nat) =>
          separateProduct J₁ J₂ Series (P₁ N (fun d => tot (_root_.Sum.inl d)))
            (P₂ N (fun d => tot (_root_.Sum.inr d)))
        (_root_.IsEmpty Marker ∨ monomialLinear J₁ D₁ P₁ ∨ monomialLinear J₂ D₂ P₂) →
        pressure (_root_.Sum J₁ J₂) (_root_.Sum D₁ D₂) (_root_.Sum.elim place₁ place₂)
          joint (_root_.Sum.elim s₁ s₂) χ =
          pressure J₁ D₁ place₁ P₁ s₁ χ + pressure J₂ D₂ place₂ P₂ s₂ χ)
) :=
(by
  intro K inst
  dsimp only
  intro Q hr hp ho Marker instM
  try dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro J instJ place T hT hMarker
    letI := hMarker
    exact SectAssembly.plain_pressure hr hp ho place T hT
  · intro J R F instJ instR instF origin place loc B hOrigin hv t ht σ b χ hm
    exact SectAssembly.repeat_family hr hp ho place origin loc B hv (Sect.legScores R F t σ b) χ hm
  · intro J₁ J₂ R₁ F₁ R₂ F₂ instJ₁ instJ₂ instR₁ instF₁ instR₂ instF₂ o₁ o₂ x₁ x₂ l₁ l₂ B₁ B₂ ho₁ ho₂ hv₁ hv₂ t ht σ₁ b₁ σ₂ b₂ χ hm
    exact SectAssembly.family_add hr hp ho o₁ o₂ x₁ x₂ l₁ l₂ B₁ B₂ hv₁ hv₂
      (Sect.legScores R₁ F₁ t σ₁ b₁) (Sect.legScores R₂ F₂ t σ₂ b₂) χ hm)
