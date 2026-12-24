import Proofs.EneExactValueAndDistanceTest
import Proofs.SpectralCompactnessAndFlattenings
import Mathlib.Tactic

noncomputable section
open SpectralWidthBase Set
namespace SelBad
abbrev k := ℚ
abbrev J := Fin 2
local instance : DecidableEq J := Classical.decEq J
def B : Finset J := {0}
def S : Subfield k := ⊤
abbrev Q := Quot (equivalent (k:=k) J)
abbrev QS := Quot (equivalent (k:=↥S) ↥B)
abbrev Entry := Tensor (k:=k) J × ℝ
abbrev Bounds := Set (Q × ℝ)
def H : QS → ℝ := fun _ => 1
def F : Q → NNReal := SpectralJoin.F (k:=k) ({0}:Set J)
lemma Fspec : isSpectral J F := by
  exact SpectralJoin.F_mem (k:=k) ({0}:Set J) (by simp) ⟨1,by simp⟩
def K : Set (Q → NNReal) := {F}
def coeT (X : Tensor (k:=↥S) ↥B) : Tensor (k:=k) ↥B :=
  ⟨X.1, fun x => (X.2 x : k)⟩
def extT (X : Tensor (k:=↥S) ↥B) : Tensor (k:=k) J := embed B (coeT X)
def nz (X : Tensor (k:=↥S) ↥B) := tensorClass ↥B X ≠ tensorClass ↥B (zero ↥B)
def bounds : Bounds := {e | ∃ X : Tensor (k:=↥S) ↥B, nz X ∧ e = (tensorClass J (extT X),1)}
lemma Bnonempty : B.Nonempty := by simp [B]
local instance : Nonempty ↥B := ⟨⟨0,by simp [B]⟩⟩
lemma coe_nz (X : Tensor (k:=↥S) ↥B) (hX : nz X) :
    (coeT X).2 ≠ 0 := by
  intro hz
  apply hX
  apply (SWDiagonal.zero_iff X).2
  funext x
  apply Subtype.ext
  exact congrFun hz x
lemma ext_val (X : Tensor (k:=↥S) ↥B) (hX : nz X) :
    F (tensorClass J (extT X)) = 1 := by
  have hw : width F B = 0 := by
    unfold width logValue B
    rw [SWDiagonal.diag_F_singleton F Fspec 0 2 (by decide)]
    simp
  have hh := ((SWEndpoint.finish (by decide : 2 ≤ Fintype.card J) F Fspec).1 B Bnonempty).2.1 hw
    (coeT X) (fun he => coe_nz X hX ((SWDiagonal.zero_iff _).1 he))
  unfold logValue at hh
  have hp := SWDiagonal.positive_nonzero F Fspec (extT X) ((SWNormalize.embed_ne_zero_iff B _).2 (coe_nz X hX))
  have he := congrArg Real.exp hh
  rw [Real.exp_zero, Real.exp_log (by exact_mod_cast zero_lt_one.trans_le hp)] at he
  exact_mod_cast he
lemma bound_val {e : Q × ℝ} (he : e ∈ bounds) : F e.1 = 1 := by
  obtain ⟨X,hX,rfl⟩ := he
  exact ext_val X hX
lemma bounds_nz (e : Q × ℝ) (he : e ∈ bounds ∪ bounds) :
    e.1 ≠ tensorClass J (zero J) := by
  have hh : e ∈ bounds := by simpa using he
  intro hz
  have hv := bound_val hh
  rw [hz,Fspec.1] at hv
  norm_num at hv
lemma one_nz : nz (one (k:=↥S) ↥B) := by
  intro hz
  have h := (SWDiagonal.zero_iff (one (k:=↥S) ↥B)).1 hz
  have hv := congrFun h (fun _ => (0 : Fin 1))
  exact one_ne_zero hv
lemma bounds_pos : ∃ e ∈ bounds, 0 < e.2 :=
  ⟨(tensorClass J (extT (one ↥B)),1),⟨one ↥B,one_nz,rfl⟩,by norm_num⟩
def product (es : List Entry) : Tensor (k:=k) J :=
  es.foldr (fun e acc => tensorProduct J e.1 acc) (one J)
def follows (es : List Entry) : Prop := ∀ e∈es, (tensorClass J e.1,e.2) ∈ bounds
lemma product_val (es : List Entry) (h : follows es) : F (tensorClass J (product es)) = 1 := by
  induction es with
  | nil => exact Fspec.2.1
  | cons e es ih =>
    change F (tensorClass J (tensorProduct J e.1 (product es))) = 1
    rw [Fspec.2.2.2.1, bound_val (h e (by simp)),
      ih (fun a ha => h a (by simp [ha])),one_mul]
lemma strict_vacuous (U L : List Entry) (hU : follows U) (hL : follows L)
    (h : ∀ G ∈ K, G (tensorClass J (product L)) < G (tensorClass J (product U))) : False := by
  have hh := h F (by simp [K])
  rw [product_val L hL, product_val U hU] at hh
  exact (lt_irrefl _ hh)
lemma no_G : ¬ ∃ G : QS → NNReal, isSpectral ↥B G ∧
    ∀ X : Tensor (k:=↥S) ↥B, nz X →
      Real.log (G (tensorClass ↥B X):ℝ) = H (tensorClass ↥B X)/(1/Real.log 2) := by
  rintro ⟨G,hG,h⟩
  have hh := h (one ↥B) one_nz
  rw [hG.2.1] at hh
  simp [H] at hh
  exact (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))) hh.symm
#print axioms Fspec
#print axioms ext_val
#print axioms strict_vacuous
#print axioms no_G
end SelBad

namespace SelBad
theorem exact_refute : ¬ (∀ (k : Type) (J : Type) [_root_.Field k] [_root_.Fintype J],
  2 ≤ _root_.Fintype.card J →
  letI : _root_.DecidableEq J := _root_.Classical.decEq J
  let Tensor (R : Type) (I : Type) :=
    Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → R
  let restricts (R : Type) (I : Type) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (U V : Tensor R I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) R,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ
          (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
            U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (R : Type) (I : Type) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (U V : Tensor R I) :=
    restricts R I U V ∧ restricts R I V U
  let tensorClass (R : Type) (I : Type) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] := _root_.Quot.mk (equivalent R I)
  let zero (R : Type) (I : Type) [_root_.Field R] : Tensor R I :=
    ⟨fun _ => 0, fun _ => 0⟩
  let one (R : Type) (I : Type) [_root_.Field R] : Tensor R I :=
    ⟨fun _ => 1, fun _ => 1⟩
  let directSum (R : Type) (I : Type) [_root_.Field R] [_root_.Fintype I]
      (U V : Tensor R I) : Tensor R I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (R : Type) (I : Type) [_root_.Field R]
      (U V : Tensor R I) : Tensor R I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let tensorPower (X : Tensor k J) (j : _root_.Nat) : Tensor k J :=
    _root_.Nat.rec (one k J) (fun _ power => tensorProduct k J power X) j
  let diagonal (R : Type) (I : Type) [_root_.Field R]
      (r : _root_.Nat) : Tensor R I :=
    ⟨fun _ => r, fun x =>
      @_root_.ite R (∀ i j : I, x i = x j) (_root_.Classical.propDecidable _) 1 0⟩
  let extendTensor (B : _root_.Finset J) (S : _root_.Subfield k)
      (X : Tensor ↥S ↥B) : Tensor k J :=
    let dims (j : J) := if h : j ∈ B then X.1 ⟨j, h⟩ else 1
    ⟨dims, fun x =>
      (X.2 (fun j => _root_.Fin.cast (_root_.dite_eq_left j.property) (x j.val)) : k)⟩
  let isSpectral (R : Type) (I : Type) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent R I) → _root_.NNReal) : Prop :=
    F (tensorClass R I (zero R I)) = 0 ∧
    F (tensorClass R I (one R I)) = 1 ∧
    (∀ U V : Tensor R I, F (tensorClass R I (directSum R I U V)) =
      F (tensorClass R I U) + F (tensorClass R I V)) ∧
    (∀ U V : Tensor R I, F (tensorClass R I (tensorProduct R I U V)) =
      F (tensorClass R I U) * F (tensorClass R I V)) ∧
    (∀ U V : Tensor R I, restricts R I U V → F (tensorClass R I V) ≤ F (tensorClass R I U))
  let Points := _root_.Quot (equivalent k J) → _root_.NNReal
  let spectrum : _root_.Set Points := {F | isSpectral k J F}
  let logValue (F : Points) (X : Tensor k J) : _root_.Real :=
    _root_.Real.log (F (tensorClass k J X) : _root_.Real)
  let nonzero (R : Type) (I : Type) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (X : Tensor R I) : Prop :=
    tensorClass R I X ≠ tensorClass R I (zero R I)
  let Bounds := _root_.Set (_root_.Quot (equivalent k J) × _root_.Real)
  let Entry := Tensor k J × _root_.Real
  let followsBounds (entries : _root_.List Entry) (bounds : Bounds) : Prop :=
    ∀ e ∈ entries, (tensorClass k J e.1, e.2) ∈ bounds
  let product (entries : _root_.List Entry) : Tensor k J :=
    _root_.List.foldr (fun e acc => tensorProduct k J e.1 acc) (one k J) entries
  let boundSum (entries : _root_.List Entry) : _root_.Real :=
    _root_.List.sum (_root_.List.map (fun e => e.2) entries)
  let Term := Entry × _root_.Real
  let hasAllowedTerms (terms : _root_.List Term) (bounds : Bounds) : Prop :=
    ∀ t ∈ terms, (tensorClass k J t.1.1, t.1.2) ∈ bounds ∧ 0 ≤ t.2
  let linearCombination (terms : _root_.List Term) (f : Entry → _root_.Real) :
      _root_.Real :=
    _root_.List.sum (_root_.List.map (fun t => t.2 * f t.1) terms)
  let Test := _root_.List Term × _root_.List Term
  let isTest (upper lower : Bounds) (T : Test) : Prop :=
    hasAllowedTerms T.1 upper ∧ hasAllowedTerms T.2 lower ∧
    linearCombination T.1 (fun e => e.2) = linearCombination T.2 (fun e => e.2)
  let testValue (T : Test) (F : Points) : _root_.Real :=
    linearCombination T.1 (fun e => logValue F e.1) -
      linearCombination T.2 (fun e => logValue F e.1)
  ∀ (K : _root_.Set Points) (upper lower : Bounds),
    _root_.Set.Nonempty K → _root_.IsCompact K → K ⊆ spectrum →
    (∀ e ∈ upper ∪ lower, e.1 ≠ tensorClass k J (zero k J)) →
    (∃ e ∈ lower, 0 < e.2) →
    ((∀ U L : _root_.List Entry, followsBounds U upper → followsBounds L lower →
        (∀ F ∈ K, F (tensorClass k J (product L)) < F (tensorClass k J (product U))) →
        boundSum L ≤ boundSum U) ∨
      (K = spectrum ∧
        ∀ U L : _root_.List Entry, followsBounds U upper → followsBounds L lower →
          (∃ C : _root_.Nat, 1 ≤ C ∧ ∀ j : _root_.Nat, 1 ≤ j →
            restricts k J
              (tensorProduct k J (diagonal k J C) (tensorPower (product U) j))
              (tensorPower (product L) j)) →
          boundSum L ≤ boundSum U)) →
    ∀ (tests : _root_.Set Test) (D : Test), isTest upper lower D →
      (∀ T ∈ tests, isTest upper lower T ∧ ∀ F ∈ K, 0 ≤ testValue T F) →
      ∃ F ∈ K, (∀ T ∈ tests, testValue T F = 0) ∧ testValue D F ≤ 0 ∧
        ∀ (B : _root_.Finset J) (S : _root_.Subfield k)
          (H : _root_.Quot (equivalent ↥S ↥B) → _root_.Real),
          _root_.Finset.Nonempty B →
          let w := H (tensorClass ↥S ↥B (diagonal ↥S ↥B 2)) / _root_.Real.log 2
          let widthF := logValue F (extendTensor B S (diagonal ↥S ↥B 2)) / _root_.Real.log 2
          0 < w →
          (∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
            let e := (tensorClass k J (extendTensor B S X), H (tensorClass ↥S ↥B X))
            e ∈ upper ∧ e ∈ lower) →
          (∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
            logValue F (extendTensor B S X) = widthF * H (tensorClass ↥S ↥B X) / w) ∧
          (∃ G : _root_.Quot (equivalent ↥S ↥B) → _root_.NNReal, isSpectral ↥S ↥B G ∧
            ∀ X : Tensor ↥S ↥B, nonzero ↥S ↥B X →
              _root_.Real.log (G (tensorClass ↥S ↥B X) : _root_.Real) =
                H (tensorClass ↥S ↥B X) / w)) := by
  intro h
  letI : DecidableEq J := Classical.decEq J
  specialize h k J (by decide)
  dsimp only at h
  have hK : K.Nonempty := ⟨F,by simp [K]⟩
  have hcomp : IsCompact K := isCompact_singleton
  have hspec : ∀ G ∈ K, isSpectral J G := by
    intro G hG
    have e : G = F := by simpa [K] using hG
    subst G
    exact Fspec
  have hsel := h K bounds bounds hK hcomp hspec bounds_nz bounds_pos
    (Or.inl (fun U L hU hL hstrict => (strict_vacuous U L hU hL hstrict).elim))
  let D : List ((Tensor (k:=k) J × ℝ) × ℝ) × List ((Tensor (k:=k) J × ℝ) × ℝ) := ([],[])
  have hout := hsel ∅ D (by simp [D]) (by simp)
  obtain ⟨G,hG,_,_,hprop⟩ := hout
  have hpos : 0 < (1:ℝ)/Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hreq := hprop B S H Bnonempty (by exact hpos)
    (by intro X hX; exact ⟨⟨X,hX,rfl⟩,⟨X,hX,rfl⟩⟩)
  apply no_G
  exact hreq.2
#print axioms exact_refute
end SelBad
