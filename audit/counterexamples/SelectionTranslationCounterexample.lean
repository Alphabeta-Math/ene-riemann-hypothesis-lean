import Proofs.StrictComparison
import Mathlib.Tactic
noncomputable section
open Set SpectralCompact
namespace SelectionCounter
def Original : Prop :=
∀ (k : Type) (J : Type) [_root_.Field k] [_root_.Fintype J],
  2 ≤ _root_.Fintype.card J →
  letI : _root_.DecidableEq J := _root_.Classical.decEq J
  let Tensor (R : Type _) (I : Type _) :=
    Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → R
  let restricts (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (U V : Tensor R I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) R,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ
          (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
            U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] (U V : Tensor R I) :=
    restricts R I U V ∧ restricts R I V U
  let tensorClass (R : Type _) (I : Type _) [_root_.Field R]
      [_root_.Fintype I] [_root_.DecidableEq I] := _root_.Quot.mk (equivalent R I)
  let zero (R : Type _) (I : Type _) [_root_.Field R] : Tensor R I :=
    ⟨fun _ => 0, fun _ => 0⟩
  let one (R : Type _) (I : Type _) [_root_.Field R] : Tensor R I :=
    ⟨fun _ => 1, fun _ => 1⟩
  let directSum (R : Type _) (I : Type _) [_root_.Field R] [_root_.Fintype I]
      (U V : Tensor R I) : Tensor R I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (R : Type _) (I : Type _) [_root_.Field R]
      (U V : Tensor R I) : Tensor R I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let tensorPower (X : Tensor k J) (j : _root_.Nat) : Tensor k J :=
    _root_.Nat.rec (one k J) (fun _ power => tensorProduct k J power X) j
  let diagonal (R : Type _) (I : Type _) [_root_.Field R]
      (r : _root_.Nat) : Tensor R I :=
    ⟨fun _ => r, fun x =>
      @_root_.ite R (∀ i j : I, x i = x j) (_root_.Classical.propDecidable _) 1 0⟩
  let extendTensor (B : _root_.Finset J) (S : _root_.Subfield k)
      (X : Tensor ↥S ↥B) : Tensor k J :=
    let dims (j : J) := if h : j ∈ B then X.1 ⟨j, h⟩ else 1
    ⟨dims, fun x =>
      (X.2 (fun j => _root_.Fin.cast (_root_.dite_eq_left j.property) (x j.val)) : k)⟩
  let isSpectral (R : Type _) (I : Type _) [_root_.Field R]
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
  let nonzero (R : Type _) (I : Type _) [_root_.Field R]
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
                H (tensorClass ↥S ↥B X) / w)
abbrev J := Fin 3
abbrev k := Rat
local instance : DecidableEq J := Classical.decEq J
def B : Finset J := {0,1}
def cut : Set J := ↑B
def F : Quot (@equivalent k J _ _ _) → NNReal := SpectralJoin.F cut
lemma Fspec : F ∈ spectrum (k:=k) (J:=J) := by
  apply SpectralJoin.F_mem
  · exact ⟨0,by simp [cut,B]⟩
  · refine ⟨2,?_⟩
    change (2:Fin 3) ∉ B
    intro h
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h <;> omega
def K : Set (Quot (@equivalent k J _ _ _) → NNReal) := {F}
def boundSet : Set (Quot (@equivalent k J _ _ _) × ℝ) := {e | F e.1=1 ∧ e.2=1}
def S : Subfield Rat := ⊤
abbrev extDims (X : Tensor ↥S ↥B) (j : J) : Nat :=
  if h : j∈B then X.1 ⟨j,h⟩ else 1
def extTensor (X : Tensor ↥S ↥B) : Tensor k J :=
  ⟨extDims X,fun x => (X.2 (fun j => Fin.cast (dite_eq_left j.property) (x j.val)) : k)⟩
lemma ext_nonzero (X : Tensor ↥S ↥B) (hX : cl X ≠ cl (zero : Tensor ↥S ↥B)) :
    (extTensor X).2 ≠ 0 := by
  have h := fun h => hX ((SeparationTensorBridge.zero_iff X).2 h)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  let y (j : J) : Fin (extDims X j) :=
    if hj : j∈B then Fin.cast (dite_eq_left hj).symm (x ⟨j,hj⟩) else ⟨0,by simp [extDims,hj]⟩
  intro hz
  have he := congrFun hz y
  have hy : (fun j : ↥B => Fin.cast (dite_eq_left j.property) (y j.val)) = x := by
    funext j
    simp only [y,dif_pos j.property]
    exact Fin.ext rfl
  change (X.2 (fun j=>Fin.cast (dite_eq_left j.property) (y j.val)):Rat)=0 at he
  rw [hy] at he
  exact hx (Subtype.ext he)
lemma ext_rank (X : Tensor ↥S ↥B) (hX : cl X ≠ cl (zero : Tensor ↥S ↥B)) :
    F (cl (extTensor X)) = 1 := by
  classical
  have hlow : (1:NNReal) ≤ F (cl (extTensor X)) :=
    Fspec.2.1 ▸ Fspec.2.2.2.2 (extTensor X) one (SeparationTensorBridge.restrict_one _ (ext_nonzero X hX))
  have hhi : F (cl (extTensor X)) ≤ 1 := by
    change (SpectralJoin.rk cut (extTensor X):NNReal) ≤ 1
    unfold SpectralJoin.rk
    have hc : Subsingleton (SpectralRestrict.Col cut (extDims X)) := by
      constructor
      intro a b
      funext j
      exact Fin.ext (by have hj : j.val ∉ B := j.property; have hA := (a j).isLt; have hB := (b j).isLt; simp [extDims,hj] at hA hB; omega)
    letI := hc
    have hcard : Fintype.card (SpectralRestrict.Col cut (extDims X)) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hc
    exact_mod_cast ((Matrix.rank_le_card_width _).trans hcard)
  exact le_antisymm hhi hlow
lemma product_eq (xs : List (Tensor k J × ℝ))
    (hxs : ∀ e ∈ xs,(cl e.1,e.2) ∈ boundSet) :
    F (cl (xs.foldr (fun e acc => tensorProduct e.1 acc) one))=1 := by
  induction xs with
  | nil => exact Fspec.2.1
  | cons a l ih =>
    have ha : F (cl a.1)=1 := (hxs a (by simp)).1
    change F (cl (tensorProduct a.1 (l.foldr (fun e acc=>tensorProduct e.1 acc) one)))=1
    rw [Fspec.2.2.2.1,ha,ih (fun e he=>hxs e (by simp [he])),mul_one]
lemma original_false : ¬ Original := by
  intro h
  unfold Original at h
  have hh := h k J (by norm_num : 2 ≤ Fintype.card J)
  dsimp only at hh
  have hK : K ⊆ spectrum (k:=k) (J:=J) := by
    intro f hf
    have : f=F := hf
    simpa [this] using Fspec
  have hnon : ∀ e ∈ boundSet ∪ boundSet, e.1 ≠ cl (zero : Tensor k J) := by
    intro e he he0
    have hE : e∈boundSet := by simpa using he
    have hF := hE.1
    rw [he0,Fspec.1] at hF
    norm_num at hF
  have hpos : ∃ e∈boundSet, 0 < e.2 := ⟨(cl (one : Tensor k J),1),⟨Fspec.2.1,rfl⟩,by norm_num⟩
  have hcomp : ∀ U L : List (Tensor k J × ℝ),
      (∀ e ∈ U,(cl e.1,e.2) ∈ boundSet) → (∀ e ∈ L,(cl e.1,e.2) ∈ boundSet) →
      (∀ G ∈ K, G (cl (L.foldr (fun e acc => tensorProduct e.1 acc) one)) <
        G (cl (U.foldr (fun e acc => tensorProduct e.1 acc) one))) →
      (L.map Prod.snd).sum ≤ (U.map Prod.snd).sum := by
    intro U L hU hL hc
    have he := hc F (by simp [K])
    rw [product_eq U hU,product_eq L hL] at he
    exact False.elim ((lt_irrefl _) he)
  have result := hh K boundSet boundSet (by exact ⟨F,Set.mem_singleton F⟩)
    (isCompact_singleton) hK hnon hpos (Or.inl hcomp) ∅ ([],[]) (by simp) (by simp)
  obtain ⟨G,hG,_,_,hfinal⟩ := result
  have hE := hfinal B S (fun _=>1) (by exact ⟨0,Finset.mem_insert_self _ _⟩)
    (by change 0 < (1:ℝ)/Real.log 2; exact div_pos zero_lt_one (Real.log_pos (show (1:ℝ)<2 by norm_num))) (by
      intro X hX
      exact ⟨⟨ext_rank X hX,rfl⟩,⟨ext_rank X hX,rfl⟩⟩)
  obtain ⟨_,G',hGs,hEq⟩ := hE
  have hOne : cl (one : Tensor ↥S ↥B) ≠ cl (zero : Tensor ↥S ↥B) := by
    intro he
    have hc := (SeparationTensorBridge.zero_iff (one : Tensor ↥S ↥B)).1 he
    have hval := congrFun hc (fun j => (⟨0, Nat.zero_lt_one⟩ : Fin ((one : Tensor ↥S ↥B).1 j)))
    exact one_ne_zero hval
  have hval := hEq one hOne
  have hg1 := hGs.2.1
  change G' (cl (one : Tensor ↥S ↥B)) = 1 at hg1
  change Real.log (G' (cl (one : Tensor ↥S ↥B)) : ℝ) = 1 / (1 / Real.log 2) at hval
  rw [hg1] at hval
  norm_num at hval
  exact (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))) hval.symm
#print axioms Fspec
#print axioms ext_rank
#print axioms original_false
end SelectionCounter
