import Proofs.SpectralSubsetWidths
import Proofs.EneExactValueAndDistanceTest
import Proofs.Selection

set_option maxHeartbeats 2000000

/- Source §12.1, “A midpoint criterion,” p.52, equation (12.2), Sources/paper.tex lines 3805–3841, https://hexagonmath.org/pdf/2612.02867v1#page=52. The actual Option B old-site adjoin is preserved. Integer upper/lower products are factored into old nonzero tensors and natural multiplicity of Z, so the exact comparison premise eliminates all strictly positive balanced tests. The old reference β=log F₀ is the actual normalized spectral log point; old deviation functions are uniformly approximated by balanced tests using the checked Selection scalar estimate, with exact zero-width case handled separately. Compactness selects a spectral point with every old deviation zero and the actual test D≤0. Log AM–GM, width≤1 and the triangle inequality are nonnegative terms in D, hence vanish, giving equal midpoint distances, full old width and preserved old values. This faithfully follows the article's selection method; no old midpoint assumed and no stronger hypotheses introduced. The author-cited OpenAI materials were checked for strategic inspiration only: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean blob a626b6a3b82fd36b311228d1ad9aeb48b78b5acc (FlexPrice, soft, explicit width-zero case), https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean blob 7982d21b9c5d3a14d17ac613a61b0957db43401b (move_leg and finite dependent layouts), https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Convex.lean blob bf03c23f0bbf9fe9718256afbefc1f4dc73319fa (translation_le) under Apache-2.0 https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. No OpenAI imported/copied proof or assumed result. Only pinned Mathlib https://github.com/leanprover-community/mathlib4/tree/6174942a3eb82a0cae809731eeda21bf09eece8c and verified native Selection, SpectralSubsetWidths, EneExactValueAndDistanceTest supply proofs. The exact A–D support compiled together and literal endpoint separately compiled against it with standard [propext, choice, Quot.sound]. No new source defect found; the accepted endpoint is byte-for-byte unchanged. -/
noncomputable section
namespace MIC
open Classical SpectralWidthBase
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]
abbrev J (B : Type v) := Option B
def oldSet (B : Type v) [Fintype B] [DecidableEq B] : Finset (Option B) := Finset.univ.image Option.some
def adjoin (X : Tensor (k:=k) B) : Tensor (k:=k) (Option B) :=
  let dims : Option B → Nat
    | .none => 1
    | .some i => X.1 i
  ⟨dims, fun x => X.2 (fun i => x (Option.some i))⟩
def wire {I : Type v} [Fintype I] [DecidableEq I] (x y : I) : Tensor (k:=k) I := diagonal {x,y} 2
def power {I : Type v} (X : Tensor (k:=k) I) (n : Nat) : Tensor (k:=k) I := Nat.rec (one I) (fun _ V => tensorProduct I V X) n
def X (a : B) : Tensor (k:=k) (Option B) := wire (Option.some a) none
def Y (b : B) : Tensor (k:=k) (Option B) := wire none (Option.some b)
def Z (a b : B) : Tensor (k:=k) (Option B) := directSum _ (X a) (Y b)
def P (a b : B) : Tensor (k:=k) B := tensorProduct B (power (diagonal Finset.univ 2) 2) (wire a b)
def nz {I : Type v} [Fintype I] [DecidableEq I] (X : Tensor (k:=k) I) := tensorClass I X ≠ tensorClass I (zero I)
abbrev Points (I : Type v) [Fintype I] [DecidableEq I] := Quot (equivalent (k:=k) I) → NNReal
def β (F₀ : Points (k:=k) B) (X : Tensor (k:=k) B) : ℝ := logValue F₀ X
def lower (F₀ : Points (k:=k) B) : SelectionCompact.Literal.Bounds (k:=k) (J:=Option B) :=
  {e | ∃ X : Tensor (k:=k) B, nz X ∧ e = (tensorClass _ (adjoin X), β F₀ X)}
def upper (F₀ : Points (k:=k) B) (a b : B) : SelectionCompact.Literal.Bounds (k:=k) (J:=Option B) :=
  lower F₀ ∪ {(tensorClass _ (Z a b), β F₀ (P a b)/2)}
def D (F₀ : Points (k:=k) B) (a b : B) : SelectionCompact.Literal.Test (k:=k) (J:=Option B) :=
  ([((Z a b,β F₀ (P a b)/2),1)], [((adjoin (P a b),β F₀ (P a b)),1/2)])
def dev (F₀ : Points (k:=k) B) (T : Tensor (k:=k) B) (F : Points (k:=k) (Option B)) : ℝ :=
  |logValue F (adjoin T) - width F (oldSet B) * β F₀ T|
end MIC

set_option maxHeartbeats 2000000
/- Source §12.1 p.52, paper.tex 3805–3845. Explicit dependent layout pullback
inspired strategically by OpenAI math Price/Movement.lean move_leg,
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
No OpenAI proof imported, copied, or assumed. -/
namespace MICAdjoin
open Classical SpectralWidthBase MIC
open scoped BigOperators
noncomputable section
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]

theorem some_mem (i : B) : Option.some i ∈ oldSet B := by
  simp [oldSet]
theorem none_notMem : (none : Option B) ∉ oldSet B := by
  simp [oldSet]

def oldEquiv (B : Type v) [Fintype B] [DecidableEq B] : B ≃ ↥(oldSet B) :=
  Equiv.ofBijective (fun i => ⟨some i,some_mem i⟩) (by
    constructor
    · intro a b h
      exact Option.some.inj (congrArg Subtype.val h)
    · intro j
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i,Subtype.ext hi⟩)

@[simp] theorem oldEquiv_val (i : B) : ((oldEquiv B) i).val = some i := rfl
theorem old_nonempty [Nonempty B] : (oldSet B).Nonempty :=
  ⟨some (Classical.choice ‹Nonempty B›),some_mem _⟩

def oldReindex (U : Tensor (k:=k) B) : Tensor (k:=k) ↥(oldSet B) :=
  ⟨fun j => U.1 ((oldEquiv B).symm j), fun y =>
    U.2 (fun i => Fin.cast (congrArg U.1 ((oldEquiv B).symm_apply_apply i)) (y (oldEquiv B i)))⟩

theorem tensor_eq {I : Type v} (U V : Tensor (k:=k) I) (hd : U.1 = V.1)
    (hv : ∀ y, U.2 y = V.2 (fun i => Fin.cast (congrFun hd i) (y i))) : U = V := by
  rcases U with ⟨d,u⟩
  rcases V with ⟨e,v⟩
  dsimp at hd hv
  subst e
  have h : u = v := by funext y; simpa using hv y
  subst v
  rfl

theorem adjoin_eq_embed (U : Tensor (k:=k) B) : adjoin U = embed (oldSet B) (oldReindex U) := by
  classical
  have hd : (adjoin U).1 = (embed (oldSet B) (oldReindex U)).1 := by
    funext j
    cases j with
    | none => simp [adjoin,embed,none_notMem]
    | some i =>
      simp only [adjoin,embed,oldReindex,some_mem,dif_pos]
      change U.1 i = U.1 ((oldEquiv B).symm (oldEquiv B i))
      rw [Equiv.symm_apply_apply]
  apply tensor_eq _ _ hd
  intro y
  change U.2 (fun i => y (some i)) =
    U.2 (fun i => Fin.cast _ (Fin.cast _ (Fin.cast _ (y ((oldEquiv B) i).val))))
  rfl

theorem reindex_nz [Nonempty B] (U : Tensor (k:=k) B) (hU : nz U) : nz (oldReindex U) := by
  letI : Nonempty ↥(oldSet B) := ⟨oldEquiv B (Classical.choice ‹Nonempty B›)⟩
  intro h
  have hz := (SWDiagonal.zero_iff _).1 h
  apply hU
  apply (SWDiagonal.zero_iff _).2
  funext x
  have hh := congrFun hz (fun j => x ((oldEquiv B).symm j))
  change U.2 (fun i => Fin.cast _ (x ((oldEquiv B).symm (oldEquiv B i)))) = 0 at hh
  convert hh using 2
  funext i
  apply Fin.ext
  exact congrArg (fun z => (x z).val) ((oldEquiv B).symm_apply_apply i).symm

theorem adjoin_nz [Nonempty B] (U : Tensor (k:=k) B) (hU : nz U) : nz (adjoin U) := by
  rw [adjoin_eq_embed]
  intro h
  have hz := (SWDiagonal.zero_iff _).1 h
  have hr := reindex_nz U hU
  letI : Nonempty ↥(oldSet B) := ⟨oldEquiv B (Classical.choice ‹Nonempty B›)⟩
  exact hr ((SWDiagonal.zero_iff _).2 (by
    by_contra hn
    exact (SWNormalize.embed_ne_zero_iff _ _).2 hn hz))

theorem adjoin_one : adjoin (one B : Tensor (k:=k) B) = one (Option B) := by
  have hd : (adjoin (one B : Tensor (k:=k) B)).1 = (one (k:=k) (Option B)).1 :=
    funext fun j => by cases j <;> rfl
  exact tensor_eq _ _ hd (fun _ => rfl)

theorem adjoin_prod (U V : Tensor (k:=k) B) :
    adjoin (tensorProduct B U V) = tensorProduct (Option B) (adjoin U) (adjoin V) := by
  have hd : (adjoin (tensorProduct B U V)).1 =
      (tensorProduct (Option B) (adjoin U) (adjoin V)).1 := by
    funext i; cases i <;> rfl
  apply tensor_eq _ _ hd
  intro y
  change U.2 (fun i => (finProdFinEquiv.symm (y (some i))).1) *
    V.2 (fun i => (finProdFinEquiv.symm (y (some i))).2) =
    U.2 (fun i => (finProdFinEquiv.symm (Fin.cast _ (y (some i)))).1) *
    V.2 (fun i => (finProdFinEquiv.symm (Fin.cast _ (y (some i)))).2)
  rfl

theorem adjoin_diag_general (S : Finset B) (r : ℕ) :
    adjoin (diagonal (k:=k) S r) = diagonal (S.image Option.some) r := by
  classical
  have hd : (adjoin (diagonal (k:=k) S r)).1 = (diagonal (k:=k) (S.image Option.some) r).1 := by
    funext j
    cases j <;> simp [adjoin,diagonal]
  apply tensor_eq _ _ hd
  intro y
  simp only [adjoin,diagonal,Fin.val_cast]
  congr 1
  apply propext
  constructor
  · intro h i j
    obtain ⟨i',hi',hi⟩ := Finset.mem_image.mp i.property
    obtain ⟨j',hj',hj⟩ := Finset.mem_image.mp j.property
    change (y i.val).val = (y j.val).val
    calc
      _ = (y (some i')).val := congrArg (fun z => (y z).val) hi.symm
      _ = (y (some j')).val := h ⟨i',hi'⟩ ⟨j',hj'⟩
      _ = _ := congrArg (fun z => (y z).val) hj
  · intro h i j
    exact h ⟨some i.val,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
      ⟨some j.val,Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩⟩

theorem adjoin_diag : adjoin (diagonal (k:=k) (Finset.univ : Finset B) 2) = diagonal (oldSet B) 2 :=
  adjoin_diag_general _ _

theorem adjoin_wire (a b : B) : adjoin (wire (k:=k) a b) = wire (some a) (some b) := by
  unfold MIC.wire
  rw [adjoin_diag_general]
  simp

theorem adjoin_power (U : Tensor (k:=k) B) (n : ℕ) :
    adjoin (power U n) = power (adjoin U) n := by
  induction n with
  | zero => exact adjoin_one
  | succ n ih =>
    change adjoin (tensorProduct B (power U n) U) = tensorProduct (Option B) (power (adjoin U) n) (adjoin U)
    rw [adjoin_prod,ih]

theorem product_nz {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (U V : Tensor (k:=k) I) (hU : nz U) (hV : nz V) : nz (tensorProduct I U V) := by
  have hu : U.2 ≠ 0 := fun h => hU ((SWDiagonal.zero_iff U).2 h)
  have hv : V.2 ≠ 0 := fun h => hV ((SWDiagonal.zero_iff V).2 h)
  obtain ⟨x,hx⟩ : ∃ x,U.2 x ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨y,hy⟩ : ∃ y,V.2 y ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  intro h
  have hh := congrFun ((SWDiagonal.zero_iff _).1 h) (fun i => finProdFinEquiv (x i,y i))
  change U.2 (fun i => (finProdFinEquiv.symm (finProdFinEquiv (x i,y i))).1) *
    V.2 (fun i => (finProdFinEquiv.symm (finProdFinEquiv (x i,y i))).2) = 0 at hh
  simp only [Equiv.symm_apply_apply] at hh
  exact mul_ne_zero hx hy hh

theorem diag_nz {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Finset I) (hS : S.Nonempty) : nz (diagonal (k:=k) S 2) :=
  fun h => SWDiagonal.diag_nonzero S 2 hS (by decide) ((SWDiagonal.zero_iff _).1 h)

theorem wire_nz {I : Type v} [Fintype I] [DecidableEq I] (a b : I) : nz (wire (k:=k) a b) := by
  letI : Nonempty I := ⟨a⟩
  exact diag_nz _ ⟨a,by simp⟩

theorem power_nz {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (U : Tensor (k:=k) I) (hU : nz U) (n : ℕ) : nz (power U n) := by
  induction n with
  | zero =>
    intro h
    have hh := congrFun ((SWDiagonal.zero_iff _).1 h) (fun _ => (0 : Fin 1))
    exact one_ne_zero hh
  | succ n ih => exact product_nz _ _ ih hU

theorem P_nz (a b : B) : nz (P (k:=k) a b) := by
  letI : Nonempty B := ⟨a⟩
  exact product_nz _ _ (power_nz _ (diag_nz _ Finset.univ_nonempty) _) (wire_nz a b)

theorem Z_nz (a b : B) : nz (Z (k:=k) a b) :=
  EVDTensor.sum_nonzero _ _ (wire_nz (some a) none)

theorem F_adjoin_mul (F : Points (k:=k) (Option B)) (hF : isSpectral _ F)
    (U V : Tensor (k:=k) B) :
    F (tensorClass _ (adjoin (tensorProduct B U V))) =
      F (tensorClass _ (adjoin U)) * F (tensorClass _ (adjoin V)) := by
  rw [adjoin_prod,hF.2.2.2.1]

theorem log_mul [Nonempty B] (F : Points (k:=k) (Option B)) (hF : isSpectral _ F)
    (U V : Tensor (k:=k) B) (hU : nz U) (hV : nz V) :
    logValue F (adjoin (tensorProduct B U V)) =
      logValue F (adjoin U) + logValue F (adjoin V) := by
  unfold logValue
  rw [F_adjoin_mul _ hF,NNReal.coe_mul, Real.log_mul]
  · exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one (SWDiagonal.positive_nonzero F hF _ (fun h => adjoin_nz U hU (SWDiagonal.zero_iff _ |>.2 h)))))
  · exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one (SWDiagonal.positive_nonzero F hF _ (fun h => adjoin_nz V hV (SWDiagonal.zero_iff _ |>.2 h)))))

theorem F_adjoin_power (F : Points (k:=k) (Option B)) (hF : isSpectral _ F)
    (U : Tensor (k:=k) B) (n : ℕ) :
    F (tensorClass _ (adjoin (power U n))) = F (tensorClass _ (adjoin U)) ^ n := by
  induction n with
  | zero => simpa [MIC.power,adjoin_one] using hF.2.1
  | succ n ih =>
    change F (tensorClass _ (adjoin (tensorProduct B (power U n) U))) = _
    rw [F_adjoin_mul _ hF,ih,pow_succ]

theorem log_power (F : Points (k:=k) (Option B)) (hF : isSpectral _ F)
    (U : Tensor (k:=k) B) (n : ℕ) :
    logValue F (adjoin (power U n)) = (n : ℝ) * logValue F (adjoin U) := by
  unfold logValue
  rw [F_adjoin_power _ hF, NNReal.coe_pow, Real.log_pow]

theorem log_P (F : Points (k:=k) (Option B)) (hF : isSpectral _ F) (a b : B) :
    logValue F (adjoin (P a b)) =
      (2*width F (oldSet B)+distance F (some a) (some b))*Real.log 2 := by
  letI : Nonempty B := ⟨a⟩
  unfold P
  rw [log_mul _ hF _ _ (power_nz _ (diag_nz _ Finset.univ_nonempty) _) (wire_nz a b),
    log_power _ hF,adjoin_diag,adjoin_wire,EVDAssembly.log_diag]
  unfold MIC.wire
  rw [EVDAssembly.log_diag]
  unfold distance
  ring

theorem reindex_sum (U V : Tensor (k:=k) B) :
    oldReindex (directSum B U V) = directSum ↥(oldSet B) (oldReindex U) (oldReindex V) := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext y
    let e := oldEquiv B
    let x : (i : B) → Fin (U.1 i + V.1 i) :=
      fun i => Fin.cast (congrArg (fun i => U.1 i+V.1 i) (e.symm_apply_apply i)) (y (e i))
    have hx (i : B) : (x i).val = (y (e i)).val := rfl
    have h₁ : (∀ i, (x i).val < U.1 i) ↔ (∀ j, (y j).val < U.1 (e.symm j)) := by
      constructor
      · intro h j
        obtain ⟨i,rfl⟩ := e.surjective j
        simpa only [hx,e.symm_apply_apply] using h i
      · intro h i
        simpa only [hx,e.symm_apply_apply] using h (e i)
    have h₂ : (∀ i, U.1 i ≤ (x i).val) ↔ (∀ j, U.1 (e.symm j) ≤ (y j).val) := by
      constructor
      · intro h j
        obtain ⟨i,rfl⟩ := e.surjective j
        simpa only [hx,e.symm_apply_apply] using h i
      · intro h i
        simpa only [hx,e.symm_apply_apply] using h (e i)
    change (directSum B U V).2 x = _
    by_cases hl : ∀ i, (x i).val < U.1 i
    · have hr := h₁.mp hl
      change (if h : ∀ i, (x i).val < U.1 i then _ else _) =
        (if h : ∀ j, (y j).val < U.1 (e.symm j) then _ else _)
      rw [dif_pos hl,dif_pos hr]
      rfl
    · have hr := fun h => hl (h₁.mpr h)
      change (if h : ∀ i, (x i).val < U.1 i then _ else _) =
        (if h : ∀ j, (y j).val < U.1 (e.symm j) then _ else _)
      rw [dif_neg hl,dif_neg hr]
      change (if h : ∀ i, U.1 i ≤ (x i).val then _ else _) =
        (if h : ∀ j, U.1 (e.symm j) ≤ (y j).val then _ else _)
      by_cases hl₂ : ∀ i, U.1 i ≤ (x i).val
      · rw [dif_pos hl₂,dif_pos (h₂.mp hl₂)]
        change V.2 (fun i => Fin.subNat (U.1 i) (Fin.cast (Nat.add_comm _ _) (x i)) (hl₂ i)) =
          V.2 (fun i => Fin.cast (congrArg V.1 (e.symm_apply_apply i))
            (Fin.subNat (U.1 (e.symm (e i))) (Fin.cast (Nat.add_comm _ _) (y (e i))) (h₂.mp hl₂ (e i))))
        apply congrArg V.2
        funext i
        apply Fin.ext
        change (x i).val - U.1 i = (y (e i)).val - U.1 (e.symm (e i))
        rw [hx,e.symm_apply_apply]
      · rw [dif_neg hl₂,dif_neg (fun h => hl₂ (h₂.mpr h))]

theorem old_zero_width [Nonempty B] (F : Points (k:=k) (Option B))
    (hJ : 2 ≤ Fintype.card (Option B)) (hF : isSpectral _ F) (hw : width F (oldSet B) = 0)
    (U : Tensor (k:=k) B) (hU : nz U) : logValue F (adjoin U) = 0 := by
  rw [adjoin_eq_embed]
  exact EVDTensor.zero_width_logs hJ F hF _ old_nonempty hw _ (reindex_nz U hU)

theorem old_log_sum [Nonempty B] (F : Points (k:=k) (Option B))
    (hJ : 2 ≤ Fintype.card (Option B)) (hF : isSpectral _ F) (hw : 0 < width F (oldSet B))
    (U V : Tensor (k:=k) B) (hU : nz U) (hV : nz V) :
    logValue F (adjoin (directSum B U V)) = width F (oldSet B) *
      Real.log (Real.exp (logValue F (adjoin U) / width F (oldSet B)) +
        Real.exp (logValue F (adjoin V) / width F (oldSet B))) := by
  rw [adjoin_eq_embed,reindex_sum,adjoin_eq_embed U,adjoin_eq_embed V]
  exact EVDAssembly.log_sum F _ hJ hF old_nonempty hw _ _ (reindex_nz U hU) (reindex_nz V hV)

end
end MICAdjoin
#print axioms MICAdjoin.adjoin_eq_embed
#print axioms MICAdjoin.adjoin_nz
#print axioms MICAdjoin.adjoin_prod
#print axioms MICAdjoin.adjoin_diag_general
#print axioms MICAdjoin.adjoin_power
#print axioms MICAdjoin.P_nz
#print axioms MICAdjoin.Z_nz
#print axioms MICAdjoin.log_P
#print axioms MICAdjoin.reindex_sum
#print axioms MICAdjoin.old_zero_width
#print axioms MICAdjoin.old_log_sum
namespace MICCompare
open Classical SpectralWidthBase MIC
open scoped BigOperators
noncomputable section
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B] [Nonempty B]
abbrev Entry := Tensor (k:=k) (Option B) × ℝ
abbrev Point := MIC.Points (k:=k) (Option B)
def allowed (bounds : SelectionCompact.Literal.Bounds (k:=k) (J:=Option B))
    (e : Entry (k:=k) (B:=B)) : Prop := (tensorClass _ e.1,e.2) ∈ bounds

theorem one_nz (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) :
    MIC.nz (one B : Tensor (k:=k) B) := by
  intro h
  have hf := congrArg F₀ h
  rw [hF₀.1,hF₀.2.1] at hf
  exact one_ne_zero hf

theorem product_nz (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀)
    (T U : Tensor (k:=k) B) (ht : MIC.nz T) (hu : MIC.nz U) :
    MIC.nz (tensorProduct B T U) := by
  intro h
  have ht' := SWDiagonal.positive_nonzero F₀ hF₀ T (fun hz => ht ((SWDiagonal.zero_iff T).mpr hz))
  have hu' := SWDiagonal.positive_nonzero F₀ hF₀ U (fun hz => hu ((SWDiagonal.zero_iff U).mpr hz))
  have hh := congrArg F₀ h
  rw [hF₀.2.2.2.1,hF₀.1] at hh
  exact (mul_ne_zero (zero_lt_one.trans_le ht').ne' (zero_lt_one.trans_le hu').ne') hh

theorem β_product (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀)
    (T U : Tensor (k:=k) B) (ht : MIC.nz T) (hu : MIC.nz U) :
    MIC.β F₀ (tensorProduct B T U) = MIC.β F₀ T + MIC.β F₀ U := by
  have ht' := SWDiagonal.positive_nonzero F₀ hF₀ T (fun hz => ht ((SWDiagonal.zero_iff T).mpr hz))
  have hu' := SWDiagonal.positive_nonzero F₀ hF₀ U (fun hz => hu ((SWDiagonal.zero_iff U).mpr hz))
  unfold MIC.β SpectralWidthBase.logValue
  rw [hF₀.2.2.2.1,NNReal.coe_mul,Real.log_mul]
  · exact_mod_cast (zero_lt_one.trans_le ht').ne'
  · exact_mod_cast (zero_lt_one.trans_le hu').ne'

theorem β_one (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) :
    MIC.β F₀ (one B) = 0 := by simp [MIC.β,SpectralWidthBase.logValue,hF₀.2.1]

theorem power_eval {I : Type v} [Fintype I] [DecidableEq I]
    (F : MIC.Points (k:=k) I) (hF : isSpectral I F) (T : Tensor (k:=k) I) (n : ℕ) :
    F (tensorClass I (MIC.power T n)) = F (tensorClass I T)^n := by
  induction n with
  | zero => exact hF.2.1
  | succ n ih =>
    change F (tensorClass I (tensorProduct I (MIC.power T n) T)) = _
    rw [hF.2.2.2.1,ih,pow_succ]

theorem lower_factor
    (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀)
    (hone : MIC.adjoin (one B : Tensor (k:=k) B) = one (Option B))
    (hmul : ∀ U V : Tensor (k:=k) B,
      MIC.adjoin (tensorProduct B U V) = tensorProduct (Option B) (MIC.adjoin U) (MIC.adjoin V))
    (l : List (Entry (k:=k) (B:=B))) (hl : ∀ e∈l, allowed (MIC.lower F₀) e) :
    ∃ L : Tensor (k:=k) B, MIC.nz L ∧
      SelectionApprox.sumVals l Prod.snd = MIC.β F₀ L ∧
      ∀ F : Point (k:=k) (B:=B), isSpectral (Option B) F →
        F (tensorClass (Option B) (SelectionSpectral.prodEntries l)) =
        F (tensorClass (Option B) (MIC.adjoin L)) := by
  induction l with
  | nil =>
    refine ⟨one B,one_nz F₀ hF₀,?_,?_⟩
    · simp [SelectionApprox.sumVals,β_one F₀ hF₀]
    · intro F hF
      rw [hone]
      rfl
  | cons e l ih =>
    obtain ⟨L,hL,hβ,hval⟩ := ih (fun t ht => hl t (by simp [ht]))
    obtain ⟨T,hT,he⟩ : ∃ T : Tensor (k:=k) B, MIC.nz T ∧
        (tensorClass (Option B) e.1,e.2) = (tensorClass (Option B) (MIC.adjoin T),MIC.β F₀ T) :=
      hl e (by simp)
    refine ⟨tensorProduct B T L,product_nz F₀ hF₀ T L hT hL,?_,?_⟩
    · change e.2 + SelectionApprox.sumVals l Prod.snd = _
      rw [congrArg Prod.snd he,hβ,β_product F₀ hF₀ T L hT hL]
    · intro F hF
      change F (tensorClass _ (tensorProduct (Option B) e.1 (SelectionSpectral.prodEntries l))) = _
      have hc : tensorClass (Option B) e.1 = tensorClass (Option B) (MIC.adjoin T) := congrArg Prod.fst he
      rw [hF.2.2.2.1,hval F hF,hc,hmul,hF.2.2.2.1]

theorem upper_factor
    (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (a b : B)
    (hone : MIC.adjoin (one B : Tensor (k:=k) B) = one (Option B))
    (hmul : ∀ U V : Tensor (k:=k) B,
      MIC.adjoin (tensorProduct B U V) = tensorProduct (Option B) (MIC.adjoin U) (MIC.adjoin V))
    (u : List (Entry (k:=k) (B:=B))) (hu : ∀ e∈u, allowed (MIC.upper F₀ a b) e) :
    ∃ U : Tensor (k:=k) B, MIC.nz U ∧ ∃ n : ℕ,
      SelectionApprox.sumVals u Prod.snd = MIC.β F₀ U + (n:ℝ)*MIC.β F₀ (MIC.P a b)/2 ∧
      ∀ F : Point (k:=k) (B:=B), isSpectral (Option B) F →
        F (tensorClass (Option B) (SelectionSpectral.prodEntries u)) =
        F (tensorClass (Option B) (MIC.adjoin U)) * F (tensorClass (Option B) (MIC.Z a b))^n := by
  induction u with
  | nil =>
    refine ⟨one B,one_nz F₀ hF₀,0,?_,?_⟩
    · simp [SelectionApprox.sumVals,β_one F₀ hF₀]
    · intro F hF
      simp [SelectionSpectral.prodEntries,hone]
      rfl
  | cons e u ih =>
    obtain ⟨U,hU,n,hβ,hval⟩ := ih (fun t ht => hu t (by simp [ht]))
    have he : (tensorClass (Option B) e.1,e.2) ∈ MIC.upper F₀ a b := hu e (by simp)
    rcases he with he|he
    · obtain ⟨T,hT,hT'⟩ := he
      refine ⟨tensorProduct B T U,product_nz F₀ hF₀ T U hT hU,n,?_,?_⟩
      · change e.2 + SelectionApprox.sumVals u Prod.snd = _
        rw [congrArg Prod.snd hT',hβ,β_product F₀ hF₀ T U hT hU]
        ring
      · intro F hF
        change F (tensorClass _ (tensorProduct (Option B) e.1 (SelectionSpectral.prodEntries u))) = _
        have hc : tensorClass (Option B) e.1 = tensorClass (Option B) (MIC.adjoin T) := congrArg Prod.fst hT'
        rw [hF.2.2.2.1,hval F hF,hc,hmul,hF.2.2.2.1,mul_assoc]
    · have hZ : (tensorClass (Option B) e.1,e.2) =
          (tensorClass (Option B) (MIC.Z (k:=k) a b), MIC.β F₀ (MIC.P a b)/2) := he
      refine ⟨U,hU,n+1,?_,?_⟩
      · change e.2 + SelectionApprox.sumVals u Prod.snd = _
        rw [congrArg Prod.snd hZ,hβ,Nat.cast_succ]
        ring
      · intro F hF
        change F (tensorClass _ (tensorProduct (Option B) e.1 (SelectionSpectral.prodEntries u))) = _
        have hc : tensorClass (Option B) e.1 = tensorClass (Option B) (MIC.Z (k:=k) a b) := congrArg Prod.fst hZ
        rw [hF.2.2.2.1,hval F hF,hc,pow_succ]
        ac_rfl

theorem product_compare
    (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (a b : B)
    (hone : MIC.adjoin (one B : Tensor (k:=k) B) = one (Option B))
    (hmul : ∀ U V : Tensor (k:=k) B,
      MIC.adjoin (tensorProduct B U V) = tensorProduct (Option B) (MIC.adjoin U) (MIC.adjoin V))
    (K : Set (Point (k:=k) (B:=B))) (hSpec : ∀ F∈K, isSpectral (Option B) F)
    (w : ℝ) (hw : 0 < w)
    (hcmp : ∀ L U : Tensor (k:=k) B, MIC.nz L → MIC.nz U → ∀ n : ℕ,
      (∀ F∈K, F (tensorClass _ (MIC.adjoin L)) <
        F (tensorClass _ (tensorProduct _ (MIC.adjoin U) (MIC.power (MIC.Z a b) n)))) →
      2 * (w * MIC.β F₀ L) ≤ 2 * (w * MIC.β F₀ U) + (n:ℝ) * (w * MIC.β F₀ (MIC.P a b)))
    (u l : List (Entry (k:=k) (B:=B)))
    (hu : ∀ e∈u, allowed (MIC.upper F₀ a b) e) (hl : ∀ e∈l, allowed (MIC.lower F₀) e)
    (hstrict : ∀ F∈K, F (tensorClass _ (SelectionSpectral.prodEntries l)) <
      F (tensorClass _ (SelectionSpectral.prodEntries u))) :
    SelectionApprox.sumVals l Prod.snd ≤ SelectionApprox.sumVals u Prod.snd := by
  obtain ⟨L,hL,hβL,hvalL⟩ := lower_factor F₀ hF₀ hone hmul l hl
  obtain ⟨U,hU,n,hβU,hvalU⟩ := upper_factor F₀ hF₀ a b hone hmul u hu
  have h := hcmp L U hL hU n (by
    intro F hF
    have hs := hstrict F hF
    rw [hvalL F (hSpec F hF),hvalU F (hSpec F hF)] at hs
    rw [(hSpec F hF).2.2.2.1,power_eval F (hSpec F hF)]
    exact hs)
  rw [hβL,hβU]
  apply le_of_mul_le_mul_left _ hw
  nlinarith

end
end MICCompare
#print axioms MICCompare.product_compare
namespace MICCompare
open Classical SpectralWidthBase MIC
noncomputable section
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B] [Nonempty B]

theorem bounds_nz (F₀ : MIC.Points (k:=k) B) (a b : B)
    (hAdjoin : ∀ T : Tensor (k:=k) B, MIC.nz T → MIC.nz (MIC.adjoin T))
    (hZ : MIC.nz (MIC.Z (k:=k) a b)) :
    ∀ e ∈ MIC.upper F₀ a b ∪ MIC.lower F₀, e.1 ≠ tensorClass (Option B) (zero (Option B)) := by
  intro e he
  have aux : e ∈ MIC.lower F₀ → e.1 ≠ tensorClass (Option B) (zero (Option B)) := by
    intro h
    obtain ⟨T,hT,he⟩ := h
    rw [he]
    exact hAdjoin T hT
  rcases he with he|he
  · rcases he with he|he
    · exact aux he
    · have h : e = (tensorClass _ (MIC.Z (k:=k) a b), MIC.β F₀ (MIC.P a b)/2) := he
      rw [h]
      exact hZ
  · exact aux he

theorem anchor (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) :
    ∃ e∈MIC.lower F₀, 0 < e.2 := by
  let T : Tensor (k:=k) B := SpectralCompact.D 2
  have hF : F₀ (tensorClass B T) = 2 := SpectralCompact.D_eval (show F₀ ∈ SpectralCompact.spectrum from hF₀) 2
  have hT : MIC.nz T := by
    intro h
    have hh := congrArg F₀ h
    rw [hF,hF₀.1] at hh
    norm_num at hh
  refine ⟨(tensorClass _ (MIC.adjoin T),MIC.β F₀ T),⟨T,hT,rfl⟩,?_⟩
  change 0 < Real.log (F₀ (tensorClass B T):ℝ)
  rw [hF]
  exact Real.log_pos (by norm_num)

end

section arbitraryDec
open SelectionCompact.Literal
variable {k J : Type*} [Field k] [Fintype J] [d : DecidableEq J] [Nonempty J]

theorem no_positive_test (hJ : 2 ≤ Fintype.card J)
    (K : Set (Points (k:=k) (J:=J))) (hK : IsCompact K)
    (hne : K.Nonempty) (hSpec : K ⊆ SpectralCompact.spectrum)
    (upper lower : Bounds (k:=k) (J:=J))
    (hNZ : ∀ e∈upper∪lower, e.1≠SpectralCompact.cl (SpectralCompact.zero : SpectralCompact.Tensor k J))
    (ha : ∃ e∈lower, 0 < e.2)
    (hcompare : ∀ U L : List (SelectionCompact.Literal.Entry (k:=k) (J:=J)),
        (∀ e∈U, (SpectralCompact.cl e.1,e.2)∈upper) →
        (∀ e∈L, (SpectralCompact.cl e.1,e.2)∈lower) →
        (∀ F∈K, F (SpectralCompact.cl (SelectionSpectral.prodEntries L)) <
          F (SpectralCompact.cl (SelectionSpectral.prodEntries U))) →
        SelectionApprox.sumVals L Prod.snd ≤ SelectionApprox.sumVals U Prod.snd)
    (T : Test (k:=k) (J:=J)) (hT : isTest upper lower T) :
    ∃ F∈K, value T F ≤ 0 := by
  have hd : d = Classical.decEq J := Subsingleton.elim _ _
  subst d
  have hn := SelectionSpectral.eliminate_balanced hJ K hK hne hSpec upper lower hNZ ha
    (Or.inl hcompare) T.1 T.2 hT.1 hT.2.1 hT.2.2
  by_contra! h
  exact hn h
end arbitraryDec
end MICCompare
#print axioms MICCompare.bounds_nz
#print axioms MICCompare.anchor
#print axioms MICCompare.no_positive_test
namespace MICCompare
open Classical SpectralWidthBase MIC
noncomputable section
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B] [Nonempty B]
theorem midpoint_tests_nonpositive
    (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (a b : B)
    (hone : MIC.adjoin (one B : Tensor (k:=k) B) = one (Option B))
    (hmul : ∀ U V : Tensor (k:=k) B,
      MIC.adjoin (tensorProduct B U V) = tensorProduct (Option B) (MIC.adjoin U) (MIC.adjoin V))
    (hAdjoin : ∀ T : Tensor (k:=k) B, MIC.nz T → MIC.nz (MIC.adjoin T))
    (hZ : MIC.nz (MIC.Z (k:=k) a b))
    (K : Set (Point (k:=k) (B:=B))) (hK : IsCompact K) (hne : K.Nonempty)
    (hSpec : ∀ F∈K, isSpectral (Option B) F)
    (w : ℝ) (hw : 0 < w)
    (hcmp : ∀ L U : Tensor (k:=k) B, MIC.nz L → MIC.nz U → ∀ n : ℕ,
      (∀ F∈K, F (tensorClass _ (MIC.adjoin L)) <
        F (tensorClass _ (tensorProduct _ (MIC.adjoin U) (MIC.power (MIC.Z a b) n)))) →
      2 * (w * MIC.β F₀ L) ≤ 2 * (w * MIC.β F₀ U) + (n:ℝ) * (w * MIC.β F₀ (MIC.P a b)))
    (T : SelectionCompact.Literal.Test (k:=k) (J:=Option B))
    (hT : SelectionCompact.Literal.isTest (MIC.upper F₀ a b) (MIC.lower F₀) T) :
    ∃ F∈K, SelectionCompact.Literal.value T F ≤ 0 := by
  have hJ : 2 ≤ Fintype.card (Option B) := by
    rw [Fintype.card_option]
    have h := Fintype.card_pos (α:=B)
    omega
  exact no_positive_test hJ K hK hne hSpec _ _
    (bounds_nz F₀ a b hAdjoin hZ) (anchor F₀ hF₀)
    (fun U L hu hl hlt => product_compare F₀ hF₀ a b hone hmul K hSpec w hw hcmp U L hu hl hlt) T hT
end
end MICCompare
#print axioms MICCompare.midpoint_tests_nonpositive
namespace MICDev
open SpectralWidthBase SelectionCompact.Literal MIC Classical
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B] [Nonempty B]

abbrev Q (B : Type v) [Fintype B] [DecidableEq B] := Quot (equivalent (k:=k) B) → NNReal
def delta : Tensor (k:=k) B := diagonal Finset.univ 2

theorem oldSet_nonempty : (MIC.oldSet B).Nonempty := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact ⟨some b,by simp [MIC.oldSet]⟩

theorem beta_delta (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) : MIC.β F₀ delta = Real.log 2 := by
  have he : (delta (k:=k) (B:=B)) = SpectralCompact.D 2 := by
    classical
    unfold delta SpectralWidthBase.diagonal SpectralCompact.D
    have hd : (fun j : B => if j ∈ (Finset.univ : Finset B) then 2 else 1) = (fun _ => 2) := by funext j; simp
    generalize hdd : (fun j : B => if j ∈ (Finset.univ : Finset B) then 2 else 1) = d
    rw [hd] at hdd
    subst d
    congr 1
    funext a
    congr 1
    apply propext
    constructor
    · intro h i j
      apply Fin.ext
      exact h ⟨i,Finset.mem_univ _⟩ ⟨j,Finset.mem_univ _⟩
    · intro h i j
      exact congrArg Fin.val (h i.val j.val)
  unfold MIC.β SpectralWidthBase.logValue
  rw [he]
  change Real.log (F₀ (SpectralCompact.cl (SpectralCompact.D 2)) : ℝ) = Real.log 2
  rw [SpectralCompact.D_eval hF₀ 2]
  norm_num

theorem pos_eval (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (T : Tensor (k:=k) B) (hT : MIC.nz T) :
    0 < (F₀ (tensorClass B T) : ℝ) := by
  have hp := SWDiagonal.positive_nonzero F₀ hF₀ T (fun h => hT ((SWDiagonal.zero_iff T).2 h))
  exact_mod_cast zero_lt_one.trans_le hp

theorem beta_nonneg (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (T : Tensor (k:=k) B) (hT : MIC.nz T) :
    0 ≤ MIC.β F₀ T := by
  apply Real.log_nonneg
  exact_mod_cast (SWDiagonal.positive_nonzero F₀ hF₀ T (fun hz => hT ((SWDiagonal.zero_iff T).2 hz)))

theorem pow_eval (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (T : Tensor (k:=k) B) (n : Nat) :
    F₀ (tensorClass B (MIC.power T n)) = F₀ (tensorClass B T)^n := by
  induction n with
  | zero => exact hF₀.2.1
  | succ n ih =>
    change F₀ (tensorClass B (tensorProduct B (MIC.power T n) T)) = _
    rw [hF₀.2.2.2.1,ih,pow_succ]

theorem pow_nz (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (T : Tensor (k:=k) B) (hT : MIC.nz T) (n : Nat) :
    MIC.nz (MIC.power T n) := by
  intro hz
  have he := pow_eval F₀ hF₀ T n
  rw [show tensorClass B (MIC.power T n) = tensorClass B (zero B) from hz,hF₀.1] at he
  exact (pow_ne_zero n (by exact_mod_cast (pos_eval F₀ hF₀ T hT).ne') he.symm)

theorem delta_nz : MIC.nz (delta (k:=k) (B:=B)) := by
  intro hz
  exact SWDiagonal.diag_nonzero (Finset.univ : Finset B) 2 Finset.univ_nonempty (by decide) ((SWDiagonal.zero_iff _).mp hz)

theorem beta_pow (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (T : Tensor (k:=k) B) (n : Nat) :
    MIC.β F₀ (MIC.power T n) = (n:ℝ)*MIC.β F₀ T := by
  unfold MIC.β SpectralWidthBase.logValue
  rw [pow_eval F₀ hF₀, NNReal.coe_pow, Real.log_pow]

theorem beta_sum (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (U V : Tensor (k:=k) B) (hU : MIC.nz U) (hV : MIC.nz V) :
    MIC.β F₀ (directSum B U V) = Real.log (Real.exp (MIC.β F₀ U) + Real.exp (MIC.β F₀ V)) := by
  unfold MIC.β SpectralWidthBase.logValue
  rw [hF₀.2.2.1,NNReal.coe_add, Real.exp_log (pos_eval F₀ hF₀ U hU),Real.exp_log (pos_eval F₀ hF₀ V hV)]

def HA (F₀ : MIC.Points (k:=k) B) (U V : Tensor (k:=k) B) :=
  MIC.β F₀ (directSum B U V) - Real.log 2 - (1/2:ℝ)*(MIC.β F₀ U+MIC.β F₀ V)

theorem HA_center (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (U V : Tensor (k:=k) B) (hU : MIC.nz U) (hV : MIC.nz V) :
    HA F₀ U V = EVDScalar.centered 1 (MIC.β F₀ U) (MIC.β F₀ V) 1 := by
  rw [HA,beta_sum F₀ hF₀ U V hU hV]
  unfold EVDScalar.centered
  simp only [Nat.cast_one,one_mul,div_one]
  rw [Real.log_div (by positivity : (Real.exp (MIC.β F₀ U)+Real.exp (MIC.β F₀ V)) ≠ 0) (by norm_num)]
  ring

def At (F₀ : MIC.Points (k:=k) B) (U V : Tensor (k:=k) B) : SelectionCompact.Literal.Test (k:=k) (J:=Option B) :=
  ([((MIC.adjoin (directSum B U V),MIC.β F₀ (directSum B U V)),1)],
    [((MIC.adjoin delta,MIC.β F₀ delta),1+HA F₀ U V/Real.log 2),
      ((MIC.adjoin U,MIC.β F₀ U),1/2),((MIC.adjoin V,MIC.β F₀ V),1/2)])

theorem mem_low (F₀ : MIC.Points (k:=k) B) (T : Tensor (k:=k) B) (hT : MIC.nz T) :
    (tensorClass _ (MIC.adjoin T),MIC.β F₀ T) ∈ MIC.lower F₀ := ⟨T,hT,rfl⟩

theorem At_valid (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (a b : B)
    (U V : Tensor (k:=k) B) (hU : MIC.nz U) (hV : MIC.nz V) :
    isTest (MIC.upper F₀ a b) (MIC.lower F₀) (At F₀ U V) := by
  have hS := mem_low F₀ (directSum B U V) (EVDTensor.sum_nonzero _ _ hU)
  have hD := mem_low F₀ delta delta_nz
  have h1 := mem_low F₀ U hU
  have h2 := mem_low F₀ V hV
  have hHA : 0 ≤ HA F₀ U V := by rw [HA_center F₀ hF₀ U V hU hV]; exact (SelScalar.center_bound (by norm_num : (0:ℝ)<1)).1
  have hcoef : 0 ≤ 1 + HA F₀ U V / Real.log 2 := by positivity
  refine ⟨?_,?_,?_⟩
  · simp [At,allowed]
    exact Or.inl hS
  · simp [At,allowed,hcoef]
    exact ⟨hD,h1,h2⟩
  · simp [At,linear,beta_delta F₀ hF₀]
    unfold HA
    field_simp [SelScalar.Lpos.ne'] <;> ring

def AF (F : MIC.Points (k:=k) (Option B)) (U V : Tensor (k:=k) B) :=
  SpectralWidthBase.logValue F (MIC.adjoin (directSum B U V)) - width F (MIC.oldSet B) * Real.log 2 -
    (1/2:ℝ)*(SpectralWidthBase.logValue F (MIC.adjoin U)+SpectralWidthBase.logValue F (MIC.adjoin V))

theorem At_value (F₀ : MIC.Points (k:=k) B) (F : MIC.Points (k:=k) (Option B)) (U V : Tensor (k:=k) B)
    (hd : SpectralWidthBase.logValue F (MIC.adjoin (delta (k:=k) (B:=B))) = width F (MIC.oldSet B) * Real.log 2) :
    value (At F₀ U V) F = AF F U V - HA F₀ U V * width F (MIC.oldSet B) := by
  unfold value At linear
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul]
  change SpectralWidthBase.logValue F (MIC.adjoin (directSum B U V)) - ((1+HA F₀ U V/Real.log 2) * SpectralWidthBase.logValue F (MIC.adjoin (delta (k:=k) (B:=B))) + (1/2*SpectralWidthBase.logValue F (MIC.adjoin U) + 1/2*SpectralWidthBase.logValue F (MIC.adjoin V))) = _
  rw [hd]
  unfold AF
  field_simp [SelScalar.Lpos.ne'] <;> ring

theorem AF_center (F : MIC.Points (k:=k) (Option B)) (U V : Tensor (k:=k) B)
    (hSum : SpectralWidthBase.logValue F (MIC.adjoin (directSum B U V)) = width F (MIC.oldSet B) * Real.log
      (Real.exp (SpectralWidthBase.logValue F (MIC.adjoin U)/width F (MIC.oldSet B)) + Real.exp (SpectralWidthBase.logValue F (MIC.adjoin V)/width F (MIC.oldSet B)))) :
    AF F U V = EVDScalar.centered (width F (MIC.oldSet B)) (SpectralWidthBase.logValue F (MIC.adjoin U)) (SpectralWidthBase.logValue F (MIC.adjoin V)) 1 := by
  unfold AF
  rw [hSum]
  unfold EVDScalar.centered
  simp only [Nat.cast_one,one_mul]
  rw [Real.log_div (by positivity : (Real.exp _ + Real.exp _) ≠ 0) (by norm_num)]
  ring

#print axioms At_valid
#print axioms At_value
#print axioms AF_center
end MICDev
namespace MICDev
open SpectralWidthBase SelectionCompact.Literal MIC Classical
open scoped Topology
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B] [Nonempty B]

theorem dev_approx (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀) (a b : B)
    (K : Set (MIC.Points (k:=k) (Option B))) (hSpec : ∀ F∈K,isSpectral _ F)
    (hdiag : ∀ F∈K, SpectralWidthBase.logValue F (MIC.adjoin (delta (k:=k) (B:=B))) = width F (MIC.oldSet B) * Real.log 2)
    (hpow : ∀ F∈K, ∀ (T : Tensor (k:=k) B) (n : Nat), SpectralWidthBase.logValue F (MIC.adjoin (MIC.power T n)) = (n:ℝ)*SpectralWidthBase.logValue F (MIC.adjoin T))
    (hsum : ∀ F∈K, ∀ (U V : Tensor (k:=k) B), MIC.nz U → MIC.nz V → 0 < width F (MIC.oldSet B) →
      SpectralWidthBase.logValue F (MIC.adjoin (directSum B U V)) = width F (MIC.oldSet B) * Real.log
        (Real.exp (SpectralWidthBase.logValue F (MIC.adjoin U)/width F (MIC.oldSet B)) + Real.exp (SpectralWidthBase.logValue F (MIC.adjoin V)/width F (MIC.oldSet B))))
    (hzero : ∀ F∈K, width F (MIC.oldSet B)=0 → ∀ (T : Tensor (k:=k) B), MIC.nz T → SpectralWidthBase.logValue F (MIC.adjoin T)=0)
    (T : Tensor (k:=k) B) (hT : MIC.nz T) : Approx K (MIC.upper F₀ a b) (MIC.lower F₀) (MIC.dev F₀ T) := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (4*SelScalar.L/ε))
  have hn' : 0<n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ((le_max_left _ _).trans hn.le))
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn'
  let m := SelScalar.b 1 (MIC.β F₀ T) n
  let U := MIC.power T n
  let V := MIC.power (delta (k:=k) (B:=B)) m
  have hUn : MIC.nz U := pow_nz F₀ hF₀ T hT n
  have hVn : MIC.nz V := pow_nz F₀ hF₀ _ delta_nz m
  let W := scl (2/(n:ℝ)) (At F₀ U V)
  refine ⟨W,test_scl _ _ _ _ (by positivity) (At_valid F₀ hF₀ a b U V hUn hVn),?_⟩
  intro F hF
  have hσ := EVDAssembly.width_nonneg F (MIC.oldSet B) (hSpec F hF)
  have hmax := SelBridge.width_le_one (MIC.oldSet B) F (hSpec F hF) oldSet_nonempty
  change |value W F - MIC.dev F₀ T F| ≤ ε
  rw [value_scl,At_value F₀ F U V (hdiag F hF)]
  rcases eq_or_lt_of_le hσ with h0|hpos
  · have hz := h0.symm
    have hAF : AF F U V = 0 := by
      unfold AF
      rw [hzero F hF hz _ (EVDTensor.sum_nonzero _ _ hUn), hzero F hF hz U hUn, hzero F hF hz V hVn,hz]
      ring
    simp [hAF,MIC.dev,hz,hzero F hF hz T hT,hε.le]
  · rw [AF_center F U V (hsum F hF U V hUn hVn hpos),HA_center F₀ hF₀ U V hUn hVn]
    have hFU := hpow F hF T n
    have hFV := hpow F hF (delta (k:=k) (B:=B)) m
    rw [hdiag F hF] at hFV
    have hHU := beta_pow F₀ hF₀ T n
    have hHV := beta_pow F₀ hF₀ (delta (k:=k) (B:=B)) m
    rw [beta_delta F₀ hF₀] at hHV
    change SpectralWidthBase.logValue F (MIC.adjoin U) = _ at hFU
    change SpectralWidthBase.logValue F (MIC.adjoin V) = _ at hFV
    change MIC.β F₀ U = _ at hHU
    change MIC.β F₀ V = _ at hHV
    rw [hFU,hFV,hHU,hHV]
    have he := SelScalar.test_error (w:=1) (h:=MIC.β F₀ T) (σ:=width F (MIC.oldSet B))
      (x:=SpectralWidthBase.logValue F (MIC.adjoin T)) (by norm_num) (beta_nonneg F₀ hF₀ T hT) hpos hmax n hn'
    simp only [SelScalar.test,one_mul,div_one,SelScalar.L] at he
    change |2/(n:ℝ) * (EVDScalar.centered (width F (MIC.oldSet B)) ((n:ℝ)*SpectralWidthBase.logValue F (MIC.adjoin T)) ((m:ℝ)*(width F (MIC.oldSet B)*Real.log 2)) 1 - EVDScalar.centered 1 ((n:ℝ)*MIC.β F₀ T) ((m:ℝ)*Real.log 2) 1 * width F (MIC.oldSet B))-MIC.dev F₀ T F| ≤ ε
    apply he.trans
    apply (div_le_iff₀ hnR).2
    have h := lt_of_le_of_lt (le_max_right 1 (4*SelScalar.L/ε)) hn
    exact ((div_lt_iff₀ hε).1 h).le.trans_eq (mul_comm _ _)

theorem dev_cont (F₀ : MIC.Points (k:=k) B) (K : Set (MIC.Points (k:=k) (Option B)))
    (hSpec : ∀ F∈K,isSpectral _ F)
    (T : Tensor (k:=k) B) (hT : MIC.nz (MIC.adjoin T)) : ContinuousOn (MIC.dev F₀ T) K := by
  have h1 := SelectionCompact.Literal.log_cont K hSpec (MIC.adjoin T) hT
  have hD : MIC.nz (diagonal (k:=k) (MIC.oldSet B) 2) := by
    intro hz
    exact SWDiagonal.diag_nonzero _ _ oldSet_nonempty (by decide) ((SWDiagonal.zero_iff _).mp hz)
  have h2 := (SelectionCompact.Literal.log_cont K hSpec _ hD).div_const (Real.log 2)
  exact (h1.sub (h2.mul continuousOn_const)).abs

#print axioms dev_approx
#print axioms dev_cont
end MICDev
namespace MICGeometry
open Classical SpectralWidthBase MIC
open scoped BigOperators
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B]
noncomputable section

theorem test_D (F₀ : MIC.Points (k:=k) B) (a b : B)
    (hP : MIC.nz (MIC.P (k:=k) a b)) :
    SelectionCompact.Literal.isTest (MIC.upper F₀ a b) (MIC.lower F₀) (MIC.D F₀ a b) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    simp only [MIC.D,List.mem_singleton] at ht
    subst t
    constructor
    · exact Or.inr rfl
    · norm_num
  · intro t ht
    simp only [MIC.D,List.mem_singleton] at ht
    subst t
    constructor
    · exact ⟨MIC.P a b,hP,rfl⟩
    · norm_num
  · simp [MIC.D,SelectionCompact.Literal.linear]
    ring

theorem value_D (F₀ : MIC.Points (k:=k) B) (a b : B)
    (F : MIC.Points (k:=k) (Option B)) :
    SelectionCompact.Literal.value (MIC.D F₀ a b) F =
      logValue F (MIC.Z a b) - (1/2)*logValue F (MIC.adjoin (MIC.P a b)) := by
  simp [MIC.D,SelectionCompact.Literal.value,SelectionCompact.Literal.linear,
    SelectionCompact.Literal.logValue,logValue,SpectralCompact.cl,tensorClass]
  rfl

theorem wire_pos {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (F : MIC.Points (k:=k) I) (hF : isSpectral I F) (x y : I) :
    0 < (F (tensorClass I (MIC.wire x y)):ℝ) := by
  exact_mod_cast (zero_lt_one.trans_le (SWDiagonal.positive_nonzero F hF _
    (SWDiagonal.diag_nonzero {x,y} 2 (by simp) (by decide))))

theorem width_subset {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    (F : MIC.Points (k:=k) I) (hF : isSpectral I F)
    (S T : Finset I) (hS : S.Nonempty) (hST : S⊆T) :
    width F S ≤ width F T := by
  unfold width logValue
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log
  · exact_mod_cast (zero_lt_one.trans_le (SWDiagonal.positive_nonzero F hF _
      (SWDiagonal.diag_nonzero S 2 hS (by decide))))
  · exact_mod_cast SWDiagonal.diag_F_subset F hF S T hS hST 2

theorem triangle (F : MIC.Points (k:=k) (Option B)) (hF : isSpectral _ F)
    (a b : B) :
    distance F (Option.some a) (Option.some b) ≤
      distance F (Option.some a) none + distance F none (Option.some b) := by
  exact (width_subset F hF {_root_.Option.some a,_root_.Option.some b}
    {_root_.Option.some a,none,_root_.Option.some b} (by simp) (by simp [Finset.insert_subset_iff])).trans
      (SWTree.triangle_wire_width F hF (Option.some a) none (Option.some b))

theorem amgm_log (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    0 ≤ Real.log (x+y)-Real.log 2-(Real.log x+Real.log y)/2 ∧
    (Real.log (x+y)-Real.log 2-(Real.log x+Real.log y)/2=0 → x=y) := by
  have h0 : 0 < 4*x*y := by positivity
  have h1 : 0 < (x+y)^2 := by positivity
  have hle : 4*x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  have hlog := Real.log_le_log h0 hle
  rw [Real.log_mul (by positivity : (4:ℝ)*x ≠0) hy.ne',
    Real.log_mul (by norm_num : (4:ℝ)≠0) hx.ne',
    show (4:ℝ)=2^2 by norm_num, Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  refine ⟨by linarith,fun h=>?_⟩
  have hh : Real.log (4*x*y)=Real.log ((x+y)^2) := by
    rw [Real.log_mul (by positivity : (4:ℝ)*x ≠0) hy.ne',
      Real.log_mul (by norm_num : (4:ℝ)≠0) hx.ne',
      show (4:ℝ)=2^2 by norm_num, Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have he : 4*x*y=(x+y)^2 := Real.log_injOn_pos h0 h1 hh
  nlinarith [sq_nonneg (x-y)]

theorem midpoint_from_D (F₀ : MIC.Points (k:=k) B) (a b : B)
    (F : MIC.Points (k:=k) (Option B)) (hF : isSpectral _ F)
    (hP : logValue F (MIC.adjoin (MIC.P a b)) =
      (2*width F (MIC.oldSet B)+distance F (Option.some a) (Option.some b))*Real.log 2)
    (hD : SelectionCompact.Literal.value (MIC.D F₀ a b) F ≤ 0) :
    width F (MIC.oldSet B)=1 ∧
    distance F (Option.some a) none = distance F none (Option.some b) ∧
    distance F (Option.some a) none + distance F none (Option.some b) =
      distance F (Option.some a) (Option.some b) := by
  let x : ℝ := F (tensorClass _ (MIC.X a))
  let y : ℝ := F (tensorClass _ (MIC.Y b))
  have hx : 0<x := wire_pos F hF (Option.some a) none
  have hy : 0<y := wire_pos F hF none (Option.some b)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW := SelBridge.width_le_one (MIC.oldSet B) F hF
    (show (MIC.oldSet B).Nonempty from ⟨Option.some a,by simp [MIC.oldSet]⟩)
  have hT := triangle F hF a b
  have hZ : logValue F (MIC.Z a b)=Real.log (x+y) := by
    unfold logValue MIC.Z
    rw [hF.2.2.1]
    rfl
  have hax : Real.log x=distance F (Option.some a) none*Real.log 2 := by
    change logValue F (MIC.X a) = _
    unfold distance width
    change logValue F (MIC.X a) = logValue F (MIC.X a) / Real.log 2 * Real.log 2
    field_simp
  have hay : Real.log y=distance F none (Option.some b)*Real.log 2 := by
    change logValue F (MIC.Y b) = _
    unfold distance width
    change logValue F (MIC.Y b) = logValue F (MIC.Y b) / Real.log 2 * Real.log 2
    field_simp
  obtain ⟨ham,hameq⟩ := amgm_log x y hx hy
  rw [value_D,hZ,hP] at hD
  have hsum : Real.log (x+y)- (1/2)*
        ((2*width F (MIC.oldSet B)+distance F (Option.some a) (Option.some b))*Real.log 2) =
      (Real.log (x+y)-Real.log 2-(Real.log x+Real.log y)/2) +
      (1-width F (MIC.oldSet B))*Real.log 2 +
      (distance F (Option.some a) none+distance F none (Option.some b)-
        distance F (Option.some a) (Option.some b))*Real.log 2/2 := by
    rw [hax,hay]
    ring
  have hWn : 0≤(1-width F (MIC.oldSet B))*Real.log 2 :=
    mul_nonneg (sub_nonneg.mpr hW) h2.le
  have hTn : 0≤(distance F (Option.some a) none+distance F none (Option.some b)-
      distance F (Option.some a) (Option.some b))*Real.log 2/2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hT) h2.le) (by norm_num)
  rw [hsum] at hD
  have hAm : Real.log (x+y)-Real.log 2-(Real.log x+Real.log y)/2 = 0 := by linarith
  have hWe : (1-width F (MIC.oldSet B))*Real.log 2=0 := by linarith
  have hTe : (distance F (Option.some a) none+distance F none (Option.some b)-
      distance F (Option.some a) (Option.some b))*Real.log 2=0 := by linarith
  have hexy := hameq hAm
  have hxy := congrArg Real.log hexy
  rw [hax,hay] at hxy
  refine ⟨?_,?_,?_⟩
  · have he := (mul_eq_zero.mp hWe).resolve_right h2.ne'
    linarith
  · exact (mul_right_cancel₀ h2.ne' hxy)
  · have he := (mul_eq_zero.mp hTe).resolve_right h2.ne'
    linarith

theorem finish_distances (F₀ : MIC.Points (k:=k) B) (a b : B)
    (F : MIC.Points (k:=k) (Option B)) (w : ℝ)
    (hW : width F (MIC.oldSet B)=1)
    (hmid : distance F (Option.some a) none = distance F none (Option.some b))
    (hT : distance F (Option.some a) none + distance F none (Option.some b) =
      distance F (Option.some a) (Option.some b))
    (hdev : ∀ T : Tensor (k:=k) B, MIC.nz T → MIC.dev F₀ T F=0)
    (hnz : MIC.nz (MIC.wire (k:=k) a b))
    (hwire : MIC.adjoin (MIC.wire (k:=k) a b)=MIC.wire (Option.some a) (Option.some b)) :
    (∀ U : Tensor (k:=k) B, MIC.nz U → w*logValue F (MIC.adjoin U)=w*logValue F₀ U) ∧
    w*distance F (Option.some a) none = (w*logValue F₀ (MIC.wire a b)/Real.log 2)/2 ∧
    w*distance F none (Option.some b) = (w*logValue F₀ (MIC.wire a b)/Real.log 2)/2 := by
  have hvals (U : Tensor (k:=k) B) (hU : MIC.nz U) :
      logValue F (MIC.adjoin U)=logValue F₀ U := by
    have hh := hdev U hU
    unfold MIC.dev MIC.β at hh
    rw [hW,one_mul,abs_eq_zero] at hh
    exact sub_eq_zero.mp hh
  have hWire := hvals (MIC.wire a b) hnz
  rw [hwire] at hWire
  have hdist : distance F (Option.some a) (Option.some b) =
      logValue F₀ (MIC.wire a b)/Real.log 2 := by
    unfold distance width
    change logValue F (MIC.wire (Option.some a) (Option.some b))/Real.log 2 = _
    rw [hWire]
  refine ⟨fun U hU=>congrArg (w*·) (hvals U hU),?_,?_⟩
  · have h : distance F (Option.some a) none =
      (logValue F₀ (MIC.wire a b)/Real.log 2)/2 := by linarith
    rw [h]
    ring
  · have h : distance F none (Option.some b) =
      (logValue F₀ (MIC.wire a b)/Real.log 2)/2 := by linarith
    rw [h]
    ring

#print axioms test_D
#print axioms value_D
#print axioms midpoint_from_D
#print axioms finish_distances
end
end MICGeometry
set_option maxHeartbeats 2000000
noncomputable section
namespace MICFinish
open Classical SpectralWidthBase MIC SelectionCompact.Literal
universe u v
variable {k : Type u} [Field k] {B : Type v} [Fintype B] [DecidableEq B] [Nonempty B]

theorem solve (a b : B) (w : ℝ) (hw : 0<w) (F₀ : MIC.Points (k:=k) B) (hF₀ : isSpectral B F₀)
    (K : Set (MIC.Points (k:=k) (Option B))) (hne : K.Nonempty) (hK : IsCompact K)
    (hSpec : ∀ F∈K,isSpectral (Option B) F)
    (hcmp : ∀ L U : Tensor (k:=k) B, MIC.nz L → MIC.nz U → ∀ n : ℕ,
      (∀ F∈K, F (tensorClass _ (MIC.adjoin L)) <
        F (tensorClass _ (tensorProduct _ (MIC.adjoin U) (MIC.power (MIC.Z a b) n)))) →
      2 * (w * MIC.β F₀ L) ≤ 2 * (w * MIC.β F₀ U) + (n:ℝ) * (w * MIC.β F₀ (MIC.P a b))) :
    ∃ F∈K, (∀ U : Tensor (k:=k) B, MIC.nz U → w*SpectralWidthBase.logValue F (MIC.adjoin U)=w*SpectralWidthBase.logValue F₀ U) ∧
    w*distance F (Option.some a) none = (w*SpectralWidthBase.logValue F₀ (MIC.wire a b)/Real.log 2)/2 ∧
    w*distance F none (Option.some b) = (w*SpectralWidthBase.logValue F₀ (MIC.wire a b)/Real.log 2)/2 := by
  have hJ : 2 ≤ Fintype.card (Option B) := by
    rw [Fintype.card_option]
    have h := Fintype.card_pos (α:=B)
    omega
  have hAdjoin : ∀ T : Tensor (k:=k) B,MIC.nz T → MIC.nz (MIC.adjoin T) := MICAdjoin.adjoin_nz
  have hZ := MICAdjoin.Z_nz (k:=k) a b
  have hnot := MICCompare.midpoint_tests_nonpositive F₀ hF₀ a b MICAdjoin.adjoin_one MICAdjoin.adjoin_prod hAdjoin hZ K hK hne hSpec w hw hcmp
  have hD := MICGeometry.test_D F₀ a b (MICAdjoin.P_nz a b)
  have hDZ := MICCompare.bounds_nz F₀ a b hAdjoin hZ
  have hdc := SelectionCompact.Literal.test_cont K hSpec _ _ hDZ _ hD
  let I := {T : Tensor (k:=k) B // MIC.nz T}
  have hap (t : I) : Approx K (MIC.upper F₀ a b) (MIC.lower F₀) (MIC.dev F₀ t.val) := by
    apply MICDev.dev_approx F₀ hF₀ a b K hSpec ?_ ?_ ?_ ?_ t.val t.property
    · intro F hF
      unfold MICDev.delta
      rw [MICAdjoin.adjoin_diag,EVDAssembly.log_diag]
    · intro F hF T n
      exact MICAdjoin.log_power F (hSpec F hF) T n
    · intro F hF U V hU hV hw'
      exact MICAdjoin.old_log_sum F hJ (hSpec F hF) hw' U V hU hV
    · intro F hF hw' T hT
      exact MICAdjoin.old_zero_width F hJ (hSpec F hF) hw' T hT
  obtain ⟨F,hF,hzero,hDval⟩ := SelectionCompact.Literal.select_approx K hK hne _ _ hnot
    (fun t : I => MIC.dev F₀ t.val) (value (MIC.D F₀ a b)) (approx_test K _ _ _ hD) hdc hap
    (fun t=>MICDev.dev_cont F₀ K hSpec t.val (hAdjoin _ t.property)) (fun t F _=>abs_nonneg _)
  obtain ⟨hW,heq,hsum⟩ := MICGeometry.midpoint_from_D F₀ a b F (hSpec F hF) (MICAdjoin.log_P F (hSpec F hF) a b) hDval
  exact ⟨F,hF,MICGeometry.finish_distances F₀ a b F w hW heq hsum (fun T hT=>hzero ⟨T,hT⟩) (MICAdjoin.wire_nz a b) (MICAdjoin.adjoin_wire a b)⟩
#print axioms solve
end MICFinish

namespace MICFinish
open Classical SpectralWidthBase MIC

theorem finish : ∀ (k : Type*) (B : Type*) [_root_.Field k] [_root_.Fintype B],
  ∀ a b : B, a ≠ b →
  letI : _root_.DecidableEq B := _root_.Classical.decEq B
  let Tensor (I : Type _) := Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → k
  let restricts (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) k,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
          U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) := restricts I U V ∧ restricts I V U
  let tensorClass (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I] :=
    _root_.Quot.mk (equivalent I)
  let zero (I : Type _) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum (I : Type _) [_root_.Fintype I] (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (I : Type _) (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let isSpectral (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent I) → _root_.NNReal) : Prop :=
    F (tensorClass I (zero I)) = 0 ∧
    F (tensorClass I (one I)) = 1 ∧
    (∀ U V : Tensor I, F (tensorClass I (directSum I U V)) =
      F (tensorClass I U) + F (tensorClass I V)) ∧
    (∀ U V : Tensor I, F (tensorClass I (tensorProduct I U V)) =
      F (tensorClass I U) * F (tensorClass I V)) ∧
    (∀ U V : Tensor I, restricts I U V → F (tensorClass I V) ≤ F (tensorClass I U))
  let J := _root_.Option B
  let p : J := _root_.Option.none
  let adjoin (U : Tensor B) : Tensor J :=
    let dims : J → _root_.Nat
      | .none => 1
      | .some i => U.1 i
    ⟨dims, fun x => U.2 (fun i => x (_root_.Option.some i))⟩
  let diagonal (I : Type _) [_root_.DecidableEq I]
      (S : _root_.Finset I) (r : _root_.Nat) : Tensor I :=
    ⟨fun i => if i ∈ S then r else 1, fun x =>
      @_root_.ite k (∀ i j : ↥S, (x i.val).val = (x j.val).val)
        (_root_.Classical.propDecidable _) 1 0⟩
  let wire (I : Type _) [_root_.DecidableEq I] (x y : I) : Tensor I :=
    diagonal I (_root_.Insert.insert x (_root_.Insert.insert y ∅)) 2
  let power (I : Type _) (U : Tensor I) (n : _root_.Nat) : Tensor I :=
    _root_.Nat.rec (one I) (fun _ V => tensorProduct I V U) n
  let logValue (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent I) → _root_.NNReal) (U : Tensor I) : _root_.Real :=
    _root_.Real.log (F (tensorClass I U) : _root_.Real)
  let nonzero (U : Tensor B) : Prop := tensorClass B U ≠ tensorClass B (zero B)
  let X := wire J (_root_.Option.some a) p
  let Y := wire J p (_root_.Option.some b)
  let Z := directSum J X Y
  let P := tensorProduct B (power B (diagonal B _root_.Finset.univ 2) 2) (wire B a b)
  ∀ (w : _root_.Real) (F₀ : _root_.Quot (equivalent B) → _root_.NNReal),
    0 < w → isSpectral B F₀ →
    let H (U : Tensor B) := w * logValue B F₀ U
    let oldDistance (x y : B) : _root_.Real := H (wire B x y) / _root_.Real.log 2
    let l := oldDistance a b
    (∀ x y : B, x ≠ y → 0 < oldDistance x y) →
    ∀ K : _root_.Set (_root_.Quot (equivalent J) → _root_.NNReal),
      _root_.Set.Nonempty K → _root_.IsCompact K →
      (∀ F ∈ K, isSpectral J F) →
      (∀ L U : Tensor B, nonzero L → nonzero U → ∀ n : _root_.Nat,
        (∀ F ∈ K, F (tensorClass J (adjoin L)) <
          F (tensorClass J (tensorProduct J (adjoin U) (power J Z n)))) →
        2 * H L ≤ 2 * H U + (n : _root_.Real) * H P) →
      ∃ F ∈ K,
        (∀ U : Tensor B, nonzero U → w * logValue J F (adjoin U) = H U) ∧
        let d (x y : J) := w * (logValue J F (wire J x y) / _root_.Real.log 2)
        d (_root_.Option.some a) p = l / 2 ∧ d p (_root_.Option.some b) = l / 2 := by
  intro k B _ _ a b hab Tensor restricts equivalent tensorClass zero one directSum tensorProduct isSpectral J p adjoin diagonal wire power logValue nonzero X Y Z P w F₀ hw hF₀ H oldDistance l hdist K hne hK hSpec hcmp
  letI : Nonempty B := ⟨a⟩
  exact MICFinish.solve a b w hw F₀ hF₀ K hne hK hSpec hcmp
#print axioms finish
end MICFinish


theorem MidpointInsertionCriterion : (
∀ (k : Type*) (B : Type*) [_root_.Field k] [_root_.Fintype B],
  ∀ a b : B, a ≠ b →
  letI : _root_.DecidableEq B := _root_.Classical.decEq B
  let Tensor (I : Type _) := Σ dims : I → _root_.Nat, (∀ i : I, _root_.Fin (dims i)) → k
  let restricts (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) : Prop :=
    ∃ maps : ∀ i : I, _root_.Matrix (_root_.Fin (V.1 i)) (_root_.Fin (U.1 i)) k,
      ∀ y : ∀ i : I, _root_.Fin (V.1 i),
        V.2 y = _root_.Finset.sum _root_.Finset.univ (fun x : ∀ i : I, _root_.Fin (U.1 i) =>
          U.2 x * _root_.Finset.prod _root_.Finset.univ (fun i : I => maps i (y i) (x i)))
  let equivalent (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (U V : Tensor I) := restricts I U V ∧ restricts I V U
  let tensorClass (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I] :=
    _root_.Quot.mk (equivalent I)
  let zero (I : Type _) : Tensor I := ⟨fun _ => 0, fun _ => 0⟩
  let one (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let directSum (I : Type _) [_root_.Fintype I] (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i + V.1 i, fun x =>
      if h : ∀ i : I, (x i).val < U.1 i then
        U.2 (fun i => _root_.Fin.castLT (x i) (h i))
      else if h : ∀ i : I, U.1 i ≤ (x i).val then
        V.2 (fun i => _root_.Fin.subNat (U.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (x i)) (h i))
      else 0⟩
  let tensorProduct (I : Type _) (U V : Tensor I) : Tensor I :=
    ⟨fun i => U.1 i * V.1 i, fun x =>
      U.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).1) *
      V.2 (fun i => (_root_.Equiv.symm _root_.finProdFinEquiv (x i)).2)⟩
  let isSpectral (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent I) → _root_.NNReal) : Prop :=
    F (tensorClass I (zero I)) = 0 ∧
    F (tensorClass I (one I)) = 1 ∧
    (∀ U V : Tensor I, F (tensorClass I (directSum I U V)) =
      F (tensorClass I U) + F (tensorClass I V)) ∧
    (∀ U V : Tensor I, F (tensorClass I (tensorProduct I U V)) =
      F (tensorClass I U) * F (tensorClass I V)) ∧
    (∀ U V : Tensor I, restricts I U V → F (tensorClass I V) ≤ F (tensorClass I U))
  let J := _root_.Option B
  let p : J := _root_.Option.none
  let adjoin (U : Tensor B) : Tensor J :=
    let dims : J → _root_.Nat
      | .none => 1
      | .some i => U.1 i
    ⟨dims, fun x => U.2 (fun i => x (_root_.Option.some i))⟩
  let diagonal (I : Type _) [_root_.DecidableEq I]
      (S : _root_.Finset I) (r : _root_.Nat) : Tensor I :=
    ⟨fun i => if i ∈ S then r else 1, fun x =>
      @_root_.ite k (∀ i j : ↥S, (x i.val).val = (x j.val).val)
        (_root_.Classical.propDecidable _) 1 0⟩
  let wire (I : Type _) [_root_.DecidableEq I] (x y : I) : Tensor I :=
    diagonal I (_root_.Insert.insert x (_root_.Insert.insert y ∅)) 2
  let power (I : Type _) (U : Tensor I) (n : _root_.Nat) : Tensor I :=
    _root_.Nat.rec (one I) (fun _ V => tensorProduct I V U) n
  let logValue (I : Type _) [_root_.Fintype I] [_root_.DecidableEq I]
      (F : _root_.Quot (equivalent I) → _root_.NNReal) (U : Tensor I) : _root_.Real :=
    _root_.Real.log (F (tensorClass I U) : _root_.Real)
  let nonzero (U : Tensor B) : Prop := tensorClass B U ≠ tensorClass B (zero B)
  let X := wire J (_root_.Option.some a) p
  let Y := wire J p (_root_.Option.some b)
  let Z := directSum J X Y
  let P := tensorProduct B (power B (diagonal B _root_.Finset.univ 2) 2) (wire B a b)
  ∀ (w : _root_.Real) (F₀ : _root_.Quot (equivalent B) → _root_.NNReal),
    0 < w → isSpectral B F₀ →
    let H (U : Tensor B) := w * logValue B F₀ U
    let oldDistance (x y : B) : _root_.Real := H (wire B x y) / _root_.Real.log 2
    let l := oldDistance a b
    (∀ x y : B, x ≠ y → 0 < oldDistance x y) →
    ∀ K : _root_.Set (_root_.Quot (equivalent J) → _root_.NNReal),
      _root_.Set.Nonempty K → _root_.IsCompact K →
      (∀ F ∈ K, isSpectral J F) →
      (∀ L U : Tensor B, nonzero L → nonzero U → ∀ n : _root_.Nat,
        (∀ F ∈ K, F (tensorClass J (adjoin L)) <
          F (tensorClass J (tensorProduct J (adjoin U) (power J Z n)))) →
        2 * H L ≤ 2 * H U + (n : _root_.Real) * H P) →
      ∃ F ∈ K,
        (∀ U : Tensor B, nonzero U → w * logValue J F (adjoin U) = H U) ∧
        let d (x y : J) := w * (logValue J F (wire J x y) / _root_.Real.log 2)
        d (_root_.Option.some a) p = l / 2 ∧ d p (_root_.Option.some b) = l / 2
) :=
(by exact MICFinish.finish)
