import Mathlib
import Proofs.SpectralCompactnessAndFlattenings
import Proofs.Separation

set_option maxHeartbeats 2000000

namespace StrictTensor
open SpectralCompact
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
abbrev Q (k J : Type*) [Field k] [Fintype J] [DecidableEq J] := Quot (@equivalent k J _ _ _)
def power (U : Tensor k J) (j : Nat) : Tensor k J :=
  Nat.rec one (fun _ p => tensorProduct p U) j
def tensorLe (x y : Q k J) : Prop :=
  Quot.liftOn x (fun X => Quot.liftOn y (fun Y => restricts Y X) (by
    intro A B h
    apply propext
    exact ⟨fun h' => SeparationTensorBridge.restrict_trans _ _ _ h.2 h',
      fun h' => SeparationTensorBridge.restrict_trans _ _ _ h.1 h'⟩)) (by
    intro A B h
    refine Quot.inductionOn y ?_
    intro Y
    apply propext
    exact ⟨fun h' => SeparationTensorBridge.restrict_trans _ _ _ h' h.1,
      fun h' => SeparationTensorBridge.restrict_trans _ _ _ h' h.2⟩)
end StrictTensor


namespace StrictTensor
open SpectralCompact
open scoped BigOperators
noncomputable section
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nonempty J]

theorem reindex_restrict (U V : Tensor k J) (e : ∀ j, Fin (V.1 j) ≃ Fin (U.1 j))
    (h : ∀ y,V.2 y=U.2 (fun j => e j (y j))) : restricts U V := by
  classical
  refine ⟨fun j y x => if x=e j y then 1 else 0,?_⟩
  intro y
  let x₀ := fun j => e j (y j)
  rw [Finset.sum_eq_single x₀]
  · simp [x₀,h]
  · intro x hx hne
    have he : ∃ j, x j≠x₀ j := by contrapose! hne; exact funext hne
    obtain ⟨j,hj⟩:=he
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),mul_zero]
  · simp

theorem reindex_equiv (U V : Tensor k J) (e : ∀ j, Fin (V.1 j) ≃ Fin (U.1 j))
    (h : ∀ y,V.2 y=U.2 (fun j => e j (y j))) : equivalent U V := by
  refine ⟨reindex_restrict U V e h,reindex_restrict V U (fun j => (e j).symm) ?_⟩
  intro x
  rw [h]
  apply congrArg U.2
  funext j
  exact (e j).apply_symm_apply (x j) |>.symm

theorem ds_left (U V : Tensor k J) (u : ∀ j, Fin (U.1 j)) :
    (directSum U V).2 (SpectralBlock.fstCoord U.1 V.1 u)=U.2 u := by
  unfold directSum
  dsimp
  have h : ∀ j,(SpectralBlock.fstCoord U.1 V.1 u j).val < U.1 j := fun j => (u j).isLt
  rw [dif_pos h]
  rfl

theorem ds_right (U V : Tensor k J) (v : ∀ j, Fin (V.1 j)) :
    (directSum U V).2 (SpectralBlock.sndCoord U.1 V.1 v)=V.2 v := by
  unfold directSum
  dsimp
  have h : ¬∀ j, (SpectralBlock.sndCoord U.1 V.1 v j).val<U.1 j := by
    intro hh
    obtain ⟨j⟩ := ‹Nonempty J›
    specialize hh j
    simp [SpectralBlock.sndCoord] at hh
  rw [dif_neg h,dif_pos (fun j => by simp [SpectralBlock.sndCoord])]
  apply congrArg V.2
  funext j
  apply Fin.ext
  simp [SpectralBlock.sndCoord]

theorem ds_off (U V : Tensor k J) (x : ∀ j, Fin (U.1 j+V.1 j))
    (hx : x∉Set.range (SpectralBlock.coordEmb U.1 V.1 ‹Nonempty J›)) :
    (directSum U V).2 x=0 := by
  unfold directSum
  dsimp
  rw [dif_neg (fun h => hx (SpectralBlock.coord_mem_first U.1 V.1 ‹Nonempty J› x h)),
    dif_neg (fun h => hx (SpectralBlock.coord_mem_second U.1 V.1 ‹Nonempty J› x h))]

theorem ds_sum (U V : Tensor k J) (f : (∀ j, Fin (U.1 j+V.1 j)) → k) :
    ∑ x, (directSum U V).2 x * f x =
      (∑ u, U.2 u * f (SpectralBlock.fstCoord U.1 V.1 u))+
      (∑ v, V.2 v * f (SpectralBlock.sndCoord U.1 V.1 v)) := by
  classical
  let e := SpectralBlock.coordEmb U.1 V.1 ‹Nonempty J›
  let F : (∀ j,Fin (U.1 j+V.1 j)) → k := fun x => (directSum U V).2 x*f x
  change ∑ x,F x = _
  have hsub : ∑ x∈Finset.univ.map e,F x = ∑ x,F x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hn : x∉Set.range e := by
      intro h
      obtain ⟨z,rfl⟩ := h
      exact hx (Finset.mem_map.mpr ⟨z,Finset.mem_univ _,rfl⟩)
    exact mul_eq_zero_of_left (ds_off U V x hn) _
  rw [← hsub,Finset.sum_map,Fintype.sum_sum_type]
  simp [e,F,ds_left,ds_right]

-- Maps that preserve matching block coordinates and vanish on cross blocks.
def blockMap (U V U' V' : Tensor k J)
    (A : ∀ j, Matrix (Fin (U'.1 j)) (Fin (U.1 j)) k)
    (B' : ∀ j, Matrix (Fin (V'.1 j)) (Fin (V.1 j)) k) (j : J) :
    Matrix (Fin (U'.1 j+V'.1 j)) (Fin (U.1 j+V.1 j)) k :=
  fun y x => match finSumFinEquiv.symm y,finSumFinEquiv.symm x with
    | .inl y,.inl x => A j y x
    | .inr y,.inr x => B' j y x
    | _,_ => 0

theorem restrict_ds (U V U' V' : Tensor k J)
    (hU : restricts U U') (hV : restricts V V') :
    restricts (directSum U V) (directSum U' V') := by
  classical
  obtain ⟨A,hA⟩ := hU
  obtain ⟨B',hB⟩ := hV
  let M := blockMap U V U' V' A B'
  refine ⟨M,?_⟩
  intro y
  rw [ds_sum U V (fun x => ∏ j,M j (y j) (x j))]
  by_cases h : ∀ j,(y j).val<U'.1 j
  · let u := fun j => Fin.castLT (y j) (h j)
    have hy : y=SpectralBlock.fstCoord U'.1 V'.1 u := by funext j; apply Fin.ext; rfl
    rw [hy,ds_left,hA]
    have hleft (x : ∀ j,Fin (U.1 j)) : (∏ j, M j (SpectralBlock.fstCoord U'.1 V'.1 u j)
      (SpectralBlock.fstCoord U.1 V.1 x j))=∏ j,A j (u j) (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [M,blockMap,SpectralBlock.fstCoord,← finSumFinEquiv_apply_left]
    have hright (x : ∀ j,Fin (V.1 j)) : (∏ j, M j (SpectralBlock.fstCoord U'.1 V'.1 u j)
      (SpectralBlock.sndCoord U.1 V.1 x j))=0 := by
      obtain ⟨j⟩ := ‹Nonempty J›
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [M,blockMap,SpectralBlock.fstCoord,SpectralBlock.sndCoord,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]
    simp [hleft,hright]
  · by_cases h' : ∀ j,U'.1 j≤(y j).val
    · let v := fun j => Fin.subNat (U'.1 j) (Fin.cast (Nat.add_comm _ _) (y j)) (h' j)
      have hy : y=SpectralBlock.sndCoord U'.1 V'.1 v := by
        funext j; apply Fin.ext
        change (y j).val=U'.1 j+((y j).val-U'.1 j)
        exact (Nat.add_sub_of_le (h' j)).symm
      rw [hy,ds_right,hB]
      have hleft (x : ∀ j,Fin (U.1 j)) : (∏ j, M j (SpectralBlock.sndCoord U'.1 V'.1 v j)
        (SpectralBlock.fstCoord U.1 V.1 x j))=0 := by
        obtain ⟨j⟩ := ‹Nonempty J›
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [M,blockMap,SpectralBlock.fstCoord,SpectralBlock.sndCoord,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]
      have hright (x : ∀ j,Fin (V.1 j)) : (∏ j,M j (SpectralBlock.sndCoord U'.1 V'.1 v j)
        (SpectralBlock.sndCoord U.1 V.1 x j))=∏ j,B' j (v j) (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [M,blockMap,SpectralBlock.sndCoord,← finSumFinEquiv_apply_right]
      simp [hleft,hright]
    · have hzero : (directSum U' V').2 y=0 := by
        unfold directSum; dsimp; rw [dif_neg h,dif_neg h']
      rw [hzero]
      obtain ⟨j,hj⟩ := not_forall.mp h
      obtain ⟨l,hl⟩ := not_forall.mp h'
      have hleft (x : ∀ j,Fin (U.1 j)) : (∏ j,M j (y j) (SpectralBlock.fstCoord U.1 V.1 x j))=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        cases he : finSumFinEquiv.symm (y j) with
        | inl a =>
          have hh := congrArg Fin.val (finSumFinEquiv.apply_symm_apply (y j))
          rw [he,finSumFinEquiv_apply_left] at hh
          change a.val=(y j).val at hh
          exact False.elim (hj (hh ▸ a.isLt))
        | inr b => simp [M,blockMap,he,SpectralBlock.fstCoord,← finSumFinEquiv_apply_left]
      have hright (x : ∀ j,Fin (V.1 j)) : (∏ j,M j (y j) (SpectralBlock.sndCoord U.1 V.1 x j))=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        cases he : finSumFinEquiv.symm (y l) with
        | inl a => simp [M,blockMap,he,SpectralBlock.sndCoord,← finSumFinEquiv_apply_right]
        | inr b =>
          have hh := congrArg Fin.val (finSumFinEquiv.apply_symm_apply (y l))
          rw [he,finSumFinEquiv_apply_right] at hh
          exact False.elim (hl (by simp at hh; omega))
      simp [hleft,hright]

end
end StrictTensor

namespace StrictTensor
open SpectralCompact SeparationTensorBridge
noncomputable section
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nonempty J]

theorem class_eq_iff (U V : Tensor k J) : cl U=cl V ↔ equivalent U V := by
  constructor
  · intro h
    let f : Quot (@equivalent k J _ _ _) → Prop :=
      Quot.lift (fun W => equivalent U W) (fun A B hab => propext ⟨
        fun h => ⟨restrict_trans U A B h.1 hab.1,restrict_trans B A U hab.2 h.2⟩,
        fun h => ⟨restrict_trans U B A h.1 hab.2,restrict_trans A B U hab.1 h.2⟩⟩)
    have he := congrArg f h
    change equivalent U U = equivalent U V at he
    rw [← he]
    exact ⟨restrict_refl U,restrict_refl U⟩
  · exact Quot.sound

def actualOrder (x y : Quot (@equivalent k J _ _ _)) : Prop :=
  Quot.liftOn₂ x y (fun U V => restricts V U)
    (fun A B C h => propext ⟨fun hh => restrict_trans C B A h.2 hh,fun hh => restrict_trans B C A h.1 hh⟩)
    (fun A B C h => propext ⟨fun hh => restrict_trans C A B hh h.1,fun hh => restrict_trans C B A hh h.2⟩)

theorem actualOrder_cl (U V : Tensor k J) : actualOrder (cl U) (cl V) ↔ restricts V U := Iff.rfl

def actualPreorder : Preorder (Quot (@equivalent k J _ _ _)) where
  le := actualOrder
  le_refl := by intro a; induction a using Quot.inductionOn with | _ U => exact restrict_refl U
  le_trans := by
    intro a b c
    induction a using Quot.inductionOn with | _ U =>
      induction b using Quot.inductionOn with | _ V =>
        induction c using Quot.inductionOn with | _ W =>
          exact fun h1 h2 => restrict_trans W V U h2 h1

def actualAdd (x y : Quot (@equivalent k J _ _ _)) : Quot (@equivalent k J _ _ _) :=
  Quot.liftOn₂ x y (fun U V => cl (directSum U V))
    (fun A B C h => Quot.sound ⟨restrict_ds A B A C (restrict_refl A) h.1,restrict_ds A C A B (restrict_refl A) h.2⟩)
    (fun A B C h => Quot.sound ⟨restrict_ds A C B C h.1 (restrict_refl C),restrict_ds B C A C h.2 (restrict_refl C)⟩)

def actualMul (x y : Quot (@equivalent k J _ _ _)) : Quot (@equivalent k J _ _ _) :=
  Quot.liftOn₂ x y (fun U V => cl (tensorProduct U V))
    (fun A B C h => Quot.sound (equiv_tp A B A C ⟨restrict_refl A,restrict_refl A⟩ h))
    (fun A B C h => Quot.sound (equiv_tp A C B C h ⟨restrict_refl C,restrict_refl C⟩))

theorem actualAdd_cl (U V : Tensor k J) : actualAdd (cl U) (cl V)=cl (directSum U V) := rfl
theorem actualMul_cl (U V : Tensor k J) : actualMul (cl U) (cl V)=cl (tensorProduct U V) := rfl

theorem actualAdd_mono (a b c d : Quot (@equivalent k J _ _ _))
    (h1 : actualOrder a b) (h2 : actualOrder c d) : actualOrder (actualAdd a c) (actualAdd b d) := by
  induction a using Quot.inductionOn with | _ A =>
    induction b using Quot.inductionOn with | _ B =>
      induction c using Quot.inductionOn with | _ C =>
        induction d using Quot.inductionOn with | _ D =>
          exact restrict_ds B D A C h1 h2

theorem actualMul_mono (a b c d : Quot (@equivalent k J _ _ _))
    (h1 : actualOrder a b) (h2 : actualOrder c d) : actualOrder (actualMul a c) (actualMul b d) := by
  induction a using Quot.inductionOn with | _ A =>
    induction b using Quot.inductionOn with | _ B =>
      induction c using Quot.inductionOn with | _ C =>
        induction d using Quot.inductionOn with | _ D =>
          exact restrict_tp B D A C h1 h2

theorem actualOrder_zero (a : Quot (@equivalent k J _ _ _)) : actualOrder (cl (zero : Tensor k J)) a := by
  induction a using Quot.inductionOn with | _ A => exact SeparationCone.restrict_zero A

theorem actualOrder_one (a : Quot (@equivalent k J _ _ _)) (ha : a≠cl (zero : Tensor k J)) :
    actualOrder (cl (one : Tensor k J)) a := by
  induction a using Quot.inductionOn with | _ A => exact restrict_one A (fun h => ha ((zero_iff A).2 h))

theorem actualOrder_D (a : Quot (@equivalent k J _ _ _)) :
    ∃ n,actualOrder a (cl (D n)) := by
  induction a using Quot.inductionOn with | _ A => exact ⟨_,restrict_D A⟩

end
end StrictTensor

namespace StrictTensor
open SpectralCompact SeparationTensorBridge
noncomputable section
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nonempty J]

theorem tp_comm_equiv (U V : Tensor k J) : equivalent (tensorProduct U V) (tensorProduct V U) := by
  apply reindex_equiv _ _ (fun j => finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
  intro y
  change V.2 (fun j => (finProdFinEquiv.symm (y j)).1) *
    U.2 (fun j => (finProdFinEquiv.symm (y j)).2) =
    U.2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv ((finProdFinEquiv.symm (y j)).2,
      (finProdFinEquiv.symm (y j)).1))).1) *
    V.2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv ((finProdFinEquiv.symm (y j)).2,
      (finProdFinEquiv.symm (y j)).1))).2)
  simp [mul_comm]

theorem tp_assoc_equiv (U V W : Tensor k J) :
    equivalent (tensorProduct (tensorProduct U V) W) (tensorProduct U (tensorProduct V W)) := by
  let E (j : J) : Fin (U.1 j*(V.1 j*W.1 j)) ≃ Fin ((U.1 j*V.1 j)*W.1 j) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)))
  apply reindex_equiv _ _ E
  intro y
  change U.2 (fun j => (finProdFinEquiv.symm (y j)).1) *
      (V.2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm (y j)).2).1)*
      W.2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm (y j)).2).2))=
    (U.2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm (E j (y j))).1).1)*
      V.2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm (E j (y j))).1).2))*
      W.2 (fun j => (finProdFinEquiv.symm (E j (y j))).2)
  have hE (j : J) : E j (y j) = finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (y j)).1,(finProdFinEquiv.symm (finProdFinEquiv.symm (y j)).2).1),(finProdFinEquiv.symm (finProdFinEquiv.symm (y j)).2).2) := rfl
  simp only [hE,Equiv.symm_apply_apply]
  ring

theorem tp_one_equiv (U : Tensor k J) : equivalent (tensorProduct U (one : Tensor k J)) U := by
  let e (j : J) : Fin (U.1 j) ≃ Fin (U.1 j * 1) :=
    {toFun := fun x => finProdFinEquiv (x,0)
     invFun := fun y => (finProdFinEquiv.symm y).1
     left_inv := by intro x; simp
     right_inv := by intro y; apply finProdFinEquiv.symm.injective; simp; exact Subsingleton.elim _ _}
  apply reindex_equiv _ _ e
  intro y
  change U.2 y=U.2 (fun j => (finProdFinEquiv.symm (finProdFinEquiv (y j,(0 : Fin 1)))).1)*1
  simp

theorem tp_zero_equiv (U : Tensor k J) : equivalent (tensorProduct U (zero : Tensor k J)) zero := by
  apply (class_eq_iff _ _).mp
  apply (zero_iff _).mpr
  funext x
  obtain ⟨j⟩ := ‹Nonempty J›
  exact Fin.elim0 ((finProdFinEquiv.symm (x j)).2)

theorem ds_zero_equiv (U : Tensor k J) : equivalent (directSum U (zero : Tensor k J)) U := by
  let e (j : J) : Fin (U.1 j) ≃ Fin (U.1 j+0) := finCongr (Nat.add_zero _).symm
  apply reindex_equiv (directSum U (zero : Tensor k J)) U e
  intro y
  have he : (fun j => e j (y j))=SpectralBlock.fstCoord U.1 (fun _ => 0) y := by
    funext j; apply Fin.ext; rfl
  exact (ds_left U zero y).symm.trans (congrArg (directSum U zero).2 he.symm)

theorem ds_comm_equiv (U V : Tensor k J) : equivalent (directSum U V) (directSum V U) := by
  let e (j : J) : Fin (V.1 j+U.1 j) ≃ Fin (U.1 j+V.1 j) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  apply reindex_equiv _ _ e
  intro y
  have heL (v : ∀ j, Fin (V.1 j)) : (fun j => e j (SpectralBlock.fstCoord V.1 U.1 v j))=
      SpectralBlock.sndCoord U.1 V.1 v := by
    funext j
    simp [e,SpectralBlock.fstCoord,SpectralBlock.sndCoord,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]
  have heR (u : ∀ j, Fin (U.1 j)) : (fun j => e j (SpectralBlock.sndCoord V.1 U.1 u j))=
      SpectralBlock.fstCoord U.1 V.1 u := by
    funext j
    simp [e,SpectralBlock.fstCoord,SpectralBlock.sndCoord,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]
  by_cases hy : y∈Set.range (SpectralBlock.coordEmb V.1 U.1 ‹Nonempty J›)
  · obtain ⟨a,rfl⟩ := hy
    cases a with
    | inl v => exact (ds_left V U v).trans ((ds_right U V v).symm.trans (congrArg (directSum U V).2 (heL v).symm))
    | inr u => exact (ds_right V U u).trans ((ds_left U V u).symm.trans (congrArg (directSum U V).2 (heR u).symm))
  · apply (ds_off V U y hy).trans
    symm
    apply ds_off U V
    intro hx
    obtain ⟨a,ha⟩ := hx
    apply hy
    cases a with
    | inl u =>
      refine ⟨Sum.inr u,?_⟩
      funext j
      apply (e j).injective
      rw [SpectralBlock.coordEmb_inr]
      exact (congrFun (heR u) j).trans (congrFun ha j)
    | inr v =>
      refine ⟨Sum.inl v,?_⟩
      funext j
      apply (e j).injective
      rw [SpectralBlock.coordEmb_inl]
      exact (congrFun (heL v) j).trans (congrFun ha j)

end
end StrictTensor

namespace StrictTensor
open SpectralCompact SeparationTensorBridge
noncomputable section
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nonempty J]

theorem ds_assoc_equiv (U V W : Tensor k J) :
    equivalent (directSum (directSum U V) W) (directSum U (directSum V W)) := by
  let e (j : J) : Fin (U.1 j+(V.1 j+W.1 j)) ≃ Fin ((U.1 j+V.1 j)+W.1 j) :=
    finCongr (Nat.add_assoc _ _ _).symm
  apply reindex_equiv _ _ e
  intro y
  change (∀ j,Fin (U.1 j+(V.1 j+W.1 j))) at y
  let x := fun j => e j (y j)
  have hx (j : J) : (x j).val=(y j).val := rfl
  -- all three pure regions; any mixed coordinate lies in the zero support
  by_cases hU : ∀ j,(y j).val<U.1 j
  · let u : ∀ j,Fin (U.1 j) := fun j => Fin.castLT (y j) (hU j)
    have hy : y=SpectralBlock.fstCoord U.1 (fun j => V.1 j+W.1 j) u := by funext j; apply Fin.ext; rfl
    have hxx : x=SpectralBlock.fstCoord (fun j => U.1 j+V.1 j) W.1
        (SpectralBlock.fstCoord U.1 V.1 u) := by
      funext j; apply Fin.ext; exact hx j
    change (directSum U (directSum V W)).2 y=(directSum (directSum U V) W).2 x
    exact (congrArg (directSum U (directSum V W)).2 hy).trans ((ds_left U (directSum V W) u).trans ((ds_left U V u).symm.trans ((ds_left (directSum U V) W (SpectralBlock.fstCoord U.1 V.1 u)).symm.trans (congrArg (directSum (directSum U V) W).2 hxx.symm))))
  · by_cases hUV : ∀ j,(y j).val<U.1 j+V.1 j
    · by_cases hU' : ∀ j,U.1 j≤(y j).val
      · let v : ∀ j,Fin (V.1 j) := fun j => ⟨(y j).val-U.1 j,by have := hUV j; have := hU' j; omega⟩
        have hy : y=SpectralBlock.sndCoord U.1 (fun j => V.1 j+W.1 j)
            (SpectralBlock.fstCoord V.1 W.1 v) := by
          funext j; apply Fin.ext
          change (y j).val=U.1 j+((y j).val-U.1 j)
          exact (Nat.add_sub_of_le (hU' j)).symm
        have hxx : x=SpectralBlock.fstCoord (fun j => U.1 j+V.1 j) W.1
            (SpectralBlock.sndCoord U.1 V.1 v) := by
          funext j; apply Fin.ext
          change (x j).val=U.1 j+((y j).val-U.1 j)
          rw [hx,Nat.add_sub_of_le (hU' j)]
        change (directSum U (directSum V W)).2 y=(directSum (directSum U V) W).2 x
        exact (congrArg (directSum U (directSum V W)).2 hy).trans ((ds_right U (directSum V W) (SpectralBlock.fstCoord V.1 W.1 v)).trans ((ds_left V W v).trans ((ds_right U V v).symm.trans ((ds_left (directSum U V) W (SpectralBlock.sndCoord U.1 V.1 v)).symm.trans (congrArg (directSum (directSum U V) W).2 hxx.symm)))))
      · let z : ∀ j,Fin (U.1 j+V.1 j) := fun j => Fin.castLT (y j) (hUV j)
        have hxx : x=SpectralBlock.fstCoord (fun j => U.1 j+V.1 j) W.1 z := by funext j; apply Fin.ext; exact hx j
        have h0 : (directSum U V).2 z=0 := by unfold directSum; dsimp [z]; rw [dif_neg hU,dif_neg hU']
        have h1 : (directSum U (directSum V W)).2 y=0 := by unfold directSum; dsimp; rw [dif_neg hU,dif_neg hU']
        change (directSum U (directSum V W)).2 y=(directSum (directSum U V) W).2 x
        exact h1.trans ((congrArg (directSum (directSum U V) W).2 hxx).trans ((ds_left (directSum U V) W z).trans h0)).symm
    · by_cases hUV' : ∀ j,U.1 j+V.1 j≤(y j).val
      · let w : ∀ j,Fin (W.1 j) := fun j => ⟨(y j).val-(U.1 j+V.1 j),by have hh := (y j).isLt; change (y j).val<U.1 j+(V.1 j+W.1 j) at hh; have := hUV' j; omega⟩
        have hy : y=SpectralBlock.sndCoord U.1 (fun j => V.1 j+W.1 j)
            (SpectralBlock.sndCoord V.1 W.1 w) := by
          funext j; apply Fin.ext
          change (y j).val=U.1 j+(V.1 j+((y j).val-(U.1 j+V.1 j)))
          have := hUV' j
          omega
        have hxx : x=SpectralBlock.sndCoord (fun j => U.1 j+V.1 j) W.1 w := by
          funext j; apply Fin.ext
          change (x j).val=U.1 j+V.1 j+((y j).val-(U.1 j+V.1 j))
          rw [hx,Nat.add_sub_of_le (hUV' j)]
        change (directSum U (directSum V W)).2 y=(directSum (directSum U V) W).2 x
        exact (congrArg (directSum U (directSum V W)).2 hy).trans ((ds_right U (directSum V W) (SpectralBlock.sndCoord V.1 W.1 w)).trans ((ds_right V W w).trans ((ds_right (directSum U V) W w).symm.trans (congrArg (directSum (directSum U V) W).2 hxx.symm))))
      · have hr0 : (directSum (directSum U V) W).2 x=0 := by
          unfold directSum
          dsimp
          have h1 : ¬∀ j,(x j).val < U.1 j+V.1 j := fun h => hUV (fun j => by rw [←hx]; exact h j)
          have h2 : ¬∀ j,U.1 j+V.1 j≤(x j).val := fun h => hUV' (fun j => by rw [←hx]; exact h j)
          rw [dif_neg h1,dif_neg h2]
        by_cases hU' : ∀ j,U.1 j≤(y j).val
        · let z : ∀ j,Fin (V.1 j+W.1 j) := fun j => Fin.subNat (U.1 j) (Fin.cast (Nat.add_comm _ _) (y j)) (hU' j)
          have hy : y=SpectralBlock.sndCoord U.1 (fun j => V.1 j+W.1 j) z := by
            funext j; apply Fin.ext
            change (y j).val=U.1 j+((y j).val-U.1 j)
            exact (Nat.add_sub_of_le (hU' j)).symm
          have hz0 : (directSum V W).2 z=0 := by
            unfold directSum; dsimp [z]
            have h1 : ¬∀ j, (y j).val-U.1 j<V.1 j := fun h => hUV (fun j => by have := h j; have := hU' j; omega)
            have h2 : ¬∀ j,V.1 j≤(y j).val-U.1 j := fun h => hUV' (fun j => by have := h j; have := hU' j; omega)
            rw [dif_neg h1,dif_neg h2]
          change (directSum U (directSum V W)).2 y=(directSum (directSum U V) W).2 x
          exact (congrArg (directSum U (directSum V W)).2 hy).trans ((ds_right U (directSum V W) z).trans (hz0.trans hr0.symm))
        · have hl0 : (directSum U (directSum V W)).2 y=0 := by unfold directSum; dsimp; rw [dif_neg hU,dif_neg hU']
          exact hl0.trans hr0.symm

end
end StrictTensor

namespace StrictTensor
open SpectralCompact SeparationTensorBridge
noncomputable section
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nonempty J]

theorem tp_ds_distrib (U V W : Tensor k J) :
    equivalent (tensorProduct (directSum U V) W) (directSum (tensorProduct U W) (tensorProduct V W)) := by
  let e (j : J) : Fin (U.1 j*W.1 j+V.1 j*W.1 j) ≃ Fin ((U.1 j+V.1 j)*W.1 j) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
      ((Equiv.sumProdDistrib _ _ _).symm.trans ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv)))
  apply reindex_equiv _ _ e
  intro y
  change (∀ j,Fin (U.1 j*W.1 j+V.1 j*W.1 j)) at y
  let x := fun j => (finProdFinEquiv.symm (e j (y j))).1
  let w := fun j => (finProdFinEquiv.symm (e j (y j))).2
  have heL (j : J) (t : Fin (U.1 j*W.1 j)) :
      e j (Fin.castAdd (V.1 j*W.1 j) t)=
        finProdFinEquiv (Fin.castAdd (V.1 j) (finProdFinEquiv.symm t).1,(finProdFinEquiv.symm t).2) := by
    have hh : finSumFinEquiv.symm (Fin.castAdd (V.1 j*W.1 j) t) = Sum.inl t := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_left]
    change finProdFinEquiv ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _))
      ((Equiv.sumProdDistrib _ _ _).symm
       ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)
        (finSumFinEquiv.symm (Fin.castAdd (V.1 j*W.1 j) t))))) = _
    rw [hh]
    rfl
  have heR (j : J) (t : Fin (V.1 j*W.1 j)) :
      e j (Fin.natAdd (U.1 j*W.1 j) t)=
        finProdFinEquiv (Fin.natAdd (U.1 j) (finProdFinEquiv.symm t).1,(finProdFinEquiv.symm t).2) := by
    have hh : finSumFinEquiv.symm (Fin.natAdd (U.1 j*W.1 j) t) = Sum.inr t := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
    change finProdFinEquiv ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _))
      ((Equiv.sumProdDistrib _ _ _).symm
       ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)
        (finSumFinEquiv.symm (Fin.natAdd (U.1 j*W.1 j) t))))) = _
    rw [hh]
    rfl
  change (directSum (tensorProduct U W) (tensorProduct V W)).2 y=(directSum U V).2 x*W.2 w
  by_cases hy : y∈Set.range (SpectralBlock.coordEmb (fun j => U.1 j*W.1 j) (fun j => V.1 j*W.1 j) ‹Nonempty J›)
  · obtain ⟨z,hz⟩ := hy
    cases z with
    | inl z =>
      have hz' : y=SpectralBlock.fstCoord (fun j => U.1 j*W.1 j) (fun j => V.1 j*W.1 j) z := hz.symm
      let a := fun j => (finProdFinEquiv.symm (z j)).1
      let b := fun j => (finProdFinEquiv.symm (z j)).2
      have hxy : x=SpectralBlock.fstCoord U.1 V.1 a := by
        funext j
        change (finProdFinEquiv.symm (e j (y j))).1 = _
        rw [congrFun hz' j]
        change (finProdFinEquiv.symm (e j (Fin.castAdd _ (z j)))).1=_
        rw [heL,Equiv.symm_apply_apply]
        rfl
      have hw : w=b := by
        funext j
        change (finProdFinEquiv.symm (e j (y j))).2=_
        rw [congrFun hz' j]
        change (finProdFinEquiv.symm (e j (Fin.castAdd _ (z j)))).2=_
        rw [heL,Equiv.symm_apply_apply]
      have hL := ds_left (tensorProduct U W) (tensorProduct V W) z
      exact (congrArg _ hz').trans (hL.trans (by
        change U.2 a*W.2 b=(directSum U V).2 x*W.2 w
        rw [hxy,hw]; exact congrArg (fun q => q*W.2 b) (ds_left U V a).symm))
    | inr z =>
      have hz' : y=SpectralBlock.sndCoord (fun j => U.1 j*W.1 j) (fun j => V.1 j*W.1 j) z := hz.symm
      let a := fun j => (finProdFinEquiv.symm (z j)).1
      let b := fun j => (finProdFinEquiv.symm (z j)).2
      have hxy : x=SpectralBlock.sndCoord U.1 V.1 a := by
        funext j
        change (finProdFinEquiv.symm (e j (y j))).1 = _
        rw [congrFun hz' j]
        change (finProdFinEquiv.symm (e j (Fin.natAdd _ (z j)))).1=_
        rw [heR,Equiv.symm_apply_apply]
        rfl
      have hw : w=b := by
        funext j
        change (finProdFinEquiv.symm (e j (y j))).2=_
        rw [congrFun hz' j]
        change (finProdFinEquiv.symm (e j (Fin.natAdd _ (z j)))).2=_
        rw [heR,Equiv.symm_apply_apply]
      have hL := ds_right (tensorProduct U W) (tensorProduct V W) z
      exact (congrArg _ hz').trans (hL.trans (by
        change V.2 a*W.2 b=(directSum U V).2 x*W.2 w
        rw [hxy,hw]; exact congrArg (fun q => q*W.2 b) (ds_right U V a).symm))
  · have hh : x∉Set.range (SpectralBlock.coordEmb U.1 V.1 ‹Nonempty J›) := by
      intro hx
      obtain ⟨z,hz⟩ := hx
      apply hy
      cases z with
      | inl a =>
        let z : ∀ j,Fin (U.1 j*W.1 j) := fun j => finProdFinEquiv (a j,w j)
        refine ⟨Sum.inl z,?_⟩
        funext j
        apply (e j).injective
        change e j (Fin.castAdd _ (z j))=e j (y j)
        rw [heL]
        apply finProdFinEquiv.symm.injective
        simp only [Equiv.symm_apply_apply,z]
        apply Prod.ext
        · exact congrFun hz j
        · rfl
      | inr a =>
        let z : ∀ j,Fin (V.1 j*W.1 j) := fun j => finProdFinEquiv (a j,w j)
        refine ⟨Sum.inr z,?_⟩
        funext j
        apply (e j).injective
        change e j (Fin.natAdd _ (z j))=e j (y j)
        rw [heR]
        apply finProdFinEquiv.symm.injective
        simp only [Equiv.symm_apply_apply,z]
        apply Prod.ext
        · exact congrFun hz j
        · rfl
    exact (ds_off (tensorProduct U W) (tensorProduct V W) y hy).trans (by rw [ds_off U V x hh,zero_mul])

end
end StrictTensor

namespace StrictTensor
open SpectralCompact SeparationTensorBridge
noncomputable section
variable (k J : Type*) [Field k] [Fintype J] [DecidableEq J] [Nonempty J]

@[instance_reducible] def tensorSemiring : CommSemiring (Q k J) where
  zero := cl (zero : Tensor k J)
  one := cl (one : Tensor k J)
  add := actualAdd
  mul := actualMul
  add_assoc := by
    intro a b c
    induction a using Quot.inductionOn with | _ A =>
      induction b using Quot.inductionOn with | _ B =>
        induction c using Quot.inductionOn with | _ C =>
          exact Quot.sound (ds_assoc_equiv A B C)
  zero_add := by
    intro a
    induction a using Quot.inductionOn with | _ A =>
      exact (Quot.sound (ds_comm_equiv zero A)).trans (Quot.sound (ds_zero_equiv A))
  add_zero := by
    intro a
    induction a using Quot.inductionOn with | _ A => exact Quot.sound (ds_zero_equiv A)
  add_comm := by
    intro a b
    induction a using Quot.inductionOn with | _ A =>
      induction b using Quot.inductionOn with | _ B => exact Quot.sound (ds_comm_equiv A B)
  mul_assoc := by
    intro a b c
    induction a using Quot.inductionOn with | _ A =>
      induction b using Quot.inductionOn with | _ B =>
        induction c using Quot.inductionOn with | _ C => exact Quot.sound (tp_assoc_equiv A B C)
  one_mul := by
    intro a
    induction a using Quot.inductionOn with | _ A =>
      exact (Quot.sound (tp_comm_equiv one A)).trans (Quot.sound (tp_one_equiv A))
  mul_one := by
    intro a
    induction a using Quot.inductionOn with | _ A => exact Quot.sound (tp_one_equiv A)
  mul_comm := by
    intro a b
    induction a using Quot.inductionOn with | _ A =>
      induction b using Quot.inductionOn with | _ B => exact Quot.sound (tp_comm_equiv A B)
  zero_mul := by
    intro a
    induction a using Quot.inductionOn with | _ A =>
      exact (Quot.sound (tp_comm_equiv zero A)).trans (Quot.sound (tp_zero_equiv A))
  mul_zero := by
    intro a
    induction a using Quot.inductionOn with | _ A => exact Quot.sound (tp_zero_equiv A)
  right_distrib := by
    intro a b c
    induction a using Quot.inductionOn with | _ A =>
      induction b using Quot.inductionOn with | _ B =>
        induction c using Quot.inductionOn with | _ C => exact Quot.sound (tp_ds_distrib A B C)
  left_distrib := by
    intro a b c
    induction a using Quot.inductionOn with | _ A =>
      induction b using Quot.inductionOn with | _ B =>
        induction c using Quot.inductionOn with | _ C =>
          calc
            cl (tensorProduct A (directSum B C)) = cl (tensorProduct (directSum B C) A) := Quot.sound (tp_comm_equiv A _)
            _ = cl (directSum (tensorProduct B A) (tensorProduct C A)) := Quot.sound (tp_ds_distrib B C A)
            _ = cl (directSum (tensorProduct A B) (tensorProduct A C)) :=
              congrArg₂ actualAdd (Quot.sound (tp_comm_equiv B A)) (Quot.sound (tp_comm_equiv C A))
  nsmul := @nsmulRec (Q k J) ⟨cl (zero : Tensor k J)⟩ ⟨actualAdd⟩
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  npow := @npowRec (Q k J) ⟨cl (one : Tensor k J)⟩ ⟨actualMul⟩
  npow_zero := by intros; rfl
  npow_succ := by intros; rfl
  natCast := fun n => cl (D (k:=k) (J:=J) n)
  natCast_zero := congrArg cl D_zero
  natCast_succ := fun n => congrArg cl (directSum_D n).symm

@[instance_reducible] def tensorPreorder : Preorder (Q k J) where
  le := tensorLe
  le_refl := by intro a; induction a using Quot.inductionOn with | _ A => exact restrict_refl A
  le_trans := by
    intro a b c
    induction a using Quot.inductionOn with | _ A =>
      induction b using Quot.inductionOn with | _ B =>
        induction c using Quot.inductionOn with | _ C => exact fun h1 h2 => restrict_trans C B A h2 h1

theorem tensorLe_cl (U V : Tensor k J) : tensorLe (cl U) (cl V) ↔ restricts V U := Iff.rfl
theorem tensorLe_actual (a b : Q k J) : tensorLe a b ↔ actualOrder a b := by
  induction a using Quot.inductionOn with | _ A =>
    induction b using Quot.inductionOn with | _ B => rfl

section
local instance : CommSemiring (Q k J) := tensorSemiring k J
local instance : Preorder (Q k J) := tensorPreorder k J

theorem class_add (U V : Tensor k J) : cl U+cl V=cl (directSum U V) := rfl
theorem class_mul (U V : Tensor k J) : cl U*cl V=cl (tensorProduct U V) := rfl
theorem class_zero : cl (zero : Tensor k J)=(0 : Q k J) := rfl
theorem class_one : cl (one : Tensor k J)=(1 : Q k J) := rfl
theorem class_D (n : Nat) : cl (D (k:=k) (J:=J) n)=(n : Q k J) := rfl
theorem class_power (U : Tensor k J) (j : Nat) : cl (power U j)=cl U^j := by
  induction j with
  | zero => simp [power,class_one]
  | succ j ih =>
    rw [pow_succ,← ih]
    rfl
theorem order_add (a b c d : Q k J) (hab : a≤b) (hcd : c≤d) : a+c≤b+d :=
  (tensorLe_actual k J _ _).mpr (actualAdd_mono _ _ _ _ ((tensorLe_actual k J _ _).mp hab) ((tensorLe_actual k J _ _).mp hcd))
theorem order_mul (a b c d : Q k J) (hab : a≤b) (hcd : c≤d) : a*c≤b*d :=
  (tensorLe_actual k J _ _).mpr (actualMul_mono _ _ _ _ ((tensorLe_actual k J _ _).mp hab) ((tensorLe_actual k J _ _).mp hcd))
theorem order_zero (a : Q k J) : 0≤a :=
  (tensorLe_actual k J _ _).mpr (actualOrder_zero a)
theorem order_one (a : Q k J) (ha : a≠0) : 1≤a :=
  (tensorLe_actual k J _ _).mpr (actualOrder_one a ha)
theorem order_nat_bound (a : Q k J) : ∃ n : Nat,a≤n := by
  obtain ⟨n,h⟩ := actualOrder_D a
  exact ⟨n,(tensorLe_actual k J _ _).mpr h⟩

end
end
end StrictTensor

namespace StrictCompletion
variable {S : Type*} [CommSemiring S]
def rel (x y : S × S) : Prop := ∃ t : S, x.1+y.2+t=y.1+x.2+t

theorem rel_refl (x : S × S) : rel x x := ⟨0,rfl⟩
theorem rel_symm {x y : S × S} : rel x y → rel y x := fun ⟨t,h⟩ => ⟨t,h.symm⟩
theorem rel_trans {x y z : S × S} (hxy : rel x y) (hyz : rel y z) : rel x z := by
  obtain ⟨t,h⟩ := hxy
  obtain ⟨u,k⟩ := hyz
  refine ⟨y.2+t+u,?_⟩
  calc
    _ = (x.1+y.2+t)+(z.2+u) := by ac_rfl
    _ = (y.1+x.2+t)+(z.2+u) := by rw [h]
    _ = (y.1+z.2+u)+(x.2+t) := by ac_rfl
    _ = (z.1+y.2+u)+(x.2+t) := by rw [k]
    _ = _ := by ac_rfl
def pairSetoid (S : Type*) [CommSemiring S] : Setoid (S × S) :=
  ⟨rel,rel_refl,fun h => rel_symm h,fun h k => rel_trans h k⟩
abbrev G (S : Type*) [CommSemiring S] := Quotient (pairSetoid S)
def mk (x : S × S) : G S := Quotient.mk _ x

def plus (x y : S × S) : S × S := (x.1+y.1,x.2+y.2)
def times (x y : S × S) : S × S := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def minus (x : S × S) : S × S := (x.2,x.1)

theorem plus_right {x y : S × S} (h : rel x y) (z : S × S) : rel (plus x z) (plus y z) := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,?_⟩
  dsimp [plus]
  calc
    _ = (x.1+y.2+t)+(z.1+z.2) := by ac_rfl
    _ = (y.1+x.2+t)+(z.1+z.2) := by rw [h]
    _ = _ := by ac_rfl

theorem times_right {x y : S × S} (h : rel x y) (z : S × S) : rel (times x z) (times y z) := by
  obtain ⟨t,h⟩ := h
  have he := congrArg (fun a => a*z.1) h
  have hf := congrArg (fun a => a*z.2) h.symm
  refine ⟨t*z.1+t*z.2,?_⟩
  dsimp [times]
  calc
    _ = (x.1+y.2+t)*z.1+(y.1+x.2+t)*z.2 := by ring
    _ = (y.1+x.2+t)*z.1+(x.1+y.2+t)*z.2 := by rw [he,hf]
    _ = _ := by ring

theorem minus_rel {x y : S × S} (h : rel x y) : rel (minus x) (minus y) := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,?_⟩
  dsimp [minus]
  simpa only [add_comm x.2 y.1,add_comm y.2 x.1] using h.symm

theorem plus_comm (x y : S × S) : plus x y = plus y x := by ext <;> simp [plus,add_comm]
theorem times_comm (x y : S × S) : times x y = times y x := by ext <;> simp [times] <;> ring

instance : Add (G S) := ⟨Quotient.map₂ plus (fun x y h z w k =>
  rel_trans (plus_right h z) (by rw [plus_comm y z,plus_comm y w]; exact plus_right k y))⟩
instance : Mul (G S) := ⟨Quotient.map₂ times (fun x y h z w k =>
  rel_trans (times_right h z) (by rw [times_comm y z,times_comm y w]; exact times_right k y))⟩
instance : Neg (G S) := ⟨Quotient.map minus (fun _ _ h => minus_rel h)⟩
instance : Zero (G S) := ⟨mk (0,0)⟩
instance : One (G S) := ⟨mk (1,0)⟩

theorem mk_add (x y : S × S) : mk x + mk y = mk (plus x y) := rfl
theorem mk_mul (x y : S × S) : mk x * mk y = mk (times x y) := rfl
theorem mk_neg (x : S × S) : -mk x = mk (minus x) := rfl
theorem mk_zero : (0 : G S) = mk (0,0) := rfl
theorem mk_one : (1 : G S) = mk (1,0) := rfl

theorem g_sound {x y : S × S} (h : rel x y) : mk x = mk y := Quotient.sound h
theorem g_exact {x y : S × S} (h : mk x = mk y) : rel x y := Quotient.exact h

instance : CommRing (G S) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := by intros; rfl
  add_assoc := by
    intro a b c
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    induction c using Quotient.inductionOn with | _ z =>
    change mk (plus (plus x y) z) = mk (plus x (plus y z))
    congr 1
    ext <;> simp [plus,add_assoc]
  zero_add := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    change mk (plus (0,0) x) = mk x
    congr 1
    ext <;> simp [plus]
  add_zero := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    change mk (plus x (0,0)) = mk x
    congr 1
    ext <;> simp [plus]
  add_comm := by
    intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    change mk (plus x y) = mk (plus y x)
    rw [plus_comm]
  neg_add_cancel := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    change mk (plus (minus x) x) = mk (0,0)
    apply g_sound
    refine ⟨0,?_⟩
    simp [plus,minus,add_comm]
  mul_assoc := by
    intro a b c
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    induction c using Quotient.inductionOn with | _ z =>
    change mk (times (times x y) z) = mk (times x (times y z))
    congr 1
    ext <;> simp [times] <;> ring
  mul_comm := by
    intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    change mk (times x y) = mk (times y x)
    rw [times_comm]
  one_mul := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    change mk (times (1,0) x) = mk x
    congr 1
    ext <;> simp [times]
  mul_one := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    change mk (times x (1,0)) = mk x
    congr 1
    ext <;> simp [times]
  zero_mul := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    change mk (times (0,0) x) = mk (0,0)
    congr 1
    ext <;> simp [times]
  mul_zero := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    change mk (times x (0,0)) = mk (0,0)
    congr 1
    ext <;> simp [times]
  left_distrib := by
    intro a b c
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    induction c using Quotient.inductionOn with | _ z =>
    change mk (times x (plus y z)) = mk (plus (times x y) (times x z))
    congr 1
    ext <;> simp [times,plus] <;> ring
  right_distrib := by
    intro a b c
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    induction c using Quotient.inductionOn with | _ z =>
    change mk (times (plus x y) z) = mk (plus (times x z) (times y z))
    congr 1
    ext <;> simp [times,plus] <;> ring

def of : S →+* G S where
  toFun a := mk (a,0)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    change mk (a+b,0) = mk (plus (a,0) (b,0))
    simp [plus]
  map_mul' a b := by
    change mk (a*b,0) = mk (times (a,0) (b,0))
    simp [times]

theorem of_eq_iff (a b : S) : of a = of b ↔ ∃ c : S, a+c=b+c := by
  change mk (a,0) = mk (b,0) ↔ _
  constructor
  · intro h
    simpa [rel] using g_exact h
  · intro h
    apply g_sound
    simpa [rel] using h

end StrictCompletion

namespace StrictTensor
open SpectralCompact
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

theorem cl_exact {U V : Tensor k J} (h : cl U=cl V) : equivalent U V := by
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel a b h => exact h
  | refl a => exact ⟨SeparationTensorBridge.restrict_refl a,SeparationTensorBridge.restrict_refl a⟩
  | symm a b h ih => exact ⟨ih.2,ih.1⟩
  | trans a b c h1 h2 ih1 ih2 =>
    exact ⟨SeparationTensorBridge.restrict_trans _ _ _ ih1.1 ih2.1,SeparationTensorBridge.restrict_trans _ _ _ ih2.2 ih1.2⟩

theorem stable_eq_of_image [CommSemiring (Q k J)]
    (hz : cl (zero : Tensor k J) = (0 : Q k J))
    (ho : cl (one : Tensor k J) = (1 : Q k J))
    (ha : ∀ U V : Tensor k J, cl (directSum U V) = cl U+cl V)
    (hm : ∀ U V : Tensor k J, cl (tensorProduct U V) = cl U*cl V)
    {U V : Tensor k J} (he : SeparationCone.image U = SeparationCone.image V) :
    ∃ W : Tensor k J, equivalent (directSum U W) (directSum V W) := by
  let ev : SeparationCone.Poly (k:=k) (J:=J) →+* StrictCompletion.G (Q k J) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) StrictCompletion.of
  have hk : SeparationCone.ideal (k:=k) (J:=J) ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    intro p hp
    change ev p = 0
    rcases hp with hp|hp|⟨A,B,hp⟩|⟨A,B,hp⟩ <;> rw [hp] <;>
      simp [ev,MvPolynomial.eval₂Hom_X',hz,ho,ha,hm]
  let f := Ideal.Quotient.lift (SeparationCone.ideal (k:=k) (J:=J)) ev (fun p hp => hk hp)
  have hh := congrArg f he
  have hh' : StrictCompletion.of (cl U) = StrictCompletion.of (cl V) := by
    change ev (MvPolynomial.X (cl U)) = ev (MvPolynomial.X (cl V)) at hh
    simpa only [ev,MvPolynomial.eval₂Hom_X'] using hh
  obtain ⟨w,hw⟩ := (StrictCompletion.of_eq_iff (cl U) (cl V)).mp hh'
  revert hw
  refine Quot.inductionOn w ?_
  intro W hW
  refine ⟨W,cl_exact ?_⟩
  rw [ha,ha]
  exact hW

end StrictTensor


namespace StrictCone
open SpectralCompact SeparationCone SeparationJoin
open scoped BigOperators
noncomputable section
variable {k J : Type*} [Field k] [Fintype J] [Nonempty J]
noncomputable local instance : DecidableEq J := Classical.decEq J

theorem uniformGap (F₀ : Quot (@equivalent k J _ _ _) → NNReal)
    (h₀ : F₀ ∈ SpectralCompact.spectrum) (U L : Tensor k J)
    (h : ∀ F ∈ SpectralCompact.spectrum, F (cl L) < F (cl U)) :
    ∃ b : Nat, 1 ≤ b ∧ ∀ F ∈ SpectralCompact.spectrum,
      (b : ℝ) * (F (cl U) : ℝ) > ((b : ℝ)+1) * (F (cl L) : ℝ) := by
  let f : (Quot (@equivalent k J _ _ _) → NNReal) → ℝ :=
    fun F => (F (cl U) : ℝ) - (F (cl L) : ℝ)
  have hc : Continuous f := (NNReal.continuous_coe.comp (continuous_apply _)).sub
    (NNReal.continuous_coe.comp (continuous_apply _))
  obtain ⟨F₁,h₁,hmin⟩ := (SpectralCompact.compact (k:=k) (J:=J)).exists_isMinOn ⟨F₀,h₀⟩ hc.continuousOn
  have hp : 0 < f F₁ := sub_pos.mpr (by exact_mod_cast h F₁ h₁)
  obtain ⟨C,hC⟩ := spectrum_bound (k:=k) (J:=J)
  obtain ⟨b,hb⟩ := exists_nat_gt ((C (cl L) : ℝ) / f F₁)
  have hbc : (C (cl L) : ℝ) < (b : ℝ) * f F₁ := (div_lt_iff₀ hp).mp hb
  have hbpos : 1 ≤ b := by
    by_contra! hh
    have : b = 0 := by omega
    simp [this] at hbc
  refine ⟨b,hbpos,?_⟩
  intro F hF
  have hl : (F (cl L) : ℝ) ≤ (C (cl L) : ℝ) := by exact_mod_cast hC F hF (cl L)
  have hm : f F₁ ≤ f F := hmin hF
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ (b : ℝ) by positivity)
  have hlt := hl.trans_lt (hbc.trans_le hmul)
  dsimp [f] at hlt
  nlinarith

theorem coneGap (F₀ : Quot (@equivalent k J _ _ _) → NNReal)
    (h₀ : F₀ ∈ SpectralCompact.spectrum) (U L : Tensor k J) (b : Nat)
    (h : ∀ F ∈ SpectralCompact.spectrum, (b : ℝ) * (F (cl U) : ℝ) > ((b : ℝ)+1) * (F (cl L) : ℝ)) :
    ((b : A (k:=k) (J:=J)) * g U - ((b : A)+1) * g L) ∈ P := by
  by_contra hn
  obtain ⟨e,⟨F,hF,he⟩,hneg⟩ := separateExact F₀ h₀ _ hn
  rw [map_sub,map_mul,map_mul,map_add,map_one,map_natCast,he U,he L] at hneg
  linarith [h F hF]

/- Collapse the actual finite cone sum. The only supplied lemma is the
   concrete coordinate direct-sum monotonicity, proved separately. -/
theorem collapse (F₀ : Quot (@equivalent k J _ _ _) → NNReal)
    (h₀ : F₀ ∈ SpectralCompact.spectrum)
    (sumMono : ∀ U V U' V' : Tensor k J, restricts U V → restricts U' V' →
      restricts (directSum U U') (directSum V V'))
    (z : A (k:=k) (J:=J)) (hz : z ∈ P) :
    ∃ S : NZ (k:=k) (J:=J), ∃ R R' : Tensor k J, restricts R R' ∧
      z = Localization.mk (image R - image R') (denom S) := by
  obtain ⟨n,U,V,S,hUV,rfl⟩ := hz
  have aux (I : Finset (Fin n)) : ∃ T : NZ (k:=k) (J:=J), ∃ R R' : Tensor k J,
      restricts R R' ∧
        (∑ i ∈ I, Localization.mk (image (U i) - image (V i)) (denom (S i))) =
          Localization.mk (image R - image R') (denom T) := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨⟨one,oneNZ F₀ h₀⟩,zero,zero,SeparationTensorBridge.restrict_refl _,?_⟩
      simp [Localization.mk_zero]
    | @insert i I hi ih =>
      obtain ⟨T,R,R',hRR,he⟩ := ih
      obtain ⟨T',hT'⟩ := denominator_single F₀ h₀ (denom (S i) * denom T)
      refine ⟨T',directSum (tensorProduct (S i).val R) (tensorProduct T.val (U i)),
        directSum (tensorProduct (S i).val R') (tensorProduct T.val (V i)),
        sumMono _ _ _ _ (hprod _ _ _ hRR) (hprod _ _ _ (hUV i)),?_⟩
      rw [Finset.sum_insert hi,he,Localization.add_mk,hT',image_sum,image_sum]
      simp only [image_product,denom]
      congr 1
      ring
  exact aux Finset.univ

set_option synthInstance.maxHeartbeats 400000 in
theorem clearGap (F₀ : Quot (@equivalent k J _ _ _) → NNReal)
    (h₀ : F₀ ∈ SpectralCompact.spectrum)
    (sumMono : ∀ U V U' V' : Tensor k J, restricts U V → restricts U' V' →
      restricts (directSum U U') (directSum V V'))
    (U L : Tensor k J) (b : Nat)
    (h : ∀ F ∈ SpectralCompact.spectrum, (b : ℝ) * (F (cl U) : ℝ) > ((b : ℝ)+1) * (F (cl L) : ℝ)) :
    ∃ T : NZ (k:=k) (J:=J), ∃ R R' : Tensor k J, restricts R R' ∧
      (b : Completion (k:=k) (J:=J)) * image T.val * image U -
        ((b : Completion)+1) * image T.val * image L = image R - image R' := by
  obtain ⟨S,R,R',hRR,he⟩ := collapse F₀ h₀ sumMono _ (coneGap F₀ h₀ U L b h)
  rw [eq_comm,Localization.mk_eq_mk',IsLocalization.mk'_eq_iff_eq_mul] at he
  let f : Completion (k:=k) (J:=J) →+* A (k:=k) (J:=J) := algebraMap _ _
  have hg (X : Tensor k J) : g X = f (image X) := by
    simp [g,f,Localization.mk_eq_mk',IsLocalization.mk'_one]
  rw [hg U,hg L] at he
  change f (image R - image R') = ((b : A) * f (image U) -
    ((b : A)+1) * f (image L)) * f (image S.val) at he
  have he' : f (image R - image R') =
      f (((b : Completion) * image U - ((b : Completion)+1) * image L) * image S.val) := by
    simpa only [map_mul,map_sub,map_natCast,map_add,map_one] using he
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists (denominators (k:=k) (J:=J)) (A (k:=k) (J:=J))).mp he'
  obtain ⟨C,hC⟩ := denominator_single F₀ h₀ c
  obtain ⟨T,hT⟩ := denominator_single F₀ h₀ (c * denom S)
  have hcv : image C.val = c.val := congrArg Subtype.val hC
  have htv : image T.val = c.val * image S.val := congrArg Subtype.val hT
  refine ⟨T,tensorProduct C.val R,tensorProduct C.val R',hprod _ _ _ hRR,?_⟩
  rw [image_product,image_product,hcv,htv]
  linear_combination -hc
end
end StrictCone

/- Source Lemma 4.2 sp:strict, paper.tex 1071–1097. Retain catalyst M rather than cancel; explicit monotonicity and finite bound assumptions. OpenAI/math conceptual interface orientation only: pinned https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean, Apache-2.0 lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. Raw files fetched and independently Git-blob checked: Price/Defs.lean a626b6a3b82fd36b311228d1ad9aeb48b78b5acc (FlexPrice.mono_kernel and Price.direct), Price/Movement.lean 7982d21b9c5d3a14d17ac613a61b0957db43401b (via_wire, layout split), Price/Joint/Convex.lean bf03c23f0bbf9fe9718256afbefc1f4dc73319fa (translation_le and translation). Explicit monotonicity hypotheses inspire interfaces; these do not supply retention or semiring comparison proof. No OpenAI imports, adaptations, or assumed theorems. -/
namespace StrictAmplify
variable {S : Type*} [CommSemiring S] [Preorder S]

theorem repeat_retain
    (add_mono : ∀ {a b c : S}, a≤b → a+c≤b+c)
    {x y m : S} (h : y+m≤x+m) (a : Nat) :
    (a:S)*y+m≤(a:S)*x+m := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      ((a+1:Nat):S)*y+m = (a:S)*y+(y+m) := by push_cast; ring
      _ ≤ (a:S)*y+(x+m) := by simpa [add_comm] using add_mono (c:=(a:S)*y) h
      _ = ((a:S)*y+m)+x := by ring
      _ ≤ ((a:S)*x+m)+x := add_mono ih
      _ = ((a+1:Nat):S)*x+m := by push_cast; ring

theorem amplify
    (add_mono : ∀ {a b c : S}, a≤b → a+c≤b+c)
    (mul_mono : ∀ {a b c : S}, a≤b → a*c≤b*c)
    (nonneg : ∀ x : S, 0≤x)
    (one_le_nonzero : ∀ x : S, x≠0 → 1≤x)
    (bounded : ∀ x : S, ∃ n : Nat, x≤(n:S))
    (b : Nat) (hb : 1≤b) (D U L M : S)
    (hD : D≠0) (hU : U≠0)
    (h : ((b+1:Nat):S)*D*L+M ≤ (b:S)*D*U+M) :
    ∃ C : Nat, 1≤C ∧ ∀ j : Nat, 1≤j → L^j≤(C:S)*U^j := by
  have hcast : ∀ n : Nat, 1≤n → (1:S)≤(n:S) := by
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    push_cast
    have hm := add_mono (c:=(1:S)) (nonneg (k:S))
    simpa [add_comm] using hm
  obtain ⟨a₀,ha₀⟩ := bounded M
  let a := a₀+1
  have ha : 1≤a := by omega
  have hDU : 1≤D*U := by
    calc
      1 = 1*1 := by simp
      _ ≤ D*1 := mul_mono (one_le_nonzero D hD)
      _ ≤ D*U := by simpa [mul_comm] using (mul_mono (c:=D) (one_le_nonzero U hU))
  have hMa : M≤(a:S)*(D*U) := by
    calc
      M ≤ (a₀:S) := ha₀
      _ ≤ (a:S) := by
        simpa [a, Nat.cast_add, add_comm] using add_mono (c:=(a₀:S)) (nonneg 1)
      _ = (a:S)*1 := by simp
      _ ≤ (a:S)*(D*U) := by simpa [mul_comm] using mul_mono (c:=(a:S)) hDU
  let P : S := ((a*(b+1):Nat):S)*D
  have hP : 1≤P := by
    have hh : 1≤a*(b+1) := Nat.mul_pos (by omega) (by omega)
    calc
      1 = 1*1 := by simp
      _ ≤ ((a*(b+1):Nat):S)*1 := mul_mono (hcast _ hh)
      _ ≤ P := by simpa [P,mul_comm] using mul_mono (c:=((a*(b+1):Nat):S)) (one_le_nonzero D hD)
  have hrep := repeat_retain add_mono h a
  have hPcomp : P*L≤P*U := by
    calc
      P*L ≤ P*L+M := by simpa [add_comm] using add_mono (c:=P*L) (nonneg M)
      _ = (a:S)*(((b+1:Nat):S)*D*L)+M := by dsimp [P]; push_cast; ring
      _ ≤ (a:S)*((b:S)*D*U)+M := hrep
      _ ≤ (a:S)*((b:S)*D*U)+(a:S)*(D*U) := by
        simpa [add_comm] using add_mono (c:=(a:S)*((b:S)*D*U)) hMa
      _ = P*U := by dsimp [P]; push_cast; ring
  have hPow (j : Nat) : P*L^j≤P*U^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        P*L^(j+1) = (P*L^j)*L := by rw [pow_succ]; ring
        _ ≤ (P*U^j)*L := mul_mono ih
        _ = (P*L)*U^j := by ring
        _ ≤ (P*U)*U^j := mul_mono hPcomp
        _ = P*U^(j+1) := by rw [pow_succ]; ring
  obtain ⟨C₀,hC₀⟩ := bounded P
  let C := C₀+1
  have hC : P≤(C:S) := hC₀.trans (by simpa [C,Nat.cast_add,add_comm] using add_mono (c:=(C₀:S)) (nonneg 1))
  refine ⟨C,by omega,?_⟩
  intro j hj
  calc
    L^j = 1*L^j := by simp
    _ ≤ P*L^j := mul_mono hP
    _ ≤ P*U^j := hPow j
    _ ≤ (C:S)*U^j := mul_mono hC

end StrictAmplify
namespace StrictAmplify
open SpectralCompact StrictTensor
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
variable [CommSemiring (Q k J)] [Preorder (Q k J)]

theorem cl_power (hmul : ∀ U V : Tensor k J, cl (tensorProduct U V)=cl U*cl V)
    (hone : cl (one : Tensor k J)=1) (U : Tensor k J) (j : Nat) : cl (power U j)=(cl U)^j := by
  induction j with
  | zero => exact hone.trans (pow_zero _).symm
  | succ j ih =>
    change cl (tensorProduct (power U j) U)=_
    rw [hmul,ih,pow_succ]

theorem amplify_to_tensor
    (hmul : ∀ U V : Tensor k J, cl (tensorProduct U V)=cl U*cl V)
    (hone : cl (one : Tensor k J)=1)
    (hzero : cl (zero : Tensor k J)=0)
    (hnat : ∀ n : Nat, cl (D (k:=k) (J:=J) n)=(n:Q k J))
    (hle : ∀ U V : Tensor k J, cl V≤cl U ↔ restricts U V)
    (add_mono : ∀ {a b c : Q k J}, a≤b → a+c≤b+c)
    (mul_mono : ∀ {a b c : Q k J}, a≤b → a*c≤b*c)
    (nonneg : ∀ x : Q k J, 0≤x)
    (one_le_nonzero : ∀ x : Q k J, x≠0 → 1≤x)
    (bounded : ∀ x : Q k J, ∃ n : Nat, x≤(n:Q k J))
    (b : Nat) (hb : 1≤b) (D₀ U L : Tensor k J) (M : Q k J)
    (hD : cl D₀≠cl (zero : Tensor k J)) (hU : cl U≠cl (zero : Tensor k J))
    (h : ((b+1:Nat):Q k J)*cl D₀*cl L+M≤(b:Q k J)*cl D₀*cl U+M) :
    ∃ C : Nat, 1≤C ∧ ∀ j : Nat,1≤j → restricts (tensorProduct (D C) (power U j)) (power L j) := by
  obtain ⟨C,hC,hcomp⟩ := amplify add_mono mul_mono nonneg one_le_nonzero bounded b hb
    (cl D₀) (cl U) (cl L) M (by rwa [hzero] at hD) (by rwa [hzero] at hU) h
  refine ⟨C,hC,?_⟩
  intro j hj
  apply (hle _ _).mp
  rw [hmul,hnat,cl_power hmul hone,cl_power hmul hone]
  exact hcomp j hj

end StrictAmplify

/- Original source Lemma 4.2 sp:strict, https://hexagonmath.org/pdf/2612.02867v1#page=15, paper.tex 1071–1097. Actual compact spectrum, strict gap, localization denominator clearing and stable equality in explicitly constructed formal difference ring implement the manuscript. The auxiliary M is retained throughout the induction; additive cancellation is never assumed. Actual tensor quotient semiring uses coordinate permutations and block-diagonal maps. The proof uses checked local Proofs.Separation and Proofs.SpectralCompactnessAndFlattenings (repository https://github.com/Alphabeta-Math/ene-riemann-hypothesis-lean); pinned Mathlib repository https://github.com/leanprover-community/mathlib4 revision 6174942a3eb82a0cae809731eeda21bf09eece8c Apache-2.0. No source mathematical error found. Actual author-cited pinned OpenAI files read and independently blob-verified by native helpers, design organization only: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean (a626b6a3b82fd36b311228d1ad9aeb48b78b5acc), FlexPrice.mono_kernel, Price.direct; https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean (7982d21b9c5d3a14d17ac613a61b0957db43401b), via_wire/explicit layout split; https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Convex.lean (bf03c23f0bbf9fe9718256afbefc1f4dc73319fa), translation_le and translation; Apache-2.0 lean/LICENSE blob 261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. They motivate explicit coordinate/monotonicity interfaces, not a strict-comparison proof. No OpenAI proofs imported or assumed. -/


theorem StrictComparison : (
∀ (k : Type*) (J : Type*) [Field k] [Fintype J], 2 ≤ Fintype.card J →
  letI : DecidableEq J := Classical.decEq J
  let Tensor := Σ dims : J → Nat, (∀ j : J, Fin (dims j)) → k
  let restricts := fun (U V : Tensor) =>
    ∃ maps : ∀ j : J, Matrix (Fin (V.1 j)) (Fin (U.1 j)) k,
      ∀ y : ∀ j : J, Fin (V.1 j),
        V.2 y = Finset.sum Finset.univ (fun x : ∀ j : J, Fin (U.1 j) =>
          U.2 x * Finset.prod Finset.univ (fun j : J => maps j (y j) (x j)))
  let equivalent := fun (U V : Tensor) => restricts U V ∧ restricts V U
  let tensorClass := Quot.mk equivalent
  let zero : Tensor := ⟨fun _ => 0, fun _ => 0⟩
  let one : Tensor := ⟨fun _ => 1, fun _ => 1⟩
  let directSum := fun (U V : Tensor) =>
    (⟨fun j => U.1 j + V.1 j, fun x =>
      if h : ∀ j : J, (x j).val < U.1 j then
        U.2 (fun j => Fin.castLT (x j) (h j))
      else if h : ∀ j : J, U.1 j ≤ (x j).val then
        V.2 (fun j => Fin.subNat (U.1 j) (Fin.cast (Nat.add_comm _ _) (x j)) (h j))
      else 0⟩ : Tensor)
  let tensorProduct := fun (U V : Tensor) =>
    (⟨fun j => U.1 j * V.1 j, fun x =>
      U.2 (fun j => (Equiv.symm finProdFinEquiv (x j)).1) *
      V.2 (fun j => (Equiv.symm finProdFinEquiv (x j)).2)⟩ : Tensor)
  let spectrum : Set (Quot equivalent → NNReal) :=
    { F | F (tensorClass zero) = 0 ∧
          F (tensorClass one) = 1 ∧
          (∀ U V : Tensor, F (tensorClass (directSum U V)) =
            F (tensorClass U) + F (tensorClass V)) ∧
          (∀ U V : Tensor, F (tensorClass (tensorProduct U V)) =
            F (tensorClass U) * F (tensorClass V)) ∧
          (∀ U V : Tensor, restricts U V → F (tensorClass V) ≤ F (tensorClass U)) }
  let fullDiagonal := fun (C : Nat) =>
    (⟨fun _ => C, fun x => if ∀ a b : J, x a = x b then 1 else 0⟩ : Tensor)
  let tensorPower := fun (U : Tensor) (j : Nat) =>
    Nat.rec one (fun _ power => tensorProduct power U) j
  ∀ U L : Tensor,
    tensorClass U ≠ tensorClass zero →
    tensorClass L ≠ tensorClass zero →
    (∀ F ∈ spectrum, F (tensorClass L) < F (tensorClass U)) →
    ∃ C : Nat, 1 ≤ C ∧ ∀ j : Nat, 1 ≤ j →
      restricts (tensorProduct (fullDiagonal C) (tensorPower U j)) (tensorPower L j)
) :=
(by
  intro k J _ _ hj
  letI : DecidableEq J := Classical.decEq J
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  letI : CommSemiring (StrictTensor.Q k J) := StrictTensor.tensorSemiring k J
  letI : Preorder (StrictTensor.Q k J) := StrictTensor.tensorPreorder k J
  dsimp only
  intro U L hu hl h
  have hspec : (SpectralCompact.spectrum (k:=k) (J:=J)).Nonempty :=
    (SpectralCompactnessAndFlattenings k J hj).2.1
  obtain ⟨F,hF⟩ := hspec
  obtain ⟨b,hb,hgap⟩ := StrictCone.uniformGap F hF U L h
  obtain ⟨T,R,R',hRR,hE⟩ := StrictCone.clearGap F hF (fun A B C D h1 h2 => StrictTensor.restrict_ds A C B D h1 h2) U L b hgap
  let X := SpectralCompact.directSum
    (SpectralCompact.tensorProduct (SpectralCompact.tensorProduct (SpectralCompact.D b) T.val) U) R'
  let Y := SpectralCompact.directSum
    (SpectralCompact.tensorProduct (SpectralCompact.tensorProduct (SpectralCompact.D (b+1)) T.val) L) R
  have hXY : SeparationCone.image X = SeparationCone.image Y := by
    dsimp [X,Y]
    rw [SeparationCone.image_sum,SeparationCone.image_sum,
      SeparationCone.image_product,SeparationCone.image_product,
      SeparationCone.image_product,SeparationCone.image_product,
      SeparationCone.image_D,SeparationCone.image_D,Nat.cast_add,Nat.cast_one]
    linear_combination hE
  obtain ⟨V,hV⟩ := StrictTensor.stable_eq_of_image
    (StrictTensor.class_zero k J) (StrictTensor.class_one k J)
    (fun a b => ((StrictTensor.class_add k J) a b).symm)
    (fun a b => ((StrictTensor.class_mul k J) a b).symm) hXY
  have he := (StrictTensor.class_eq_iff _ _).mpr hV
  simp only [X,Y,← (StrictTensor.class_add k J),← (StrictTensor.class_mul k J),(StrictTensor.class_D k J)] at he
  let M : StrictTensor.Q k J := SpectralCompact.cl R' + SpectralCompact.cl V
  have hineq : ((b+1:Nat):StrictTensor.Q k J)*SpectralCompact.cl T.val*SpectralCompact.cl L+M ≤
      (b:StrictTensor.Q k J)*SpectralCompact.cl T.val*SpectralCompact.cl U+M := by
    have hRR' : SpectralCompact.cl R' ≤ SpectralCompact.cl R := hRR
    have hi := (StrictTensor.order_add k J) _ _ _ _ (le_refl (((b+1:Nat):StrictTensor.Q k J)*SpectralCompact.cl T.val*SpectralCompact.cl L)) hRR'
    have hi' := (StrictTensor.order_add k J) _ _ _ _ hi (le_refl (SpectralCompact.cl V))
    dsimp [M]
    rw [← add_assoc,← add_assoc,he]
    exact hi'
  exact StrictAmplify.amplify_to_tensor
    (fun a b => ((StrictTensor.class_mul k J) a b).symm) (StrictTensor.class_one k J) (StrictTensor.class_zero k J)
    (StrictTensor.class_D k J) (fun _ _ => Iff.rfl)
    (fun h => (StrictTensor.order_add k J) _ _ _ _ h (le_refl _))
    (fun h => (StrictTensor.order_mul k J) _ _ _ _ h (le_refl _))
    (StrictTensor.order_zero k J) (StrictTensor.order_one k J) (StrictTensor.order_nat_bound k J)
    b hb T.val U L M T.property hu hineq)
