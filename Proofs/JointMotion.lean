import Proofs.SpectralIndexMotion
import Proofs.TensorMoveFoldAndCoincidence
import Proofs.TapsAndProfiles

set_option maxHeartbeats 2000000

/- Actual source: Lemma 4.9 p. 19, paper.tex lines 1368–1412.
The fixed-ancilla exterior power proof is the source's graded CAR, actual
cut maps and log-binomial optimizer; each four-corner bound uses an active
moving leg. We use the registered verified local prerequisite TapsAndProfiles
for the exact exterior constructions and one-leg case, not an assumed theorem.
The active FourBound invariant repairs the proof scaffold, not the translated
theorem; a stationary distinguished leg cannot initialize the induction.
The author's cited OpenAI/math source files Price/Joint/{Exterior,Cut,Split,Convex}.lean,
at verified revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0, blobs c1685cbe3df0dd142c2e2c57dd8ef6f3f9a8ac29,
9a2134fe509db5c0f11008ba89eb6fd57ab937e0,
fdc09d2a25e43d69ca6fe2f2cd606f10f0278105,
bf03c23f0bbf9fe9718256afbefc1f4dc73319fa, informed diagrams and iteration,
not imported, copied or assumed proofs. Full source URLs:
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint
Mathlib sole external verified source. No original-paper error found here. -/


noncomputable section
namespace JM
open Classical SpectralWidthBase SIMBase TMFMove
open scoped BigOperators
universe u
abbrev Plane := TMFDiag.Plane
variable {k : Type u} [Field k]
abbrev Values := TMFMove.Values (k:=k) (S:=Plane)
def Rules (Q : Values (k:=k)) : Prop :=
  Q ∅ (one ↥(∅ : Finset Plane)) = 0 ∧
  (∀ B T, T.2 = 0 → Q B T = ⊥) ∧ TMFMove.finiteRule Q ∧
  TMFMove.extRule Q ∧ TMFMove.prodRule Q ∧
  ∀ (B : Finset Plane), B.Nonempty → ∀ T U : Tensor (k:=k) ↥B,
      (0 < TMFDiag.width B → EReal.exp (Q B (directSum ↥B T U) / (TMFDiag.width B:EReal)) =
          EReal.exp (Q B T / (TMFDiag.width B:EReal)) + EReal.exp (Q B U / (TMFDiag.width B:EReal))) ∧
      (TMFDiag.width B = 0 → Q B (directSum ↥B T U) = max (Q B T) (Q B U))
def eval (Q : Values (k:=k)) {n : Nat} (T : Tensor (k:=k) (Fin n)) (p : Fin n → Plane) : ℝ :=
  (TMFMove.placed Q n T p).toReal
def mid {n : Nat} (p q : Fin n → Plane) : Fin n → Plane := fun i => (1/2:ℝ) • p i + (1/2:ℝ) • q i
def splice {n : Nat} (i : Fin n) (p q : Fin n → Plane) : Fin n → Plane := fun j => if j=i then p j else q j
def moves {n : Nat} (p q : Fin n → Plane) : Nat := (Finset.univ.filter (fun i => p i ≠ q i)).card
def MidBound (Q : Values (k:=k)) (m : Nat) : Prop :=
  ∀ {n : Nat} (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p q, moves p q ≤ m →
    eval Q T (mid p q) ≤ (eval Q T p + eval Q T q)/2
def FourBound (Q : Values (k:=k)) (m : Nat) (θ : ℝ) : Prop :=
  ∀ {n : Nat} (T : Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p q (i : Fin n), moves p q ≤ m →
    eval Q T (mid p q) ≤ (eval Q T p + eval Q T q)/2 + θ *
      (eval Q T (splice i p q) + eval Q T (splice i q p) - eval Q T p - eval Q T q)
end JM

set_option maxHeartbeats 2000000
noncomputable section
namespace JMLayout
open Classical
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I
abbrev Plane := TMFDiag.Plane
abbrev Tensor (I : Type) := Sect.Tensor I k
abbrev Values := TMFMove.Values (k:=k) (S:=Plane)

abbrev Block {J L : Type} [Fintype J] (f : J → L) (T : Sect.Tensor J k) (l : L) :=
  (j : {j : J // f j=l}) → Fin (T.1 j.val)
def blockEquiv {J L : Type} [Fintype J] (f : J → L) (T : Sect.Tensor J k) (l : L) :
    Block f T l ≃ Fin ((Sect.regroup J L f T).1 l) := by
  letI : Fintype (Block f T l) := Fintype.ofFinite _
  exact Fintype.equivFin _
def pack {J L : Type} [Fintype J] (f : J → L) (T : Sect.Tensor J k) :
    ((j : J)→Fin (T.1 j)) ≃ ((l : L)→Fin ((Sect.regroup J L f T).1 l)) where
  toFun x l := blockEquiv f T l (fun j => x j.val)
  invFun y j := (blockEquiv f T (f j)).symm (y (f j)) ⟨j,rfl⟩
  left_inv x := by
    funext j
    change (blockEquiv f T (f j)).symm ((blockEquiv f T (f j)) _) ⟨j,rfl⟩ = _
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    funext l
    apply (blockEquiv f T l).symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    obtain ⟨j,hj⟩ := j
    subst l
    rfl

theorem regroup_eval {J L : Type} [Fintype J] (f : J → L) (T : Sect.Tensor J k) (x : ∀ j, Fin (T.1 j)) :
    (Sect.regroup J L f T).2 (pack f T x) = T.2 x := by
  change T.2 ((pack f T).symm (pack f T x)) = _
  rw [Equiv.symm_apply_apply]

def blockComp {J L M : Type} [Fintype J] [Fintype L] (f : J → L) (g : L → M) (T : Sect.Tensor J k) (m : M) :
    Block (g ∘ f) T m ≃ Block g (Sect.regroup J L f T) m where
  toFun x l := blockEquiv f T l.val (fun j => x ⟨j.val, by change g (f j.val)=m; rw [j.property]; exact l.property⟩)
  invFun y j := (blockEquiv f T (f j.val)).symm (y ⟨f j.val,j.property⟩) ⟨j.val,rfl⟩
  left_inv x := by
    funext j
    change ((blockEquiv f T (f j.val)).symm ((blockEquiv f T (f j.val)) _)) ⟨j.val,rfl⟩ = _
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    funext l
    apply (blockEquiv f T l.val).symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    obtain ⟨l,hl⟩ := l
    obtain ⟨j,hj⟩ := j
    change f j = l at hj
    subst l
    rfl

def compLocal {J L M : Type} [Fintype J] [Fintype L] (f : J → L) (g : L → M) (T : Sect.Tensor J k) (m : M) :
    Fin ((Sect.regroup J M (g ∘ f) T).1 m) ≃ Fin ((Sect.regroup L M g (Sect.regroup J L f T)).1 m) :=
  (blockEquiv (g ∘ f) T m).symm.trans ((blockComp f g T m).trans (blockEquiv g (Sect.regroup J L f T) m))

theorem compLocal_eval {J L M : Type} [Fintype J] [Fintype L] (f : J → L) (g : L → M) (T : Sect.Tensor J k)
    (x : ∀ m, Fin ((Sect.regroup J M (g ∘ f) T).1 m)) :
    (Sect.regroup L M g (Sect.regroup J L f T)).2 (fun m => compLocal f g T m (x m)) =
      (Sect.regroup J M (g ∘ f) T).2 x := by
  change T.2 _ = T.2 _
  apply congrArg T.2
  funext j
  change (blockEquiv f T (f j)).symm ((blockEquiv g (Sect.regroup J L f T) (g (f j))).symm (compLocal f g T (g (f j)) (x (g (f j)))) ⟨f j,rfl⟩) ⟨j,rfl⟩ = _
  unfold compLocal
  erw [Equiv.symm_apply_apply]
  change (blockEquiv f T (f j)).symm ((blockEquiv f T (f j)) _) ⟨j,rfl⟩ = _
  rw [Equiv.symm_apply_apply]
  rfl

-- Actual integral coordinate reindex equivalence (both directions), not arbitrary field restriction.
theorem coord_value (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (B : Finset Plane) (T U : Sect.Tensor ↥B k)
    (e : ∀ j, Fin (T.1 j) ≃ Fin (U.1 j)) (h : ∀ x,U.2 (fun j=>e j (x j))=T.2 x) : Q B T = Q B U := by
  have fwd (T U : Sect.Tensor ↥B k) (e : ∀ j, Fin (T.1 j) ≃ Fin (U.1 j))
      (h : ∀ x,U.2 (fun j=>e j (x j))=T.2 x) : Q B U ≤ Q B T := by
    let M : (j : ↥B)→Matrix (Fin (U.1 j)) (Fin (T.1 j)) k := fun j y x=>if y=e j x then 1 else 0
    have hM : ∀ j y x,A (M j y x) := by intro j y x; unfold M; split <;> assumption
    have hmap : TMFMove.applyMaps B T U.1 M = U := by
      let f : Fintype (∀ j : ↥B,Fin (T.1 j)) := inferInstance
      rw [←TMFAdapters.apply_eq B T U.1 M f]
      refine Sigma.ext (show (TMFAdapters.applyWith B T U.1 M f).1=U.1 from rfl) ?_
      apply heq_of_eq
      funext y
      change (@Finset.univ _ f).sum (fun x=>T.2 x * ∏ j,M j (y j) (x j)) = U.2 y
      let x₀ : ∀ j,Fin (T.1 j) := fun j=>(e j).symm (y j)
      rw [Finset.sum_eq_single x₀]
      · rw [←h x₀]
        have hh : (fun j=>e j (x₀ j))=y := funext fun j=>Equiv.apply_symm_apply _ _
        rw [hh]
        have hp : (∏ j,M j (y j) (x₀ j))=1 := by
          apply Finset.prod_eq_one
          intro j _
          unfold M
          split
          · rfl
          · rename_i hne
            exact (hne ((congrFun hh j).symm)).elim
        rw [hp,mul_one]
      · intro x _ hx
        have hh : ∃ j,y j≠e j (x j) := by
          by_contra hn
          push_neg at hn
          apply hx
          funext j
          exact (e j).injective ((hn j).symm.trans (Equiv.apply_symm_apply _ _).symm)
        obtain ⟨j,hj⟩:=hh
        have hz : M j (y j) (x j)=0 := by
          unfold M
          split
          · rename_i hEq
            exact (hj hEq).elim
          · rfl
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,mul_zero]
      · simp
    have he := hm B T U.1 M hM
    rwa [hmap] at he
  apply le_antisymm
  · exact fwd U T (fun j=>(e j).symm) (fun y=>by specialize h (fun j=>(e j).symm (y j)); simpa using h.symm)
  · exact fwd T U e h

end JMLayout

namespace JMLayout
open Classical SpectralWidthBase
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def incl {B C : Finset Plane} (h : B ⊆ C) : ↥B → ↥C := fun b=>⟨b.val,h b.property⟩

def inclBlock {B C : Finset Plane} (h : B⊆C) (T : Sect.Tensor ↥B k) (j : ↥C) :
    Fin ((SIMBase.includeSubset Plane B C h T).1 j) ≃ Block (incl h) T j := by
  classical
  by_cases hj : j.val ∈ B
  · let i₀ : ↥B := ⟨j.val,hj⟩
    have hi₀ : incl h i₀=j := Subtype.ext rfl
    have hd : (SIMBase.includeSubset Plane B C h T).1 j = T.1 i₀ := by simp [SIMBase.includeSubset,SIMBase.adjoinTrivial,hj,i₀]
    have he (i : {i : ↥B // incl h i=j}) : i₀=i.val := Subtype.ext (congrArg Subtype.val i.property).symm
    let e : Fin (T.1 i₀) ≃ Block (incl h) T j := {
      toFun := fun x i => Fin.cast (congrArg T.1 (he i)) x
      invFun := fun z => z ⟨i₀,hi₀⟩
      left_inv := fun x=>by apply Fin.ext; rfl
      right_inv := fun z=>by
        funext i
        apply Fin.ext
        have hi : (⟨i₀,hi₀⟩ : {i : ↥B // incl h i=j}) = i := by
          apply Subtype.ext
          exact he i
        exact congrArg (fun a : {i : ↥B // incl h i=j} => (z a).val) hi }
    exact (finCongr hd).trans e
  · have hd : (SIMBase.includeSubset Plane B C h T).1 j = 1 := by simp [SIMBase.includeSubset,SIMBase.adjoinTrivial,hj]
    letI : IsEmpty {i : ↥B // incl h i=j} := ⟨fun i=>hj ((congrArg Subtype.val i.property) ▸ i.val.property)⟩
    let e : Fin 1 ≃ Block (incl h) T j := {
      toFun := fun _ i=>isEmptyElim i
      invFun := fun _=>0
      left_inv := fun x=>Subsingleton.elim _ _
      right_inv := fun _=>funext fun i=>isEmptyElim i }
    exact (finCongr hd).trans e

theorem inclBlock_calc {B C : Finset Plane} (h : B⊆C) (T : Sect.Tensor ↥B k)
    (y : ∀ j, Fin ((SIMBase.includeSubset Plane B C h T).1 j)) (i : ↥B) :
    (inclBlock h T (incl h i) (y (incl h i))) ⟨i,rfl⟩ =
      Fin.cast (show (SIMBase.includeSubset Plane B C h T).1 (incl h i) = T.1 i by simp [SIMBase.includeSubset,SIMBase.adjoinTrivial,incl,i.property]) (y (incl h i)) := by
  unfold inclBlock
  rw [dif_pos (show (incl h i).val∈B from i.property)]
  apply Fin.ext
  rfl

theorem incl_value (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q) {B C : Finset Plane} (h : B⊆C) (T : Sect.Tensor ↥B k) :
    Q C (Sect.regroup ↥B ↥C (incl h) T) = Q B T := by
  let e (j : ↥C) := (inclBlock h T j).trans (blockEquiv (incl h) T j)
  have hh : Q C (SIMBase.includeSubset Plane B C h T) = Q C (Sect.regroup ↥B ↥C (incl h) T) := by
    apply coord_value Q A h0 h1 hm C _ _ e
    intro x
    change T.2 _ = T.2 _
    apply congrArg T.2
    funext i
    change (blockEquiv (incl h) T (incl h i)).symm ((blockEquiv (incl h) T (incl h i)) (inclBlock h T (incl h i) (x (incl h i)))) ⟨i,rfl⟩ = _
    rw [Equiv.symm_apply_apply]
    exact inclBlock_calc h T x i
  exact hh.symm.trans (he B C h T)

def toPlane (z : Sect.Point) : Plane := WithLp.toLp 2 (![z.1,z.2] : Fin 2 → ℝ)
theorem toPlane_inj : Function.Injective toPlane := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun z : Plane => z 0) h
  · exact congrArg (fun z : Plane => z 1) h

def supp {J : Type} [Fintype J] (x : J→Sect.Point) : Finset Plane := Finset.univ.image (toPlane ∘ x)
def loc {J : Type} [Fintype J] (x : J→Sect.Point) : J→↥(supp x) := fun j => ⟨toPlane (x j), Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
def qval (Q : Values (k:=k)) : Sect.QType k := fun J _ x T => Q (supp x) (Sect.regroup J ↥(supp x) (loc x) T)

theorem qreg (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q) : Sect.QRegroup (qval Q) := by
  intro J L _ _ x y f hf T
  let B := supp x
  let C := supp y
  have hBC : B ⊆ C := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨f j,Finset.mem_univ _,congrArg toPlane (hf j)⟩
  have heq : (loc y) ∘ f = incl hBC ∘ loc x := funext fun j=>Subtype.ext (congrArg toPlane (hf j))
  change Q C (Sect.regroup L ↥C (loc y) (Sect.regroup J L f T)) = Q B (Sect.regroup J ↥B (loc x) T)
  rw [← incl_value Q A h0 h1 hm he hBC]
  have hleft := coord_value Q A h0 h1 hm C _ _ (compLocal f (loc y) T) (compLocal_eval f (loc y) T)
  have hright := coord_value Q A h0 h1 hm C _ _ (compLocal (loc x) (incl hBC) T) (compLocal_eval (loc x) (incl hBC) T)
  rw [←hleft,←hright,heq]

end JMLayout
namespace JMLayout
open Classical SpectralWidthBase
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def blockProd {J L : Type} [Fintype J] (f : J → L) (T U : Sect.Tensor J k) (l : L) :
    Block f (Sect.product J T U) l ≃ Block f T l × Block f U l where
  toFun a := (fun j=>(finProdFinEquiv.symm (a j)).1,fun j=>(finProdFinEquiv.symm (a j)).2)
  invFun a := fun j=>finProdFinEquiv (a.1 j,a.2 j)
  left_inv a := by funext j; exact finProdFinEquiv.apply_symm_apply _
  right_inv a := by
    rcases a with ⟨x,y⟩
    apply Prod.ext <;> funext j <;> simp

def prodLocal {J L : Type} [Fintype J] (f : J → L) (T U : Sect.Tensor J k) (l : L) :
    Fin ((Sect.regroup J L f (Sect.product J T U)).1 l) ≃
      Fin ((Sect.product L (Sect.regroup J L f T) (Sect.regroup J L f U)).1 l) :=
  (blockEquiv f (Sect.product J T U) l).symm.trans
    ((blockProd f T U l).trans ((Equiv.prodCongr (blockEquiv f T l) (blockEquiv f U l)).trans finProdFinEquiv))

theorem prodLocal_eval {J L : Type} [Fintype J] (f : J → L) (T U : Sect.Tensor J k)
    (x : ∀ l, Fin ((Sect.regroup J L f (Sect.product J T U)).1 l)) :
    (Sect.product L (Sect.regroup J L f T) (Sect.regroup J L f U)).2 (fun l=>prodLocal f T U l (x l)) =
      (Sect.regroup J L f (Sect.product J T U)).2 x := by
  change T.2 _ * U.2 _ = T.2 _ * U.2 _
  congr 1
  · apply congrArg T.2
    funext j
    change (blockEquiv f T (f j)).symm ((finProdFinEquiv.symm (prodLocal f T U (f j) (x (f j)))).1) ⟨j,rfl⟩ = _
    unfold prodLocal
    erw [Equiv.symm_apply_apply]
    change (blockEquiv f T (f j)).symm ((blockEquiv f T (f j)) _) ⟨j,rfl⟩ = _
    rw [Equiv.symm_apply_apply]
    rfl
  · apply congrArg U.2
    funext j
    change (blockEquiv f U (f j)).symm ((finProdFinEquiv.symm (prodLocal f T U (f j) (x (f j)))).2) ⟨j,rfl⟩ = _
    unfold prodLocal
    erw [Equiv.symm_apply_apply]
    change (blockEquiv f U (f j)).symm ((blockEquiv f U (f j)) _) ⟨j,rfl⟩ = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem qprod (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (hp : TMFMove.prodRule Q)
    {J : Type} [Fintype J] (x : J→Sect.Point) (T U : Sect.Tensor J k) :
    qval Q J x (Sect.product J T U) = qval Q J x T + qval Q J x U := by
  unfold qval
  let B := supp x
  have h := coord_value Q A h0 h1 hm B _ _ (prodLocal (loc x) T U) (prodLocal_eval (loc x) T U)
  rw [h]
  exact TMFMove.prod_same Q hp B _ _

theorem regroup_nonzero_iff {J L : Type} [Fintype J] (f : J → L) (T : Sect.Tensor J k) :
    (Sect.regroup J L f T).2 ≠ 0 ↔ T.2 ≠ 0 := by
  constructor
  · intro h hz
    apply h
    funext y
    change T.2 ((pack f T).symm y)=0
    rw [hz]
    rfl
  · intro h hz
    apply h
    funext x
    have he := congrFun hz ((pack f T) x)
    rwa [regroup_eval] at he

theorem qfinite (Q : Values (k:=k)) (hz : ∀ B T,T.2=0→Q B T=⊥) (hf : TMFMove.finiteRule Q)
    {J : Type} [Fintype J] (x : J→Sect.Point) (T : Sect.Tensor J k) :
    (qval Q J x T=⊥ ↔ ¬ Sect.nonzero J T) ∧ qval Q J x T < ⊤ := by
  by_cases hT : T.2=0
  · have hg : (Sect.regroup J ↥(supp x) (loc x) T).2=0 := by by_contra h; exact (regroup_nonzero_iff _ _).mp h hT
    have he := hz (supp x) _ hg
    change (Q (supp x) _=⊥ ↔ _) ∧ Q (supp x) _<⊤
    rw [he]
    simp [Sect.nonzero,hT]
  · obtain ⟨a,ha⟩ := hf (supp x) _ ((regroup_nonzero_iff _ _).mpr hT)
    have hNZ : Sect.nonzero J T := by simpa only [Sect.nonzero,Pi.zero_apply] using Function.ne_iff.mp hT
    change (Q (supp x) _=⊥ ↔ _) ∧ Q (supp x) _<⊤
    rw [ha]
    simp [hNZ]

end JMLayout
namespace JMLayout
open Classical SpectralWidthBase
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I
def regroupMap {J L : Type} [Fintype J] (f : J → L) (T U : Sect.Tensor J k)
    (M : Sect.LocalMaps J T U) : Sect.LocalMaps L (Sect.regroup J L f T) (Sect.regroup J L f U) :=
  fun l y x => ∏ j : {j : J // f j = l},
    M j.val ((blockEquiv f U l).symm y j) ((blockEquiv f T l).symm x j)

theorem group_prod {J L : Type} [Fintype J] [Fintype L] (f : J → L) (a : J → k) :
    (∏ l : L, ∏ j : {j : J // f j = l}, a j.val) = ∏ j, a j := by
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv f) _ _ (fun _ => rfl)

theorem regroupMap_prod {J L : Type} [Fintype J] [Fintype L] (f : J → L)
    (T U : Sect.Tensor J k) (M : Sect.LocalMaps J T U)
    (x : ∀ j, Fin (T.1 j)) (y : ∀ j, Fin (U.1 j)) :
    (∏ l, regroupMap f T U M l (pack f U y l) (pack f T x l)) =
      ∏ j, M j (y j) (x j) := by
  unfold regroupMap
  have h (l : L) : (∏ j : {j : J // f j = l},
      M j.val ((blockEquiv f U l).symm (pack f U y l) j)
        ((blockEquiv f T l).symm (pack f T x l) j)) =
      ∏ j : {j : J // f j = l}, M j.val (y j.val) (x j.val) := by
    apply Finset.prod_congr rfl
    intro j _
    change M j.val ((blockEquiv f U l).symm (blockEquiv f U l _) j)
      ((blockEquiv f T l).symm (blockEquiv f T l _) j) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp_rw [h]
  exact group_prod f (fun j => M j (y j) (x j))

theorem regroupMap_takesTo {J L : Type} [Fintype J] [Fintype L] (f : J → L)
    (T U : Sect.Tensor J k) (M : Sect.LocalMaps J T U) (h : Sect.takesTo J T U M) :
    Sect.takesTo L (Sect.regroup J L f T) (Sect.regroup J L f U) (regroupMap f T U M) := by
  intro y
  obtain ⟨y,rfl⟩ := (pack f U).surjective y
  rw [regroup_eval, h]
  apply Fintype.sum_equiv (pack f T)
  intro x
  rw [regroup_eval, regroupMap_prod]

theorem regroupMap_integral {J L : Type} [Fintype J] (f : J → L)
    (T U : Sect.Tensor J k) (M : Sect.LocalMaps J T U) (v : AbsoluteValue k Real)
    (hv : Sect.integralMaps J v T U M) : Sect.integralMaps L v (Sect.regroup J L f T) (Sect.regroup J L f U) (regroupMap f T U M) := by
  intro l y x
  unfold regroupMap
  rw [map_prod]
  have hprod (s : Finset {j : J // f j = l}) : (∏ j ∈ s,
      v (M j.val ((blockEquiv f U l).symm y j) ((blockEquiv f T l).symm x j))) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact mul_le_one₀ (hv _ _ _) (Finset.prod_nonneg (fun _ _ => v.nonneg _)) ih
  exact hprod Finset.univ


theorem qval_map (Q : Values (k:=k)) (A : k→Prop) (hm : TMFMove.mono Q A)
    {J : Type} [Fintype J] (x : J→Sect.Point) (T U : Sect.Tensor J k) (M : Sect.LocalMaps J T U)
    (h : Sect.takesTo J T U M) (hM : ∀ l y z,A (regroupMap (loc x) T U M l y z)) : qval Q J x U ≤ qval Q J x T := by
  have he := regroupMap_takesTo (loc x) T U M h
  have ht : TMFMove.applyMaps (supp x) (Sect.regroup J ↥(supp x) (loc x) T) (Sect.regroup J ↥(supp x) (loc x) U).1 (regroupMap (loc x) T U M) = Sect.regroup J ↥(supp x) (loc x) U := by
    let f : Fintype (∀ j : ↥(supp x),Fin ((Sect.regroup J ↥(supp x) (loc x) T).1 j)) := inferInstance
    rw [←TMFAdapters.apply_eq _ _ _ _ f]
    refine Sigma.ext (show (TMFAdapters.applyWith (supp x) (Sect.regroup J ↥(supp x) (loc x) T) (Sect.regroup J ↥(supp x) (loc x) U).1 (regroupMap (loc x) T U M) f).1 = (Sect.regroup J ↥(supp x) (loc x) U).1 from rfl) ?_
    apply heq_of_eq
    funext y
    unfold TMFAdapters.applyWith
    dsimp only
    convert (he y).symm using 1 <;> congr!
  have hV := hm (supp x) _ _ _ hM
  rwa [ht] at hV

theorem qval_map_local (Q : Values (k:=k)) (v : AbsoluteValue k ℝ) (hm : TMFMove.mono Q (fun c=>v c≤1))
    {J : Type} [Fintype J] (x : J→Sect.Point) (T U : Sect.Tensor J k) (M : Sect.LocalMaps J T U)
    (h : Sect.takesTo J T U M) (hM : Sect.integralMaps J v T U M) : qval Q J x U ≤ qval Q J x T :=
  qval_map Q _ hm x T U M h (regroupMap_integral _ _ _ _ v hM)

end JMLayout
namespace JMLayout
open Classical SpectralWidthBase
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem regroup_unit {J L : Type} [Fintype J] (f : J → L) :
    Sect.regroup J L f (Sect.unit (K:=k) J) = Sect.unit L := by
  have hd (l : L) : (Sect.regroup J L f (Sect.unit (K:=k) J)).1 l = (Sect.unit (K:=k) L).1 l := by
    letI : Unique (Block f (Sect.unit (K:=k) J) l) := ⟨⟨fun _=>0⟩,fun a=>funext fun j=>Subsingleton.elim _ _⟩
    have hh := Fintype.card_congr (blockEquiv f (Sect.unit (K:=k) J) l)
    have hc : Fintype.card (Block f (Sect.unit (K:=k) J) l)=1 := Fintype.card_unique
    rw [hc,Fintype.card_fin] at hh
    exact hh.symm
  exact SIMQuotientSpace.tensor_ext _ _ hd (fun _=>rfl)

theorem qunit (Q : Values (k:=k)) (hu : Q ∅ (one ↥(∅ : Finset Plane))=0) (he : TMFMove.extRule Q)
    {J : Type} [Fintype J] (x : J → Sect.Point) : qval Q J x (Sect.unit J)=0 := by
  unfold qval
  rw [regroup_unit]
  apply TMFCoinc.unit_value Q hu _
  intro B C h T
  rw [show TMFCoinc.extend B C h T = SIMBase.includeSubset Plane B C h T from TMFMove.literal_include B C h T]
  exact he B C h T

def bijBlock {J L : Type} [Fintype J] (e : J ≃ L) (T : Sect.Tensor J k) (l : L) :
    Fin (T.1 (e.symm l)) ≃ Block e T l where
  toFun x j := Fin.cast (congrArg T.1 (e.symm_apply_eq.mpr j.property.symm)) x
  invFun y := y ⟨e.symm l,e.apply_symm_apply l⟩
  left_inv x := by apply Fin.ext; rfl
  right_inv y := by
    funext j
    apply Fin.ext
    have hj : (⟨e.symm l,e.apply_symm_apply l⟩ : {j : J // e j=l}) = j := by
      apply Subtype.ext
      exact e.symm_apply_eq.mpr j.property.symm
    exact congrArg (fun b : {j : J // e j=l} => (y b).val) hj

def bijLocal {J L : Type} [Fintype J] (e : J ≃ L) (T : Sect.Tensor J k) (l : L) :
    Fin ((SIMQuotient.reindex e T).1 l) ≃ Fin ((Sect.regroup J L e T).1 l) :=
  (bijBlock e T l).trans (blockEquiv e T l)

theorem bijLocal_eval {J L : Type} [Fintype J] (e : J ≃ L) (T : Sect.Tensor J k)
    (x : ∀ l, Fin ((SIMQuotient.reindex e T).1 l)) :
    (Sect.regroup J L e T).2 (fun l=>bijLocal e T l (x l)) = (SIMQuotient.reindex e T).2 x := by
  change T.2 _ = T.2 _
  apply congrArg T.2
  funext j
  change (blockEquiv e T (e j)).symm ((blockEquiv e T (e j)) (bijBlock e T (e j) (x (e j)))) ⟨j,rfl⟩ = _
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

def locEquiv {J : Type} [Fintype J] (x : J→Sect.Point) (hx : Function.Injective x) : J ≃ ↥(supp x) :=
  Equiv.ofBijective (loc x) ⟨fun a b hab=>hx (toPlane_inj (congrArg Subtype.val hab)), by
    intro l
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp l.property
    exact ⟨j,Subtype.ext hj⟩⟩

theorem qval_inj (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1) (hm : TMFMove.mono Q A)
    {J : Type} [Fintype J] (x : J→Sect.Point) (hx : Function.Injective x) (T : Sect.Tensor J k) :
    qval Q J x T = Q (supp x) (SIMQuotient.reindex (locEquiv x hx) T) := by
  symm
  exact coord_value Q A h0 h1 hm (supp x) _ _ (bijLocal (locEquiv x hx) T) (bijLocal_eval (locEquiv x hx) T)

theorem width_eq {J : Type} [Fintype J] (x : J → Sect.Point) : Sect.width J x = TMFDiag.width (supp x) := by
  classical
  unfold Sect.width TMFDiag.width
  by_cases h : (Finset.univ : Finset J).Nonempty
  · have hs : (supp x).Nonempty := h.image _
    rw [dif_pos h,dif_pos hs]
    have hfun : (fun θ : ℝ => (Finset.univ : Finset J).sup' h (fun j => (x j).1*Real.cos θ + (x j).2*Real.sin θ)) =
        (fun θ : ℝ => (supp x).sup' hs (fun z=>Real.cos θ*z 0+Real.sin θ*z 1)) := by
      funext θ
      have hsup := Finset.sup'_image (f:=toPlane ∘ x) (s:=Finset.univ) (by exact hs) (fun z:Plane=>Real.cos θ*z 0+Real.sin θ*z 1)
      have he : (fun j => (x j).1*Real.cos θ+(x j).2*Real.sin θ) = (fun z:Plane=>Real.cos θ*z 0+Real.sin θ*z 1) ∘ (toPlane ∘ x) := by
        funext j
        change (x j).1*Real.cos θ+(x j).2*Real.sin θ=Real.cos θ*(x j).1+Real.sin θ*(x j).2
        ring
      rw [he]
      exact hsup.symm
    rw [hfun]
  · have hs : ¬(supp x).Nonempty := fun hh=>h hh.of_image
    rw [dif_neg h,dif_neg hs]

theorem qprop (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1) (hm : TMFMove.mono Q A)
    (hu : Q ∅ (one ↥(∅ : Finset Plane))=0) (hz : ∀ B T,T.2=0→Q B T=⊥) (hf : TMFMove.finiteRule Q)
    (he : TMFMove.extRule Q) (hp : TMFMove.prodRule Q)
    (hs : ∀ (B : Finset Plane), B.Nonempty → ∀ T U : Sect.Tensor ↥B k,
      (0 < TMFDiag.width B → EReal.exp (Q B (directSum ↥B T U) / (TMFDiag.width B:EReal)) =
          EReal.exp (Q B T / (TMFDiag.width B:EReal)) + EReal.exp (Q B U / (TMFDiag.width B:EReal))) ∧
      (TMFDiag.width B = 0 → Q B (directSum ↥B T U) = max (Q B T) (Q B U))) : Sect.QProps (qval Q) := by
  intro J _ x
  refine ⟨qunit Q hu he x,fun T=>qfinite Q hz hf x T,fun T U=>qprod Q A h0 h1 hm hp x T U,?_⟩
  intro hx hn T U
  have hne : (supp x).Nonempty := Finset.univ_nonempty.image _
  rw [width_eq x,qval_inj Q A h0 h1 hm x hx (Sect.directSum J T U),qval_inj Q A h0 h1 hm x hx T,qval_inj Q A h0 h1 hm x hx U]
  change _
  rw [show Sect.directSum J T U = directSum J T U from rfl, SIMQuotientSpace.reindex_sum]
  exact hs (supp x) hne _ _

end JMLayout
namespace JMLayout
open Classical SpectralWidthBase
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def fiberFin {n : Nat} (x : Fin n→Sect.Point) (T : Sect.Tensor (Fin n) k) (j : ↥(supp x)) :
    Block (loc x) T j ≃ SIMGrouping.FiberCoord T (toPlane ∘ x) j.val where
  toFun a i := a ⟨i.val,Subtype.ext i.property⟩
  invFun a i := a ⟨i.val,congrArg Subtype.val i.property⟩
  left_inv a := by funext i; rfl
  right_inv a := by funext i; rfl

def finFamily {n : Nat} (x : Fin n→Sect.Point) (T : Sect.Tensor (Fin n) k) (j : ↥(supp x)) :
    Fintype (SIMGrouping.FiberCoord T (toPlane ∘ x) j.val) := Fintype.ofFinite _

def finLocal {n : Nat} (x : Fin n→Sect.Point) (T : Sect.Tensor (Fin n) k) (j : ↥(supp x)) :
    Fin ((Sect.regroup (Fin n) ↥(supp x) (loc x) T).1 j) ≃
    Fin ((TMFAdapters.groupWith T (toPlane ∘ x) (supp x) (fun i=>(loc x i).property) (finFamily x T)).1 j) :=
  (blockEquiv (loc x) T j).symm.trans ((fiberFin x T j).trans (@Fintype.equivFin _ (finFamily x T j)))

theorem finLocal_eval {n : Nat} (x : Fin n→Sect.Point) (T : Sect.Tensor (Fin n) k)
    (a : ∀ j, Fin ((Sect.regroup (Fin n) ↥(supp x) (loc x) T).1 j)) :
    (TMFAdapters.groupWith T (toPlane ∘ x) (supp x) (fun i=>(loc x i).property) (finFamily x T)).2 (fun j=>finLocal x T j (a j)) =
      (Sect.regroup (Fin n) ↥(supp x) (loc x) T).2 a := by
  change T.2 _ = T.2 _
  apply congrArg T.2
  funext i
  change (@Fintype.equivFin _ (finFamily x T (loc x i))).symm
      (finLocal x T (loc x i) (a (loc x i))) ⟨i,rfl⟩ = _
  unfold finLocal
  erw [Equiv.symm_apply_apply]
  rfl

theorem qval_fin (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1) (hm : TMFMove.mono Q A)
    (he : TMFMove.extRule Q) {n : Nat} (x : Fin n→Sect.Point) (T : Sect.Tensor (Fin n) k) :
    qval Q (Fin n) x T = TMFMove.placed Q n T (toPlane ∘ x) := by
  have h := coord_value Q A h0 h1 hm (supp x) _ _ (finLocal x T) (finLocal_eval x T)
  have hh := congrArg (Q (supp x)) (TMFAdapters.group_eq T (toPlane ∘ x) (supp x) (fun i=>(loc x i).property) (finFamily x T))
  exact h.trans (hh.trans (TMFMove.group_value Q he T (toPlane ∘ x) (supp x) (fun i=>(loc x i).property)).symm)

theorem toPlane_scale (a : ℝ) (x : Sect.Point) : toPlane (a*x.1,a*x.2)=a • toPlane x := by
  ext i
  fin_cases i <;> rfl

theorem qval_scale_place (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1) (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q)
    (hscale : ∀ (n : Nat) (T : SpectralWidthBase.Tensor (k:=k) (Fin n)) (p : Fin n→Plane) (c : ℝ), 0<c →
      TMFMove.placed Q n T (fun i=>c • p i)=(c:EReal)*TMFMove.placed Q n T p)
    {J : Type} [Fintype J] (x : J→Sect.Point) (T : Sect.Tensor J k) (c : ℝ) (hc : 0<c) :
    qval Q J (Sect.scalePlace J c x) T = (c:EReal)*qval Q J x T := by
  let e := Fintype.equivFin J
  let X (i : Fin (Fintype.card J)) := x (e.symm i)
  let U := Sect.regroup J (Fin (Fintype.card J)) e T
  have hreg := qreg Q A h0 h1 hm he
  have h1' := hreg J (Fin (Fintype.card J)) x X e (fun j=>congrArg x (e.symm_apply_apply j)) T
  have h2' := hreg J (Fin (Fintype.card J)) (Sect.scalePlace J c x) (Sect.scalePlace _ c X) e
    (fun j=>congrArg (fun z : Sect.Point => (c*z.1,c*z.2)) (congrArg x (e.symm_apply_apply j))) T
  change qval Q (Fin (Fintype.card J)) X U = _ at h1'
  change qval Q (Fin (Fintype.card J)) (Sect.scalePlace _ c X) U = _ at h2'
  rw [←h1',←h2',qval_fin Q A h0 h1 hm he,qval_fin Q A h0 h1 hm he]
  have hp : toPlane ∘ Sect.scalePlace _ c X = (fun i=>c • (toPlane ∘ X) i) := funext fun i=>toPlane_scale c (X i)
  rw [hp]
  exact hscale _ _ _ c hc

theorem qval_scale_coeff (Q : Values (k:=k)) (v : AbsoluteValue k ℝ) (lam : ℝ)
    (hscale : ∀ (B : Finset Plane) (T : Sect.Tensor ↥B k) (c : k), c≠0→Q B ⟨T.1,fun a=>c*T.2 a⟩ = Q B T + ((lam*Real.log (v c)):EReal))
    {J : Type} [Fintype J] (x : J→Sect.Point) (T : Sect.Tensor J k) (c : k) (hc : c≠0) :
    qval Q J x (Sect.scaleCoeff J c T) = qval Q J x T + ((lam*Real.log (v c)):EReal) := by
  exact hscale (supp x) (Sect.regroup J ↥(supp x) (loc x) T) c hc

theorem qops_geo (Q : Values (k:=k)) (hm : TMFMove.mono Q (fun _=>True)) (he : TMFMove.extRule Q)
    (hscale : ∀ (n : Nat) (T : SpectralWidthBase.Tensor (k:=k) (Fin n)) (p : Fin n→Plane) (c : ℝ), 0<c →
      TMFMove.placed Q n T (fun i=>c • p i)=(c:EReal)*TMFMove.placed Q n T p) : Sect.QOps (qval Q) := by
  left
  intro J _ x
  constructor
  · intro _ T U L h
    exact qval_map Q (fun _=>True) hm x T U L h (fun _ _ _=>True.intro)
  · intro c hc T
    exact qval_scale_place Q (fun _=>True) True.intro True.intro hm he hscale x T c hc

theorem qops_local [CharZero k] (Q : Values (k:=k)) (p : Nat) (v : AbsoluteValue k ℝ) (lam : ℝ)
    (hp : Nat.Prime p) (hl : 0<lam) (hn : IsNonarchimedean v) (hv : ∀ r : Rat, v (r:k) = (padicNorm p r:ℝ))
    (hm : TMFMove.mono Q (fun c=>v c≤1))
    (hscale : ∀ (B : Finset Plane) (T : Sect.Tensor ↥B k) (c : k), c≠0→Q B ⟨T.1,fun a=>c*T.2 a⟩ = Q B T + ((lam*Real.log (v c)):EReal)) : Sect.QOps (qval Q) := by
  right
  refine ⟨p,v,lam,hp,hl,hn,hv,?_⟩
  intro J _ x
  constructor
  · intro _ T U L hM h
    exact qval_map_local Q v hm x T U L h hM
  · intro c hc T
    exact qval_scale_coeff Q v lam hscale x T c hc

end JMLayout

namespace JMLayout
open Classical SpectralWidthBase
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem qval_motion (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1) (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q)
    (hmove : ∀ (n : Nat) (T : SpectralWidthBase.Tensor (k:=k) (Fin n)), T.2≠0 → ∀ p q : Fin n→Plane,
      |(TMFMove.placed Q n T p).toReal-(TMFMove.placed Q n T q).toReal|≤∑ i, dist (p i) (q i)*Real.log (T.1 i:ℝ))
    {J : Type} [Fintype J] (x y : J→Sect.Point) (T : Sect.Tensor J k) (hT : T.2≠0) :
    |(qval Q J x T).toReal-(qval Q J y T).toReal| ≤ ∑ j, dist (toPlane (x j)) (toPlane (y j))*Real.log (T.1 j:ℝ) := by
  let e := Fintype.equivFin J
  let X (i : Fin (Fintype.card J)) := x (e.symm i)
  let Y (i : Fin (Fintype.card J)) := y (e.symm i)
  let U := Sect.regroup J (Fin (Fintype.card J)) e T
  have hreg := qreg Q A h0 h1 hm he
  have hx := hreg J (Fin (Fintype.card J)) x X e (fun j=>congrArg x (e.symm_apply_apply j)) T
  have hy := hreg J (Fin (Fintype.card J)) y Y e (fun j=>congrArg y (e.symm_apply_apply j)) T
  change qval Q (Fin (Fintype.card J)) X U = _ at hx
  change qval Q (Fin (Fintype.card J)) Y U = _ at hy
  rw [←hx,←hy,qval_fin Q A h0 h1 hm he,qval_fin Q A h0 h1 hm he]
  have hU := (regroup_nonzero_iff e T).mpr hT
  apply (hmove _ U hU (toPlane ∘ X) (toPlane ∘ Y)).trans_eq
  have hd (i : Fin (Fintype.card J)) : U.1 i = T.1 (e.symm i) := by
    have hh := Fintype.card_congr (bijLocal e T i)
    rw [Fintype.card_fin,Fintype.card_fin] at hh
    exact hh.symm
  simp_rw [hd]
  exact Fintype.sum_equiv e.symm _ _ (fun _=>rfl)

theorem qval_move_le (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1) (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q)
    (hz : ∀ B T,T.2=0→Q B T=⊥) (hf : TMFMove.finiteRule Q)
    (hmove : ∀ (n : Nat) (T : SpectralWidthBase.Tensor (k:=k) (Fin n)), T.2≠0 → ∀ p q : Fin n→Plane,
      |(TMFMove.placed Q n T p).toReal-(TMFMove.placed Q n T q).toReal|≤∑ i, dist (p i) (q i)*Real.log (T.1 i:ℝ))
    {J : Type} [Fintype J] (x y : J→Sect.Point) (T : Sect.Tensor J k) :
    qval Q J x T ≤ qval Q J y T + ((∑ j, dist (toPlane (x j)) (toPlane (y j))*Real.log (T.1 j:ℝ) : ℝ):EReal) := by
  by_cases hT : T.2=0
  · have hb : ¬ Sect.nonzero J T := by simp [Sect.nonzero,hT]
    have hh := (qfinite Q hz hf x T).1.mpr hb
    rw [hh]
    exact bot_le
  · have hb : Sect.nonzero J T := Function.ne_iff.mp hT
    have hx := qfinite Q hz hf x T
    have hy := qfinite Q hz hf y T
    have hx' := EReal.coe_toReal hx.2.ne (fun h=>(hx.1.mp h) hb)
    have hy' := EReal.coe_toReal hy.2.ne (fun h=>(hy.1.mp h) hb)
    have h := (le_abs_self _).trans (qval_motion Q A h0 h1 hm he hmove x y T hT)
    rw [←hx',←hy',←EReal.coe_add,EReal.coe_le_coe_iff]
    linarith

end JMLayout

namespace JMLayout
open Classical SpectralWidthBase
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem singleton_binary (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (B : Finset Plane) [Subsingleton ↥B] (hB : Nonempty ↥B)
    (hu : Q B (one ↥B)=0) (T : Sect.Tensor ↥B k) (hcoeff : ∀ a,T.2 a=0 ∨ T.2 a=1)
    (hT : T.2≠0) : Q B T=0 := by
  have hm' : TMFCoinc.monotoneMaps Q A := by
    intro C U d M hM
    have hh := hm C U d M hM
    have he : TMFCoinc.applyMaps C U d M = TMFMove.applyMaps C U d M := by
      rw [←TMFAdapters.apply_eq_coinc C U d M (inferInstance),TMFAdapters.apply_eq]
    rwa [he]
  apply le_antisymm
  · have hh := hm' B (TMFCoinc.unit ↥B) T.1 (TMFCoinc.columnMap T) (fun j b a=>by
      rcases hcoeff (TMFCoinc.tupleAt T j b) with h|h <;> unfold TMFCoinc.columnMap <;> rw [h] <;> assumption)
    rwa [TMFCoinc.column_exact hB,show TMFCoinc.unit (k:=k) ↥B = one ↥B from rfl,hu] at hh
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp hT
    have ha' : T.2 a=1 := (hcoeff a).resolve_left (by simpa using ha)
    have hh := hm' B T (fun _=>1) (TMFCoinc.pickMap T a) (fun j b c=>by unfold TMFCoinc.pickMap; split <;> assumption)
    rw [TMFCoinc.pick_exact,ha'] at hh
    have hU : TMFCoinc.scale (TMFCoinc.unit (k:=k) ↥B) 1 = one ↥B := by
      unfold TMFCoinc.scale TMFCoinc.unit SpectralWidthBase.one
      simp
    rwa [hU,hu] at hh

theorem qval_wire_same (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (hu : Q ∅ (one ↥(∅ : Finset Plane))=0) (he : TMFMove.extRule Q)
    (p : Sect.Point) (r : Nat) (hr : 0<r) :
    qval Q (Fin 2) (fun _=>p) (SIMBase.diagonal (k:=k) (Fin 2) r)=0 := by
  let x : Fin 2→Sect.Point := fun _=>p
  let B := supp x
  let T := SIMBase.diagonal (k:=k) (Fin 2) r
  let U := Sect.regroup (Fin 2) ↥B (loc x) T
  have hB : B.Nonempty := ⟨toPlane p,(loc x 0).property⟩
  letI : Subsingleton ↥B := ⟨fun a b=>Subtype.ext (by
    obtain ⟨i,hi,ha⟩ := Finset.mem_image.mp a.property
    obtain ⟨j,hj,hb⟩ := Finset.mem_image.mp b.property
    exact ha.symm.trans hb)⟩
  have hU : U.2≠0 := by
    apply (regroup_nonzero_iff (loc x) T).mpr
    intro hz
    let a₀ : ∀ i, Fin (T.1 i) := fun _=>⟨0,hr⟩
    have hh : T.2 a₀ = (0:k) := congrFun hz a₀
    have h1' : T.2 a₀ = (1:k) := by simp [T,SIMBase.diagonal,a₀]
    exact one_ne_zero (h1'.symm.trans hh)
  have hbcoeff (b : ∀ i,Fin (T.1 i)) : T.2 b=0 ∨ T.2 b=1 := by
    unfold T SIMBase.diagonal
    dsimp only
    split <;> simp
  have hcoeff : ∀ a,U.2 a=0 ∨ U.2 a=1 := fun a=>hbcoeff ((pack (loc x) T).symm a)
  change Q B U=0
  apply singleton_binary Q A h0 h1 hm B hB.to_subtype _ U hcoeff hU
  apply TMFCoinc.unit_value Q hu _
  intro C D h V
  rw [show TMFCoinc.extend C D h V = SIMBase.includeSubset Plane C D h V from TMFMove.literal_include C D h V]
  exact he C D h V

end JMLayout

set_option maxHeartbeats 2000000
noncomputable section
namespace JMLayout
open Classical SpectralWidthBase
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem qval_move_one (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1) (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q)
    (hz : ∀ B T,T.2=0→Q B T=⊥) (hf : TMFMove.finiteRule Q)
    (hmove : ∀ (n : Nat) (T : SpectralWidthBase.Tensor (k:=k) (Fin n)), T.2≠0 → ∀ p q : Fin n→Plane,
      |(TMFMove.placed Q n T p).toReal-(TMFMove.placed Q n T q).toReal|≤∑ i, dist (p i) (q i)*Real.log (T.1 i:ℝ))
    {J : Type} [Fintype J] (x y : J→Sect.Point) (T : Sect.Tensor J k) (i : J) (hxy : ∀ j,j≠i→x j=y j) :
    qval Q J x T ≤ qval Q J y T + ((dist (toPlane (x i)) (toPlane (y i))*Real.log (T.1 i:ℝ) : ℝ):EReal) := by
  have h := qval_move_le Q A h0 h1 hm he hz hf hmove x y T
  rw [Finset.sum_eq_single i] at h
  · exact h
  · intro j _ hj
    rw [hxy j hj,dist_self,zero_mul]
  · simp

abbrev Sites (A : Type) := Sum A (Sum Unit (Sum Unit Unit))
abbrev leftSite {A : Type} : Sites A := Sum.inr (Sum.inl ())
abbrev midSite {A : Type} : Sites A := Sum.inr (Sum.inr (Sum.inl ()))
abbrev rightSite {A : Type} : Sites A := Sum.inr (Sum.inr (Sum.inr ()))
def layout {A : Type} (u : A→Sect.Point) (a x b : Sect.Point) : Sites A→Sect.Point :=
  Sum.elim u (Sum.elim (fun _=>a) (Sum.elim (fun _=>x) (fun _=>b)))

def distP (a b : Sect.Point) : ℝ := dist (toPlane a) (toPlane b)

-- The premise hcut is exactly the numerical raw specialization of the checked plus_bound_all
-- (base at z, ordinary grade R wire a→x, cut degree Rplus wire x→z).
-- TMF raw movement supplies the extra right-site relocation to fixed b.
theorem plus_transport (Q : Values (k:=k)) {I : Type} [Fintype I]
    (V : Sect.Tensor (Sites I) k) (u : I→Sect.Point) (base : Sect.Point→EReal)
    (R Rp : Nat) (hR : V.1 rightSite=R)
    (hmotion : ∀ x y : Sites I→Sect.Point, ∀ i, (∀ j,j≠i→x j=y j) →
      qval Q _ x V ≤ qval Q _ y V + ((distP (x i) (y i)*Real.log (V.1 i:ℝ):ℝ):EReal))
    (hcut : ∀ a x z, qval Q _ (layout u a x z) V ≤ base z +
      ((distP a x*Real.log (R:ℝ):ℝ):EReal) + ((distP x z*Real.log (Rp:ℝ):ℝ):EReal))
    (a b x z : Sect.Point) : qval Q _ (layout u a x b) V ≤ base z +
      ((distP a x*Real.log (R:ℝ):ℝ):EReal) + ((distP x z*Real.log (Rp:ℝ):ℝ):EReal) +
      ((distP z b*Real.log (R:ℝ):ℝ):EReal) := by
  have h := hmotion (layout u a x b) (layout u a x z) rightSite (fun j hj=>by
    rcases j with j|(_|(_|_)) <;> first | rfl | exact (hj rfl).elim)
  change qval Q _ (layout u a x b) V ≤ qval Q _ (layout u a x z) V + ((distP b z*Real.log (V.1 rightSite:ℝ):ℝ):EReal) at h
  rw [hR,show distP b z=distP z b from dist_comm _ _] at h
  exact h.trans (add_le_add (hcut a x z) le_rfl)

-- Mirror: left source z, cut degree Rminus wire z→x, ordinary grade R wire x→b.
theorem minus_transport (Q : Values (k:=k)) {I : Type} [Fintype I]
    (V : Sect.Tensor (Sites I) k) (u : I→Sect.Point) (base : Sect.Point→EReal)
    (R Rm : Nat) (hR : V.1 leftSite=R)
    (hmotion : ∀ x y : Sites I→Sect.Point, ∀ i, (∀ j,j≠i→x j=y j) →
      qval Q _ x V ≤ qval Q _ y V + ((distP (x i) (y i)*Real.log (V.1 i:ℝ):ℝ):EReal))
    (hcut : ∀ z x b, qval Q _ (layout u z x b) V ≤ base z +
      ((distP z x*Real.log (Rm:ℝ):ℝ):EReal) + ((distP x b*Real.log (R:ℝ):ℝ):EReal))
    (a b x z : Sect.Point) : qval Q _ (layout u a x b) V ≤ base z +
      ((distP z x*Real.log (Rm:ℝ):ℝ):EReal) + ((distP x b*Real.log (R:ℝ):ℝ):EReal) +
      ((distP a z*Real.log (R:ℝ):ℝ):EReal) := by
  have h := hmotion (layout u a x b) (layout u z x b) leftSite (fun j hj=>by
    rcases j with j|(_|(_|_)) <;> first | rfl | exact (hj rfl).elim)
  change qval Q _ (layout u a x b) V ≤ qval Q _ (layout u z x b) V + ((distP a z*Real.log (V.1 leftSite:ℝ):ℝ):EReal) at h
  rw [hR] at h
  exact h.trans (add_le_add (hcut z x b) le_rfl)

theorem plus_corners (Q : Values (k:=k)) {I : Type} [Fintype I] (V : Sect.Tensor (Sites I) k)
    (u : I→Sect.Point) (base : Sect.Point→EReal) (R Rp : Nat) (a b : Sect.Point)
    (h : ∀ x z, qval Q _ (layout u a x b) V ≤ base z +
      ((distP a x*Real.log (R:ℝ):ℝ):EReal)+((distP x z*Real.log (Rp:ℝ):ℝ):EReal)+((distP z b*Real.log (R:ℝ):ℝ):EReal)) :
    (qval Q _ (layout u a a b) V ≤ base a + ((distP a b*Real.log (R:ℝ):ℝ):EReal)) ∧
    (qval Q _ (layout u a b b) V ≤ base b + ((distP a b*Real.log (R:ℝ):ℝ):EReal)) ∧
    (qval Q _ (layout u a a b) V ≤ base b + ((distP a b*Real.log (Rp:ℝ):ℝ):EReal)) := by
  have haa : distP a a=0 := dist_self _
  have hbb : distP b b=0 := dist_self _
  refine ⟨?_,?_,?_⟩
  · simpa [haa] using h a a
  · simpa [hbb] using h b b
  · simpa [haa,hbb] using h a b

theorem minus_corners (Q : Values (k:=k)) {I : Type} [Fintype I] (V : Sect.Tensor (Sites I) k)
    (u : I→Sect.Point) (base : Sect.Point→EReal) (R Rm : Nat) (a b : Sect.Point)
    (h : ∀ x z, qval Q _ (layout u a x b) V ≤ base z +
      ((distP z x*Real.log (Rm:ℝ):ℝ):EReal)+((distP x b*Real.log (R:ℝ):ℝ):EReal)+((distP a z*Real.log (R:ℝ):ℝ):EReal)) :
    (qval Q _ (layout u a a b) V ≤ base a + ((distP a b*Real.log (R:ℝ):ℝ):EReal)) ∧
    (qval Q _ (layout u a b b) V ≤ base b + ((distP a b*Real.log (R:ℝ):ℝ):EReal)) ∧
    (qval Q _ (layout u a b b) V ≤ base a + ((distP a b*Real.log (Rm:ℝ):ℝ):EReal)) := by
  have haa : distP a a=0 := dist_self _
  have hbb : distP b b=0 := dist_self _
  refine ⟨?_,?_,?_⟩
  · simpa [haa] using h a a
  · simpa [hbb] using h b b
  · simpa [haa,hbb] using h b a

end JMLayout

set_option maxHeartbeats 2000000
noncomputable section
namespace JMLayout
open Classical Sect
open scoped BigOperators
universe u
variable {K : Type u} [Field K] {I : Type} [Fintype I]
local instance (I : Type) : DecidableEq I := Classical.decEq I
def typed {I : Type} (A : I → Type) [∀ i, Fintype (A i)] (f : (∀ i,A i)→K) : Sect.Tensor I K :=
  ⟨fun i=>Fintype.card (A i),fun y=>f (fun i=>(Fintype.equivFin (A i)).symm (y i))⟩
def padBlock (f : Fin 2 → I) (hf : Function.Injective f) (r : ℕ)
    (A : I → Type) [∀ j, Nonempty (A j)]
    (e : ∀ i, A (f i) ≃ Fin r)
    (hother : ∀ j, (∀ i, f i ≠ j) → Subsingleton (A j)) (j : I) :
    A j ≃ Block f (SIMBase.diagonal (k:=K) (Fin 2) r) j := by
  classical
  let F := fun x : A j => fun i : {i : Fin 2 // f i=j} =>
    e i.val (cast (congrArg A i.property.symm) x)
  apply Equiv.ofBijective F
  constructor
  · intro x y h
    by_cases hex : ∃ i : Fin 2, f i=j
    · obtain ⟨i,hi⟩ := hex
      have hh := congrFun h ⟨i,hi⟩
      have h' := (e i).injective hh
      exact (Equiv.cast (congrArg A hi.symm)).injective h'
    · haveI := hother j (fun i h => hex ⟨i,h⟩)
      exact Subsingleton.elim _ _
  · intro z
    by_cases hex : ∃ i : Fin 2, f i=j
    · obtain ⟨i,hi⟩ := hex
      let x : A j := cast (congrArg A hi) ((e i).symm (z ⟨i,hi⟩))
      refine ⟨x,?_⟩
      funext i'
      have hEq : i' = ⟨i,hi⟩ := Subtype.ext (hf (i'.property.trans hi.symm))
      subst i'
      simp [F,x]
    · refine ⟨Classical.choice inferInstance,?_⟩
      funext i
      exact (hex ⟨i.val,i.property⟩).elim

theorem padded_relabel (Q : QType K) (hreg : QRegroup Q)
    (hcoord : ∀ (J : Type) [Fintype J] (x : J → Point) (T U : Sect.Tensor J K)
      (e : ∀ j, Fin (U.1 j) ≃ Fin (T.1 j)), (∀ y,U.2 y=T.2 (fun j=>e j (y j))) → Q J x U=Q J x T)
    (x : I → Point) (a b : I) (hab : a ≠ b) (r : ℕ) (hr : 0<r)
    (A : I → Type) [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (e : ∀ i : Fin 2, A (if i=0 then a else b) ≃ Fin r)
    (hother : ∀ j, (∀ i : Fin 2, (if i=0 then a else b) ≠ j) → Subsingleton (A j)) :
    Q I x (typed A (fun y => @ite K (e 0 (y a) = e 1 (y b)) (Classical.propDecidable _) 1 0)) =
      Q (Fin 2) (fun i=> if i=0 then x a else x b) (SIMBase.diagonal (k:=K) (Fin 2) r) := by
  classical
  let f : Fin 2 → I := fun i => if i=0 then a else b
  have hf : Function.Injective f := by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let T := SIMBase.diagonal (k:=K) (Fin 2) r
  let U := typed A (fun y => @ite K (e 0 (y a) = e 1 (y b)) (Classical.propDecidable _) 1 0)
  have hv : Q I x U = Q I x (regroup _ I f T) := by
    refine hcoord I x (regroup _ I f T) U
      (fun j => (Fintype.equivFin (A j)).symm.trans ((padBlock f hf r A e hother j).trans (blockEquiv f T j))) ?_
    intro y
    let z := fun j => (Fintype.equivFin (A j)).symm (y j)
    change (@ite K (e 0 (z a) = e 1 (z b)) (Classical.propDecidable _) 1 0) = _
    let bcoord (i : Fin 2) : Fin r := (blockEquiv f T (f i)).symm
      ((blockEquiv f T (f i)) (padBlock f hf r A e hother (f i) (z (f i)))) ⟨i,rfl⟩
    have hb (i : Fin 2) : bcoord i = e i (z (f i)) := by
      dsimp only [bcoord]
      rw [Equiv.symm_apply_apply]
      rfl
    change _ = @ite K (∀ i j, bcoord i = bcoord j) (Classical.propDecidable _) 1 0
    have heq : (e 0 (z a) = e 1 (z b)) ↔ ∀ i j, bcoord i=bcoord j := by
      rw [show e 0 (z a)=e 1 (z b) ↔ bcoord 0=bcoord 1 by rw [hb,hb]; rfl]
      constructor
      · intro hh i j
        fin_cases i <;> fin_cases j <;> simp_all
      · intro hh
        exact hh 0 1
    by_cases hh : e 0 (z a) = e 1 (z b)
    · exact (if_pos hh).trans (if_pos (heq.mp hh)).symm
    · exact (if_neg hh).trans (if_neg (fun h' => hh (heq.mpr h'))).symm
  exact hv.trans (hreg (Fin 2) I _ x f (fun i=>by unfold f; split <;> rfl) T)


theorem padded_wire_value (Q : Values (k:=K)) (A₀ : K→Prop) (h0 : A₀ 0) (h1 : A₀ 1)
    (hm : TMFMove.mono Q A₀) (hu : Q ∅ (SpectralWidthBase.one ↥(∅ : Finset Plane))=0) (he : TMFMove.extRule Q)
    (hcoord : ∀ (J : Type) [Fintype J] (x : J → Point) (T U : Sect.Tensor J K)
      (e : ∀ j, Fin (U.1 j) ≃ Fin (T.1 j)), (∀ y,U.2 y=T.2 (fun j=>e j (y j))) → qval Q J x U=qval Q J x T)
    (hWire : ∀ p q : Point, p≠q → ∀ r : Nat, 0<r →
      qval Q (Fin 2) (fun i=>if i=0 then p else q) (SIMBase.diagonal (k:=K) (Fin 2) r) =
        ((dist (toPlane p) (toPlane q)*Real.log (r:ℝ)):EReal))
    (x : I → Point) (a b : I) (hab : a ≠ b) (r : ℕ) (hr : 0<r)
    (B : I → Type) [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)]
    (e : ∀ i : Fin 2, B (if i=0 then a else b) ≃ Fin r)
    (hother : ∀ j, (∀ i : Fin 2, (if i=0 then a else b) ≠ j) → Subsingleton (B j)) :
    qval Q I x (typed B (fun y => @ite K (e 0 (y a) = e 1 (y b)) (Classical.propDecidable _) 1 0)) =
      ((dist (toPlane (x a)) (toPlane (x b))*Real.log (r:ℝ)):EReal) := by
  rw [padded_relabel (qval Q) (qreg Q A₀ h0 h1 hm he) hcoord x a b hab r hr B e hother]
  by_cases hx : x a=x b
  · have hh : (fun i : Fin 2=>if i=0 then x a else x b) = fun _=>x a := by funext i; split <;> simp [hx]
    rw [hh,qval_wire_same Q A₀ h0 h1 hm hu he _ r hr,hx,dist_self]
    norm_num
  · exact hWire _ _ hx r hr

theorem pairPoint_toPlane (p : Sect.Point) : TMFDiag.pairPoint (toPlane p) = p := by
  cases p
  rfl

theorem dist_toPlane (p q : Sect.Point) : dist (toPlane p) (toPlane q) = TMFDiag.distance p q := by
  rw [←TMFDiag.pair_distance,pairPoint_toPlane,pairPoint_toPlane]
end JMLayout


/- Source Lemma 4.9, paper.tex 1368–1412. The independently checked
TapConvexAsymptotic.optimizer handles both signs and the closed endpoints.
Author-cited OpenAI Price/Joint/Convex.lean (revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0) motivates the
universal convexity improvement using additional fixed ancilla legs; the
proof below is new and uses only the checked Mathlib-based local optimizer.
No OpenAI theorem is imported, copied, or assumed. -/
namespace JMScalar
open Filter TapConvexAsymptotic
open scoped Topology
noncomputable section

abbrev optimizer := TapConvexAsymptotic.optimizer
abbrev one_midpoint := TapWireCost.midpoint_amplified

def gap (p00 p01 p10 p11 : ℝ) := p01+p10-p00-p11
def tilt (p00 p01 p10 p11 : ℝ) := (p00-p10+p01-p11)/2
def four (θ p00 p01 p10 p11 : ℝ) :=
  (1/2-θ)*(p00+p11)+θ*(p01+p10)

theorem four_eq (θ p00 p01 p10 p11 : ℝ) :
    four θ p00 p01 p10 p11 = (p00+p11)/2 + θ*gap p00 p01 p10 p11 := by
  unfold four gap
  ring

theorem tilt_bound (r : ℕ) (d p00 p01 p10 p11 : ℝ)
    (h0 : |p00-p10| ≤ d*Real.log (r:ℝ))
    (h1 : |p01-p11| ≤ d*Real.log (r:ℝ)) :
    |tilt p00 p01 p10 p11| ≤ d*Real.log (r:ℝ) := by
  unfold tilt
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := abs_add_le (p00-p10) (p01-p11)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  calc
    |p00-p10+p01-p11| = |(p00-p10)+(p01-p11)| := by congr 1; ring
    _ ≤ |p00-p10|+|p01-p11| := h
    _ ≤ _ := by linarith

theorem four_mono (θ : ℝ) (hθ:0≤θ) (hθ':θ≤1/2)
    {a00 a01 a10 a11 b00 b01 b10 b11 : ℝ}
    (h00:a00≤b00) (h01:a01≤b01) (h10:a10≤b10) (h11:a11≤b11) :
    four θ a00 a01 a10 a11 ≤ four θ b00 b01 b10 b11 := by
  unfold four
  gcongr

theorem four_affine (θ n C p00 p01 p10 p11 : ℝ) :
    four θ (n*p00+C) (n*p01+C) (n*p10+C) (n*p11+C) =
      n*four θ p00 p01 p10 p11+C := by
  unfold four
  ring

theorem plus_corner (θ n C z p00 p01 p10 p11 : ℝ) :
    four θ (n*p00+C) (n*p11+C+z) (n*p10+C) (n*p11+C) =
      n*four (θ/2) p00 p01 p10 p11 + C +
        θ*(z-n*tilt p00 p01 p10 p11) := by
  unfold four tilt
  ring

theorem minus_corner (θ n C z p00 p01 p10 p11 : ℝ) :
    four θ (n*p00+C) (n*p01+C) (n*p00+C+z) (n*p11+C) =
      n*four (θ/2) p00 p01 p10 p11 + C +
        θ*(z+n*tilt p00 p01 p10 p11) := by
  unfold four tilt
  ring

-- The raw midpoint of either nonzero component is bounded by the
-- displayed weighted combination of its four actual corner values;
-- a zero component contributes bot, without requiring finite corner values.
theorem fold_real (v a b : ℝ) (U V : EReal)
    (hU : U≤(a:EReal)) (hV : V≤(b:EReal))
    (h : (v:EReal) ≤ max U V) : v ≤ max a b := by
  have hh : (v:EReal) ≤ max (a:EReal) (b:EReal) :=
    h.trans (max_le_max hU hV)
  rw [le_max_iff] at hh ⊢
  exact hh.imp EReal.coe_le_coe_iff.mp EReal.coe_le_coe_iff.mp

theorem component_bound (θ n C z p00 p01 p10 p11 : ℝ)
    (hθ:0≤θ) (hθ':θ≤1/2) (A:EReal)
    (h : A=⊥ ∨ ∃ a00 a01 a10 a11 : ℝ,
      A ≤ (four θ a00 a01 a10 a11 : EReal) ∧
      a00≤n*p00+C ∧ a01≤n*p11+C+z ∧ a10≤n*p10+C ∧ a11≤n*p11+C) :
    A ≤ (four θ (n*p00+C) (n*p11+C+z) (n*p10+C) (n*p11+C) : EReal) := by
  rcases h with h|⟨a00,a01,a10,a11,hA,h00,h01,h10,h11⟩
  · rw [h]
    exact bot_le
  · exact hA.trans (by exact_mod_cast four_mono θ hθ hθ' h00 h01 h10 h11)

theorem component_bound_minus (θ n C z p00 p01 p10 p11 : ℝ)
    (hθ:0≤θ) (hθ':θ≤1/2) (A:EReal)
    (h : A=⊥ ∨ ∃ a00 a01 a10 a11 : ℝ,
      A ≤ (four θ a00 a01 a10 a11 : EReal) ∧
      a00≤n*p00+C ∧ a01≤n*p01+C ∧ a10≤n*p00+C+z ∧ a11≤n*p11+C) :
    A ≤ (four θ (n*p00+C) (n*p01+C) (n*p00+C+z) (n*p11+C) : EReal) := by
  rcases h with h|⟨a00,a01,a10,a11,hA,h00,h01,h10,h11⟩
  · rw [h]
    exact bot_le
  · exact hA.trans (by exact_mod_cast four_mono θ hθ hθ' h00 h01 h10 h11)

theorem improve (r : ℕ) (hr:2≤r) (d W θ pmid p00 p01 p10 p11 : ℝ)
    (hd:0<d) (hθ:0≤θ) (hθ':θ≤1/2)
    (hLip0 : |p00-p10|≤d*Real.log (r:ℝ))
    (hLip1 : |p01-p11|≤d*Real.log (r:ℝ))
    (hold : pmid≤four θ p00 p01 p10 p11)
    (hBound : ∀ n l : ℕ, 0<n → 1≤l → l<r^n →
      let C := d*Real.log ((r^n).choose l:ℝ)
      let zplus := d*Real.log (((r^n).choose (l+1):ℝ)/((r^n).choose l:ℝ))
      let zminus := d*Real.log (((r^n).choose (l-1):ℝ)/((r^n).choose l:ℝ))
      (n:ℝ)*pmid+C ≤
        max (four θ ((n:ℝ)*p00+C) ((n:ℝ)*p11+C+zplus) ((n:ℝ)*p10+C) ((n:ℝ)*p11+C))
            (four θ ((n:ℝ)*p00+C) ((n:ℝ)*p01+C) ((n:ℝ)*p00+C+zminus) ((n:ℝ)*p11+C)) +
          W*Real.log 2) :
    pmid ≤ four (θ/2) p00 p01 p10 p11 := by
  by_cases hG : 0<gap p00 p01 p10 p11
  · let c := tilt p00 p01 p10 p11
    obtain ⟨l,hl,hp,hm⟩ := optimizer r hr d c hd (tilt_bound r d p00 p01 p10 p11 hLip0 hLip1)
    let target := four (θ/2) p00 p01 p10 p11
    let plus (n:ℕ) := d/(n:ℝ)*Real.log (plusRatio r l n)
    let minus (n:ℕ) := d/(n:ℝ)*Real.log (minusRatio r l n)
    let err (n:ℕ) := W*Real.log 2/(n:ℝ)
    have he : Tendsto err atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
      simpa [err,div_eq_mul_inv,Function.comp_def] using tendsto_const_nhds.mul h
    have hineq : ∀ᶠ n : ℕ in atTop, pmid ≤
        max (target+θ*(plus n-c)) (target+θ*(minus n+c))+err n := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      obtain ⟨hl1,hl2⟩ := hl n hn
      have hN : 0<(n:ℝ) := by exact_mod_cast hn
      have h := hBound n (l n) hn hl1 hl2
      dsimp only at h
      rw [plus_corner,minus_corner] at h
      rw [← max_add_add_right, le_max_iff] at h ⊢
      rcases h with h|h
      · left
        apply le_of_mul_le_mul_right ?_ hN
        dsimp [target,plus,c,err,plusRatio]
        field_simp
        nlinarith
      · right
        apply le_of_mul_le_mul_right ?_ hN
        dsimp [target,minus,c,err,minusRatio]
        field_simp
        nlinarith
    have hplus : Tendsto (fun n => target+θ*(plus n-c)) atTop (𝓝 target) := by
      change Tendsto plus atTop (𝓝 c) at hp
      simpa using (hp.sub_const c).const_mul θ |>.const_add target
    have hminus : Tendsto (fun n => target+θ*(minus n+c)) atTop (𝓝 target) := by
      change Tendsto minus atTop (𝓝 (-c)) at hm
      simpa using (hm.add_const c).const_mul θ |>.const_add target
    have H : Tendsto (fun n => max (target+θ*(plus n-c)) (target+θ*(minus n+c))+err n)
      atTop (𝓝 target) := by simpa using (hplus.max hminus).add he
    exact le_of_tendsto_of_tendsto tendsto_const_nhds H hineq
  · rw [four_eq] at hold ⊢
    exact hold.trans (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ (le_of_not_gt hG)])

def theta (j : ℕ) : ℝ := (1/2)^j/4

theorem theta_nonneg (j : ℕ) : 0≤theta j := by unfold theta; positivity
theorem theta_le (j : ℕ) : theta j≤1/4 := by
  unfold theta
  have h : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith
theorem theta_succ (j : ℕ) : theta (j+1)=theta j/2 := by simp [theta,pow_succ]; ring

theorem theta_limit : Tendsto theta atTop (𝓝 0) := by
  unfold theta
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).div_const 4

theorem scalar_limit (pmid p00 p01 p10 p11 : ℝ)
    (h : ∀ j, pmid≤four (theta j) p00 p01 p10 p11) :
    pmid ≤ (p00+p11)/2 := by
  have H : Tendsto (fun j => four (theta j) p00 p01 p10 p11) atTop (𝓝 ((p00+p11)/2)) := by
    simp_rw [four_eq]
    simpa using (theta_limit.mul_const (gap p00 p01 p10 p11)).const_add ((p00+p11)/2)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds H h

theorem finish_iteration {k : Type*} [Field k] (Q : JM.Values (k:=k)) (m : ℕ)
    (h0 : JM.FourBound Q m (1/4))
    (step : ∀ θ : ℝ, 0≤θ → θ≤1/4 → JM.FourBound Q m θ → JM.FourBound Q m (θ/2)) :
    JM.MidBound Q m := by
  have hall : ∀ j : ℕ, JM.FourBound Q m (theta j) := by
    intro j
    induction j with
    | zero =>
      rw [show theta 0 = 1/4 by norm_num [theta]]
      exact h0
    | succ j ih =>
      rw [theta_succ]
      exact step _ (theta_nonneg j) (theta_le j) ih
  intro n T hT p q hm
  by_cases hn : n=0
  · have hp : p=q := by funext i; exact Fin.elim0 (hn ▸ i)
    subst q
    have hmid : JM.mid p p=p := by funext i; unfold JM.mid; rw [← add_smul]; norm_num
    rw [hmid]
    linarith
  · let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
    apply scalar_limit _ (JM.eval Q T p) (JM.eval Q T (JM.splice i p q))
      (JM.eval Q T (JM.splice i q p)) (JM.eval Q T q)
    intro j
    rw [four_eq]
    exact hall j T hT p q i hm
end
end JMScalar

namespace JMFinish
open Classical SpectralWidthBase SIMBase JM TMFMove Filter
open scoped BigOperators Topology
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem ext_diag (Q : JM.Values (k:=k)) (hr : JM.Rules Q) :
    ∀ B C (h : B ⊆ C) T, Q C (TMFDiag.extend B C h T) = Q B T := by
  intro B C h T
  have hh := hr.2.2.2.1 B C h T
  rw [← TMFMove.literal_include] at hh
  change Q C (TMFDiag.extendWith (Classical.decEq _) B C h T) = Q B T at hh
  rw [TMFDiag.extendWith_eq] at hh
  exact hh

theorem wire_value (Q : JM.Values (k:=k)) (hr : JM.Rules Q) :
    ∀ x y : JM.Plane, ∀ r : ℕ, 0 < r →
      Q (SIMBase.pair _ x y) (SIMBase.diagonal (k:=k) ↥(SIMBase.pair _ x y) r) =
        ((dist x y * Real.log (r:ℝ)):EReal) := by
  have hdiag := TMFDiag.diag_value Q hr.1 hr.2.2.1 (ext_diag Q hr)
    (by intro B hB T U
        have hh := hr.2.2.2.2.2 B hB T U
        convert hh using 1 <;> unfold TMFDiag.directSum SpectralWidthBase.directSum <;> congr!)
  intro x y r h
  have hd := hdiag (SIMBase.pair _ x y) (by simp [SIMBase.pair]) r h
  have hW : TMFDiag.width (SIMBase.pair JM.Plane x y) = dist x y := by
    have hh := TMFDiag.width_pair x y
    unfold SIMBase.pair
    convert hh using 2 <;> congr!
  rw [hW] at hd
  simpa only [TMFDiag.diagonal,SIMBase.diagonal,EReal.coe_mul] using hd

theorem motion_eval (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (hm : TMFMove.mono Q allowed)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (p q : Fin n→JM.Plane) :
    |JM.eval Q T p-JM.eval Q T q| ≤ ∑ i, dist (p i) (q i)*Real.log (T.1 i:ℝ) :=
  TMFMove.motion Q allowed h0 h1 hm hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.1 (wire_value Q hr) n T hT p q

theorem continuous_eval (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (hm : TMFMove.mono Q allowed)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) :
    Continuous (JM.eval Q T) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _=>abs_nonneg _) (fun p=>motion_eval Q hr allowed h0 h1 hm T hT p q) ?_
  have h : Continuous fun p : Fin n → JM.Plane =>
      ∑ i, dist (p i) (q i)*Real.log (T.1 i:ℝ) := by fun_prop
  simpa using h.tendsto q

theorem placed_finite (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) (p : Fin n→JM.Plane) :
    TMFMove.placed Q n T p = ((JM.eval Q T p):EReal) := by
  obtain ⟨r,hr'⟩ := hr.2.2.1 _ _ (SIMGrouping.grouped_nonzero T hT p _ _)
  change TMFMove.placed Q n T p = (r:EReal) at hr'
  simp [JM.eval,hr',EReal.toReal_coe]

theorem placed_zero (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 = 0) (p : Fin n→JM.Plane) :
    TMFMove.placed Q n T p = ⊥ := by
  unfold TMFMove.placed
  apply hr.2.1
  funext a
  change T.2 _ = 0
  rw [hT]
  rfl

theorem coe_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (f : E→ℝ) (hc : Continuous f)
    (hm : ∀ x y, f ((1/2:ℝ) • x + (1/2:ℝ) • y) ≤ (f x+f y)/2) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ,?_⟩
  intro p hp q hq a b ha hb hab
  let g (t:ℝ) := f ((1-t) • p+t • q) - ((1-t)*f p+t*f q)
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hgmid (s t : ℝ) : g ((s+t)/2) ≤ (g s+g t)/2 := by
    have hx := hm ((1-s) • p+s • q) ((1-t) • p+t • q)
    rw [show (1/2:ℝ) • ((1-s) • p+s • q) + (1/2:ℝ) • ((1-t) • p+t • q) =
      (1-(s+t)/2) • p+((s+t)/2) • q by module] at hx
    unfold g
    linarith
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hg.continuousOn
  have hgt : g t ≤ 0 := by
    by_contra! hh
    by_cases hle : t ≤ 1/2
    · have h2 : 2*t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩
      have hm' := hgmid 0 (2*t)
      rw [hg0,show (0+2*t)/2=t by ring] at hm'
      have h2' : g (2*t) ≤ g t := hmax h2
      linarith
    · have h2 : 2*t-1 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
      have hm' := hgmid (2*t-1) 1
      rw [hg1,show (2*t-1+1)/2=t by ring] at hm'
      have h2' : g (2*t-1) ≤ g t := hmax h2
      linarith
  have hb' : b ∈ Set.Icc (0:ℝ) 1 := ⟨hb,by linarith⟩
  have hgb := (hmax hb').trans hgt
  have hab' : 1-b = a := by linarith
  unfold g at hgb
  rw [hab'] at hgb
  simpa [smul_eq_mul] using sub_nonpos.mp hgb

theorem convex_eval (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (hm : TMFMove.mono Q allowed)
    (hmid : ∀ m, JM.MidBound Q m)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0) :
    ConvexOn ℝ Set.univ (JM.eval Q T) := by
  apply coe_convex _ (continuous_eval Q hr allowed h0 h1 hm T hT)
  intro p q
  exact hmid (JM.moves p q) T hT p q le_rfl

theorem bounded_convex_constant (f : ℝ→ℝ) (hf : ConvexOn ℝ Set.univ f)
    (M : ℝ) (hM : ∀ t, f t ≤ M) : ∀ x y, f x = f y := by
  have hle (x y:ℝ) : f y ≤ f x := by
    by_contra! h
    obtain ⟨N,hN⟩ := exists_nat_gt (max 1 ((M-f x)/(f y-f x)))
    have hN1 : 1 < (N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hN2 : M-f x < (N:ℝ)*(f y-f x) := by
      have hh := (div_lt_iff₀ (sub_pos.mpr h)).mp (lt_of_le_of_lt (le_max_right _ _) hN)
      linarith
    have hn : 0 < (N:ℝ) := by linarith
    have hi : 0 ≤ (1:ℝ)-1/N := sub_nonneg.mpr (by
      apply (div_le_iff₀ hn).mpr
      linarith)
    have hj : 0 ≤ (1:ℝ)/N := by positivity
    have he := hf.2 (Set.mem_univ x) (Set.mem_univ (x+(N:ℝ)*(y-x))) hi hj (by ring)
    simp only [smul_eq_mul] at he
    have hz : (1-1/(N:ℝ))*x + (1/(N:ℝ))*(x+(N:ℝ)*(y-x)) = y := by
      field_simp
      ring
    rw [hz] at he
    have he' : f y ≤ (1-1/(N:ℝ))*f x + (1/(N:ℝ))*M := he.trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hM _) hj))
    have he'' := mul_le_mul_of_nonneg_left he' hn.le
    rw [show (N:ℝ)*((1-1/(N:ℝ))*f x+(1/(N:ℝ))*M)=((N:ℝ)-1)*f x+M by
      field_simp <;> ring] at he''
    linarith
  intro x y
  exact le_antisymm (hle y x) (hle x y)

theorem translation_eval (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (hm : TMFMove.mono Q allowed)
    (hmid : ∀ m, JM.MidBound Q m)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2 ≠ 0)
    (c : ℝ) (hconst : ∀ x : JM.Plane, JM.eval Q T (fun _ => x) = c)
    (p : Fin n→JM.Plane) (u : JM.Plane) :
    JM.eval Q T (fun i => p i+u) = JM.eval Q T p := by
  let g (t : ℝ) := JM.eval Q T (fun i => p i+t • u)
  have hg : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ,?_⟩
    intro s hs t ht a b ha hb hab
    have h := (convex_eval Q hr allowed h0 h1 hm hmid T hT).2
      (Set.mem_univ (fun i => p i+s • u : Fin n→JM.Plane))
      (Set.mem_univ (fun i => p i+t • u : Fin n→JM.Plane)) ha hb hab
    have he : a • (fun i => p i+s • u) + b • (fun i => p i+t • u) =
      (fun i => p i + (a*s+b*t) • u) := by
      funext i
      simp only [Pi.add_apply,Pi.smul_apply]
      rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul,hab,one_smul]
    rw [he] at h
    exact h
  let M := c + ∑ i : Fin n, dist (p i) 0 * Real.log (T.1 i:ℝ)
  have hM (t : ℝ) : g t ≤ M := by
    have h := motion_eval Q hr allowed h0 h1 hm T hT (fun i => p i+t • u) (fun _=> t • u)
    rw [hconst] at h
    have hd (i : Fin n) : dist (p i+t • u) (t • u) = dist (p i) 0 := by
      simpa only [zero_add] using dist_add_right (p i) 0 (t • u)
    change |g t-c| ≤ ∑ i, dist (p i+t • u) (t • u)*Real.log (T.1 i:ℝ) at h
    simp_rw [hd] at h
    have h' := (abs_le.mp h).2
    unfold g M
    linarith
  have hh := bounded_convex_constant g hg M hM 1 0
  simpa [g] using hh

end
end JMFinish
namespace JMFinish
open Classical SpectralWidthBase SIMBase JM TMFMove
open scoped BigOperators
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem coincidence_maps (Q : JM.Values (k:=k)) (allowed : k→Prop)
    (hm : TMFMove.mono Q allowed) : TMFCoinc.monotoneMaps Q allowed := by
  intro B T d M hM
  have h := hm B T d M hM
  rw [← TMFAdapters.apply_eq B T d M inferInstance,
    TMFAdapters.apply_eq_coinc] at h
  exact h

theorem coincidence_unit (Q : JM.Values (k:=k)) (hr : JM.Rules Q) :
    ∀ B, Q B (TMFCoinc.unit ↥B) = 0 := by
  apply TMFCoinc.unit_value Q hr.1
  intro B C h T
  have hh := hr.2.2.2.1 B C h T
  rw [← TMFMove.literal_include] at hh
  exact hh

theorem geometric_const (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (hm : TMFMove.mono Q (fun _=>True))
    (hs : ∀ (n : Nat) (T : Tensor (k:=k) (Fin n)) (p : Fin n→JM.Plane) (c : ℝ), 0<c →
      TMFMove.placed Q n T (fun i=>c • p i) = (c:EReal)*TMFMove.placed Q n T p)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2≠0) (x : JM.Plane) :
    JM.eval Q T (fun _=>x) = 0 := by
  have h := TMFCoinc.geometric_coincidence Q (coincidence_maps Q _ hm) (coincidence_unit Q hr)
    hr.2.2.1 hs n T hT x
  change TMFMove.placed Q n T (fun _=>x) = 0 at h
  simp [JM.eval,h]

theorem local_const (v : AbsoluteValue k ℝ) (lam : ℝ) (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (hm : TMFMove.mono Q (fun c=>v c≤1))
    (hs : ∀ (B : Finset JM.Plane) (T : Tensor (k:=k) ↥B) (c : k), c ≠ 0 →
      Q B (TMFCoinc.scale T c) = Q B T + ((lam*Real.log (v c)):EReal))
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2≠0) (x : JM.Plane) :
    JM.eval Q T (fun _=>x) = lam*Real.log (TMFCoinc.maxNorm T v:ℝ) := by
  have h := TMFCoinc.local_coincidence v lam Q (coincidence_maps Q _ hm) (coincidence_unit Q hr) hs n T hT x
  change TMFMove.placed Q n T (fun _=>x) = _ at h
  rw [JM.eval,h,← EReal.coe_mul,EReal.toReal_coe]

theorem local_allowed (v : AbsoluteValue k ℝ) : v 0≤1 ∧ v 1≤1 ∧ v (-1)≤1 := by simp

def jointMotion (Q : JM.Values (k:=k)) : Prop :=
  ∀ (n : Nat) (T : Tensor (k:=k) (Fin n)),
    (∀ (p q : Fin n→JM.Plane) (a b : ℝ), 0≤a → 0≤b → a+b=1 →
      TMFMove.placed Q n T (fun i=>a • p i+b • q i) ≤
        (a:EReal)*TMFMove.placed Q n T p+(b:EReal)*TMFMove.placed Q n T q) ∧
    (∀ (p : Fin n→JM.Plane) (u : JM.Plane),
      TMFMove.placed Q n T (fun i=>p i+u) = TMFMove.placed Q n T p)

theorem finish (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (allowed : k→Prop) (h0 : allowed 0) (h1 : allowed 1) (hm : TMFMove.mono Q allowed)
    (hmid : ∀ m, JM.MidBound Q m)
    (hc : ∀ (n : Nat) (T : Tensor (k:=k) (Fin n)), T.2≠0 →
      ∃ c : ℝ, ∀ x : JM.Plane, JM.eval Q T (fun _=>x)=c) :
    jointMotion Q := by
  intro n T
  by_cases hT : T.2=0
  · refine ⟨?_,?_⟩
    · intros
      rw [placed_zero Q hr T hT]
      exact bot_le
    · intros
      rw [placed_zero Q hr T hT,placed_zero Q hr T hT]
  · refine ⟨?_,?_⟩
    · intro p q a b ha hb hab
      rw [placed_finite Q hr T hT,placed_finite Q hr T hT,placed_finite Q hr T hT,
        ← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,EReal.coe_le_coe_iff]
      exact (convex_eval Q hr allowed h0 h1 hm hmid T hT).2
        (Set.mem_univ p) (Set.mem_univ q) ha hb hab
    · intro p u
      obtain ⟨c,hc⟩ := hc n T hT
      rw [placed_finite Q hr T hT,placed_finite Q hr T hT,
        translation_eval Q hr allowed h0 h1 hm hmid T hT c hc p u]

end
end JMFinish
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace JMBranch
open Classical Sect TapConvexWire TapJointConvexity
universe u
variable {K : Type u} [Field K]
variable {A : Type} [Fintype A]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem wireDistinct (Q : JMLayout.Values (k:=K)) (hp : QProps (JMLayout.qval Q))
    (p q : Point) (hpq : p ≠ q) (r : ℕ) (hr : 0<r) :
    JMLayout.qval Q (Fin 2) (fun i=>if i=0 then p else q) (SIMBase.diagonal (k:=K) (Fin 2) r) =
      ((dist (JMLayout.toPlane p) (JMLayout.toPlane q)*Real.log (r:ℝ)):EReal) := by
  rw [JMLayout.dist_toPlane]
  exact TapWireCost.wire_value_two (JMLayout.qval Q) hp p q hpq r hr

theorem left_wire_any (Q : JMLayout.Values (k:=K)) (allow : K→Prop) (h0 : allow 0) (h1 : allow 1)
    (hm : TMFMove.mono Q allow) (hu : Q ∅ (SpectralWidthBase.one ↥(∅ : Finset JMLayout.Plane))=0)
    (he : TMFMove.extRule Q) (hreg : QRegroup (JMLayout.qval Q))
    (ho : QOps (JMLayout.qval Q)) (hQ : QProps (JMLayout.qval Q))
    (x : Sites A → Point) (r l : ℕ) (hl : l ≤ r) :
    JMLayout.qval Q (Sites A) x (typed (WireLeft A r l) (fun y => delta (y leftSite) (y midSite))) =
      (↑(JMLayout.distP (x leftSite) (x midSite) * Real.log (r.choose l:ℝ)):EReal) := by
  classical
  let X := Grade r l
  let e0 : X ≃ Fin (r.choose l) := (Fintype.equivFin X).trans (finCongr (grade_card r l))
  letI : Nonempty X := Fintype.card_pos_iff.mp (by rw [grade_card]; exact Nat.choose_pos hl)
  letI (s : Sites A) : Nonempty (WireLeft A r l s) := by
    rcases s with j|(_|(_|_))
    · exact ⟨(0:Fin 1)⟩
    · exact inferInstanceAs (Nonempty X)
    · exact inferInstanceAs (Nonempty X)
    · exact ⟨()⟩
  let e (i : Fin 2) : WireLeft A r l (if i=0 then leftSite else midSite) ≃ Fin (r.choose l) := by
    exact (Equiv.cast (by by_cases h : i=0 <;> simp [h]; all_goals rfl)).trans e0
  have hother (j : Sites A) (hj : ∀ i : Fin 2, (if i=0 then leftSite else midSite) ≠ j) :
      Subsingleton (WireLeft A r l j) := by
    rcases j with j|(_|(_|_))
    · exact inferInstanceAs (Subsingleton (Fin 1))
    · exact (hj 0 rfl).elim
    · exact (hj 1 rfl).elim
    · exact inferInstanceAs (Subsingleton Unit)
  have hc : ∀ (J : Type) [Fintype J] (y : J→Point)
      (T U : Sect.Tensor J K) (e : ∀ j, Fin (U.1 j) ≃ Fin (T.1 j)),
      (∀ v,U.2 v=T.2 (fun j=>e j (v j))) → JMLayout.qval Q J y U=JMLayout.qval Q J y T :=
    fun J _ y T U e hh => SectRestriction.coordinate_equiv hreg ho y T U e hh
  have H := JMLayout.padded_wire_value Q allow h0 h1 hm hu he hc (wireDistinct Q hQ)
    x leftSite midSite (by intro h; cases h) (r.choose l) (Nat.choose_pos hl)
    (WireLeft A r l) e hother
  have he : (fun y : ∀ j, WireLeft A r l j => delta (K:=K) (y leftSite) (y midSite)) =
    (fun y => @ite K (e 0 (y leftSite)=e 1 (y midSite)) (Classical.propDecidable _) 1 0) := by
    funext y
    unfold delta
    simp only [e]
    change (@ite K (y leftSite=y midSite) (Classical.propDecidable _) 1 0) =
      @ite K (e0 (y leftSite)=e0 (y midSite)) (Classical.propDecidable _) 1 0
    by_cases hh : y leftSite = y midSite
    · exact (if_pos hh).trans (if_pos (congrArg e0 hh)).symm
    · exact (if_neg hh).trans (if_neg (fun hf => hh (e0.injective hf))).symm
  rw [he]
  exact H

theorem right_wire_any (Q : JMLayout.Values (k:=K)) (allow : K→Prop) (h0 : allow 0) (h1 : allow 1)
    (hm : TMFMove.mono Q allow) (hu : Q ∅ (SpectralWidthBase.one ↥(∅ : Finset JMLayout.Plane))=0)
    (he : TMFMove.extRule Q) (hreg : QRegroup (JMLayout.qval Q))
    (ho : QOps (JMLayout.qval Q)) (hQ : QProps (JMLayout.qval Q))
    (x : Sites A → Point) (r l : ℕ) (hl : l ≤ r) :
    JMLayout.qval Q (Sites A) x (typed (Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l)) (fun y => delta (y midSite) (y rightSite))) =
      (↑(JMLayout.distP (x midSite) (x rightSite) * Real.log (r.choose l:ℝ)):EReal) := by
  classical
  let X := Grade r l
  let e0 : X ≃ Fin (r.choose l) := (Fintype.equivFin X).trans (finCongr (grade_card r l))
  letI : Nonempty X := Fintype.card_pos_iff.mp (by rw [grade_card]; exact Nat.choose_pos hl)
  letI (s : Sites A) : Nonempty (Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l) s) := by
    rcases s with j|(_|(_|_))
    · exact ⟨(0:Fin 1)⟩
    · exact ⟨()⟩
    · exact inferInstanceAs (Nonempty X)
    · exact inferInstanceAs (Nonempty X)
  let e (i : Fin 2) : Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l) (if i=0 then midSite else rightSite) ≃ Fin (r.choose l) := by
    exact (Equiv.cast (by by_cases h : i=0 <;> simp [h]; all_goals rfl)).trans e0
  have hother (j : Sites A) (hj : ∀ i : Fin 2, (if i=0 then midSite else rightSite) ≠ j) :
      Subsingleton (Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l) j) := by
    rcases j with j|(_|(_|_))
    · exact inferInstanceAs (Subsingleton (Fin 1))
    · exact inferInstanceAs (Subsingleton Unit)
    · exact (hj 0 rfl).elim
    · exact (hj 1 rfl).elim
  have hc : ∀ (J : Type) [Fintype J] (y : J→Point)
      (T U : Sect.Tensor J K) (e : ∀ j, Fin (U.1 j) ≃ Fin (T.1 j)),
      (∀ v,U.2 v=T.2 (fun j=>e j (v j))) → JMLayout.qval Q J y U=JMLayout.qval Q J y T :=
    fun J _ y T U e hh => SectRestriction.coordinate_equiv hreg ho y T U e hh
  have H := JMLayout.padded_wire_value Q allow h0 h1 hm hu he hc (wireDistinct Q hQ)
    x midSite rightSite (by intro h; cases h) (r.choose l) (Nat.choose_pos hl)
    (Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l)) e hother
  have he : (fun y : ∀ j, Fam (fun _ : A => 1) Unit (Grade r l) (Grade r l) j => delta (K:=K) (y midSite) (y rightSite)) =
    (fun y => @ite K (e 0 (y midSite)=e 1 (y rightSite)) (Classical.propDecidable _) 1 0) := by
    funext y
    unfold delta
    simp only [e]
    change (@ite K (y midSite=y rightSite) (Classical.propDecidable _) 1 0) =
      @ite K (e0 (y midSite)=e0 (y rightSite)) (Classical.propDecidable _) 1 0
    by_cases hh : y midSite = y rightSite
    · exact (if_pos hh).trans (if_pos (congrArg e0 hh)).symm
    · exact (if_neg hh).trans (if_neg (fun hf => hh (e0.injective hf))).symm
  rw [he]
  exact H

/-- Exact source split tensors, with the same degree l at the two fixed ancillary sites. -/
def plusTensor (d : A → ℕ) {r : ℕ} (l : ℕ) (U : (∀ j, Fin (d j)) → Fin r → K) :
    Sect.Tensor (Sites A) K :=
  typed (Fam d (Grade r l) (Fin r) (Grade r l)) (plusTarget d U)

def minusTensor (d : A → ℕ) {r : ℕ} (l : ℕ) (U : (∀ j, Fin (d j)) → Fin r → K) :
    Sect.Tensor (Sites A) K :=
  typed (Fam d (Grade r (l+1)) (Fin r) (Grade r (l+1))) (TapMinusWire.minusTarget d U)

theorem plus_dim (d : A → ℕ) {r : ℕ} (l : ℕ) (U : (∀ j, Fin (d j)) → Fin r → K) :
    (plusTensor d l U).1 rightSite = r.choose l := grade_card r l

theorem minus_dim (d : A → ℕ) {r : ℕ} (l : ℕ) (U : (∀ j, Fin (d j)) → Fin r → K) :
    (minusTensor d l U).1 leftSite = r.choose (l+1) := by
  change Fintype.card (Grade r (l+1)) = _
  exact grade_card r (l+1)

theorem plus_raw (Q : JMLayout.Values (k:=K)) (allow : K→Prop) (h0 : allow 0) (h1 : allow 1)
    (hm : TMFMove.mono Q allow) (hu : Q ∅ (SpectralWidthBase.one ↥(∅ : Finset JMLayout.Plane))=0)
    (he : TMFMove.extRule Q) (hr : QRegroup (JMLayout.qval Q))
    (ho : QOps (JMLayout.qval Q)) (hp : QProps (JMLayout.qval Q))
    (d : A→ℕ) {r l : ℕ} (hl : l<r)
    (U : (∀ j, Fin (d j))→Fin r→K) (hn : ∃ a i,U a i≠0)
    (u : A→Point) (a x z : Point) :
    JMLayout.qval Q _ (JMLayout.layout u a x z) (plusTensor d l U) ≤
      TapMotionFinish.baseValue (JMLayout.qval Q) d r U u z +
      ((JMLayout.distP a x*Real.log (r.choose l:ℝ)):EReal) +
      ((JMLayout.distP x z*Real.log (r.choose (l+1):ℝ)):EReal) := by
  let y := JMLayout.layout u a x z
  have h := TapMinusWire.plus_bound_all (JMLayout.qval Q) hr ho hp d (l:=l) U y
  dsimp only at h
  rw [TapMotionFinish.right_base_value _ hr ho d r U hn y,
    left_wire_any Q allow h0 h1 hm hu he hr ho hp y r l (by omega),
    right_wire_any Q allow h0 h1 hm hu he hr ho hp y r (l+1) (by omega)] at h
  exact h

theorem minus_raw (Q : JMLayout.Values (k:=K)) (allow : K→Prop) (h0 : allow 0) (h1 : allow 1)
    (hm : TMFMove.mono Q allow) (hu : Q ∅ (SpectralWidthBase.one ↥(∅ : Finset JMLayout.Plane))=0)
    (he : TMFMove.extRule Q) (hr : QRegroup (JMLayout.qval Q))
    (ho : QOps (JMLayout.qval Q)) (hp : QProps (JMLayout.qval Q))
    (d : A→ℕ) {r l : ℕ} (hl : l<r)
    (U : (∀ j, Fin (d j))→Fin r→K) (hn : ∃ a i,U a i≠0)
    (u : A→Point) (z x b : Point) :
    JMLayout.qval Q _ (JMLayout.layout u z x b) (minusTensor d l U) ≤
      TapMotionFinish.baseValue (JMLayout.qval Q) d r U u z +
      ((JMLayout.distP z x*Real.log (r.choose l:ℝ)):EReal) +
      ((JMLayout.distP x b*Real.log (r.choose (l+1):ℝ)):EReal) := by
  let y := JMLayout.layout u z x b
  have h := TapMinusWire.minus_bound_all (JMLayout.qval Q) hr ho hp d (l:=l) U y
  dsimp only at h
  rw [TapMotionFinish.left_base_value _ hr ho d r U hn y,
    left_wire_any Q allow h0 h1 hm hu he hr ho hp y r l (by omega),
    right_wire_any Q allow h0 h1 hm hu he hr ho hp y r (l+1) (by omega)] at h
  exact h
end JMBranch

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace JMBranch
open Classical Sect TapConvexWire TapJointConvexity
universe u
variable {K : Type u} [Field K]
variable {A : Type} [Fintype A]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def OneMove (Q : JMLayout.Values (k:=K)) : Prop :=
  ∀ (J : Type) [Fintype J] (V : Sect.Tensor J K) (x y : J→Point) (i : J),
    (∀ j,j≠i→x j=y j) →
    JMLayout.qval Q J x V ≤ JMLayout.qval Q J y V +
      ((JMLayout.distP (x i) (y i)*Real.log (V.1 i:ℝ)):EReal)

theorem oneMove_of_rules (Q : JMLayout.Values (k:=K)) (allow : K→Prop)
    (h0 : allow 0) (h1 : allow 1) (hm : TMFMove.mono Q allow) (he : TMFMove.extRule Q)
    (hz : ∀ B T,T.2=0→Q B T=⊥) (hf : TMFMove.finiteRule Q)
    (hmove : ∀ (n : Nat) (T : SpectralWidthBase.Tensor (k:=K) (Fin n)), T.2≠0 →
      ∀ p q : Fin n→JMLayout.Plane,
      |(TMFMove.placed Q n T p).toReal-(TMFMove.placed Q n T q).toReal|≤
        ∑ i, dist (p i) (q i)*Real.log (T.1 i:ℝ)) : OneMove Q := by
  intro J _ V x y i hxy
  exact JMLayout.qval_move_one Q allow h0 h1 hm he hz hf hmove x y V i hxy

/- Actual cuts, with zero-length wires admitted by left_wire_any/right_wire_any.
   The ancillary sites are fixed, so the branch uses the same moving-leg count. -/
theorem plus_corners_actual (Q : JMLayout.Values (k:=K)) (allow : K→Prop) (h0 : allow 0) (h1 : allow 1)
    (hm : TMFMove.mono Q allow) (hu : Q ∅ (SpectralWidthBase.one ↥(∅ : Finset JMLayout.Plane))=0)
    (he : TMFMove.extRule Q) (hr : QRegroup (JMLayout.qval Q))
    (ho : QOps (JMLayout.qval Q)) (hp : QProps (JMLayout.qval Q))
    (hmove : OneMove Q)
    (d : A→ℕ) {r l : ℕ} (hl : l<r)
    (U : (∀ j, Fin (d j))→Fin r→K) (hn : ∃ a i,U a i≠0)
    (u : A→Point) (a b : Point) :
    (JMLayout.qval Q _ (JMLayout.layout u a a b) (plusTensor d l U) ≤
      TapMotionFinish.baseValue (JMLayout.qval Q) d r U u a +
      ((JMLayout.distP a b*Real.log (r.choose l:ℝ)):EReal)) ∧
    (JMLayout.qval Q _ (JMLayout.layout u a b b) (plusTensor d l U) ≤
      TapMotionFinish.baseValue (JMLayout.qval Q) d r U u b +
      ((JMLayout.distP a b*Real.log (r.choose l:ℝ)):EReal)) ∧
    (JMLayout.qval Q _ (JMLayout.layout u a a b) (plusTensor d l U) ≤
      TapMotionFinish.baseValue (JMLayout.qval Q) d r U u b +
      ((JMLayout.distP a b*Real.log (r.choose (l+1):ℝ)):EReal)) := by
  apply JMLayout.plus_corners Q (plusTensor d l U) u
    (TapMotionFinish.baseValue (JMLayout.qval Q) d r U u) (r.choose l) (r.choose (l+1)) a b
  intro x z
  exact JMLayout.plus_transport Q (plusTensor d l U) u
    (TapMotionFinish.baseValue (JMLayout.qval Q) d r U u) (r.choose l) (r.choose (l+1))
    (plus_dim d l U) (hmove _ (plusTensor d l U))
    (plus_raw Q allow h0 h1 hm hu he hr ho hp d hl U hn u) a b x z

theorem minus_corners_actual (Q : JMLayout.Values (k:=K)) (allow : K→Prop) (h0 : allow 0) (h1 : allow 1)
    (hm : TMFMove.mono Q allow) (hu : Q ∅ (SpectralWidthBase.one ↥(∅ : Finset JMLayout.Plane))=0)
    (he : TMFMove.extRule Q) (hr : QRegroup (JMLayout.qval Q))
    (ho : QOps (JMLayout.qval Q)) (hp : QProps (JMLayout.qval Q))
    (hmove : OneMove Q)
    (d : A→ℕ) {r l : ℕ} (hl : l<r)
    (U : (∀ j, Fin (d j))→Fin r→K) (hn : ∃ a i,U a i≠0)
    (u : A→Point) (a b : Point) :
    (JMLayout.qval Q _ (JMLayout.layout u a a b) (minusTensor d l U) ≤
      TapMotionFinish.baseValue (JMLayout.qval Q) d r U u a +
      ((JMLayout.distP a b*Real.log (r.choose (l+1):ℝ)):EReal)) ∧
    (JMLayout.qval Q _ (JMLayout.layout u a b b) (minusTensor d l U) ≤
      TapMotionFinish.baseValue (JMLayout.qval Q) d r U u b +
      ((JMLayout.distP a b*Real.log (r.choose (l+1):ℝ)):EReal)) ∧
    (JMLayout.qval Q _ (JMLayout.layout u a b b) (minusTensor d l U) ≤
      TapMotionFinish.baseValue (JMLayout.qval Q) d r U u a +
      ((JMLayout.distP a b*Real.log (r.choose l:ℝ)):EReal)) := by
  apply JMLayout.minus_corners Q (minusTensor d l U) u
    (TapMotionFinish.baseValue (JMLayout.qval Q) d r U u) (r.choose (l+1)) (r.choose l) a b
  intro x z
  exact JMLayout.minus_transport Q (minusTensor d l U) u
    (TapMotionFinish.baseValue (JMLayout.qval Q) d r U u) (r.choose (l+1)) (r.choose l)
    (minus_dim d l U) (hmove _ (minusTensor d l U))
    (minus_raw Q allow h0 h1 hm hu he hr ho hp d hl U hn u) a b x z

end JMBranch


noncomputable section
namespace JMLift
open Classical JMLayout
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I
abbrev realVal (Q : Values (k:=k)) {I : Type} [Fintype I] (p : I → Sect.Point) (T : Sect.Tensor I k) :=
  (qval Q I p T).toReal
def midP (a b : Sect.Point) : Sect.Point := ((a.1+b.1)/2,(a.2+b.2)/2)
def mid {I : Type} (p q : I → Sect.Point) : I → Sect.Point := fun j => midP (p j) (q j)
def splice {I : Type} (i : I) (p q : I → Sect.Point) : I → Sect.Point := fun j => if j=i then p j else q j
def moves {I : Type} [Fintype I] (p q : I → Sect.Point) := (Finset.univ.filter (fun j => p j ≠ q j)).card

theorem plane_mid (a b : Sect.Point) : toPlane (midP a b) = (1/2:ℝ) • toPlane a + (1/2:ℝ) • toPlane b := by
  ext i
  fin_cases i <;> change _ = _ <;> simp [midP,toPlane] <;> ring

theorem moves_equiv {I : Type} [Fintype I] (e : I ≃ Fin (Fintype.card I)) (p q : I → Sect.Point) :
    JM.moves (toPlane ∘ p ∘ e.symm) (toPlane ∘ q ∘ e.symm) = moves p q := by
  unfold JM.moves moves
  symm
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simp [Function.comp_apply, toPlane_inj.ne_iff, hi]
  · intro i hi j hj h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    exact fun h => hj (congrArg toPlane h)

theorem raw_equiv (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q) {I : Type} [Fintype I]
    (e : I ≃ Fin (Fintype.card I)) (T : Sect.Tensor I k) (p : I → Sect.Point) :
    qval Q I p T = TMFMove.placed Q _ (Sect.regroup I _ e T) (toPlane ∘ p ∘ e.symm) := by
  rw [←qval_fin Q A h0 h1 hm he]
  exact (qreg Q A h0 h1 hm he I _ p (p ∘ e.symm) e (fun j => by simp) T).symm

theorem nonzero_equiv {I : Type} [Fintype I] (e : I ≃ Fin (Fintype.card I))
    (T : Sect.Tensor I k) (hT : Sect.nonzero I T) :
    (Sect.regroup I _ e T).2 ≠ 0 := by
  obtain ⟨x,hx⟩ := hT
  intro hz
  exact hx (by rw [←regroup_eval e T x,hz]; rfl)

theorem four_bound (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q) (m : Nat) (θ : ℝ)
    (hfour : JM.FourBound Q m θ) {I : Type} [Fintype I]
    (T : Sect.Tensor I k) (hT : Sect.nonzero I T) (p q : I → Sect.Point)
    (i : I) (hc : moves p q ≤ m) :
    realVal Q (mid p q) T ≤ (realVal Q p T + realVal Q q T)/2 +
      θ * (realVal Q (splice i p q) T + realVal Q (splice i q p) T - realVal Q p T - realVal Q q T) := by
  let e := Fintype.equivFin I
  have hh := hfour (Sect.regroup I _ e T) (nonzero_equiv e T hT) (toPlane ∘ p ∘ e.symm)
    (toPlane ∘ q ∘ e.symm) (e i) (by rw [moves_equiv e]; exact hc)
  have hmid : JM.mid (toPlane ∘ p ∘ e.symm) (toPlane ∘ q ∘ e.symm) =
      toPlane ∘ mid p q ∘ e.symm := by funext j; exact (plane_mid _ _).symm
  have hsp (p q : I→Sect.Point) : JM.splice (e i) (toPlane ∘ p ∘ e.symm) (toPlane ∘ q ∘ e.symm) =
      toPlane ∘ splice i p q ∘ e.symm := by
    funext j
    unfold JM.splice splice
    by_cases hj : j = e i
    · subst j; simp
    · have hn : e.symm j ≠ i := fun h => hj (by rw [←h,Equiv.apply_symm_apply])
      simp [hj,hn]
  rw [hmid,hsp p q,hsp q p] at hh
  unfold JM.eval at hh
  simp only [←raw_equiv Q A h0 h1 hm he e T] at hh
  exact hh

theorem active_four_bound (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q) (m : Nat) (θ : ℝ)
    (hfour : ∀ {n : Nat} (T : SpectralWidthBase.Tensor (k:=k) (Fin n)), T.2 ≠ 0 → ∀ p q (i : Fin n), p i ≠ q i → JM.moves p q ≤ m →
    JM.eval Q T (JM.mid p q) ≤ (JM.eval Q T p + JM.eval Q T q)/2 + θ *
      (JM.eval Q T (JM.splice i p q) + JM.eval Q T (JM.splice i q p) - JM.eval Q T p - JM.eval Q T q)) {I : Type} [Fintype I]
    (T : Sect.Tensor I k) (hT : Sect.nonzero I T) (p q : I → Sect.Point)
    (i : I) (hi : p i ≠ q i) (hc : moves p q ≤ m) :
    realVal Q (mid p q) T ≤ (realVal Q p T + realVal Q q T)/2 +
      θ * (realVal Q (splice i p q) T + realVal Q (splice i q p) T - realVal Q p T - realVal Q q T) := by
  let e := Fintype.equivFin I
  have hh := hfour (Sect.regroup I _ e T) (nonzero_equiv e T hT) (toPlane ∘ p ∘ e.symm)
    (toPlane ∘ q ∘ e.symm) (e i) (by simpa [Function.comp_apply, toPlane_inj.ne_iff] using hi) (by rw [moves_equiv e]; exact hc)
  have hmid : JM.mid (toPlane ∘ p ∘ e.symm) (toPlane ∘ q ∘ e.symm) =
      toPlane ∘ mid p q ∘ e.symm := by funext j; exact (plane_mid _ _).symm
  have hsp (p q : I→Sect.Point) : JM.splice (e i) (toPlane ∘ p ∘ e.symm) (toPlane ∘ q ∘ e.symm) =
      toPlane ∘ splice i p q ∘ e.symm := by
    funext j
    unfold JM.splice splice
    by_cases hj : j = e i
    · subst j; simp
    · have hn : e.symm j ≠ i := fun h => hj (by rw [←h,Equiv.apply_symm_apply])
      simp [hj,hn]
  rw [hmid,hsp p q,hsp q p] at hh
  unfold JM.eval at hh
  simp only [←raw_equiv Q A h0 h1 hm he e T] at hh
  exact hh

theorem mid_bound (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q) (m : Nat)
    (hmid : JM.MidBound Q m) {I : Type} [Fintype I]
    (T : Sect.Tensor I k) (hT : Sect.nonzero I T) (p q : I → Sect.Point)
    (hc : moves p q ≤ m) :
    realVal Q (mid p q) T ≤ (realVal Q p T + realVal Q q T)/2 := by
  let e := Fintype.equivFin I
  have hh := hmid (Sect.regroup I _ e T) (nonzero_equiv e T hT) (toPlane ∘ p ∘ e.symm)
    (toPlane ∘ q ∘ e.symm) (by rw [moves_equiv e]; exact hc)
  have hhmid : JM.mid (toPlane ∘ p ∘ e.symm) (toPlane ∘ q ∘ e.symm) =
      toPlane ∘ mid p q ∘ e.symm := by funext j; exact (plane_mid _ _).symm
  rw [hhmid] at hh
  unfold JM.eval at hh
  simp only [←raw_equiv Q A h0 h1 hm he e T] at hh
  exact hh
end JMLift
end
noncomputable section
namespace JMLift
open Classical JMLayout Sect
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I

theorem layout_mid {I : Type} (u v : I → Point) (a b : Point) :
    mid (layout u a a b) (layout v a b b) = layout (mid u v) a (midP a b) b := by
  funext j
  rcases j with j|(_|(_|_)) <;> simp [mid,midP,layout] <;> ring

theorem layout_splice {I : Type} (u v : I → Point) (a b : Point) :
    splice midSite (layout u a a b) (layout v a b b) = layout v a a b ∧
    splice midSite (layout v a b b) (layout u a a b) = layout u a b b := by
  constructor <;> funext j <;> rcases j with j|(_|(_|_)) <;> simp [splice,midSite,layout]

def Rest {n : Nat} (i : Fin n) := {j : Fin n // j ≠ i}
instance {n : Nat} (i : Fin n) : Fintype (Rest i) := Subtype.fintype _
def sliceMap {n : Nat} (i : Fin n) : Rest i ⊕ Unit → Fin n := Sum.elim Subtype.val (fun _ => i)
theorem sliceMap_bij {n : Nat} (i : Fin n) : Function.Bijective (sliceMap i) := by
  constructor
  · intro j l h
    rcases j with j|_ <;> rcases l with l|_
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (j.property h).elim
    · exact (l.property h.symm).elim
    · rfl
  · intro j
    by_cases hj : j=i
    · exact ⟨Sum.inr (),hj.symm⟩
    · exact ⟨Sum.inl ⟨j,hj⟩,rfl⟩

def sliceEquiv {n : Nat} (i : Fin n) : Rest i ⊕ Unit ≃ Fin n :=
  Equiv.ofBijective (sliceMap i) (sliceMap_bij i)

def sliceCoeff {n : Nat} (T : Sect.Tensor (Fin n) k) (i : Fin n)
    (a : ∀ j : Rest i, Fin (T.1 j.val)) (b : Fin (T.1 i)) : k :=
  T.2 (fun j => if h : j=i then Fin.cast (congrArg T.1 h.symm) b else a ⟨j,h⟩)

theorem slice_nonzero {n : Nat} (T : Sect.Tensor (Fin n) k) (i : Fin n)
    (hT : T.2 ≠ 0) : ∃ a b, sliceCoeff T i a b ≠ 0 := by
  by_contra! h
  apply hT
  funext x
  have hx := h (fun j=>x j.val) (x i)
  have he : (fun j => if hh : j=i then Fin.cast (congrArg T.1 hh.symm) (x i) else (fun j : Rest i=>x j.val) ⟨j,hh⟩) = x := by
    funext j
    by_cases hj : j=i
    · subst j
      simp
    · simp [hj]
  unfold sliceCoeff at hx
  rw [he] at hx
  exact hx

theorem slice_value (Q : Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q) (ho : Sect.QOps (qval Q))
    {n : Nat} (T : Sect.Tensor (Fin n) k) (i : Fin n) (hT : T.2 ≠ 0) (p : Fin n → Point) :
    TapMotionFinish.baseValue (qval Q) (fun j : Rest i=>T.1 j.val) (T.1 i) (sliceCoeff T i)
      (fun j=>p j.val) (p i) = TMFMove.placed Q n T (toPlane ∘ p) := by
  obtain ⟨x,hx⟩ : ∃ x,T.2 x ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  letI (j : Fin n) : Nonempty (Fin (T.1 j)) := ⟨x j⟩
  let B := TapMotionFinish.BaseFam (fun j : Rest i=>T.1 j.val) (T.1 i)
  let f : (∀ j, B j) → k := fun y=>sliceCoeff T i (fun j=>y (Sum.inl j)) (y (Sum.inr ()))
  let e (j : Rest i ⊕ Unit) : Fin (T.1 (sliceMap i j)) ≃ B j := by
    rcases j with j|_ <;> exact Equiv.refl _
  have hh := TapMotionFinish.typed_pad_general (qval Q) (qreg Q A h0 h1 hm he) ho
    (Sum.elim (fun j : Rest i=>p j.val) (fun _ : Unit=>p i)) p (sliceMap i)
    (sliceMap_bij i).1 (fun j=>by rcases j with j|_ <;> rfl)
    B (fun j=>Fin (T.1 j)) e
    (fun j hj=>((hj ((sliceMap_bij i).2 j).choose ((sliceMap_bij i).2 j).choose_spec).elim))
    f T.2 (by
      intro z
      unfold f sliceCoeff
      apply congrArg T.2
      funext j
      by_cases hj : j=i
      · subst j
        simp [e,sliceMap] <;> rfl
      · simp [hj,e,sliceMap] <;> rfl)
  have hcoord := SectRestriction.coordinate_equiv (qreg Q A h0 h1 hm he) ho p T
    (TapConvexWire.typed (fun j=>Fin (T.1 j)) T.2)
    (fun j=>(Fintype.equivFin (Fin (T.1 j))).symm) (fun _=>rfl)
  rw [hcoord] at hh
  rw [←qval_fin Q A h0 h1 hm he]
  exact hh.symm
end JMLift
end
noncomputable section
namespace JMLift
open Classical JMLayout
local instance (I : Type) : DecidableEq I := Classical.decEq I
theorem layout_count {n : Nat} (i : Fin n) (p q : Fin n → Sect.Point) :
    moves (layout (fun j : Rest i=>p j.val) (p i) (p i) (q i))
      (layout (fun j : Rest i=>q j.val) (p i) (q i) (q i)) ≤ moves p q := by
  unfold moves
  let f : Sites (Rest i) → Fin n := Sum.elim Subtype.val (fun _=>i)
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    rcases j with j|(_|(_|_)) <;> simp [layout] at hj <;> exact hj
  · intro j hj l hl h
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hj hl
    rcases j with j|(_|(_|_)) <;> rcases l with l|(_|(_|_)) <;>
      simp [layout] at hj hl
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (j.property h).elim
    · exact (l.property h.symm).elim
    · rfl
end JMLift
end

noncomputable section
open scoped BigOperators
open Sect TapConvexWire TapWireCost TapMinusWire TapMidpointFold TapMotionFinish TapJointConvexity
namespace JointMotionC
universe u
variable {K : Type u} [Field K]
local instance (I : Type) : DecidableEq I := Classical.decEq I

def pMid {A : Type} : Sum A Unit → Sites A := Sum.elim Sum.inl (fun _ => midSite)

theorem pMid_inj {A : Type} : Function.Injective (pMid (A:=A)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [pMid]

theorem lhs_base {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q)
    (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : Sites A → Sect.Point) :
    lhsVal Q d U x = baseValue Q d r U (fun j => x (Sum.inl j)) (x leftSite) :=
  left_base_value Q hr ho d r U hU x

theorem rhs_base {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q)
    (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : Sites A → Sect.Point) :
    rhsVal Q d U x = baseValue Q d r U (fun j => x (Sum.inl j)) (x rightSite) :=
  right_base_value Q hr ho d r U hU x

theorem mid_base {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q) (ho : QOps Q)
    (d : A → Nat) (r : Nat) (U : (∀ j, Fin (d j)) → Fin r → K)
    (hU : ∃ a i, U a i ≠ 0) (x : Sites A → Sect.Point) :
    midVal Q d U x = baseValue Q d r U (fun j => x (Sum.inl j)) (x midSite) := by
  classical
  obtain ⟨a,i,hi⟩ := hU
  letI (j : Sites A) : Nonempty (MidBase d r j) := by
    rcases j with j|(_|(_|_))
    · exact ⟨a j⟩
    · exact ⟨()⟩
    · exact ⟨i⟩
    · exact ⟨()⟩
  let e (j : Sum A Unit) : MidBase d r (pMid j) ≃ TapMotionFinish.BaseFam d r j := by
    cases j <;> exact Equiv.refl _
  have hother (j : Sites A) (hj : ∀ i, pMid i ≠ j) : Subsingleton (MidBase d r j) := by
    rcases j with j|(_|(_|_))
    · exact (hj (Sum.inl j) rfl).elim
    · exact inferInstanceAs (Subsingleton Unit)
    · exact (hj (Sum.inr ()) rfl).elim
    · exact inferInstanceAs (Subsingleton Unit)
  unfold midVal baseValue
  apply typed_pad_general Q hr ho _ _ pMid pMid_inj _ (TapMotionFinish.BaseFam d r) (MidBase d r) e hother
  · intro z; rfl
  · intro j; cases j <;> rfl

def layout {A : Type} (x : A → Sect.Point) (a m b : Sect.Point) : Sites A → Sect.Point :=
  Sum.elim x (Sum.elim (fun _ => a) (Sum.elim (fun _ => m) (fun _ => b)))

theorem base_amplify {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q)
    (ho : QOps Q) (hp : QProps Q) (d : A → Nat) (r n : Nat)
    (U : (∀ j, Fin (d j)) → Fin r → K) (hU : ∃ a i, U a i ≠ 0)
    (x : A → Sect.Point) (z : Sect.Point) (p : ℝ)
    (hv : baseValue Q d r U x z = (p:EReal)) :
    baseValue Q (fun j => d j ^ n) (r^n) (amplify d r n U) x z = (((n:ℝ)*p):EReal) := by
  let y := layout x z z z
  have h := lhs_amplify Q hr ho hp d r n U y
  rw [lhs_base Q hr ho _ _ _ (amplify_nonzero d r n U hU) y,
    lhs_base Q hr ho d r U hU y] at h
  change baseValue Q (fun j => d j ^ n) (r^n) (amplify d r n U) x z =
    n • baseValue Q d r U x z at h
  rw [hv, ← EReal.coe_nsmul, nsmul_eq_mul] at h
  exact h

def actualSites {A : Type} [Fintype A] (x : Sites A → Sect.Point) : Finset Sect.Point :=
  Finset.univ.image x

theorem fold_actual {A : Type} [Fintype A] (Q : QType K) (hr : QRegroup Q)
    (ho : QOps Q) (hp : QProps Q) (d : A → Nat) (r n l : Nat)
    (hl : l < r^n) (U : (∀ j, Fin (d j)) → Fin r → K) (hU : ∃ a i, U a i≠0)
    (x : Sites A → Sect.Point) (hab : x leftSite ≠ x rightSite)
    (pmid : ℝ) (hm : baseValue Q d r U (fun j=>x (Sum.inl j)) (x midSite) = (pmid:EReal)) :
    let R := r^n
    let D := fun j => d j^n
    let V := amplify d r n U
    let B := actualSites x
    let C := distance (x leftSite) (x rightSite) * Real.log (R.choose (l+1):ℝ)
    (((n:ℝ)*pmid):EReal) + (C:EReal) ≤
      max (Q (Sites A) x (typed (FullTarget D R (l+1)) (plusTarget (r:=R) (l:=l+1) D V)))
          (Q (Sites A) x (typed (FullTarget D R (l+1)) (minusTarget (r:=R) (l:=l) D V))) +
        ((Sect.width ↥B (fun i => i.val)*Real.log 2:ℝ):EReal) := by
  classical
  dsimp only
  let R := r^n
  let D := fun j => d j^n
  let V := amplify d r n U
  let B := actualSites x
  let z : ↥B → Sect.Point := Subtype.val
  let i : Sites A → ↥B := fun j => ⟨x j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  haveI : Nonempty ↥B := ⟨i leftSite⟩
  let F := FullTarget D R (l+1)
  let t (y : ∀ j,F j) : K := V (fun j=>y (Sum.inl j)) (y midSite) * delta (y leftSite) (y rightSite)
  let f := plusTarget (r:=R) (l:=l+1) D V
  let g := minusTarget (r:=R) (l:=l) D V
  have hs (y : ∀ j,F j) : t y = f y + g y := target_split D V y
  obtain ⟨a,b,h⟩ := amplify_nonzero d r n U hU
  letI : Nonempty (Grade R (l+1)) := Fintype.card_pos_iff.mp (by rw [grade_card]; exact Nat.choose_pos (by omega))
  let w := Classical.choice (inferInstance : Nonempty (Grade R (l+1)))
  have hn : ∃ y,t y≠0 := by
    refine ⟨tuple D _ _ _ a w b w,?_⟩
    change V a b * delta w w ≠ 0
    rw [show delta (K:=K) w w = 1 from if_pos rfl,mul_one]
    exact h
  have hf := typed_split_fold Q hr ho hp x z Subtype.val_injective i (fun _=>rfl) F f g t hs hn
  have ht := full_value Q hr ho hp D (r:=R) (l:=l+1) V x
  rw [full_wire_cost Q hr ho hp x R (l+1) (by omega) hab] at ht
  change Q (Sites A) x (typed F t) = midVal Q D V x + _ at ht
  rw [ht,mid_base Q hr ho D R V (amplify_nonzero d r n U hU) x,
    base_amplify Q hr ho hp d r n U hU _ _ pmid hm] at hf
  exact hf

end JointMotionC
end
end
end
end
end
end
end

namespace JMInit
open Classical JM SpectralWidthBase
open scoped BigOperators
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem moves_eq_zero {n : Nat} {p q : Fin n→Plane} (h : moves p q=0) : p=q := by
  funext i
  by_contra hi
  have hm : i∈Finset.univ.filter (fun i=>p i ≠ q i) := by simp [hi]
  have hc := Finset.card_pos.mpr ⟨i,hm⟩
  unfold moves at h
  omega

theorem mid_same {n : Nat} (p : Fin n→Plane) : mid p p=p := by
  funext i
  unfold mid
  rw [←add_smul]
  norm_num

theorem mid_zero (Q : Values (k:=k)) : MidBound Q 0 := by
  intro n T hT p q hm
  have hp := moves_eq_zero (Nat.eq_zero_of_le_zero hm)
  subst q
  rw [mid_same]
  ring_nf
  exact le_rfl

theorem moves_splice_a {n : Nat} (p q : Fin n→Plane) (i : Fin n) (hi : p i ≠ q i) :
    moves p (splice i p q)=moves p q-1 := by
  unfold moves
  have he : Finset.univ.filter (fun j=>p j≠splice i p q j) =
      (Finset.univ.filter (fun j=>p j≠q j)).erase i := by
    ext j
    by_cases hj : j=i
    · subst j; simp [splice]
    · simp [splice,hj]
  rw [he,Finset.card_erase_of_mem (by simp [hi])]

theorem moves_splice_b {n : Nat} (p q : Fin n→Plane) (i : Fin n) (hi : p i ≠ q i) :
    moves (splice i q p) q=moves p q-1 := by
  unfold moves
  have he : Finset.univ.filter (fun j=>splice i q p j≠q j) =
      (Finset.univ.filter (fun j=>p j≠q j)).erase i := by
    ext j
    by_cases hj : j=i
    · subst j; simp [splice]
    · simp [splice,hj]
  rw [he,Finset.card_erase_of_mem (by simp [hi])]

theorem moves_le_one {n : Nat} (p q : Fin n→Plane) (i : Fin n)
    (h : ∀ j, j≠i → p j=q j) : moves p q≤1 := by
  have hsub : Finset.univ.filter (fun j=>p j≠q j) ⊆ ({i}:Finset (Fin n)) := by
    intro j hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj
    exact Finset.mem_singleton.mpr (by by_contra hn; exact hj (h j hn))
  simpa [moves] using Finset.card_le_card hsub

theorem exists_moving {n : Nat} {p q : Fin n→Plane} (h : p≠q) : ∃ i, p i ≠ q i := by
  by_contra! hh
  exact h (funext hh)

theorem mid_one_of_single (Q : Values (k:=k))
    (h : ∀ {n : Nat} (T : Tensor (k:=k) (Fin n)), T.2≠0 →
      ∀ (p q : Fin n→Plane) (i : Fin n), (∀ j, j≠i → p j=q j) →
        eval Q T (mid p q) ≤ (eval Q T p+eval Q T q)/2) : MidBound Q 1 := by
  intro n T hT p q hm
  by_cases hp : p=q
  · subst q
    rw [mid_same]
    ring_nf
    exact le_rfl
  obtain ⟨i,hi⟩ := exists_moving hp
  apply h T hT p q i
  intro j hj
  by_contra hneq
  have hsub : ({i,j}:Finset (Fin n)) ⊆ Finset.univ.filter (fun h=>p h≠q h) := by
    simp [Finset.insert_subset_iff,hi,hneq]
  have hc := Finset.card_le_card hsub
  unfold moves at hm
  have hc2 : ({i,j}:Finset (Fin n)).card=2 := by simp [Ne.symm hj]
  rw [hc2] at hc
  omega

def ActiveFourBound (Q : Values (k:=k)) (m : Nat) (θ : ℝ) : Prop :=
  ∀ {n : Nat} (T : Tensor (k:=k) (Fin n)), T.2≠0 → ∀ p q (i : Fin n),
    p i ≠ q i → moves p q ≤ m →
    eval Q T (mid p q) ≤ (eval Q T p+eval Q T q)/2 + θ *
      (eval Q T (splice i p q)+eval Q T (splice i q p)-eval Q T p-eval Q T q)

theorem initializer (Q : Values (k:=k)) (m : Nat) (hm : MidBound Q m)
    (hone : MidBound Q 1) : ActiveFourBound Q (m+1) (1/4) := by
  intro n T hT p q i hi hmov
  let x := mid p (splice i p q)
  let y := mid (splice i q p) q
  have hx : moves p (splice i p q) ≤ m := by rw [moves_splice_a p q i hi]; omega
  have hy : moves (splice i q p) q ≤ m := by rw [moves_splice_b p q i hi]; omega
  have h1 := hm T hT p (splice i p q) hx
  have h2 := hm T hT (splice i q p) q hy
  have hxy : moves x y≤1 := by
    apply moves_le_one x y i
    intro j hj
    simp [x,y,mid,splice,hj]
  have h3 := hone T hT x y hxy
  have hmid : mid x y=mid p q := by
    funext j
    by_cases hj : j=i
    · subst j
      simp only [x,y,mid,splice,if_pos,←add_smul]
      norm_num
    · simp only [x,y,mid,splice,hj,if_false,←add_smul]
      norm_num
  rw [hmid] at h3
  change eval Q T x≤_ at h1
  change eval Q T y≤_ at h2
  linarith

theorem active_mid_from_limit (Q : Values (k:=k)) (m : Nat)
    (h : ∀ θ : ℝ, 0<θ → θ≤1/4 → ActiveFourBound Q m θ) : MidBound Q m := by
  intro n T hT p q hm
  by_cases hp : p=q
  · subst q
    rw [mid_same]
    ring_nf
    exact le_rfl
  obtain ⟨i,hi⟩ := exists_moving hp
  have hv : ∀ j : Nat, eval Q T (mid p q) ≤ (eval Q T p+eval Q T q)/2+
      ((1/2:ℝ)^j/4)*(eval Q T (splice i p q)+eval Q T (splice i q p)-eval Q T p-eval Q T q) := by
    intro j
    apply h _ (by positivity) _ T hT p q i hi hm
    have hle : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have ht : Filter.Tendsto (fun j : Nat=>((1/2:ℝ)^j/4)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).div_const 4
  have hlim := (ht.mul_const (eval Q T (splice i p q)+eval Q T (splice i q p)-eval Q T p-eval Q T q)).const_add ((eval Q T p+eval Q T q)/2)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa only [zero_mul,add_zero] using hlim) hv

theorem active_iteration (Q : Values (k:=k)) (m : Nat) (h0 : ActiveFourBound Q m (1/4))
    (step : ∀ θ : ℝ, 0<θ → θ≤1/4 → ActiveFourBound Q m θ → ActiveFourBound Q m (θ/2)) :
    MidBound Q m := by
  let θ (j : Nat) : ℝ := (1/2:ℝ)^j/4
  have hpos (j : Nat) : 0<θ j := by unfold θ; positivity
  have hle (j : Nat) : θ j≤1/4 := by
    unfold θ
    have : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hall : ∀ j : Nat, ActiveFourBound Q m (θ j) := by
    intro j
    induction j with
    | zero => rw [show θ 0=1/4 by norm_num [θ]]; exact h0
    | succ j ih =>
      rw [show θ (j+1)=θ j/2 by simp [θ,pow_succ]; ring]
      exact step _ (hpos _) (hle _) ih
  intro n T hT p q hm
  by_cases he : p=q
  · subst q
    rw [mid_same]
    ring_nf
    exact le_rfl
  obtain ⟨i,hi⟩ := exists_moving he
  have hv : ∀ j : Nat, eval Q T (mid p q) ≤ (eval Q T p+eval Q T q)/2+
      θ j*(eval Q T (splice i p q)+eval Q T (splice i q p)-eval Q T p-eval Q T q) :=
    fun j=>hall j T hT p q i hi hm
  have ht : Filter.Tendsto θ Filter.atTop (nhds 0) := by
    unfold θ
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).div_const 4
  have hlim := (ht.mul_const (eval Q T (splice i p q)+eval Q T (splice i q p)-eval Q T p-eval Q T q)).const_add ((eval Q T p+eval Q T q)/2)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa only [zero_mul,add_zero] using hlim) hv

end
end JMInit
namespace JMInit
open Classical JM SpectralWidthBase
open scoped BigOperators
noncomputable section
universe u
variable {k : Type u} [Field k]
def MotionBound (Q : Values (k:=k)) : Prop :=
  ∀ {n : Nat} (T : Tensor (k:=k) (Fin n)), T.2≠0 → ∀ p q : Fin n→Plane,
    |eval Q T p-eval Q T q| ≤ ∑ i, dist (p i) (q i)*Real.log (T.1 i:ℝ)

theorem ignore_one (Q : Values (k:=k)) (hMotion : MotionBound Q)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2≠0)
    (p q : Fin n→Plane) (i : Fin n) (hr : T.1 i=1)
    (h : ∀ j, j≠i → p j=q j) : eval Q T p=eval Q T q := by
  have hh := hMotion T hT p q
  have hzero (j : Fin n) : dist (p j) (q j)*Real.log (T.1 j:ℝ)=0 := by
    by_cases hj : j=i
    · subst j; simp [hr]
    · rw [h j hj,dist_self,zero_mul]
  simp_rw [hzero,Finset.sum_const_zero] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

theorem degenerate_dim (Q : Values (k:=k)) (hMotion : MotionBound Q) (m : Nat) (hm : MidBound Q m)
    {n : Nat} (T : Tensor (k:=k) (Fin n)) (hT : T.2≠0)
    (p q : Fin n→Plane) (i : Fin n) (hi : p i ≠ q i) (hr : T.1 i=1) (hmov : moves p q≤ m+1)
    (θ : ℝ) :
    eval Q T (mid p q) ≤ (eval Q T p+eval Q T q)/2+θ*
      (eval Q T (splice i p q)+eval Q T (splice i q p)-eval Q T p-eval Q T q) := by
  have h1 : eval Q T (splice i p q)=eval Q T q :=
    ignore_one Q hMotion T hT _ _ i hr (fun j hj=>by simp [splice,hj])
  have h2 : eval Q T (splice i q p)=eval Q T p :=
    ignore_one Q hMotion T hT _ _ i hr (fun j hj=>by simp [splice,hj])
  have h3 : eval Q T (mid p q)=eval Q T (mid p (splice i p q)) :=
    ignore_one Q hMotion T hT _ _ i hr (fun j hj=>by simp [mid,splice,hj])
  have hcnt : moves p (splice i p q)≤ m := by rw [moves_splice_a p q i hi]; omega
  have h := hm T hT p (splice i p q) hcnt
  rw [h1,h2,h3]
  have he : eval Q T q+eval Q T p-eval Q T p-eval Q T q=0 := by ring
  rw [he,mul_zero,add_zero]
  rwa [h1] at h

end
end JMInit
namespace JMInit
open Classical JM SpectralWidthBase
open scoped BigOperators
noncomputable section
universe u
variable {k : Type u} [Field k]
def ptToPlane (z : Sect.Point) : Plane := WithLp.toLp 2 (![z.1,z.2] : Fin 2→ℝ)
theorem pt_inverse (z : Plane) : ptToPlane (TMFDiag.pairPoint z)=z := by
  ext j
  fin_cases j <;> rfl

theorem single_from_sect (Q : Values (k:=k)) (Q' : Sect.QType k)
    (hreg : Sect.QRegroup Q') (ho : Sect.QOps Q') (hp : Sect.QProps Q')
    (hbridge : ∀ {n : Nat} (T : Tensor (k:=k) (Fin n)) (x : Fin n→Sect.Point),
      (Q' (Fin n) x T).toReal = eval Q T (fun i=>ptToPlane (x i))) :
    MidBound Q 1 := by
  apply mid_one_of_single Q
  intro n T hT p q i hsame
  let x : Fin n→Sect.Point := fun j=>TMFDiag.pairPoint (p j)
  let w : Fin 2→ℝ := fun _=>1/2
  let z : Fin 2→Sect.Point := fun j=>if j=0 then TMFDiag.pairPoint (p i) else TMFDiag.pairPoint (q i)
  have hn : Sect.nonzero (Fin n) T := Function.ne_iff.mp hT
  have hs := TapMain.singleLeg Q' hreg ho hp (Fin n) x i T hn (Fin 2) w z
    (fun _=>by norm_num [w]) (by norm_num [w,Fin.sum_univ_two])
  have he (v : Sect.Point) : (fun j=>ptToPlane (TapAvailability.movePoint x i v j)) =
      (fun j=>if j=i then ptToPlane v else p j) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [TapAvailability.movePoint]
    · simp [TapAvailability.movePoint,hj,x,pt_inverse]
  have hp' : (fun j=>ptToPlane (TapAvailability.movePoint x i (z 0) j))=p := by
    rw [he]
    funext j
    by_cases hj : j=i
    · subst j
      simp [z,pt_inverse]
    · simp [hj]
  have hq' : (fun j=>ptToPlane (TapAvailability.movePoint x i (z 1) j))=q := by
    rw [he]
    funext j
    by_cases hj : j=i
    · subst j
      simp [z,pt_inverse]
    · simp [hj,hsame j hj]
  have hm : (fun j=>ptToPlane (TapAvailability.movePoint x i (∑ i,w i • z i) j))=mid p q := by
    rw [he]
    funext j
    by_cases hj : j=i
    · subst j
      simp only [if_true,Fin.sum_univ_two,w,z,if_true,show (1:Fin 2) ≠ 0 by decide,ite_false,mid]
      ext l
      fin_cases l <;> rfl
    · simp only [if_neg hj,mid,←hsame j hj,←add_smul]
      norm_num
  conv_rhs at hs => rw [Fin.sum_univ_two]
  rw [hbridge,hbridge,hbridge,hm,hp',hq'] at hs
  change _ ≤ (1/2:ℝ)*eval Q T p+(1/2:ℝ)*eval Q T q at hs
  linarith
end
end JMInit


noncomputable section
set_option maxHeartbeats 220000
namespace JMJoint
open Classical
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I
open JMLayout JMBranch
open TapMotionFinish

theorem four_branch (Q : JM.Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (he : TMFMove.extRule Q)
    (hp : Sect.QProps (qval Q)) {m : ℕ} {θ : ℝ} (hθ : 0≤θ) (hθ' : θ≤1/2)
    (hold : JMInit.ActiveFourBound Q m θ)
    {I : Type} [Fintype I] (V : Sect.Tensor (Sites I) k)
    (u v : I→Sect.Point) (a b : Sect.Point) (hab : a≠b)
    (hc : JMLift.moves (layout u a a b) (layout v a b b) ≤ m)
    (q00 q01 q10 q11 : ℝ)
    (h00 : qval Q _ (layout u a a b) V ≤ (q00:EReal))
    (h01 : qval Q _ (layout v a a b) V ≤ (q01:EReal))
    (h10 : qval Q _ (layout u a b b) V ≤ (q10:EReal))
    (h11 : qval Q _ (layout v a b b) V ≤ (q11:EReal)) :
    qval Q _ (layout (JMLift.mid u v) a (JMLift.midP a b) b) V ≤
      (JMScalar.four θ q00 q01 q10 q11:EReal) := by
  classical
  let qm := layout (JMLift.mid u v) a (JMLift.midP a b) b
  let x00 := layout u a a b
  let x01 := layout v a a b
  let x10 := layout u a b b
  let x11 := layout v a b b
  let F := fun x : Sites I→Sect.Point => qval Q (Sites I) x V
  change F qm ≤ _
  by_cases hV : Sect.nonzero (Sites I) V
  · have coe (x : Sites I→Sect.Point) : ((F x).toReal:EReal) = F x :=
      EReal.coe_toReal (SectRestriction.Q_ne_top_bot hp x V hV).1
        (SectRestriction.Q_ne_top_bot hp x V hV).2
    have h := JMLift.active_four_bound Q A h0 h1 hm he m θ hold V hV
      x00 x11 midSite hab hc
    have H : (F qm).toReal ≤ ((F x00).toReal+(F x11).toReal)/2 +
        θ*((F x01).toReal+(F x10).toReal-(F x00).toReal-(F x11).toReal) := by
      change (F (JMLift.mid x00 x11)).toReal ≤ ((F x00).toReal+(F x11).toReal)/2 +
        θ*((F (JMLift.splice midSite x00 x11)).toReal+
          (F (JMLift.splice midSite x11 x00)).toReal-(F x00).toReal-(F x11).toReal) at h
      have em : JMLift.mid x00 x11 = qm := JMLift.layout_mid u v a b
      have e01 : JMLift.splice midSite x00 x11 = x01 := (JMLift.layout_splice u v a b).1
      have e10 : JMLift.splice midSite x11 x00 = x10 := (JMLift.layout_splice u v a b).2
      rw [em,e01,e10] at h
      exact h
    have H' : (F qm).toReal ≤ JMScalar.four θ (F x00).toReal (F x01).toReal (F x10).toReal (F x11).toReal := by
      rw [JMScalar.four_eq,JMScalar.gap]
      exact H
    have bound (x : Sites I→Sect.Point) (z : ℝ) (h : F x≤(z:EReal)) : (F x).toReal≤z :=
      EReal.coe_le_coe_iff.mp ((coe x).le.trans h)
    have hfinal := H'.trans (JMScalar.four_mono θ hθ hθ' (bound x00 q00 h00)
      (bound x01 q01 h01) (bound x10 q10 h10) (bound x11 q11 h11))
    exact (coe qm).ge.trans (EReal.coe_le_coe_iff.mpr hfinal)
  · have hbot : F qm = ⊥ := ((hp _ qm).2.1 V).1.mpr hV
    rw [hbot]
    exact bot_le

end JMJoint
end

noncomputable section
set_option maxHeartbeats 400000
namespace JMJoint
open Classical
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I
open JMLayout JMBranch
open TapMotionFinish

-- Fully assemble the actual split on n copies, with fixed ancillary endpoints.
theorem base_improve (Q : JM.Values (k:=k)) (A : k→Prop) (h0 : A 0) (h1 : A 1)
    (hm : TMFMove.mono Q A) (hu : Q ∅ (SpectralWidthBase.one ↥(∅ : Finset JM.Plane))=0)
    (he : TMFMove.extRule Q) (hr : Sect.QRegroup (qval Q)) (ho : Sect.QOps (qval Q))
    (hp : Sect.QProps (qval Q)) (hmove : OneMove Q)
    {m : Nat} {θ : ℝ} (hθ : 0≤θ) (hθ' : θ≤1/2)
    (hold : JMInit.ActiveFourBound Q m θ)
    {I : Type} [Fintype I] (d : I→ℕ) {r : ℕ} (hr2 : 2≤r)
    (U : (∀ j,Fin (d j))→Fin r→k) (hn : ∃ y i,U y i≠0)
    (u v : I→Sect.Point) (a b : Sect.Point) (hab : a≠b)
    (hc : JMLift.moves (layout u a a b) (layout v a b b) ≤ m)
    (holdBase : realBase (qval Q) d r U (JMLift.mid u v) (JMLift.midP a b) ≤
      JMScalar.four θ (realBase (qval Q) d r U u a) (realBase (qval Q) d r U v a)
        (realBase (qval Q) d r U u b) (realBase (qval Q) d r U v b)) :
    realBase (qval Q) d r U (JMLift.mid u v) (JMLift.midP a b) ≤
      JMScalar.four (θ/2) (realBase (qval Q) d r U u a) (realBase (qval Q) d r U v a)
        (realBase (qval Q) d r U u b) (realBase (qval Q) d r U v b) := by
  classical
  let p00 := realBase (qval Q) d r U u a
  let p01 := realBase (qval Q) d r U v a
  let p10 := realBase (qval Q) d r U u b
  let p11 := realBase (qval Q) d r U v b
  let pm := realBase (qval Q) d r U (JMLift.mid u v) (JMLift.midP a b)
  let x := layout (JMLift.mid u v) a (JMLift.midP a b) b
  let W := Sect.width ↥(JointMotionC.actualSites x) (fun i=>i.val)
  let D := distP a b
  have hD : D=TapWireCost.distance a b := dist_toPlane a b
  have hDp : 0<D := by rw [hD]; exact TapWireCost.distance_pos hab
  have hLip0 : |p00-p10|≤D*Real.log (r:ℝ) := by
    rw [hD]
    exact one_leg_lipschitz (qval Q) hr ho hp d r U hn u a b
  have hLip1 : |p01-p11|≤D*Real.log (r:ℝ) := by
    rw [hD]
    exact one_leg_lipschitz (qval Q) hr ho hp d r U hn v a b
  apply JMScalar.improve r hr2 D W θ pm p00 p01 p10 p11 hDp hθ hθ' hLip0 hLip1 holdBase
  intro n l hn0 hl1 hl2
  cases l with
  | zero => omega
  | succ L =>
    dsimp only
    let R := r^n
    let dim := fun j=>d j^n
    let U' := TapMidpointFold.amplify d r n U
    have hn' := TapMidpointFold.amplify_nonzero d r n U hn
    have hLR : L+1<R := hl2
    have hL : L<R := by omega
    let C := D*Real.log (R.choose (L+1):ℝ)
    let zp := D*Real.log ((R.choose (L+1+1):ℝ)/(R.choose (L+1):ℝ))
    let zm := D*Real.log ((R.choose L:ℝ)/(R.choose (L+1):ℝ))
    have hR0 : 0<(R.choose (L+1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : L+1≤R)
    have hRp : 0<(R.choose (L+1+1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : L+1+1≤R)
    have hRm : 0<(R.choose L:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : L≤R)
    have plusC : D*Real.log (R.choose (L+1+1):ℝ)=C+zp := by
      dsimp [C,zp]
      rw [Real.log_div hRp.ne' hR0.ne']
      ring
    have minusC : D*Real.log (R.choose L:ℝ)=C+zm := by
      dsimp [C,zm]
      rw [Real.log_div hRm.ne' hR0.ne']
      ring
    have base (z : I→Sect.Point) (t : Sect.Point) :
        baseValue (qval Q) dim R U' z t =
          (((n:ℝ)*realBase (qval Q) d r U z t):EReal) :=
      JointMotionC.base_amplify (qval Q) hr ho hp d r n U hn z t _ (base_coe (qval Q) hp d r U hn z t).symm
    obtain ⟨p0,p1,p2⟩ := plus_corners_actual Q A h0 h1 hm hu he hr ho hp hmove dim hLR U' hn' u a b
    obtain ⟨p3,p4,p5⟩ := plus_corners_actual Q A h0 h1 hm hu he hr ho hp hmove dim hLR U' hn' v a b
    obtain ⟨m0,m1,m2⟩ := minus_corners_actual Q A h0 h1 hm hu he hr ho hp hmove dim hL U' hn' u a b
    obtain ⟨m3,m4,m5⟩ := minus_corners_actual Q A h0 h1 hm hu he hr ho hp hmove dim hL U' hn' v a b
    rw [base] at p0 p1 p3 p4 m0 m1 m3 m4
    simp only [←EReal.coe_mul,←EReal.coe_add] at p0 p1 p3 p4 m0 m1 m3 m4
    rw [base] at p5
    simp only [←EReal.coe_mul] at p5
    rw [plusC,←EReal.coe_add] at p5
    rw [base] at m2
    simp only [←EReal.coe_mul] at m2
    rw [minusC,←EReal.coe_add] at m2
    have ph := four_branch Q A h0 h1 hm he hp hθ hθ' hold (plusTensor dim (L+1) U') u v a b hab hc
      ((n:ℝ)*p00+C) ((n:ℝ)*p11+C+zp) ((n:ℝ)*p10+C) ((n:ℝ)*p11+C)
      p0 (by simpa only [add_assoc] using p5) p1 p4
    have mh := four_branch Q A h0 h1 hm he hp hθ hθ' hold (minusTensor dim L U') u v a b hab hc
      ((n:ℝ)*p00+C) ((n:ℝ)*p01+C) ((n:ℝ)*p00+C+zm) ((n:ℝ)*p11+C)
      m0 m3 (by simpa only [add_assoc] using m2) m4
    have H := JointMotionC.fold_actual (qval Q) hr ho hp d r n L hL U hn x hab pm
      (base_coe (qval Q) hp d r U hn _ _).symm
    dsimp only at H
    change (((n:ℝ)*pm):EReal) + ((TapWireCost.distance a b*Real.log (R.choose (L+1):ℝ)):EReal) ≤
      max (qval Q _ x (plusTensor dim (L+1) U')) (qval Q _ x (minusTensor dim L U')) +
        ((W*Real.log 2:ℝ):EReal) at H
    rw [←hD] at H
    simp only [←EReal.coe_mul,←EReal.coe_add] at H
    have H' := H.trans (add_le_add (max_le_max ph mh) le_rfl)
    have coeMax (a b : ℝ) : ((max a b : ℝ):EReal) = max (a:EReal) (b:EReal) := by
      rcases le_total a b with h|h
      · rw [max_eq_right h,max_eq_right (EReal.coe_le_coe_iff.mpr h)]
      · rw [max_eq_left h,max_eq_left (EReal.coe_le_coe_iff.mpr h)]
    rw [←coeMax,←EReal.coe_add,EReal.coe_le_coe_iff] at H'
    exact H' 

end JMJoint
end

noncomputable section
set_option maxHeartbeats 2000000
namespace JMJoint
open Classical
open scoped BigOperators
universe u
variable {k : Type u} [Field k]
local instance (I : Type) : DecidableEq I := Classical.decEq I
open JMLayout JMBranch
open TapMotionFinish

theorem point_inverse (z : JM.Plane) : toPlane (TMFDiag.pairPoint z)=z :=
  JMInit.pt_inverse z

theorem coord_moves {n : ℕ} (p q : Fin n→JM.Plane) :
    JMLift.moves (TMFDiag.pairPoint ∘ p) (TMFDiag.pairPoint ∘ q) = JM.moves p q := by
  unfold JMLift.moves JM.moves
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  exact not_congr ⟨fun h=>by simpa only [point_inverse] using congrArg toPlane h, congrArg TMFDiag.pairPoint⟩

theorem all_mid (Q : JM.Values (k:=k)) (rules : JM.Rules Q) (A : k→Prop)
    (h0 : A 0) (h1 : A 1) (hm : TMFMove.mono Q A)
    (ho : Sect.QOps (qval Q)) : ∀ m, JM.MidBound Q m := by
  have hr := qreg Q A h0 h1 hm rules.2.2.2.1
  have hp := qprop Q A h0 h1 hm rules.1 rules.2.1 rules.2.2.1 rules.2.2.2.1
    rules.2.2.2.2.1 rules.2.2.2.2.2
  have hMotion : JMInit.MotionBound Q := fun T hT p q=> JMFinish.motion_eval Q rules A h0 h1 hm T hT p q
  have hmove : OneMove Q := oneMove_of_rules Q A h0 h1 hm rules.2.2.2.1 rules.2.1 rules.2.2.1
    (fun n T hT p q=>JMFinish.motion_eval Q rules A h0 h1 hm T hT p q)
  have hone : JM.MidBound Q 1 :=
    JMInit.single_from_sect Q (qval Q) hr ho hp
      (fun T x=>congrArg EReal.toReal (qval_fin Q A h0 h1 hm rules.2.2.2.1 x T))
  intro m
  induction m with
  | zero => exact JMInit.mid_zero Q
  | succ m ih =>
    apply JMInit.active_iteration Q (m+1) (JMInit.initializer Q m ih hone)
    intro θ hθ hθ' hold n T hT p q i hi hc
    have hTdim : 0<T.1 i := by
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
      exact Nat.zero_lt_of_lt (x i).isLt
    by_cases hd1 : T.1 i=1
    · exact JMInit.degenerate_dim Q hMotion m ih T hT p q i hi hd1 hc (θ/2)
    have hd2 : 2≤T.1 i := by omega
    let P := TMFDiag.pairPoint ∘ p
    let S := TMFDiag.pairPoint ∘ q
    let u : JMLift.Rest i→Sect.Point := fun j=>P j.val
    let v : JMLift.Rest i→Sect.Point := fun j=>S j.val
    let a := P i
    let b := S i
    let d : JMLift.Rest i→ℕ := fun j=>T.1 j.val
    let U := JMLift.sliceCoeff T i
    let r := T.1 i
    have hab : a≠b := fun h=>hi (by simpa only [a,b,P,S,Function.comp_apply,point_inverse] using congrArg toPlane h)
    have hcount : JMLift.moves (layout u a a b) (layout v a b b) ≤ m+1 :=
      (JMLift.layout_count i P S).trans (by simpa only [P,S,coord_moves] using hc)
    have hbase (Y : Fin n→Sect.Point) :
        realBase (qval Q) d r U (fun j=>Y j.val) (Y i) = JM.eval Q T (toPlane ∘ Y) :=
      congrArg EReal.toReal (JMLift.slice_value Q A h0 h1 hm rules.2.2.2.1 ho T i hT Y)
    have ep : toPlane ∘ P = p := by funext j; exact point_inverse _
    have eq : toPlane ∘ S = q := by funext j; exact point_inverse _
    have em : toPlane ∘ JMLift.mid P S = JM.mid p q := by
      funext j
      rw [show (toPlane ∘ JMLift.mid P S) j=toPlane (JMLift.midP (P j) (S j)) from rfl,
        JMLift.plane_mid]
      change (1/2:ℝ) • toPlane (TMFDiag.pairPoint (p j)) +
        (1/2:ℝ) • toPlane (TMFDiag.pairPoint (q j)) = _
      rw [point_inverse,point_inverse]
      rfl
    have es (P S : Fin n→Sect.Point) :
        toPlane ∘ JMLift.splice i P S = JM.splice i (toPlane ∘ P) (toPlane ∘ S) := by
      funext j
      by_cases h : j=i <;> simp [JMLift.splice,JM.splice,h]
    have b00 : realBase (qval Q) d r U u a = JM.eval Q T p := by rw [←ep]; exact hbase P
    have b11 : realBase (qval Q) d r U v b = JM.eval Q T q := by rw [←eq]; exact hbase S
    have b01 : realBase (qval Q) d r U v a = JM.eval Q T (JM.splice i p q) := by
      have h := hbase (JMLift.splice i P S)
      rw [es,ep,eq] at h
      have hl : (fun j : JMLift.Rest i=>JMLift.splice i P S j.val)=v := by funext j; simp [JMLift.splice,j.property,v]
      rw [hl] at h
      simpa [JMLift.splice,a] using h
    have b10 : realBase (qval Q) d r U u b = JM.eval Q T (JM.splice i q p) := by
      have h := hbase (JMLift.splice i S P)
      rw [es,ep,eq] at h
      have hl : (fun j : JMLift.Rest i=>JMLift.splice i S P j.val)=u := by funext j; simp [JMLift.splice,j.property,u]
      rw [hl] at h
      simpa [JMLift.splice,b] using h
    have bm : realBase (qval Q) d r U (JMLift.mid u v) (JMLift.midP a b) = JM.eval Q T (JM.mid p q) := by
      rw [←em]
      exact hbase (JMLift.mid P S)
    have hb : realBase (qval Q) d r U (JMLift.mid u v) (JMLift.midP a b) ≤
        JMScalar.four θ (realBase (qval Q) d r U u a) (realBase (qval Q) d r U v a)
          (realBase (qval Q) d r U u b) (realBase (qval Q) d r U v b) := by
      rw [bm,b00,b01,b10,b11,JMScalar.four_eq]
      exact hold T hT p q i hi hc
    have H := base_improve Q A h0 h1 hm rules.1 rules.2.2.2.1 hr ho hp hmove hθ.le
      (by linarith) hold d hd2 U (JMLift.slice_nonzero T i hT) u v a b hab hcount hb
    rw [bm,b00,b01,b10,b11,JMScalar.four_eq] at H
    exact H

theorem finish_geometric (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (hm : TMFMove.mono Q (fun _=>True))
    (hs : ∀ (n : Nat) (T : SpectralWidthBase.Tensor (k:=k) (Fin n)) (p : Fin n→JM.Plane) (c : ℝ), 0<c →
      TMFMove.placed Q n T (fun i=>c • p i)=(c:EReal)*TMFMove.placed Q n T p) :
    JMFinish.jointMotion Q :=
  JMFinish.finish Q hr (fun _=>True) trivial trivial hm
    (all_mid Q hr _ trivial trivial hm (qops_geo Q hm hr.2.2.2.1 hs))
    (fun n T hT=>⟨0,fun x=>JMFinish.geometric_const Q hr hm hs T hT x⟩)

theorem finish_local [CharZero k] (Q : JM.Values (k:=k)) (hr : JM.Rules Q)
    (p : Nat) (hp : Nat.Prime p) (v : AbsoluteValue k ℝ)
    (hn : IsNonarchimedean v) (hv : ∀ q : Rat,v (q:k)=(padicNorm p q:ℝ))
    (lam : ℝ) (hl : 0<lam) (hm : TMFMove.mono Q (fun c=>v c≤1))
    (hs : ∀ (B : Finset JM.Plane) (T : SpectralWidthBase.Tensor (k:=k) ↥B) (c : k), c≠0→
      Q B (TMFCoinc.scale T c)=Q B T+((lam*Real.log (v c)):EReal)) :
    JMFinish.jointMotion Q :=
  JMFinish.finish Q hr (fun c=>v c≤1) (by simp) (by simp) hm
    (all_mid Q hr _ (by simp) (by simp) hm
      (qops_local Q p v lam hp hl hn hv hm hs))
    (fun n T hT=>⟨lam*Real.log (TMFCoinc.maxNorm T v:ℝ),fun x=>JMFinish.local_const v lam Q hr hm hs T hT x⟩)
end JMJoint
end


theorem JointMotion : (
∀ (k : Type*) [_root_.Field k],
  letI : ∀ I : Type _, _root_.DecidableEq I := _root_.Classical.decEq
  let Plane := _root_.EuclideanSpace _root_.Real (_root_.Fin 2)
  let width (B : _root_.Finset Plane) : _root_.Real :=
    if h : B.Nonempty then
      (1 / 2 : _root_.Real) * _root_.intervalIntegral
        (fun θ : _root_.Real => B.sup' h (fun x =>
          _root_.Real.cos θ * x 0 + _root_.Real.sin θ * x 1))
        0 (2 * _root_.Real.pi) _root_.MeasureTheory.MeasureSpace.volume
    else 0
  let Tensor (I : Type _) := Σ d : I → _root_.Nat, ((i : I) → _root_.Fin (d i)) → k
  let Values := (B : _root_.Finset Plane) → Tensor ↥B → _root_.EReal
  let unit (I : Type _) : Tensor I := ⟨fun _ => 1, fun _ => 1⟩
  let inside (B C : _root_.Finset Plane) (h : B ⊆ C) : ↥B → ↥C :=
    fun x => ⟨x.val, h x.property⟩
  let extend (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Tensor ↥B) : Tensor ↥C :=
    let d (x : ↥C) := if hx : x.val ∈ B then T.1 ⟨x.val, hx⟩ else 1
    ⟨d, fun a => T.2 (fun x =>
      _root_.Fin.cast (_root_.dite_eq_left x.property) (a (inside B C h x)))⟩
  let tensorProduct (I : Type _) (T U : Tensor I) : Tensor I :=
    ⟨fun i => T.1 i * U.1 i, fun a =>
      T.2 (fun i => (_root_.finProdFinEquiv.symm (a i)).1) *
      U.2 (fun i => (_root_.finProdFinEquiv.symm (a i)).2)⟩
  let directSum (B : _root_.Finset Plane) (T U : Tensor ↥B) : Tensor ↥B :=
    ⟨fun i => T.1 i + U.1 i, fun a =>
      if h : ∀ i : ↥B, (a i).val < T.1 i then
        T.2 (fun i => _root_.Fin.castLT (a i) (h i))
      else if h : ∀ i : ↥B, T.1 i ≤ (a i).val then
        U.2 (fun i => _root_.Fin.subNat (T.1 i)
          (_root_.Fin.cast (_root_.Nat.add_comm _ _) (a i)) (h i))
      else 0⟩
  let coord (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) (x : Plane) :=
    (i : {i : _root_.Fin n // p i = x}) → _root_.Fin (T.1 i.val)
  let group (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) (B : _root_.Finset Plane) (h : ∀ i, p i ∈ B) :
      Tensor ↥B :=
    letI (x : ↥B) : _root_.Fintype (coord n T p x.val) := inferInstanceAs
      (_root_.Fintype ((i : {i : _root_.Fin n // p i = x.val}) → _root_.Fin (T.1 i.val)))
    ⟨fun x => _root_.Fintype.card (coord n T p x.val), fun a =>
      T.2 (fun i => (_root_.Fintype.equivFin (coord n T p (p i))).symm
        (a ⟨p i, h i⟩) ⟨i, _root_.rfl⟩)⟩
  let placed (Q : Values) (n : _root_.Nat) (T : Tensor (_root_.Fin n))
      (p : _root_.Fin n → Plane) : _root_.EReal :=
    let B := _root_.Finset.image p (_root_.Finset.univ : _root_.Finset (_root_.Fin n))
    Q B (group n T p B
      (fun i => _root_.Finset.mem_image.mpr ⟨i, _root_.Finset.mem_univ i, _root_.rfl⟩))
  let applyMaps (B : _root_.Finset Plane) (T : Tensor ↥B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) k) :
      Tensor ↥B :=
    ⟨d, fun b => _root_.Finset.sum _root_.Finset.univ (fun a : (x : ↥B) → _root_.Fin (T.1 x) =>
      T.2 a * _root_.Finset.prod _root_.Finset.univ (fun x => M x (b x) (a x)))⟩
  let monotoneMaps (Q : Values) (allowed : k → Prop) : Prop :=
    ∀ (B : _root_.Finset Plane) (T : Tensor ↥B) (d : ↥B → _root_.Nat)
      (M : (x : ↥B) → _root_.Matrix (_root_.Fin (d x)) (_root_.Fin (T.1 x)) k),
      (∀ x j i, allowed (M x j i)) → Q B (applyMaps B T d M) ≤ Q B T
  let rules (Q : Values) : Prop :=
    Q ∅ (unit ↥(∅ : _root_.Finset Plane)) = 0 ∧
    (∀ (B : _root_.Finset Plane) (T : Tensor ↥B),
      (T.2 = 0 → Q B T = ⊥) ∧ (T.2 ≠ 0 → ∃ a : _root_.Real, Q B T = (a : _root_.EReal))) ∧
    (∀ (B C : _root_.Finset Plane) (h : B ⊆ C) (T : Tensor ↥B),
      Q C (extend B C h T) = Q B T) ∧
    (∀ (B C : _root_.Finset Plane) (T : Tensor ↥B) (U : Tensor ↥C),
      Q (B ∪ C) (tensorProduct ↥(B ∪ C)
        (extend B (B ∪ C) _root_.Finset.subset_union_left T)
        (extend C (B ∪ C) _root_.Finset.subset_union_right U)) = Q B T + Q C U) ∧
    (∀ (B : _root_.Finset Plane), B.Nonempty → ∀ T U : Tensor ↥B,
      let w := width B
      (0 < w → _root_.EReal.exp (Q B (directSum B T U) / (w : _root_.EReal)) =
        _root_.EReal.exp (Q B T / (w : _root_.EReal)) +
          _root_.EReal.exp (Q B U / (w : _root_.EReal))) ∧
      (w = 0 → Q B (directSum B T U) = _root_.Max.max (Q B T) (Q B U)))
  let jointMotion (Q : Values) : Prop :=
    ∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)),
      (∀ (p q : _root_.Fin n → Plane) (a b : _root_.Real),
        0 ≤ a → 0 ≤ b → a + b = 1 →
          placed Q n T (fun i => a • p i + b • q i) ≤
            (a : _root_.EReal) * placed Q n T p + (b : _root_.EReal) * placed Q n T q) ∧
      (∀ (p : _root_.Fin n → Plane) (u : Plane),
        placed Q n T (fun i => p i + u) = placed Q n T p)
  (∀ Q : Values, rules Q → monotoneMaps Q (fun _ => _root_.True) →
    (∀ (n : _root_.Nat) (T : Tensor (_root_.Fin n)) (p : _root_.Fin n → Plane)
        (c : _root_.Real), 0 < c →
      placed Q n T (fun i => c • p i) = (c : _root_.EReal) * placed Q n T p) →
    jointMotion Q) ∧
  (∀ [_root_.CharZero k] (p : _root_.Nat), _root_.Nat.Prime p →
    ∀ v : _root_.AbsoluteValue k _root_.Real,
    (∀ a b : k, v (a + b) ≤ _root_.Max.max (v a) (v b)) →
    (∀ q : _root_.Rat, v (q : k) = (_root_.padicNorm p q : _root_.Real)) →
    ∀ (lam : _root_.Real), 0 < lam → ∀ Q : Values, rules Q →
    monotoneMaps Q (fun c => v c ≤ 1) →
    (∀ (B : _root_.Finset Plane) (T : Tensor ↥B) (c : k), c ≠ 0 →
      Q B ⟨T.1, fun a => c * T.2 a⟩ =
        Q B T + ((lam * _root_.Real.log (v c)) : _root_.EReal)) →
    jointMotion Q)
) :=
(by
  intro k hk
  dsimp only
  letI : ∀ I : Type, DecidableEq I := Classical.decEq
  constructor
  · intro Q hr hm hs
    have hR : JM.Rules Q := by
      refine ⟨hr.1,fun B T=> (hr.2.1 B T).1,fun B T=> (hr.2.1 B T).2,?_,?_,?_⟩
      · intro B C h T
        rw [← TMFMove.literal_include B C h T]
        exact hr.2.2.1 B C h T
      · intro B C T U
        rw [← TMFMove.literal_include,← TMFMove.literal_include]
        exact hr.2.2.2.1 B C T U
      · intro B hB T U
        have h := hr.2.2.2.2 B hB T U
        convert h using 1 <;> unfold TMFDiag.width SpectralWidthBase.directSum <;> congr!
    have hM : TMFMove.mono Q (fun _=>True) := by
      intro B T d M hM
      have h := hm B T d M hM
      change Q B (TMFAdapters.applyWith B T d M _) ≤ Q B T at h
      rw [TMFAdapters.apply_eq] at h
      exact h
    have hS : ∀ (n : ℕ) (T : SpectralWidthBase.Tensor (k:=k) (Fin n))
        (p : Fin n→JM.Plane) (c : ℝ), 0<c →
        TMFMove.placed Q n T (fun i=>c • p i)=(c:EReal)*TMFMove.placed Q n T p := by
      intro n T p c hc
      have h := hs n T p c hc
      change Q _ (TMFAdapters.groupWith T (fun i=>c • p i) _ _ _) =
        (c:EReal)*Q _ (TMFAdapters.groupWith T p _ _ _) at h
      rw [TMFAdapters.group_eq,TMFAdapters.group_eq] at h
      exact h
    have H := JMJoint.finish_geometric Q hR hM hS
    intro n T
    have h := H n T
    constructor
    · intro p q a b ha hb hab
      have h' := h.1 p q a b ha hb hab
      change Q _ (TMFAdapters.groupWith T (fun i=>a • p i+b • q i) _ _ _) ≤
        (a:EReal)*Q _ (TMFAdapters.groupWith T p _ _ _) +
          (b:EReal)*Q _ (TMFAdapters.groupWith T q _ _ _)
      rw [TMFAdapters.group_eq,TMFAdapters.group_eq,TMFAdapters.group_eq]
      exact h'
    · intro p u
      change Q _ (TMFAdapters.groupWith T (fun i=>p i+u) _ _ _) =
        Q _ (TMFAdapters.groupWith T p _ _ _)
      rw [TMFAdapters.group_eq,TMFAdapters.group_eq]
      exact h.2 p u
  · intro hk p hp v hv hrat lam hlam Q hr hm hs
    have hR : JM.Rules Q := by
      refine ⟨hr.1,fun B T=> (hr.2.1 B T).1,fun B T=> (hr.2.1 B T).2,?_,?_,?_⟩
      · intro B C h T
        rw [← TMFMove.literal_include B C h T]
        exact hr.2.2.1 B C h T
      · intro B C T U
        rw [← TMFMove.literal_include,← TMFMove.literal_include]
        exact hr.2.2.2.1 B C T U
      · intro B hB T U
        have h := hr.2.2.2.2 B hB T U
        convert h using 1 <;> unfold TMFDiag.width SpectralWidthBase.directSum <;> congr!
    have hM : TMFMove.mono Q (fun c=>v c≤1) := by
      intro B T d M hM
      have h := hm B T d M hM
      change Q B (TMFAdapters.applyWith B T d M _) ≤ Q B T at h
      rw [TMFAdapters.apply_eq] at h
      exact h
    have H := JMJoint.finish_local Q hR p hp v hv hrat lam hlam hM hs
    intro n T
    have h := H n T
    constructor
    · intro p q a b ha hb hab
      have h' := h.1 p q a b ha hb hab
      change Q _ (TMFAdapters.groupWith T (fun i=>a • p i+b • q i) _ _ _) ≤
        (a:EReal)*Q _ (TMFAdapters.groupWith T p _ _ _) +
          (b:EReal)*Q _ (TMFAdapters.groupWith T q _ _ _)
      rw [TMFAdapters.group_eq,TMFAdapters.group_eq,TMFAdapters.group_eq]
      exact h'
    · intro p u
      change Q _ (TMFAdapters.groupWith T (fun i=>p i+u) _ _ _) =
        Q _ (TMFAdapters.groupWith T p _ _ _)
      rw [TMFAdapters.group_eq,TMFAdapters.group_eq]
      exact h.2 p u
)
