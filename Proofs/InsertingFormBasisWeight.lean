import Proofs.TapsAndProfiles
import Proofs.TranslationOfIndependentVariables
import Proofs.WirePressureMeasure

set_option maxHeartbeats 2000000

/- Source §6.4 p.30 “Inserting a form”, paper.tex 2188–2200,
https://hexagonmath.org/pdf/2612.02867v1#page=30. Prove finite maxima,
actual coordinate basis and spanning-list witnesses. Old optimum admits
only basis coefficients of at least their old vector's weight by actual
basis exchange; actual span and coefficient vanishing gives min old
basis support weight equals the attained max-min threshold. Replacing
that entry by the inserted form gives the lower weight increase, and
every possible new basis either omits the inserted form or replaces it
with a member of an attaining old spanning list outside the remaining
span, yielding the upper increase. The concrete affine weights and
Option label bijections preserve original sums exactly. Strict
intercept and old nonzero hypotheses are preserved in literal endpoint
but unnecessary for this purely finite weighted basis identity.
The planned TapsAndProfiles, TranslationOfIndependentVariables and
WirePressureMeasure dependencies provide surrounding context; no
manuscript result is needed by this independent Mathlib linear-algebra
proof. Author-cited OpenAI ATG and Geom source orientation is relevant
to the surrounding pressure model, not this purely algebraic basis
exchange; no OpenAI proof imported, adapted, or assumed.
No original paper error found. -/

noncomputable section
namespace IFB
open Classical Module
open scoped BigOperators
universe u
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

def basis (I : Type) (f : I → V) (B : Finset I) : Prop :=
  LinearIndependent K (fun j : ↥B => f j.val) ∧
    Submodule.span K (Set.range (fun j : ↥B => f j.val)) = ⊤
abbrev Bases (I : Type) (f : I → V) := {B : Finset I // basis (K:=K) I f B}
def weight {I : Type} (w : I → ℝ) (B : Finset I) : ℝ := ∑ j ∈ B,w j
def best (I : Type) (f : I → V) (w : I → ℝ) : ℝ :=
  ⨆ B : Bases (K:=K) I f, weight w B.val
def spans {I : Type} (f : I → V) (u : V) (S : Finset I) : Prop :=
  S.Nonempty ∧ u ∈ Submodule.span K (Set.range (fun j : ↥S => f j.val))
abbrev SpanLists (I : Type) (f : I → V) (u : V) := {S : Finset I // spans (K:=K) f u S}
def bottleneck {I : Type} (w : I → ℝ) (S : Finset I) : ℝ :=
  ⨅ j : ↥S,w j.val
def g (I : Type) (f : I → V) (u : V) (w : I → ℝ) : ℝ :=
  ⨆ S : SpanLists (K:=K) I f u, bottleneck w S.val
def newForm {I : Type} (f : I → V) (u : V) : Option I → V := fun j => Option.elim j u f
def newWeight {I : Type} (w : I → ℝ) (a : ℝ) : Option I → ℝ := fun j => Option.elim j a w
def bOf {I : Type} (f : I → V) (B : Finset I) (hB : basis (K:=K) I f B) : Basis ↥B K V :=
  Basis.mk hB.1 (by rw [hB.2])
def repSupport {I : Type} (f : I → V) (B : Finset I) (hB : basis (K:=K) I f B) (u : V) : Finset I :=
  ((bOf f B hB).repr u).support.map ⟨Subtype.val,Subtype.val_injective⟩
def replaceOld {I : Type} [DecidableEq I] (B : Finset I) (i j : I) : Finset I := insert j (B.erase i)
def liftOld {I : Type} [DecidableEq I] (B : Finset I) : Finset (Option I) := B.image some
def replaceNew {I : Type} [DecidableEq I] (B : Finset I) (i : I) : Finset (Option I) :=
  insert none (liftOld (B.erase i))
end IFB
end




/- Source §6.4 p.30, paper.tex 2188–2200: finite maxima over bases
and nonempty spanning lists. Actual standard coordinate basis is
transported by the label bijection. No OAI code or theorem used;
the author-cited tensor-geometry references do not supply these
finite linear-algebra and order facts. -/
namespace IFBExt
open Classical Module IFB
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
variable {I : Type} [Finite I]

theorem best_ge (f : I → V) (w : I → ℝ) (B : Finset I) (hB : IFB.basis (K:=K) I f B) :
    weight w B ≤ best (K:=K) I f w := by
  unfold best
  exact le_ciSup (Finite.bddAbove_range (fun b : Bases (K:=K) I f => weight w b.val)) (⟨B,hB⟩ : Bases (K:=K) I f)

theorem best_attained (f : I → V) (w : I → ℝ)
    (hne : Nonempty (Bases (K:=K) I f)) :
    ∃ B : Finset I, IFB.basis (K:=K) I f B ∧ weight w B = best (K:=K) I f w := by
  letI := hne
  obtain ⟨b,hb⟩ := exists_eq_ciSup_of_finite
    (f := fun b : Bases (K:=K) I f => weight w b.val)
  exact ⟨b.val,b.property,hb⟩

theorem best_le (f : I → V) (w : I → ℝ) (L : ℝ)
    (hne : Nonempty (Bases (K:=K) I f))
    (h : ∀ B, IFB.basis (K:=K) I f B → weight w B ≤ L) :
    best (K:=K) I f w ≤ L := by
  obtain ⟨B,hB,he⟩ := best_attained f w hne
  rw [←he]
  exact h B hB

theorem bottleneck_le (w : I → ℝ) (S : Finset I) (j : I) (hj : j ∈ S) :
    bottleneck w S ≤ w j := by
  unfold bottleneck
  exact ciInf_le (Finite.bddBelow_range (fun j : ↥S => w j.val)) (⟨j,hj⟩ : ↥S)

theorem le_bottleneck (w : I → ℝ) (S : Finset I) (hS : S.Nonempty) (L : ℝ)
    (h : ∀ j ∈ S, L ≤ w j) : L ≤ bottleneck w S := by
  haveI : Nonempty ↥S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  unfold bottleneck
  exact le_ciInf (fun j => h j.val j.property)

theorem bottleneck_attained (w : I → ℝ) (S : Finset I) (hS : S.Nonempty) :
    ∃ j ∈ S, w j = bottleneck w S := by
  haveI : Nonempty ↥S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciInf_of_finite (f := fun j : ↥S => w j.val)
  exact ⟨j.val,j.property,hj⟩

theorem g_ge (f : I → V) (u : V) (w : I → ℝ) (S : Finset I)
    (hS : spans (K:=K) f u S) : bottleneck w S ≤ g (K:=K) I f u w := by
  unfold g
  exact le_ciSup (Finite.bddAbove_range (fun S : SpanLists (K:=K) I f u => bottleneck w S.val)) (⟨S,hS⟩ : SpanLists (K:=K) I f u)

theorem g_attained (f : I → V) (u : V) (w : I → ℝ)
    (hne : Nonempty (SpanLists (K:=K) I f u)) :
    ∃ S : Finset I, spans (K:=K) f u S ∧ bottleneck w S = g (K:=K) I f u w := by
  letI := hne
  obtain ⟨S,hS⟩ := exists_eq_ciSup_of_finite
    (f := fun S : SpanLists (K:=K) I f u => bottleneck w S.val)
  exact ⟨S.val,S.property,hS⟩

theorem g_le (f : I → V) (u : V) (w : I → ℝ) (L : ℝ)
    (hne : Nonempty (SpanLists (K:=K) I f u))
    (h : ∀ S, spans (K:=K) f u S → bottleneck w S ≤ L) :
    g (K:=K) I f u w ≤ L := by
  obtain ⟨S,hS,he⟩ := g_attained f u w hne
  rw [←he]
  exact h S hS

theorem basis_spans (f : I → V) (u : V) (hu : u≠0) (B : Finset I)
    (hB : IFB.basis (K:=K) I f B) : spans (K:=K) f u B := by
  refine ⟨?_,?_⟩
  · by_contra hn
    have he : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hm : u ∈ Submodule.span K (Set.range (fun j : ↥B => f j.val)) := by rw [hB.2]; trivial
    rw [he] at hm
    have he' : Set.range (fun j : ↥(∅ : Finset I) => f j.val)=∅ := by
      ext x
      simp
    rw [he',Submodule.span_empty,Submodule.mem_bot] at hm
    exact hu hm
  · rw [hB.2]
    trivial

theorem spanLists_nonempty (f : I → V) (u : V) (hu : u≠0)
    (hne : Nonempty (Bases (K:=K) I f)) : Nonempty (SpanLists (K:=K) I f u) := by
  obtain ⟨B⟩ := hne
  exact ⟨⟨B.val,basis_spans f u hu B.val B.property⟩⟩

-- Generic reindexing over an injective map of old labels, not merely
-- equality of the vector sets (which may have duplicate vector labels).
theorem basis_image {I' : Type} [DecidableEq I'] (f : I → V) (f' : I' → V)
    (B : Finset I) (e : I → I') (he : Function.Injective e)
    (hf : ∀ i, f' (e i)=f i) (hB : IFB.basis (K:=K) I f B) :
    IFB.basis (K:=K) I' f' (B.image e) := by
  let e' : ↥B ≃ ↥(B.image e) := Equiv.ofBijective
    (fun i => ⟨e i.val,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (he (congrArg Subtype.val h))
      · intro j
        obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp j.property
        exact ⟨⟨i,hi⟩,Subtype.ext hij⟩)
  have hfun : (fun j : ↥(B.image e) => f' j.val) ∘ e' = fun j : ↥B => f j.val := by
    funext i
    exact hf i.val
  constructor
  · exact (linearIndependent_equiv' e' hfun).mp hB.1
  · have heq : Set.range (fun j : ↥(B.image e) => f' j.val) = Set.range (fun j : ↥B => f j.val) := by
      rw [←hfun,Set.range_comp]
      simp [e'.surjective.range_eq]
    rw [heq,hB.2]

theorem lifted_basis (f : I → V) (u : V) [DecidableEq I] (B : Finset I)
    (hB : IFB.basis (K:=K) I f B) :
    IFB.basis (K:=K) (Option I) (newForm f u) (liftOld B) := by
  exact basis_image f _ B some (Option.some_injective _) (fun _=>rfl) hB

theorem lifted_nonempty (f : I → V) (u : V) [DecidableEq I]
    (hne : Nonempty (Bases (K:=K) I f)) :
    Nonempty (Bases (K:=K) (Option I) (newForm f u)) := by
  obtain ⟨B⟩ := hne
  exact ⟨⟨liftOld B.val,lifted_basis f u B.val B.property⟩⟩

theorem lifted_weight (w : I → ℝ) (a : ℝ) [DecidableEq I] (B : Finset I) :
    weight (newWeight w a) (liftOld B)=weight w B := by
  unfold weight liftOld
  rw [Finset.sum_image]
  · rfl
  · exact (Option.some_injective _).injOn

def coordinateSet (r t : ℕ) : Finset (Fin r ⊕ Fin t) :=
  Finset.univ.image Sum.inl

theorem coordinate_basis (r t : ℕ) (v : Fin t → Fin r → K) :
    IFB.basis (K:=K) (Fin r ⊕ Fin t)
      (Sum.elim (fun i j : Fin r => if j=i then 1 else 0) v) (coordinateSet r t) := by
  let b := Pi.basisFun K (Fin r)
  let e : Fin r ≃ ↥(coordinateSet r t) := Equiv.ofBijective
    (fun i => ⟨Sum.inl i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩) (by
      constructor
      · intro a b h
        exact Sum.inl.inj (congrArg Subtype.val h)
      · intro j
        obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp j.property
        exact ⟨i,Subtype.ext hij⟩)
  have hfun : (fun j : ↥(coordinateSet r t) => Sum.elim (fun i j : Fin r => if j=i then (1:K) else 0) v j.val) ∘ e = b := by
    funext i j
    change (if j=i then (1:K) else 0)=Pi.basisFun K (Fin r) i j
    rw [Pi.basisFun_apply,Pi.single_apply]
  constructor
  · exact (linearIndependent_equiv' e hfun).mp b.linearIndependent
  · have heq : Set.range (fun j : ↥(coordinateSet r t) => Sum.elim (fun i j : Fin r => if j=i then (1:K) else 0) v j.val) = Set.range b := by
      rw [←hfun,Set.range_comp]
      simp [e.surjective.range_eq]
    rw [heq,b.span_eq]

theorem coordinate_nonempty (r t : ℕ) (v : Fin t → Fin r → K) :
    Nonempty (Bases (K:=K) (Fin r ⊕ Fin t)
      (Sum.elim (fun i j : Fin r => if j=i then 1 else 0) v)) :=
  ⟨⟨coordinateSet r t,coordinate_basis r t v⟩⟩

end
end IFBExt

namespace IFBExchange
open Classical Module
open scoped BigOperators
noncomputable section
universe u
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
variable {I : Type} [DecidableEq I]
open IFB Submodule
lemma range_eq_image (f : I→V) (B : Finset I) :
    Set.range (fun j : ↥B=>f j.val) = f '' (B:Set I) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.val,j.property,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,hj⟩,rfl⟩
lemma basis_iff (f : I→V) (B : Finset I) :
    IFB.basis (K:=K) I f B ↔ LinearIndepOn K f (B:Set I) ∧ span K (f '' (B:Set I))=⊤ := by
  unfold IFB.basis LinearIndepOn
  rw [range_eq_image]
  rfl
@[simp] lemma bOf_apply (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B) (i : ↥B) :
    bOf f B hB i=f i.val := by unfold bOf; exact Module.Basis.mk_apply _ _ _
lemma mem_repSupport (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B) (u : V) (i : I) :
    i∈repSupport f B hB u ↔ ∃ hi : i∈B,(bOf f B hB).repr u ⟨i,hi⟩ ≠ 0 := by
  unfold repSupport
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.property,Finsupp.mem_support_iff.mp hj⟩
  · rintro ⟨hi,h⟩
    exact ⟨⟨i,hi⟩,Finsupp.mem_support_iff.mpr h,rfl⟩
lemma repSupport_subset (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B) (u : V) :
    repSupport f B hB u ⊆ B := by
  intro i hi
  exact ((mem_repSupport f B hB u i).mp hi).choose
lemma repSupport_nonempty (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (u : V) (hu : u≠0) : (repSupport f B hB u).Nonempty := by
  by_contra! h
  apply hu
  apply (bOf f B hB).repr.injective
  ext i
  have hi : i.val∉repSupport f B hB u := by rw [h]; simp
  have hz : (bOf f B hB).repr u i=0 := by
    by_contra! hn
    exact hi ((mem_repSupport f B hB u i.val).2 ⟨i.property,hn⟩)
  simpa using hz
lemma support_image_eq (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B) (u : V) :
    (bOf f B hB) '' (↑((bOf f B hB).repr u).support : Set ↥B) =
      f '' (repSupport f B hB u : Set I) := by
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    refine ⟨j.val,(mem_repSupport f B hB u j.val).2 ⟨j.property,Finsupp.mem_support_iff.mp hj⟩,?_⟩
    simp
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hjB,hjv⟩ := (mem_repSupport f B hB u j).mp hj
    refine ⟨⟨j,hjB⟩,Finsupp.mem_support_iff.mpr hjv,?_⟩
    simp
lemma repSupport_spans (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B) (u : V) :
    u ∈ span K (f '' (repSupport f B hB u:Set I)) := by
  rw [← support_image_eq]
  exact (bOf f B hB).mem_span_repr_support u
lemma repSupport_spanList (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B) (u : V) (hu : u≠0) :
    IFB.spans (K:=K) f u (repSupport f B hB u) := by
  refine ⟨repSupport_nonempty f B hB u hu,?_⟩
  rw [range_eq_image]
  exact repSupport_spans f B hB u
lemma repSupport_subset_of_mem_span (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (u : V) (S : Finset I) (hSB : S ⊆ B) (hu : u∈span K (f '' (S:Set I))) :
    repSupport f B hB u ⊆ S := by
  let T : Set ↥B := {i | i.val∈S}
  have he : (bOf f B hB) '' T = f '' (S:Set I) := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.val,hi,by simp⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hSB hi⟩,hi,by simp⟩
  have hh := (bOf f B hB).repr_support_subset_of_mem_span T (he.symm ▸ hu)
  intro i hi
  obtain ⟨hBi,hcoef⟩ := (mem_repSupport f B hB u i).mp hi
  exact hh (Finsupp.mem_support_iff.mpr hcoef)
lemma not_span_erase (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (u : V) (i : I) (hi : i∈repSupport f B hB u) :
    u∉span K (f '' (B.erase i:Set I)) := by
  intro hh
  have hs := repSupport_subset_of_mem_span f B hB u (B.erase i) (Finset.erase_subset _ _) hh
  exact Finset.notMem_erase i B (hs hi)
lemma basis_exchange_of_not_mem (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (i j : I) (hi : i∈B) (hnot : f j ∉ span K (f '' (B.erase i:Set I))) :
    IFB.basis (K:=K) I f (replaceOld B i j) := by
  rw [basis_iff] at hB ⊢
  have hl : LinearIndepOn K f (B.erase i:Set I) :=
    hB.1.mono (by intro x hx; exact Finset.mem_of_mem_erase hx)
  have hBset : (B:Set I) = insert i (B.erase i:Set I) := by
    rw [← Finset.coe_insert,Finset.insert_erase hi]
  have hNewset : (replaceOld B i j:Set I) = insert j (B.erase i:Set I) := by
    simp [replaceOld]
  have hu : f j∈span K (insert (f i) (f '' (B.erase i:Set I))) := by
    rw [← Set.image_insert_eq,hBset.symm,hB.2]
    exact mem_top
  have hx : f i ∈ span K (insert (f j) (f '' (B.erase i:Set I))) :=
    mem_span_insert_exchange hu hnot
  refine ⟨hNewset ▸ hl.insert hnot,?_⟩
  apply top_unique
  rw [← hB.2]
  apply span_le.mpr
  rintro _ ⟨x,hxB,rfl⟩
  rw [hNewset,Set.image_insert_eq]
  by_cases hxi : x=i
  · simpa [hxi] using hx
  · exact subset_span (Set.mem_insert_of_mem _ ⟨x,Finset.mem_erase.mpr ⟨hxi,hxB⟩,rfl⟩)
lemma basis_replaceOld (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (i j : I) (hi : i∈repSupport f B hB (f j)) :
    IFB.basis (K:=K) I f (replaceOld B i j) :=
  basis_exchange_of_not_mem f B hB i j (repSupport_subset f B hB _ hi)
    (not_span_erase f B hB _ i hi)
lemma liftOld_set (B : Finset I) : (liftOld B:Set (Option I)) = some '' (B:Set I) := by
  ext x
  simp only [liftOld,Finset.mem_coe,Finset.mem_image,Set.mem_image]
lemma liftOld_image (f : I→V) (u : V) (B : Finset I) :
    newForm f u '' (liftOld B:Set (Option I)) = f '' (B:Set I) := by
  rw [liftOld_set,Set.image_image]
  rfl
lemma basis_liftOld (f : I→V) (u : V) (B : Finset I) (hB : IFB.basis (K:=K) I f B) :
    IFB.basis (K:=K) (Option I) (newForm f u) (liftOld B) := by
  rw [basis_iff] at hB ⊢
  rw [liftOld_set,Set.image_image]
  exact ⟨LinearIndepOn.image_of_comp some (newForm f u) hB.1,hB.2⟩
lemma liftOld_erase (B : Finset I) (i : I) : (liftOld B).erase (some i) = liftOld (B.erase i) := by
  ext x
  cases x <;> simp [liftOld,Finset.mem_erase]
lemma basis_replaceNew (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (u : V) (i : I) (hi : i∈repSupport f B hB u) :
    IFB.basis (K:=K) (Option I) (newForm f u) (replaceNew B i) := by
  have hBl := basis_liftOld f u B hB
  have hiB := repSupport_subset f B hB u hi
  have hil : some i∈liftOld B := Finset.mem_image.mpr ⟨i,hiB,rfl⟩
  have hn : newForm f u none ∉ span K (newForm f u '' ((liftOld B).erase (some i):Set (Option I))) := by
    rw [liftOld_erase,liftOld_image]
    exact not_span_erase f B hB u i hi
  have h := basis_exchange_of_not_mem (newForm f u) (liftOld B) hBl (some i) none hil hn
  simpa [replaceOld,replaceNew,liftOld_erase] using h
lemma weight_replaceOld (w : I→ℝ) (B : Finset I) (i j : I) (hi : i∈B) (hj : j∉B) :
    weight w (replaceOld B i j) = weight w B-w i+w j := by
  unfold weight replaceOld
  rw [Finset.sum_insert (fun h=>hj (Finset.mem_of_mem_erase h))]
  have hh := Finset.sum_erase_add B w hi
  linarith
lemma weight_liftOld (w : I→ℝ) (a : ℝ) (B : Finset I) :
    weight (newWeight w a) (liftOld B) = weight w B := by
  unfold weight liftOld
  rw [Finset.sum_image (fun a b _ _ h => Option.some.inj h)]
  rfl
lemma weight_replaceNew (w : I→ℝ) (a : ℝ) (B : Finset I) (i : I) (hi : i∈B) :
    weight (newWeight w a) (replaceNew B i) = weight w B-w i+a := by
  unfold replaceNew weight
  rw [Finset.sum_insert (by simp [liftOld])]
  have hh := weight_liftOld w a (B.erase i)
  unfold weight at hh
  rw [hh]
  change a + ∑ j∈B.erase i,w j = _
  have hs := Finset.sum_erase_add B w hi
  linarith

lemma mem_span_erase_of_not_support (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (u : V) (i : I) (hi : i∉repSupport f B hB u) :
    u∈span K (f '' (B.erase i:Set I)) := by
  have hs : repSupport f B hB u ⊆ B.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun h=>hi (h ▸ hj),repSupport_subset f B hB u hj⟩
  exact (span_mono (Set.image_mono (show (repSupport f B hB u:Set I) ⊆ (B.erase i:Set I) from hs)))
    (repSupport_spans f B hB u)
lemma support_basis_vector (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (j : I) (hj : j∈B) : repSupport f B hB (f j)={j} := by
  unfold repSupport
  rw [← bOf_apply f B hB ⟨j,hj⟩,Module.Basis.repr_self]
  rw [Finsupp.support_single _ (one_ne_zero : (1:K)≠0),Finset.map_singleton]
  rfl
lemma weight_replaceOld_of_support (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (w : I→ℝ) (i j : I) (hi : i∈repSupport f B hB (f j)) :
    weight w (replaceOld B i j) = weight w B-w i+w j := by
  by_cases hj : j∈B
  · rw [support_basis_vector f B hB j hj,Finset.mem_singleton] at hi
    subst i
    unfold replaceOld
    rw [Finset.insert_erase hj]
    ring
  · exact weight_replaceOld w B i j (repSupport_subset f B hB _ hi) hj
lemma span_hits_support (f : I→V) (B : Finset I) (hB : IFB.basis (K:=K) I f B)
    (S : Finset I) (i : I) (hi : i∈B) (hu : f i∈span K (f '' (S:Set I))) :
    ∃ j∈S,i∈repSupport f B hB (f j) := by
  by_contra! h
  have hmem : span K (f '' (S:Set I)) ≤ span K (f '' (B.erase i:Set I)) := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact mem_span_erase_of_not_support f B hB (f j) i (h j hj)
  have hi' : i∈repSupport f B hB (f i) := by rw [support_basis_vector f B hB i hi]; simp
  exact not_span_erase f B hB (f i) i hi' (hmem hu)

end
end IFBExchange


noncomputable section
namespace IFBThreshold
open Classical Module IFB
universe u
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
variable {I : Type} [Fintype I] (f : I → V) (w : I → ℝ)
variable (B : Finset I) (hB : basis (K:=K) I f B)

theorem mem_support_iff (x : V) (i : ↥B) :
    i.val ∈ repSupport f B hB x ↔ (bOf f B hB).repr x i ≠ 0 := by
  simp [repSupport, Finsupp.mem_support_iff]

theorem support_member (x : V) {i : I} (hi : i ∈ repSupport f B hB x) : i ∈ B := by
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
  exact hj ▸ j.property

theorem bOf_apply (i : ↥B) : bOf f B hB i = f i.val := by
  simp [bOf]

theorem old_threshold
    (hex : ∀ i j, i ∈ B → j ∉ B → i ∈ repSupport f B hB (f j) →
        basis (K:=K) I f (replaceOld B i j))
    (hopt : ∀ C, basis (K:=K) I f C → weight w C ≤ weight w B)
    (j i : I) (hi : i ∈ repSupport f B hB (f j)) : w j ≤ w i := by
  classical
  have hiB := support_member f B hB (f j) hi
  by_cases hj : j ∈ B
  · have hh := (mem_support_iff f B hB (f j) ⟨i,hiB⟩).mp hi
    rw [← bOf_apply f B hB ⟨j,hj⟩, Basis.repr_self] at hh
    by_cases e : j = i
    · simp [e]
    · exfalso
      apply hh
      exact Finsupp.single_eq_of_ne (fun ee => e (congrArg Subtype.val ee).symm)
  · have h := hopt _ (hex i j hiB hj hi)
    have hnot : j ∉ B.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    rw [weight, replaceOld, Finset.sum_insert hnot,
      Finset.sum_erase_eq_sub hiB] at h
    change w j + (weight w B - w i) ≤ weight w B at h
    linarith

theorem span_threshold
    (ht : ∀ j i, i ∈ repSupport f B hB (f j) → w j ≤ w i)
    (S : Finset I) (hS : spans (K:=K) f x S)
    (i : ↥B) (hi : (bOf f B hB).repr x i ≠ 0) :
    bottleneck w S ≤ w i.val := by
  classical
  by_contra hn
  have hlt : w i.val < bottleneck w S := lt_of_not_ge hn
  have hz : ∀ j : ↥S, (bOf f B hB).repr (f j.val) i = 0 := by
    intro j
    by_contra h
    have hh := ht j.val i.val ((mem_support_iff f B hB (f j.val) i).mpr h)
    have hmin : bottleneck w S ≤ w j.val := ciInf_le (Finite.bddBelow_range _) j
    linarith
  have allzero : ∀ y ∈ Submodule.span K (Set.range (fun j : ↥S => f j.val)),
      (bOf f B hB).repr y i = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact hz j
    | zero => simp
    | add x y hx hy ihx ihy => simp [ihx, ihy]
    | smul a x hx ih => simp [ih]
  exact hi (allzero x hS.2)

theorem bottleneck_eq
    (x : V) (hs : spans (K:=K) f x (repSupport f B hB x))
    (ht : ∀ j i, i ∈ repSupport f B hB (f j) → w j ≤ w i) :
    bottleneck w (repSupport f B hB x) = g (K:=K) I f x w := by
  classical
  let S : SpanLists (K:=K) I f x := ⟨_,hs⟩
  letI : Nonempty (SpanLists (K:=K) I f x) := ⟨S⟩
  letI : Nonempty ↥(repSupport f B hB x) := hs.1.to_subtype
  apply le_antisymm
  · exact le_ciSup (f := fun T : SpanLists (K:=K) I f x => bottleneck w T.val) (Finite.bddAbove_range _) S
  · apply ciSup_le
    intro T
    apply le_ciInf
    intro i
    let ii : ↥B := ⟨i.val,support_member f B hB x i.property⟩
    exact span_threshold f w B hB ht T.val T.property ii
      ((mem_support_iff f B hB x ii).mp i.property)

theorem lower
    (x : V) (a : ℝ) (hs : spans (K:=K) f x (repSupport f B hB x))
    (hex : ∀ i j, i ∈ B → j ∉ B → i ∈ repSupport f B hB (f j) →
        basis (K:=K) I f (replaceOld B i j))
    (hopt : best (K:=K) I f w = weight w B)
    (hnew : ∀ i ∈ repSupport f B hB x, basis (K:=K) (Option I) (newForm f x) (replaceNew B i))
    (hlift : basis (K:=K) (Option I) (newForm f x) (liftOld B)) :
    max (a - g (K:=K) I f x w) 0 ≤ best (K:=K) (Option I) (newForm f x) (newWeight w a) - best (K:=K) I f w := by
  classical
  have ht := old_threshold f w B hB hex (fun C hC =>
    (le_ciSup (f := fun C : Bases (K:=K) I f => weight w C.val)
      (Finite.bddAbove_range _) ⟨C,hC⟩).trans_eq hopt)
  have he := bottleneck_eq f w B hB x hs ht
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image (repSupport f B hB x) w hs.1
  letI : Nonempty ↥(repSupport f B hB x) := hs.1.to_subtype
  have hm' : bottleneck w (repSupport f B hB x) = w i := by
    apply le_antisymm
    · exact ciInf_le (f := fun j : ↥(repSupport f B hB x) => w j.val) (Finite.bddBelow_range _) ⟨i,hi⟩
    · exact le_ciInf (fun j => hm j j.property)
  have h := le_ciSup (f := fun C : Bases (K:=K) (Option I) (newForm f x) =>
    weight (newWeight w a) C.val) (Finite.bddAbove_range _) ⟨replaceNew B i,hnew i hi⟩
  have h' := le_ciSup (f := fun C : Bases (K:=K) (Option I) (newForm f x) =>
    weight (newWeight w a) C.val) (Finite.bddAbove_range _) ⟨liftOld B,hlift⟩
  have hiB := support_member f B hB x hi
  have hnot : none ∉ liftOld (B.erase i) := by simp [liftOld]
  have lift_weight (C : Finset I) : weight (newWeight w a) (liftOld C) = weight w C := by
    unfold weight liftOld
    rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rfl
  change weight (newWeight w a) (replaceNew B i) ≤ _ at h
  rw [replaceNew, weight, Finset.sum_insert hnot] at h
  change a + weight (newWeight w a) (liftOld (B.erase i)) ≤ _ at h
  rw [lift_weight, weight, Finset.sum_erase_eq_sub hiB] at h
  change a + (weight w B - w i) ≤ best (K:=K) (Option I) (newForm f x) (newWeight w a) at h
  change weight (newWeight w a) (liftOld B) ≤ best (K:=K) (Option I) (newForm f x) (newWeight w a) at h'
  rw [lift_weight] at h'
  rw [hopt, ← he, hm']
  exact max_le (by linarith) (by linarith)
end IFBThreshold
end


namespace IFBUpper
open Classical IFB Module Submodule
open scoped BigOperators
universe u
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def pull (N : Finset (Option I)) : Finset I := Finset.univ.filter (fun j=>some j∈N)
theorem mem_pull (N : Finset (Option I)) (j : I) : j∈pull N ↔ some j∈N := by simp [pull]
theorem none_not_lift (L : Finset I) : none ∉ liftOld L := by simp [liftOld]
theorem lift_pull_erase (N : Finset (Option I)) :
    liftOld (pull N)=N.erase none := by
  ext j
  cases j <;> simp [liftOld,mem_pull]
theorem lift_pull (N : Finset (Option I)) (hn : none ∉ N) : liftOld (pull N)=N := by
  rw [lift_pull_erase,Finset.erase_eq_of_notMem hn]
theorem insert_lift_pull (N : Finset (Option I)) (hn : none∈N) :
    insert none (liftOld (pull N))=N := by
  rw [lift_pull_erase,Finset.insert_erase hn]
theorem weight_lift (w : I→ℝ) (a : ℝ) (L : Finset I) :
    weight (newWeight w a) (liftOld L)=weight w L := by
  unfold weight liftOld
  rw [Finset.sum_image (fun i _ j _ h=>Option.some.inj h)]
  rfl

theorem image_eq_range {J : Type} (f : J→V) (L : Finset J) :
    f '' (↑L : Set J)=Set.range (fun j : ↥L=>f j.val) := by
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,hj⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j.val,j.property,rfl⟩

theorem basis_iff (f : I→V) (L : Finset I) :
    basis (K:=K) I f L ↔ LinearIndepOn K f (↑L : Set I) ∧
      span K (f '' (↑L : Set I))=⊤ := by
  unfold basis LinearIndepOn
  rw [image_eq_range]
  rfl

theorem image_lift (f : I→V) (u : V) (L : Finset I) :
    newForm f u '' (↑(liftOld L) : Set (Option I)) = f '' (↑L : Set I) := by
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨some i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩

theorem lift_li (f : I→V) (u : V) (L : Finset I)
    (h : LinearIndepOn K (newForm f u) (↑(liftOld L) : Set (Option I))) :
    LinearIndepOn K f (↑L : Set I) := by
  let e : ↥L→↥(liftOld L) := fun j=>⟨some j.val, Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩⟩
  have he : Function.Injective e := fun i j hij=>Subtype.ext (Option.some.inj (congrArg Subtype.val hij))
  exact h.comp e he

theorem pull_basis_none_absent (f : I→V) (u : V) (N : Finset (Option I))
    (hN : basis (K:=K) (Option I) (newForm f u) N) (hn : none∉N) :
    basis (K:=K) I f (pull N) := by
  have hh := (basis_iff (newForm f u) N).mp hN
  rw [←lift_pull N hn] at hh
  apply (basis_iff f (pull N)).mpr
  exact ⟨lift_li f u _ hh.1, by simpa only [image_lift] using hh.2⟩

theorem pull_insert_data (f : I→V) (u : V) (N : Finset (Option I))
    (hN : basis (K:=K) (Option I) (newForm f u) N) (hn : none∈N) :
    LinearIndepOn K f (↑(pull N) : Set I) ∧
    u ∉ span K (f '' (↑(pull N) : Set I)) ∧
    span K (insert u (f '' (↑(pull N) : Set I)))=⊤ := by
  have hh := (basis_iff (newForm f u) N).mp hN
  rw [←insert_lift_pull N hn,Finset.coe_insert,Set.image_insert_eq] at hh
  have hli := (linearIndepOn_insert (f:=newForm f u) (show none∉(↑(liftOld (pull N)) : Set (Option I)) from none_not_lift _)).mp hh.1
  rw [image_lift] at hli hh
  exact ⟨lift_li f u _ hli.1,hli.2,hh.2⟩

theorem choose_exchange (f : I→V) (u : V) (L S : Finset I)
    (hli : LinearIndepOn K f (↑L : Set I))
    (hu : u∉span K (f '' (↑L : Set I)))
    (htop : span K (insert u (f '' (↑L : Set I)))=⊤)
    (hs : spans (K:=K) f u S) :
    ∃ j∈S, j∉L ∧ basis (K:=K) I f (insert j L) := by
  have hex : ∃ j∈S, f j ∉ span K (f '' (↑L : Set I)) := by
    by_contra! h
    apply hu
    have hle : span K (f '' (↑S : Set I)) ≤ span K (f '' (↑L : Set I)) := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact h j hj
    apply hle
    rw [image_eq_range]
    exact hs.2
  obtain ⟨j,hj,hjout⟩ := hex
  have hnot : j∉L := fun h => hjout (subset_span ⟨j,h,rfl⟩)
  refine ⟨j,hj,hnot,(basis_iff f (insert j L)).mpr ?_⟩
  rw [Finset.coe_insert,Set.image_insert_eq]
  refine ⟨hli.insert hjout,?_⟩
  have hjtop : f j ∈ span K (insert u (f '' (↑L : Set I))) := by rw [htop]; trivial
  have hu' := mem_span_insert_exchange hjtop hjout
  apply top_unique
  rw [← htop]
  apply span_le.mpr
  intro x hx
  rcases hx with rfl|hx
  · exact hu'
  · exact subset_span (Set.mem_insert_of_mem _ hx)

theorem upper_weight (f : I→V) (u : V) (w : I→ℝ) (a g₀ best₀ : ℝ)
    (S : Finset I) (hs : spans (K:=K) f u S) (hS : ∀ j∈S,g₀≤ w j)
    (hbest : ∀ B : Finset I, basis (K:=K) I f B → weight w B≤ best₀)
    (N : Finset (Option I)) (hN : basis (K:=K) (Option I) (newForm f u) N) :
    weight (newWeight w a) N ≤ best₀+max (a-g₀) 0 := by
  by_cases hn : none∈N
  · let L := pull N
    have hd := pull_insert_data f u N hN hn
    obtain ⟨j,hj,hjout,hB⟩ := choose_exchange f u L S hd.1 hd.2.1 hd.2.2 hs
    have hwt : weight (newWeight w a) N=a+weight w L := by
      rw [←insert_lift_pull N hn]
      unfold weight
      rw [Finset.sum_insert (none_not_lift L)]
      change a+weight (newWeight w a) (liftOld L)=_
      rw [weight_lift]
      rfl
    have hwt' : weight w (insert j L)=w j+weight w L := by
      unfold weight
      rw [Finset.sum_insert hjout]
    have hb := hbest (insert j L) hB
    rw [hwt'] at hb
    rw [hwt]
    linarith [hS j hj,le_max_left (a-g₀) (0:ℝ)]
  · have hb := hbest (pull N) (pull_basis_none_absent f u N hN hn)
    rw [← lift_pull N hn,weight_lift]
    linarith [le_max_right (a-g₀) (0:ℝ)]

end
end IFBUpper
namespace IFBFinish
open Classical Module IFB
noncomputable section
universe u
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
variable {I : Type} [Fintype I]

theorem finish (f : I → V) (u : V) (w : I → ℝ) (a : ℝ)
    (hu : u≠0) (hne : Nonempty (Bases (K:=K) I f)) :
    best (K:=K) (Option I) (newForm f u) (newWeight w a) - best (K:=K) I f w =
      max (a-g (K:=K) I f u w) 0 := by
  obtain ⟨B,hB,hopt⟩ := IFBExt.best_attained f w hne
  have hlo := IFBThreshold.lower f w B hB u a
    (IFBExchange.repSupport_spanList f B hB u hu)
    (fun i j _ _ hi => IFBExchange.basis_replaceOld f B hB i j hi)
    hopt.symm (fun i hi => IFBExchange.basis_replaceNew f B hB u i hi)
    (IFBExt.lifted_basis f u B hB)
  obtain ⟨S,hs,hg⟩ := IFBExt.g_attained f u w (IFBExt.spanLists_nonempty f u hu hne)
  have hS : ∀ j∈S,g (K:=K) I f u w≤w j := by
    intro j hj
    rw [←hg]
    exact IFBExt.bottleneck_le w S j hj
  have hup := IFBExt.best_le (newForm f u) (newWeight w a)
    (best (K:=K) I f w+max (a-g (K:=K) I f u w) 0)
    (IFBExt.lifted_nonempty f u hne)
    (fun N hN => IFBUpper.upper_weight f u w a _ _ S hs hS (fun B hB => IFBExt.best_ge f w B hB) N hN)
  exact le_antisymm (by linarith) hlo
end
end IFBFinish


theorem InsertingFormBasisWeight : (
∀ (K : Type*) [_root_.Field K] (r t : _root_.Nat),
  let Row := _root_.Fin r
  let Tap := _root_.Fin t
  let Old := _root_.Sum Row Tap
  let Form := Row → K
  let Point := _root_.Real × _root_.Real
  let Pair := Point × _root_.Real
  let affine (a : Pair) (P : Point) : _root_.Real :=
    a.1.1 * P.1 + a.1.2 * P.2 + a.2
  ∀ (v : Tap → Form) (u : Form) (C : Old → Pair) (A : Pair),
    (∀ j, v j ≠ 0) → u ≠ 0 →
    (∀ j i, v j i ≠ 0 → (C (_root_.Sum.inr j)).2 < (C (_root_.Sum.inl i)).2) →
    (∀ i, u i ≠ 0 → A.2 < (C (_root_.Sum.inl i)).2) →
    let oldForm : Old → Form :=
      _root_.Sum.elim (fun i j => if j = i then 1 else 0) v
    let newForm : _root_.Option Old → Form := fun j => _root_.Option.elim j u oldForm
    let newPair : _root_.Option Old → Pair := fun j => _root_.Option.elim j A C
    let basis (I : Type) (f : I → Form) (B : _root_.Finset I) : Prop :=
      _root_.LinearIndependent K (fun j : ↥B => f j.val) ∧
        _root_.Submodule.span K (_root_.Set.range (fun j : ↥B => f j.val)) = ⊤
    let best (I : Type) (f : I → Form) (a : I → Pair) (P : Point) : _root_.Real :=
      ⨆ B : {B : _root_.Finset I // basis I f B},
        _root_.Finset.sum B.val (fun j => affine (a j) P)
    let g (P : Point) : _root_.Real :=
      ⨆ S : {S : _root_.Finset Old // S.Nonempty ∧
        u ∈ _root_.Submodule.span K (_root_.Set.range (fun j : ↥S => oldForm j.val))},
        ⨅ j : ↥S.val, affine (C j.val) P
    ∀ P : Point,
      best (_root_.Option Old) newForm newPair P - best Old oldForm C P =
        _root_.Max.max (affine A P - g P) 0
) :=
(by
  intro K _ r t
  dsimp only
  intro v u C A hv hu hvC huC
  intro P
  let f : Fin r ⊕ Fin t → Fin r → K := Sum.elim (fun i j => if j=i then 1 else 0) v
  let w : Fin r ⊕ Fin t → ℝ := fun j => (C j).1.1*P.1+(C j).1.2*P.2+(C j).2
  let a : ℝ := A.1.1*P.1+A.1.2*P.2+A.2
  let z : Option (Fin r ⊕ Fin t) → ℝ :=
    fun j => (j.elim A C).1.1*P.1+(j.elim A C).1.2*P.2+(j.elim A C).2
  have hz : z = IFB.newWeight w a := by
    funext j
    cases j <;> rfl
  change IFB.best (K:=K) (Option (Fin r ⊕ Fin t)) (IFB.newForm f u) z -
    IFB.best (K:=K) (Fin r ⊕ Fin t) f w = max (a-IFB.g (K:=K) (Fin r ⊕ Fin t) f u w) 0
  rw [hz]
  exact IFBFinish.finish f u w a hu (IFBExt.coordinate_nonempty r t v))
