import Mathlib
import Proofs.SparseCompaction

set_option maxHeartbeats 2000000

set_option maxRecDepth 4000
namespace LongerColumn
open scoped BigOperators Classical
def contribution (C p q : Nat) := p/C + if q < p%C then 1 else 0

theorem contribution_spec (C p q k : Nat) (hC : 0<C) (hq : q<C) :
    k*C+q<p ↔ k<contribution C p q := by
  have hp := Nat.div_add_mod p C
  have hr := Nat.mod_lt p hC
  unfold contribution
  by_cases h : q<p%C
  · rw [if_pos h]
    constructor
    · intro hlt
      by_contra! hge
      have hh := Nat.mul_le_mul_right C hge
      nlinarith
    · intro hlt
      have hh := Nat.mul_le_mul_right C (show k≤p/C by omega)
      nlinarith
  · rw [if_neg h, Nat.add_zero]
    constructor
    · intro hlt
      by_contra! hge
      have hh := Nat.mul_le_mul_right C hge
      nlinarith
    · intro hlt
      have hh := Nat.mul_le_mul_right C (show k+1≤p/C by omega)
      nlinarith [Nat.zero_le (p%C)]

theorem contribution_bound (C K p q : Nat) (hC : 0<C) (hp : p≤C*K) (hq : q<C) :
    contribution C p q ≤ K := by
  by_contra! ht
  have h := (contribution_spec C p q K hC hq).mpr ht
  nlinarith

theorem card_prefix (K m : Nat) (hm : m≤K) :
    (Finset.univ.filter (fun k : Fin K => k.val < m)).card = m := by
  by_cases he : m=K
  · subst m
    have hf : Finset.univ.filter (fun k : Fin K => k.val < K) = Finset.univ := by
      ext i; simp [i.isLt]
    rw [hf]; simp
  · let j : Fin K := ⟨m,by omega⟩
    have hf : Finset.univ.filter (fun k : Fin K => k.val < m) = Finset.Iio j := by
      ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
      rfl
    rw [hf,Fin.card_Iio]

theorem contribution_card (C K p : Nat) (q : Fin C) (hp : p≤C*K) :
    (Finset.univ.filter (fun k : Fin K => k.val*C+q.val<p)).card =
      contribution C p q.val := by
  have hC : 0<C := by have := q.isLt; omega
  have he : (Finset.univ.filter (fun k : Fin K => k.val*C+q.val<p)) =
      Finset.univ.filter (fun k : Fin K => k.val < contribution C p q.val) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact contribution_spec C p q.val k.val hC q.isLt
  rw [he]
  exact card_prefix _ _ (contribution_bound C K p q.val hC hp q.isLt)

def newCount {C : Nat} (p : Fin C → Nat) (q : Fin C) :=
  ∑ a : Fin C, contribution C (p a) q.val

theorem newCount_bound {C K : Nat} (p : Fin C → Nat) (hp : ∀ a, p a ≤ C*K) (q : Fin C) :
    newCount p q ≤ C*K := by
  unfold newCount
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => contribution_bound C K (p a) q.val (by have := q.isLt; omega) (hp a) q.isLt)
  simpa using h

theorem newCount_diff {C : Nat} (p : Fin C → Nat) (q q' : Fin C) :
    newCount p q ≤ newCount p q' + C := by
  unfold newCount
  have h : ∀ a : Fin C, contribution C (p a) q.val ≤ contribution C (p a) q'.val + 1 := by
    intro a
    unfold contribution
    split <;> split <;> omega
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => h a)
  simpa [Finset.sum_add_distrib] using hh

def newEquiv (C K : Nat) : Fin C × (Fin C × Fin K) ≃ Fin (C*(C*K)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def oldEquiv (C K : Nat) : Fin C × (Fin K × Fin C) ≃ Fin (C*(C*K)) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by rw [Nat.mul_comm K C]))

def tripleRotate (C K : Nat) : Fin C × (Fin C × Fin K) ≃ Fin C × (Fin K × Fin C) where
  toFun x := (x.2.1,x.2.2,x.1)
  invFun x := (x.2.2,x.1,x.2.1)
  left_inv := by intro x; rcases x with ⟨a,b,c⟩; rfl
  right_inv := by intro x; rcases x with ⟨a,b,c⟩; rfl

def permP (C K : Nat) : Equiv.Perm (Fin (C*(C*K))) :=
  (newEquiv C K).symm.trans ((tripleRotate C K).trans (oldEquiv C K))

@[simp] theorem P_spec (C K : Nat) (q a : Fin C) (k : Fin K) :
    permP C K (newEquiv C K (q,a,k)) = oldEquiv C K (a,k,q) := by
  simp [permP,tripleRotate]

theorem newIndex_val (C K : Nat) (q a : Fin C) (k : Fin K) :
    (newEquiv C K (q,a,k)).val = q.val*(C*K)+a.val*K+k.val := by
  simp [newEquiv,finProdFinEquiv]; ring

theorem oldIndex_val (C K : Nat) (a : Fin C) (k : Fin K) (q : Fin C) :
    (oldEquiv C K (a,k,q)).val = a.val*(C*K)+k.val*C+q.val := by
  simp [oldEquiv,finProdFinEquiv,finCongr]; ring

def rowEquiv (C R : Nat) : Fin R × Fin C ≃ Fin (C*R) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

def colEquiv (C R : Nat) : Fin C × Fin R ≃ Fin (C*R) := finProdFinEquiv

def permQ (C R : Nat) : Equiv.Perm (Fin (C*R)) :=
  (rowEquiv C R).symm.trans ((Equiv.prodComm _ _).trans (colEquiv C R))

@[simp] theorem Q_spec (C R : Nat) (r : Fin R) (q : Fin C) :
    permQ C R (rowEquiv C R (r,q)) = colEquiv C R (q,r) := by simp [permQ]

theorem rowIndex_val (C R : Nat) (r : Fin R) (q : Fin C) :
    (rowEquiv C R (r,q)).val = r.val*C+q.val := by
  simp [rowEquiv,finProdFinEquiv,finCongr]; ring

theorem colIndex_val (C R : Nat) (q : Fin C) (r : Fin R) :
    (colEquiv C R (q,r)).val = q.val*R+r.val := by
  simp [colEquiv,finProdFinEquiv]; ring

theorem newCount_card {C K : Nat} (p : Fin C → Nat) (hp : ∀ a, p a ≤ C*K) (q : Fin C) :
    (Finset.univ.filter (fun ak : Fin C × Fin K => ak.2.val*C+q.val<p ak.1)).card =
      newCount p q := by
  rw [Finset.card_filter,Fintype.sum_prod_type]
  unfold newCount
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.card_filter]
  exact contribution_card C K (p a) q (hp a)

theorem newCount_range {C K : Nat} (hC : 0<C) (p : Fin C → Nat) (hp : ∀ a, p a ≤ C*K) :
    ∃ lo hi : Nat, lo≤hi ∧ hi≤C*K ∧ hi-lo≤C ∧
      ∀ q : Fin C, lo≤newCount p q ∧ newCount p q≤hi := by
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0,hC⟩,Finset.mem_univ _⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image Finset.univ (newCount p) hne
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image Finset.univ (newCount p) hne
  refine ⟨newCount p a,newCount p b,hmin b hb,newCount_bound p hp b,?_,?_⟩
  · have h := newCount_diff p b a
    omega
  · intro q; exact ⟨hmin q (Finset.mem_univ _),hmax q (Finset.mem_univ _)⟩

def rowLow {C : Nat} (hC : 0<C) (p : Fin C → Nat) (i : Nat) : Prop :=
  i/C < newCount p ⟨i%C,Nat.mod_lt _ hC⟩

theorem disorder_window {C K : Nat} (hC : 0<C) (p : Fin C → Nat)
    (hp : ∀ a,p a≤C*K) :
    ∃ lo hi : Nat, lo≤hi ∧ hi≤C*(C*K) ∧ hi-lo≤C*C ∧
      (∀ i, i < lo → rowLow hC p i) ∧
      (∀ i, hi ≤ i → ¬rowLow hC p i) := by
  obtain ⟨mn,mx,hm,hmx,hd,hh⟩ := newCount_range hC p hp
  refine ⟨C*mn,C*mx,Nat.mul_le_mul_left C hm,Nat.mul_le_mul_left C hmx,?_,?_,?_⟩
  · rw [← Nat.mul_sub]
    exact Nat.mul_le_mul_left C hd
  · intro i hi
    unfold rowLow
    apply lt_of_lt_of_le _ (hh _).1
    apply (Nat.div_lt_iff_lt_mul hC).mpr
    simpa [Nat.mul_comm] using hi
  · intro i hi hh'
    unfold rowLow at hh'
    have h := lt_of_lt_of_le hh' (hh _).2
    have hf := (Nat.div_lt_iff_lt_mul hC).mp h
    rw [Nat.mul_comm] at hf
    omega

/-- Explicit actual old-column prefix and rotated new-column predicate. -/
def oldLow {C K : Nat} (p : Fin C → Nat) (i : Fin (C*(C*K))) : Prop :=
  let a := (oldEquiv C K).symm i
  a.2.1.val*C+a.2.2.val < p a.1

theorem rotate_column_low {C K : Nat} (p : Fin C → Nat) (q a : Fin C) (k : Fin K) :
    oldLow p (permP C K (newEquiv C K (q,a,k))) ↔ k.val*C+q.val<p a := by
  simp [oldLow,P_spec]

theorem rotated_column_count {C K : Nat} (p : Fin C → Nat) (hp : ∀ a,p a≤C*K) (q : Fin C) :
    (Finset.univ.filter (fun ak : Fin C × Fin K =>
      oldLow p (permP C K (newEquiv C K (q,ak.1,ak.2))))).card = newCount p q := by
  classical
  have he : (Finset.univ.filter (fun ak : Fin C × Fin K => oldLow p (permP C K (newEquiv C K (q,ak.1,ak.2))))) =
      Finset.univ.filter (fun ak : Fin C × Fin K => ak.2.val*C+q.val<p ak.1) := by
    ext ak; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact rotate_column_low p q ak.1 ak.2
  rw [he]
  exact newCount_card p hp q


def sortedNewLow {C R : Nat} (p : Fin C → Nat) (i : Fin (C*R)) : Prop :=
  let qr := (colEquiv C R).symm i
  qr.2.val < newCount p qr.1

theorem read_by_rows {C R : Nat} (p : Fin C → Nat) (r : Fin R) (q : Fin C) :
    sortedNewLow p (permQ C R (rowEquiv C R (r,q))) ↔ r.val < newCount p q := by
  simp [sortedNewLow]

theorem rowLow_at_index {C R : Nat} (hC : 0<C) (p : Fin C → Nat) (r : Fin R) (q : Fin C) :
    rowLow hC p (rowEquiv C R (r,q)).val ↔ r.val < newCount p q := by
  unfold rowLow
  rw [rowIndex_val]
  have hm : (r.val*C+q.val)%C=q.val := by
    rw [Nat.mul_comm r.val C,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt q.isLt]
  have hd : (r.val*C+q.val)/C = r.val := by
    rw [Nat.mul_comm r.val C,Nat.mul_add_div hC,Nat.div_eq_of_lt q.isLt,Nat.add_zero]
  have he : (⟨(r.val*C+q.val)%C,Nat.mod_lt _ hC⟩ : Fin C) = q := Fin.ext hm
  rw [hd,he]

theorem actual_read_window {C K : Nat} (hC : 0<C) (p : Fin C → Nat)
    (hp : ∀ a,p a≤C*K) :
    ∃ lo hi : Nat, lo≤hi ∧ hi≤C*(C*K) ∧ hi-lo≤C*C ∧
      (∀ i : Fin (C*(C*K)), i.val < lo → sortedNewLow p (permQ C (C*K) i)) ∧
      (∀ i : Fin (C*(C*K)), hi ≤ i.val → ¬ sortedNewLow p (permQ C (C*K) i)) := by
  obtain ⟨lo,hi,hlo,hhi,hd,hbefore,hafter⟩ := disorder_window hC p hp
  refine ⟨lo,hi,hlo,hhi,hd,?_,?_⟩
  · intro i hi'
    obtain ⟨⟨r,q⟩,rfl⟩ := (rowEquiv C (C*K)).surjective i
    exact (read_by_rows p r q).mpr ((rowLow_at_index hC p r q).mp (hbefore _ hi'))
  · intro i hi' hh
    obtain ⟨⟨r,q⟩,rfl⟩ := (rowEquiv C (C*K)).surjective i
    exact hafter _ hi' ((rowLow_at_index hC p r q).mpr ((read_by_rows p r q).mp hh))

theorem threshold_prefix {R : Nat} {α : Type*} [LinearOrder α]
    (f : Fin R → α) (hf : Monotone f) (v : α) (i : Fin R) :
    f i < v ↔ i.val < (Finset.univ.filter (fun j => f j<v)).card := by
  constructor
  · intro hi
    have hs : Finset.univ.filter (fun j : Fin R => j.val < i.val+1) ⊆
        Finset.univ.filter (fun j => f j<v) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hf (show j ≤ i from by change j.val ≤ i.val; omega)) hi⟩
    have hc := Finset.card_le_card hs
    rw [card_prefix R (i.val+1) (by omega)] at hc
    omega
  · intro hi
    by_contra! hneg
    have hs : Finset.univ.filter (fun j => f j<v) ⊆ Finset.univ.filter (fun j : Fin R => j.val < i.val) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra! hj'
      exact (not_lt_of_ge (hneg.trans (hf (show i ≤ j from hj')))) (Finset.mem_filter.mp hj).2
    have hc := Finset.card_le_card hs
    rw [card_prefix R i.val (by omega)] at hc
    omega

theorem rotated_column_count_fin {C K : Nat} (p : Fin C → Nat) (hp : ∀ a,p a≤C*K) (q : Fin C) :
    (Finset.univ.filter (fun r : Fin (C*K) =>
      oldLow p (permP C K (colEquiv C (C*K) (q,r))))).card = newCount p q := by
  rw [← rotated_column_count p hp q, Finset.card_filter,Finset.card_filter]
  refine Fintype.sum_equiv (finProdFinEquiv.symm : Fin (C*K) ≃ Fin C × Fin K) _ _ ?_
  intro r
  obtain ⟨⟨a,k⟩,rfl⟩ := (finProdFinEquiv : Fin C × Fin K ≃ Fin (C*K)).surjective r
  simp [newEquiv,colEquiv]
  split <;> simp_all

theorem oldLow_iff_threshold {C K : Nat} {α : Type*} [LinearOrder α]
    (old : Fin (C*(C*K)) → α) (v : α)
    (hmono : ∀ a : Fin C, Monotone (fun r : Fin (C*K) => old (colEquiv C (C*K) (a,r)))) :
    let p : Fin C → Nat := fun a => (Finset.univ.filter (fun r : Fin (C*K) => old (colEquiv C (C*K) (a,r)) < v)).card
    ∀ i, old i < v ↔ oldLow p i := by
  intro p i
  obtain ⟨⟨a,k,q⟩,rfl⟩ := (oldEquiv C K).surjective i
  let r : Fin (C*K) := finCongr (Nat.mul_comm K C) (finProdFinEquiv (k,q))
  have hr : r.val = k.val*C+q.val := by simp [r,finCongr,finProdFinEquiv]; ring
  have he : oldEquiv C K (a,k,q) = colEquiv C (C*K) (a,r) := by
    apply Fin.ext
    rw [oldIndex_val,colIndex_val,hr]
    omega
  have hh := threshold_prefix _ (hmono a) v r
  rw [← he] at hh
  simp only [oldLow,Equiv.symm_apply_apply]
  rw [← hr]
  exact hh

theorem second_column_counts {C K : Nat} {α : Type*} [LinearOrder α]
    (old sorted : Fin (C*(C*K)) → α) (v : α)
    (hmono : ∀ a : Fin C, Monotone (fun r : Fin (C*K) => old (colEquiv C (C*K) (a,r))))
    (hperm : ∀ q : Fin C, ∃ e : Equiv.Perm (Fin (C*K)), ∀ r,
      sorted (colEquiv C (C*K) (q,r)) = old (permP C K (colEquiv C (C*K) (q,e r)))) :
    let p : Fin C → Nat := fun a => (Finset.univ.filter (fun r : Fin (C*K) => old (colEquiv C (C*K) (a,r)) < v)).card
    ∀ q : Fin C, (Finset.univ.filter (fun r : Fin (C*K) => sorted (colEquiv C (C*K) (q,r)) < v)).card = newCount p q := by
  intro p q
  have hp : ∀ a, p a≤C*K := by
    intro a; dsimp [p]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hh := rotated_column_count_fin p hp q
  rw [← hh,Finset.card_filter,Finset.card_filter]
  obtain ⟨e,he⟩ := hperm q
  refine Fintype.sum_equiv e _ _ ?_
  intro r
  rw [he r]
  have hth := oldLow_iff_threshold old v hmono (permP C K (colEquiv C (C*K) (q,e r)))
  change old (permP C K (colEquiv C (C*K) (q,e r))) < v ↔ oldLow p (permP C K (colEquiv C (C*K) (q,e r))) at hth
  by_cases ht : old (permP C K (colEquiv C (C*K) (q,e r))) < v
  · simp [ht,hth.mp ht]
  · have hn : ¬oldLow p (permP C K (colEquiv C (C*K) (q,e r))) := fun h => ht (hth.mpr h)
    simp [ht,hn]

theorem four_pass_threshold_window {C K : Nat} {α : Type*} [LinearOrder α]
    (hC : 0<C) (old sorted : Fin (C*(C*K)) → α) (v : α)
    (hmono : ∀ a : Fin C, Monotone (fun r : Fin (C*K) => old (colEquiv C (C*K) (a,r))))
    (hmono2 : ∀ q : Fin C, Monotone (fun r : Fin (C*K) => sorted (colEquiv C (C*K) (q,r))))
    (hperm : ∀ q : Fin C, ∃ e : Equiv.Perm (Fin (C*K)), ∀ r,
      sorted (colEquiv C (C*K) (q,r)) = old (permP C K (colEquiv C (C*K) (q,e r)))) :
    ∃ lo hi : Nat, lo≤hi ∧ hi≤C*(C*K) ∧ hi-lo≤C*C ∧
      (∀ i : Fin (C*(C*K)), i.val < lo → sorted (permQ C (C*K) i) < v) ∧
      (∀ i : Fin (C*(C*K)), hi ≤ i.val → ¬ sorted (permQ C (C*K) i) < v) := by
  let p : Fin C → Nat := fun a => (Finset.univ.filter (fun r : Fin (C*K) => old (colEquiv C (C*K) (a,r)) < v)).card
  have hp : ∀ a, p a≤C*K := by
    intro a; dsimp [p]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hc := second_column_counts old sorted v hmono hperm
  have hth : ∀ i, sorted i < v ↔ sortedNewLow p i := by
    intro i
    obtain ⟨⟨q,r⟩,rfl⟩ := (colEquiv C (C*K)).surjective i
    have h := threshold_prefix _ (hmono2 q) v r
    rw [hc q] at h
    simpa [sortedNewLow] using h
  obtain ⟨lo,hi,hlo,hhi,hd,hpre,hpost⟩ := actual_read_window hC p hp
  exact ⟨lo,hi,hlo,hhi,hd,fun i hi' => (hth _).mpr (hpre i hi'),fun i hi' h => hpost i hi' ((hth _).mp h)⟩
end LongerColumn

/- Architecture inspiration only: OpenAI math revision
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
lean/OAI/Hierarchy/TaggedSortLiftRecursive.lean blob
358513d14c472da0b16503150cee5200e35a87e1 (dyadic_four_pass,
substitute_sorts, recursive_sorts; fixed four-pass clock and independent
block composition). Actual source was consulted; no code, theorem or
axiom imported or assumed. The short-interval cleanup proof below is
independently constructed from Mathlib finite-cardinality lemmas and
the author's Lemma A.10, paper.tex lines 7685–7722. -/

namespace ColumnCleanup

/-- A parallel block sort: arbitrary within-block permutation, monotone
output on each physical block. Singleton blocks can encode untouched positions. -/
def BlockSort {M : Nat} {α : Type*} [Preorder α]
    (block : Fin M → Nat) (x y : Fin M → α) : Prop :=
  ∃ p : Equiv.Perm (Fin M),
    (∀ i, y i = x (p i)) ∧ (∀ i, block (p i) = block i) ∧
    ∀ i j, i ≤ j → block i = block j → y i ≤ y j

theorem blockSort_map {M : Nat} {α β : Type*} [Preorder α] [Preorder β]
    {b : Fin M → Nat} {x y : Fin M → α} (h : BlockSort b x y)
    (f : α → β) (hf : Monotone f) : BlockSort b (f ∘ x) (f ∘ y) := by
  obtain ⟨p,hp,hb,hs⟩ := h
  exact ⟨p,fun i => congrArg f (hp i),hb,fun i j hij hbij => hf (hs i j hij hbij)⟩

def boundedDisorder {M : Nat} (u v : Nat) (x : Fin M → Bool) : Prop :=
  (∀ i, i.val < u → x i = false) ∧ (∀ i, v ≤ i.val → x i = true)

theorem blockSort_preserve {M : Nat} {b : Fin M → Nat} {x y : Fin M → Bool}
    (h : BlockSort b x y) (u v : Nat) (hx : boundedDisorder u v x) :
    boundedDisorder u v y := by
  classical
  obtain ⟨p, hp, hb, hs⟩ := h
  constructor
  · intro i hi
    by_contra hy
    have hy' : y i = true := Bool.eq_true_of_not_eq_false hy
    let S : Finset (Fin M) := Finset.univ.filter (fun j => b j = b i ∧ i ≤ j)
    let T : Finset (Fin M) := Finset.univ.filter (fun j => b j = b i ∧ u ≤ j.val)
    have hsub : S.image p ⊆ T := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hki,hik⟩ := (Finset.mem_filter.mp hk).2
      have hk' : y k = true := by
        have hh := hs i k hik hki.symm
        rw [hy'] at hh
        exact Bool.eq_true_of_true_le hh
      have hpk : u ≤ (p k).val := by
        by_contra hlt
        have hh := hx.1 (p k) (by omega)
        rw [hp k,hh] at hk'
        contradiction
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hb k).trans hki,hpk⟩
    have hT : T ⊂ S := by
      have hTS : T ⊆ S := by
        intro j hj
        obtain ⟨hbi,huj⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbi,by omega⟩
      apply (Finset.ssubset_iff_of_subset hTS).2
      refine ⟨i,by simp [S],?_⟩
      intro ht
      have := (Finset.mem_filter.mp ht).2.2
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ p.injective] at hc
    have hlt := Finset.card_lt_card hT
    omega
  · intro i hi
    by_contra hy
    have hy' : y i = false := Bool.eq_false_of_not_eq_true hy
    let S : Finset (Fin M) := Finset.univ.filter (fun j => b j = b i ∧ j ≤ i)
    let T : Finset (Fin M) := Finset.univ.filter (fun j => b j = b i ∧ j.val < v)
    have hsub : S.image p ⊆ T := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hki,hik⟩ := (Finset.mem_filter.mp hk).2
      have hk' : y k = false := by
        have hh := hs k i hik hki
        rw [hy'] at hh
        exact Bool.eq_false_of_le_false hh
      have hpk : (p k).val < v := by
        by_contra hlt
        have hh := hx.2 (p k) (by omega)
        rw [hp k,hh] at hk'
        contradiction
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hb k).trans hki,hpk⟩
    have hT : T ⊂ S := by
      have hTS : T ⊆ S := by
        intro j hj
        obtain ⟨hbi,huj⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbi,by omega⟩
      apply (Finset.ssubset_iff_of_subset hTS).2
      refine ⟨i,by simp [S],?_⟩
      intro ht
      have := (Finset.mem_filter.mp ht).2.2
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ p.injective] at hc
    have hlt := Finset.card_lt_card hT
    omega

theorem blockSort_cleanup {M : Nat} {b : Fin M → Nat} {x y : Fin M → Bool}
    (h : BlockSort b x y) (u v : Nat) (hx : boundedDisorder u v x)
    (hb : ∀ i j : Fin M, u ≤ i.val → i.val < v → u ≤ j.val → j.val < v → b i = b j) :
    Monotone y := by
  have hy := blockSort_preserve h u v hx
  obtain ⟨p,hp,hpb,hs⟩ := h
  intro i j hij
  by_cases hi : i.val < u
  · rw [hy.1 i hi]; exact Bool.false_le _
  by_cases hj : v ≤ j.val
  · rw [hy.2 j hj]; exact Bool.le_true _
  exact hs i j hij (hb i j (by omega) (by omega) (by omega) (by omega))

theorem blockSort_preserves_monotone {M : Nat} {b : Fin M → Nat} {x y : Fin M → Bool}
    (h : BlockSort b x y) (hx : Monotone x) : Monotone y := by
  intro i j hij
  by_cases hi : y i = false
  · rw [hi]; exact Bool.false_le _
  by_cases hj : y j = true
  · rw [hj]; exact Bool.le_true _
  have hi' : y i = true := Bool.eq_true_of_not_eq_false hi
  have hj' : y j = false := Bool.eq_false_of_not_eq_true hj
  -- A monotone Boolean input is fixed by every block sort.
  by_cases hxi : x i = false
  · have hb : boundedDisorder (i.val+1) M x := by
      refine ⟨?_,?_⟩
      · intro k hk
        have hh := hx (show k ≤ i by omega)
        rw [hxi] at hh
        exact Bool.eq_false_of_le_false hh
      · intro k hk
        have := k.isLt
        omega
    have hh := (blockSort_preserve h _ _ hb).1 i (by omega)
    rw [hh] at hi'; contradiction
  · have hxi' : x i = true := Bool.eq_true_of_not_eq_false hxi
    have hb : boundedDisorder 0 i.val x := by
      refine ⟨by simp,?_⟩
      intro k hk
      have hh := hx (show i ≤ k by omega)
      rw [hxi'] at hh
      exact Bool.eq_true_of_true_le hh
    have hh := (blockSort_preserve h _ _ hb).2 j (by omega)
    rw [hh] at hj'; contradiction

end ColumnCleanup
namespace ColumnCleanup

def straightBlock (R : Nat) {M : Nat} (i : Fin M) : Nat := i.val / R
def shiftedBlock (R : Nat) {M : Nat} (i : Fin M) : Nat := (i.val + R/2) / R

theorem div_eq_of_interval {R a x : Nat} (hR : 0<R)
    (hlo : a*R ≤ x) (hhi : x < (a+1)*R) : x/R = a := by
  have h1 := (Nat.le_div_iff_mul_le hR).mpr hlo
  have h2 := (Nat.div_lt_iff_lt_mul hR).mpr hhi
  omega

theorem short_interval {M R u v : Nat} (hR : 0<R) (h : v-u ≤ R/2) :
    (∀ i j : Fin M, u ≤ i.val → i.val < v → u ≤ j.val → j.val < v →
      straightBlock R i = straightBlock R j) ∨
    (∀ i j : Fin M, u ≤ i.val → i.val < v → u ≤ j.val → j.val < v →
      shiftedBlock R i = shiftedBlock R j) := by
  let a := u/R
  have ha : a*R ≤ u := Nat.div_mul_le_self _ _
  have hb : u < (a+1)*R := (Nat.div_lt_iff_lt_mul hR).mp (by dsimp [a]; omega)
  by_cases hcross : v ≤ (a+1)*R
  · left
    intro i j hi1 hi2 hj1 hj2
    exact (div_eq_of_interval hR (by omega) (by omega)).trans
      (div_eq_of_interval hR (x:=j.val) (a:=a) (by omega) (by omega)).symm
  · right
    have hlow : (a+1)*R ≤ u+R/2 := by omega
    have hhigh : v+R/2 ≤ (a+2)*R := by
      have he : (a+2)*R = (a+1)*R+R := by ring
      omega
    intro i j hi1 hi2 hj1 hj2
    exact (div_eq_of_interval hR (x:=i.val+R/2) (a:=a+1) (by omega)
      (by simpa only [Nat.add_assoc] using show i.val+R/2 < (a+2)*R by omega)).trans
      (div_eq_of_interval hR (x:=j.val+R/2) (a:=a+1) (by omega)
        (by simpa only [Nat.add_assoc] using show j.val+R/2 < (a+2)*R by omega)).symm

/-- Binary cleanup for an arbitrary short disorder interval. The end halves
are regarded as blocks; if untouched, their local monotonicity follows
from the straight-block sort. -/
theorem two_pass_cleanup {M R u v : Nat} (hR : 0<R)
    (hshort : v-u ≤ R/2) {x y z : Fin M → Bool}
    (hx : boundedDisorder u v x)
    (hstraight : BlockSort (straightBlock R) x y)
    (hshift : BlockSort (shiftedBlock R) y z) : Monotone z := by
  rcases short_interval (M:=M) hR hshort with h|h
  · exact blockSort_preserves_monotone hshift (blockSort_cleanup hstraight u v hx h)
  · exact blockSort_cleanup hshift u v (blockSort_preserve hstraight u v hx) h

def threshold {α : Type*} [LinearOrder α] (a : α) (x : α) : Bool :=
  decide (a < x)

theorem threshold_monotone {α : Type*} [LinearOrder α] (a : α) : Monotone (threshold a) := by
  intro x y hxy
  simp only [threshold]
  by_cases hx : a < x
  · simp [hx,hx.trans_le hxy]
  · simp [hx]

theorem monotone_of_thresholds {M : Nat} {α : Type*} [LinearOrder α]
    (x : Fin M → α) (h : ∀ a : α, Monotone (threshold a ∘ x)) : Monotone x := by
  intro i j hij
  by_contra hh
  have hji : x j < x i := lt_of_not_ge hh
  have hp := h (x j) hij
  have hp' : true ≤ false := by simpa [threshold,hji] using hp
  exact (by decide : ¬ (true ≤ false)) hp'

/-- Lifting the cleanup on every Boolean threshold to the original keys.
The two block permutations are preserved exactly by threshold mapping. -/
theorem two_pass_lift {M R : Nat} (hR : 0<R) {α : Type*} [LinearOrder α]
    {x y z : Fin M → α}
    (hstraight : BlockSort (straightBlock R) x y)
    (hshift : BlockSort (shiftedBlock R) y z)
    (h : ∀ a : α, ∃ u v, v-u ≤ R/2 ∧ boundedDisorder u v (threshold a ∘ x)) :
    Monotone z := by
  apply monotone_of_thresholds
  intro a
  obtain ⟨u,v,hs,hb⟩ := h a
  exact two_pass_cleanup hR hs hb
    (blockSort_map hstraight _ (threshold_monotone a))
    (blockSort_map hshift _ (threshold_monotone a))

end ColumnCleanup
namespace ColumnCleanup

def straightIndex {C R : Nat} (a : Fin C) (j : Fin R) : Fin (C*R) :=
  ⟨a.val*R+j.val,by
    have h := Nat.mul_le_mul_right R (show a.val+1 ≤ C by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    have := j.isLt
    omega⟩

theorem straightIndex_block {C R : Nat} (a : Fin C) (j : Fin R) :
    straightBlock R (straightIndex a j) = a.val := by
  apply div_eq_of_interval (by have := j.isLt; omega)
  · simp [straightIndex]
  · simp [straightIndex,Nat.add_mul]

theorem straightIndex_decomp {C R : Nat} (hR : 0<R) (i : Fin (C*R)) :
    ∃ (a : Fin C) (j : Fin R), straightIndex a j = i := by
  have ha : i.val/R < C := (Nat.div_lt_iff_lt_mul hR).mpr i.isLt
  refine ⟨⟨_,ha⟩,⟨i.val%R,Nat.mod_lt _ hR⟩,?_⟩
  apply Fin.ext
  simpa [straightIndex,Nat.mul_comm] using Nat.div_add_mod i.val R

theorem straightIndex_injective {C R : Nat} :
    Function.Injective (fun p : Fin C × Fin R => straightIndex p.1 p.2) := by
  intro a b h
  have ha : a.1 = b.1 := Fin.ext ((straightIndex_block a.1 a.2).symm.trans
    ((congrArg (straightBlock R) h).trans (straightIndex_block b.1 b.2)))
  have hb := congrArg Fin.val h
  simp only [straightIndex,Fin.val_mk] at hb
  have hbb : a.2 = b.2 := by
    apply Fin.ext
    rw [ha] at hb
    omega
  exact Prod.ext ha hbb

def straightEmbedding (C R : Nat) : (Fin C × Fin R) ↪ Fin (C*R) :=
  ⟨fun p => straightIndex p.1 p.2,straightIndex_injective⟩

/-- Recover abstract block-sort proof from actual within-column permutations. -/
theorem straight_blockSort {C R : Nat} (hR : 0<R) {α : Type*} [Preorder α]
    (x y : Fin (C*R) → α) (p : Equiv.Perm (Fin (C*R))) (σ : Fin C → Equiv.Perm (Fin R))
    (hp : ∀ i, y i = x (p i))
    (hperm : ∀ a j, p (straightIndex a j) = straightIndex a (σ a j))
    (hs : ∀ a, Monotone (fun j => y (straightIndex a j))) : BlockSort (straightBlock R) x y := by
  refine ⟨p,hp,?_,?_⟩
  · intro i
    obtain ⟨a,j,rfl⟩ := straightIndex_decomp hR i
    rw [hperm,straightIndex_block,straightIndex_block]
  · intro i j hij hblock
    obtain ⟨a,u,rfl⟩ := straightIndex_decomp hR i
    obtain ⟨b,v,rfl⟩ := straightIndex_decomp hR j
    rw [straightIndex_block,straightIndex_block] at hblock
    have hab : a=b := Fin.ext hblock
    subst b
    apply hs a
    change a.val*R+u.val ≤ a.val*R+v.val at hij
    exact Fin.le_iff_val_le_val.mpr (by omega)

def shiftIndex {C R : Nat} (a : Fin (C-1)) (j : Fin R) : Fin (C*R) :=
  ⟨R/2+a.val*R+j.val,by
    have h := Nat.mul_le_mul_right R (show a.val+2 ≤ C by have := a.isLt; omega)
    rw [Nat.add_mul] at h
    have := j.isLt
    omega⟩

theorem shiftIndex_block {C R : Nat} (hEven : R%2=0)
    (a : Fin (C-1)) (j : Fin R) :
    shiftedBlock R (shiftIndex a j) = a.val+1 := by
  unfold shiftedBlock shiftIndex
  simp only [Fin.val_mk]
  apply div_eq_of_interval (by have := j.isLt; omega)
  · rw [Nat.add_mul,Nat.one_mul]
    have h : R/2+R/2=R := by omega
    omega
  · rw [show a.val+1+1 = a.val+2 by omega,Nat.add_mul]
    have h : R/2+R/2=R := by omega
    have := j.isLt
    omega

theorem shiftIndex_injective {C R : Nat} (hEven : R%2=0) :
    Function.Injective (fun p : Fin (C-1) × Fin R => shiftIndex p.1 p.2) := by
  intro a b h
  have ha := (shiftIndex_block hEven a.1 a.2).symm.trans
    ((congrArg (shiftedBlock R) h).trans (shiftIndex_block hEven b.1 b.2))
  have haa : a.1=b.1 := Fin.ext (by omega)
  have hb := congrArg Fin.val h
  simp only [shiftIndex,Fin.val_mk] at hb
  have hbb : a.2=b.2 := by apply Fin.ext; rw [haa] at hb; omega
  exact Prod.ext haa hbb

def shiftEmbedding (C R : Nat) (hEven : R%2=0) : (Fin (C-1) × Fin R) ↪ Fin (C*R) :=
  ⟨fun p => shiftIndex p.1 p.2,shiftIndex_injective hEven⟩

theorem shiftIndex_decomp {C R : Nat} (hR : 0<R) (hEven : R%2=0)
    (i : Fin (C*R)) (hlo : 0 < shiftedBlock R i) (hhi : shiftedBlock R i < C) :
    ∃ (a : Fin (C-1)) (j : Fin R), shiftIndex a j = i := by
  let q := shiftedBlock R i
  let j := (i.val+R/2)%R
  have hq : q*R+j = i.val+R/2 := by simpa [q,j,shiftedBlock,Nat.mul_comm] using Nat.div_add_mod (i.val+R/2) R
  have hq0 : 0<q := hlo
  have hqC : q<C := hhi
  have hq' : q-1<R+C := by omega
  refine ⟨⟨q-1,by omega⟩,⟨j,Nat.mod_lt _ hR⟩,?_⟩
  apply Fin.ext
  simp only [shiftIndex,Fin.val_mk]
  have he : q*R = (q-1)*R+R := by
    calc
      q*R = (q-1+1)*R := by congr 1; omega
      _ = _ := by ring
  have hh : R/2+R/2=R := by omega
  omega

theorem shiftedBlock_le {C R : Nat} (hR : 0<R) (i : Fin (C*R)) :
    shiftedBlock R i ≤ C := by
  unfold shiftedBlock
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hR).mpr
  rw [Nat.succ_mul]
  have := i.isLt
  omega

theorem shift_end_straight {C R : Nat} (hC : 0<C) (hR : 0<R)
    (i : Fin (C*R)) :
    (shiftedBlock R i = 0 → straightBlock R i = 0) ∧
    (shiftedBlock R i = C → straightBlock R i = C-1) := by
  constructor
  · intro h
    unfold shiftedBlock at h
    apply div_eq_of_interval hR (by simp)
    have hh : (i.val+R/2)/R < 1 := by omega
    have hh' := (Nat.div_lt_iff_lt_mul hR).mp hh
    simp at hh' ⊢
    omega
  · intro h
    unfold shiftedBlock at h
    apply div_eq_of_interval hR
    · have hh := (Nat.le_div_iff_mul_le hR).mp (show C ≤ (i.val+R/2)/R by omega)
      have he : C*R = (C-1)*R+R := by
        calc
          C*R = (C-1+1)*R := by congr 1; omega
          _ = _ := by ring
      omega
    · have he : C-1+1=C := by omega
      rw [he]
      exact i.isLt

/-- Actual shifted pass sorts C-1 internal blocks and leaves the first and
last half-blocks untouched. Their monotonicity is inherited from the
straight pass. No virtual padding is needed between these two passes. -/
theorem shifted_blockSort {C R : Nat} (hC : 0<C) (hR : 0<R) (hEven : R%2=0)
    {α : Type*} [Preorder α] (x y : Fin (C*R) → α)
    (p : Equiv.Perm (Fin (C*R))) (σ : Fin (C-1) → Equiv.Perm (Fin R))
    (hp : ∀ i, y i=x (p i))
    (hperm : ∀ a j, p (shiftIndex a j)=shiftIndex a (σ a j))
    (hfixed : ∀ i, (∀ a j, shiftIndex a j ≠ i) → p i=i)
    (hs : ∀ a, Monotone (fun j => y (shiftIndex a j)))
    (hstraight : ∀ i j, i ≤ j → straightBlock R i=straightBlock R j → x i≤x j) :
    BlockSort (shiftedBlock R) x y := by
  have hend (i : Fin (C*R)) (h : shiftedBlock R i=0 ∨ shiftedBlock R i=C) : p i=i := by
    apply hfixed
    intro a j he
    have h' := shiftIndex_block hEven a j
    rw [he] at h'
    have ha := a.isLt
    omega
  refine ⟨p,hp,?_,?_⟩
  · intro i
    have hi := shiftedBlock_le hR i
    by_cases h : shiftedBlock R i=0 ∨ shiftedBlock R i=C
    · rw [hend i h]
    · obtain ⟨a,j,rfl⟩ := shiftIndex_decomp hR hEven i (by omega) (by omega)
      rw [hperm,shiftIndex_block hEven,shiftIndex_block hEven]
  · intro i j hij hblock
    have hi := shiftedBlock_le hR i
    by_cases h : shiftedBlock R i=0 ∨ shiftedBlock R i=C
    · have hj : shiftedBlock R j=0 ∨ shiftedBlock R j=C := by omega
      rw [hp i,hp j,hend i h,hend j hj]
      apply hstraight i j hij
      rcases h with h|h
      · exact ((shift_end_straight hC hR i).1 h).trans
          ((shift_end_straight hC hR j).1 (by omega)).symm
      · exact ((shift_end_straight hC hR i).2 h).trans
          ((shift_end_straight hC hR j).2 (by omega)).symm
    · obtain ⟨a,u,rfl⟩ := shiftIndex_decomp hR hEven i (by omega) (by omega)
      obtain ⟨b,v,rfl⟩ := shiftIndex_decomp hR hEven j (by omega) (by omega)
      rw [shiftIndex_block hEven,shiftIndex_block hEven] at hblock
      have hab : a=b := Fin.ext (by omega)
      subst b
      apply hs a
      change R/2+a.val*R+u.val ≤ R/2+a.val*R+v.val at hij
      exact Fin.le_iff_val_le_val.mpr (by omega)

end ColumnCleanup
namespace ColumnCleanup

theorem lastTwo_actual {C R : Nat} (hC : 0<C) (hR : 0<R) (hEven : R%2=0)
    {α : Type*} [LinearOrder α] (x y z : Fin (C*R) → α)
    (p q : Equiv.Perm (Fin (C*R)))
    (σ : Fin C → Equiv.Perm (Fin R))
    (τ : Fin (C-1) → Equiv.Perm (Fin R))
    (hp : ∀ i, y i=x (p i)) (hq : ∀ i, z i=y (q i))
    (hpermP : ∀ a j, p (straightIndex a j)=straightIndex a (σ a j))
    (hpermQ : ∀ a j, q (shiftIndex a j)=shiftIndex a (τ a j))
    (hfixed : ∀ i, (∀ a j, shiftIndex a j ≠ i) → q i=i)
    (hsP : ∀ a, Monotone (fun j => y (straightIndex a j)))
    (hsQ : ∀ a, Monotone (fun j => z (shiftIndex a j)))
    (hshort : ∀ a : α, ∃ u v, v-u ≤ R/2 ∧ boundedDisorder u v (threshold a ∘ x)) :
    Monotone z := by
  have hstraight := straight_blockSort hR x y p σ hp hpermP hsP
  have hshift := shifted_blockSort hC hR hEven y z q τ hq hpermQ hfixed hsQ
    (by obtain ⟨_,_,_,h⟩ := hstraight; exact h)
  exact two_pass_lift hR hstraight hshift hshort

end ColumnCleanup
universe u
namespace LongSort
open Function
noncomputable section

structure Round (N M : Nat) where
  calls : Nat
  wiring : Equiv.Perm (Fin M)
  blocks : (Fin calls × Fin N) ↪ Fin M

abbrev Network (N M : Nat) := List (Round N M)

def rounds {N M} (net : Network N M) : Nat := net.length
abbrev calls {N M} (net : Network N M) (r : Fin (rounds net)) : Nat := (net.get r).calls
abbrev wiring {N M} (net : Network N M) (r : Fin (rounds net)) : Equiv.Perm (Fin M) := (net.get r).wiring
abbrev blocks {N M} (net : Network N M) (r : Fin (rounds net)) :
    (Fin (calls net r) × Fin N) ↪ Fin M := (net.get r).blocks

def extend {A B : Type*} [Finite A] [Finite B] (e : A ↪ B) (p : Equiv.Perm A) : Equiv.Perm B := by
  classical
  exact p.extendDomain (Equiv.ofInjective e e.injective)

theorem extend_image {A B : Type*} [Finite A] [Finite B] (e : A ↪ B) (p : Equiv.Perm A) (a : A) :
    extend e p (e a) = e (p a) := by
  classical
  unfold extend
  exact Equiv.Perm.extendDomain_apply_image p (Equiv.ofInjective e e.injective) a

theorem extend_outside {A B : Type*} [Finite A] [Finite B] (e : A ↪ B) (p : Equiv.Perm A)
    (b : B) (h : ∀ a, e a ≠ b) : extend e p b = b := by
  classical
  unfold extend
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨a,ha⟩
  exact h a ha

def prodPerm {A B : Type*} (p : A → Equiv.Perm B) : Equiv.Perm (A × B) :=
  { toFun := fun a => (a.1,p a.1 a.2)
    invFun := fun a => (a.1,(p a.1).symm a.2)
    left_inv := by intro a; simp
    right_inv := by intro a; simp }

def Round.reorder {N M : Nat} {α : Type*}
    (r : Round N M) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α) :
    Equiv.Perm (Fin M) :=
  (extend r.blocks (prodPerm fun b => sortN (fun j => f (r.wiring (r.blocks (b,j)))))).trans r.wiring

def Round.run {N M : Nat} {α : Type*}
    (r : Round N M) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α) : Fin M → α :=
  fun i => f (r.reorder sortN f i)

theorem Round.run_block {N M : Nat} {α : Type*}
    (r : Round N M) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α)
    (b : Fin r.calls) (j : Fin N) :
    r.run sortN f (r.blocks (b,j)) =
      f (r.wiring (r.blocks (b,sortN (fun s => f (r.wiring (r.blocks (b,s)))) j))) := by
  simp [Round.run,Round.reorder,extend_image,prodPerm]

theorem Round.run_outside {N M : Nat} {α : Type*}
    (r : Round N M) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α)
    (i : Fin M) (h : ∀ p, r.blocks p ≠ i) :
    r.run sortN f i = f (r.wiring i) := by
  simp [Round.run,Round.reorder,extend_outside _ _ _ h]

def Network.run {N M : Nat} {α : Type*} (net : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α) : Fin M → α :=
  net.foldl (fun g r => r.run sortN g) f

def Network.Correct {N M : Nat} (net : Network N M) : Prop :=
  ∀ (α : Type u) [LinearOrder α] (sortN : (Fin N → α) → Equiv.Perm (Fin N)),
    (∀ f : Fin N → α, Monotone (fun j => f (sortN f j))) →
      ∀ f : Fin M → α, Monotone (net.run sortN f)

abbrev oneRound (N : Nat) : Round N N :=
  ⟨1, Equiv.refl _, ⟨Prod.snd, by
    intro a b h
    exact Prod.ext (Subsingleton.elim _ _) h⟩⟩

def base (N : Nat) : Network N N := [oneRound N]

theorem base_correct (N : Nat) : (base N).Correct := by
  intro α inst sortN hs f
  have he : (base N).run sortN f = fun j => f (sortN f j) := by
    funext j
    exact (oneRound N).run_block sortN f ⟨0,Nat.zero_lt_one⟩ j
  rw [he]
  exact hs f

def permRound {N M : Nat} (p : Equiv.Perm (Fin M)) : Round N M :=
  ⟨0,p,⟨fun a => Fin.elim0 a.1, by intro a; exact Fin.elim0 a.1⟩⟩

theorem permRound_run {N M : Nat} {α : Type*} (p : Equiv.Perm (Fin M))
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α) :
    (permRound (N:=N) p).run sortN f = f ∘ p := by
  funext i
  apply Round.run_outside
  intro a
  exact Fin.elim0 a.1

def totalCalls {N M} (net : Network N M) : Nat := (net.map Round.calls).sum
def Round.volume {N M} (r : Round N M) : Nat := (Finset.univ.filter (fun i => r.wiring i ≠ i)).card
def volume {N M} (net : Network N M) : Nat := (net.map Round.volume).sum

end
end LongSort

namespace LongSort
noncomputable section

def liftBlocks {N M R C : Nat} (e : (Fin C × Fin R) ↪ Fin M) (r : Round N R) :
    (Fin (C*r.calls) × Fin N) ↪ Fin M where
  toFun p := let cb := finProdFinEquiv.symm p.1
    e (cb.1,r.blocks (cb.2,p.2))
  inj' := by
    intro a b h
    have he := e.injective h
    have hc := congrArg Prod.fst he
    have hb := r.blocks.injective (congrArg Prod.snd he)
    apply Prod.ext
    · apply finProdFinEquiv.symm.injective
      exact Prod.ext hc (congrArg Prod.fst hb)
    · exact congrArg (fun z : Fin r.calls × Fin N => z.2) hb

abbrev liftRound {N M R C : Nat} (e : (Fin C × Fin R) ↪ Fin M) (r : Round N R) :
    Round N M := ⟨C*r.calls,extend e (prodPerm fun _ => r.wiring),liftBlocks e r⟩

theorem liftRound_wiring {N M R C : Nat} (e : (Fin C × Fin R) ↪ Fin M)
    (r : Round N R) (c : Fin C) (j : Fin R) :
    (liftRound e r).wiring (e (c,j)) = e (c,r.wiring j) := by
  simp [liftRound,extend_image,prodPerm]

theorem liftRound_blocks {N M R C : Nat} (e : (Fin C × Fin R) ↪ Fin M)
    (r : Round N R) (c : Fin C) (b : Fin r.calls) (j : Fin N) :
    (liftRound e r).blocks (finProdFinEquiv (c,b),j) = e (c,r.blocks (b,j)) := by
  change e ((finProdFinEquiv.symm (finProdFinEquiv (c,b))).1,
    r.blocks ((finProdFinEquiv.symm (finProdFinEquiv (c,b))).2,j)) = _
  simp

theorem liftRound_run {N M R C : Nat} {α : Type*} (e : (Fin C × Fin R) ↪ Fin M)
    (r : Round N R) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α)
    (c : Fin C) (j : Fin R) :
    (liftRound e r).run sortN f (e (c,j)) = r.run sortN (fun j => f (e (c,j))) j := by
  classical
  by_cases h : ∃ p, r.blocks p = j
  · obtain ⟨⟨b,s⟩,rfl⟩ := h
    rw [← liftRound_blocks e r c b s,Round.run_block,Round.run_block]
    have hmap (j : Fin N) : (extend e (prodPerm fun _ => r.wiring))
        (liftBlocks e r (finProdFinEquiv (c,b),j)) = e (c,r.wiring (r.blocks (b,j))) := by
      change (liftRound e r).wiring ((liftRound e r).blocks (finProdFinEquiv (c,b),j)) = _
      rw [liftRound_blocks,liftRound_wiring]
    simp only [hmap]
  · have hchild : ∀ p, r.blocks p ≠ j := fun p hp => h ⟨p,hp⟩
    have hparent : ∀ p, (liftRound e r).blocks p ≠ e (c,j) := by
      intro p hp
      have he := e.injective hp
      exact hchild _ (congrArg Prod.snd he)
    rw [Round.run_outside _ _ _ _ hparent,Round.run_outside _ _ _ _ hchild,liftRound_wiring]

theorem liftRound_outside {N M R C : Nat} {α : Type*} (e : (Fin C × Fin R) ↪ Fin M)
    (r : Round N R) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α)
    (i : Fin M) (h : ∀ p, e p ≠ i) :
    (liftRound e r).run sortN f i = f i := by
  rw [Round.run_outside]
  · change f (extend e (prodPerm fun _ => r.wiring) i) = f i
    rw [extend_outside _ _ _ h]
  · intro p hp
    exact h _ hp

def liftNetwork {N M R C : Nat} (e : (Fin C × Fin R) ↪ Fin M)
    (net : Network N R) : Network N M := net.map (liftRound e)

theorem liftNetwork_run {N M R C : Nat} {α : Type*} (e : (Fin C × Fin R) ↪ Fin M)
    (net : Network N R) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α)
    (c : Fin C) (j : Fin R) :
    (liftNetwork e net).run sortN f (e (c,j)) = net.run sortN (fun j => f (e (c,j))) j := by
  induction net generalizing f with
  | nil => rfl
  | cons r net ih =>
    change (liftNetwork e net).run sortN ((liftRound e r).run sortN f) (e (c,j)) =
      Network.run net sortN (r.run sortN (fun j => f (e (c,j)))) j
    rw [ih,show (fun j => (liftRound e r).run sortN f (e (c,j))) =
       r.run sortN (fun j => f (e (c,j))) from funext (liftRound_run e r sortN f c)]

theorem liftNetwork_outside {N M R C : Nat} {α : Type*} (e : (Fin C × Fin R) ↪ Fin M)
    (net : Network N R) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α)
    (i : Fin M) (h : ∀ p, e p ≠ i) :
    (liftNetwork e net).run sortN f i = f i := by
  induction net generalizing f with
  | nil => rfl
  | cons r net ih =>
    change (liftNetwork e net).run sortN ((liftRound e r).run sortN f) i = f i
    rw [ih,liftRound_outside _ _ _ _ _ h]

theorem liftNetwork_calls {N M R C : Nat} (e : (Fin C × Fin R) ↪ Fin M)
    (net : Network N R) : totalCalls (liftNetwork e net) = C*totalCalls net := by
  induction net with
  | nil => simp [totalCalls,liftNetwork]
  | cons r net ih =>
    change C*r.calls+totalCalls (liftNetwork e net) = C*(r.calls+totalCalls net)
    rw [ih,Nat.mul_add]

end
end LongSort

namespace LongSort
noncomputable section

def colEmbed (C R : Nat) : (Fin C × Fin R) ↪ Fin (C*R) :=
  finProdFinEquiv.toEmbedding

def offsetEmbed (k M off : Nat) (h : off+k ≤ M) : Fin k ↪ Fin M where
  toFun i := ⟨off+i.val,by omega⟩
  inj' := by intro a b h; apply Fin.ext; have he := congrArg Fin.val h; change off+a.val = off+b.val at he; omega

def shiftedEmbed (C R : Nat) (hC : 0 < C) : (Fin (C-1) × Fin R) ↪ Fin (C*R) :=
  finProdFinEquiv.toEmbedding.trans (offsetEmbed _ _ (R/2) (by
    have he : (C-1)*R+R = C*R := by
      calc
        (C-1)*R+R = ((C-1)+1)*R := by ring
        _ = C*R := by rw [Nat.sub_add_cancel (show 1≤C by omega)]
    have : R/2 ≤ R := Nat.div_le_self _ _
    omega))

def rotateTriple (A B C : Type*) : (A × (B × C)) ≃ (B × (C × A)) where
  toFun x := (x.2.1,x.2.2,x.1)
  invFun x := (x.2.2,x.1,x.2.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

def cyclicNewCode (C R K : Nat) (hR : C*K = R) :
    (Fin C × (Fin C × Fin K)) ≃ Fin (C*R) :=
  (Equiv.prodCongr (Equiv.refl (Fin C)) (finProdFinEquiv.trans (finCongr hR))).trans finProdFinEquiv

def cyclicOldCode (C R K : Nat) (hR : C*K = R) :
    (Fin C × (Fin C × Fin K)) ≃ Fin (C*R) :=
  (rotateTriple (Fin C) (Fin C) (Fin K)).trans
    ((Equiv.prodCongr (Equiv.refl (Fin C))
      (finProdFinEquiv.trans (finCongr (show K*C=R by simpa [Nat.mul_comm] using hR)))).trans finProdFinEquiv)

def cyclicPerm (C R K : Nat) (hR : C*K = R) : Equiv.Perm (Fin (C*R)) :=
  (cyclicNewCode C R K hR).symm.trans (cyclicOldCode C R K hR)

theorem cyclicNewCode_val (C R K : Nat) (hR : C*K = R) (q a : Fin C) (k : Fin K) :
    (cyclicNewCode C R K hR (q,a,k)).val = q.val*R+a.val*K+k.val := by
  simp [cyclicNewCode,finProdFinEquiv_apply_val,Nat.add_assoc]; ring

theorem cyclicOldCode_val (C R K : Nat) (hR : C*K = R) (q a : Fin C) (k : Fin K) :
    (cyclicOldCode C R K hR (q,a,k)).val = a.val*R+k.val*C+q.val := by
  simp [cyclicOldCode,rotateTriple,finProdFinEquiv_apply_val,Nat.add_assoc]; ring

theorem cyclicPerm_val (C R K : Nat) (hR : C*K = R) (q a : Fin C) (k : Fin K) :
    (cyclicPerm C R K hR (cyclicNewCode C R K hR (q,a,k))).val = a.val*R+k.val*C+q.val := by
  simp [cyclicPerm,cyclicOldCode_val]

def rowsCode (C R : Nat) : (Fin R × Fin C) ≃ Fin (C*R) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm R C))

def rowReadPerm (C R : Nat) : Equiv.Perm (Fin (C*R)) :=
  (rowsCode C R).symm.trans ((Equiv.prodComm (Fin R) (Fin C)).trans finProdFinEquiv)

theorem rowsCode_val (C R : Nat) (r : Fin R) (q : Fin C) :
    (rowsCode C R (r,q)).val = r.val*C+q.val := by simp [rowsCode,finProdFinEquiv_apply_val]; ring

theorem rowReadPerm_val (C R : Nat) (r : Fin R) (q : Fin C) :
    (rowReadPerm C R (rowsCode C R (r,q))).val = q.val*R+r.val := by
  simp [rowReadPerm,finProdFinEquiv_apply_val]; ring

def fourPass {N R C K : Nat} (hR : C*K = R) (hC : 0<C) (child : Network N R) :
    Network N (C*R) :=
  let col := liftNetwork (colEmbed C R) child
  let shift := liftNetwork (shiftedEmbed C R hC) child
  col ++ [permRound (cyclicPerm C R K hR)] ++ col ++
    [permRound (rowReadPerm C R)] ++ col ++ shift

theorem run_append {N M : Nat} {α : Type*} (net net' : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α) :
    (net++net').run sortN f = net'.run sortN (net.run sortN f) := by
  simp [Network.run,List.foldl_append]

theorem fourPass_run {N R C K : Nat} {α : Type*} (hR : C*K=R) (hC : 0<C)
    (child : Network N R) (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin (C*R) → α) :
    (fourPass hR hC child).run sortN f =
    let col := (liftNetwork (colEmbed C R) child).run sortN
    let shift := (liftNetwork (shiftedEmbed C R hC) child).run sortN
    shift (col (col (col f ∘ cyclicPerm C R K hR) ∘ rowReadPerm C R)) := by
  simp [fourPass,run_append,Network.run,permRound_run]

theorem fourPass_rounds {N R C K : Nat} (hR : C*K=R) (hC : 0<C)
    (child : Network N R) : rounds (fourPass hR hC child) = 4*rounds child+2 := by
  simp [rounds,fourPass,liftNetwork]
  omega

theorem totalCalls_append {N M} (a b : Network N M) :
    totalCalls (a++b) = totalCalls a + totalCalls b := by simp [totalCalls]

theorem fourPass_calls {N R C K : Nat} (hR : C*K=R) (hC : 0<C)
    (child : Network N R) : totalCalls (fourPass hR hC child) ≤ 4*C*totalCalls child := by
  simp only [fourPass,totalCalls_append,liftNetwork_calls]
  have hp : totalCalls ([permRound (N:=N) (cyclicPerm C R K hR)] : Network N (C*R)) = 0 := rfl
  have hq : totalCalls ([permRound (N:=N) (rowReadPerm C R)] : Network N (C*R)) = 0 := rfl
  rw [hp,hq]
  have h := Nat.mul_le_mul_right (totalCalls child) (Nat.sub_le C 1)
  nlinarith

end
end LongSort

namespace LongSort
noncomputable section
theorem liftRound_volume {N M R C : Nat} (e : (Fin C × Fin R) ↪ Fin M)
    (r : Round N R) : (liftRound e r).volume ≤ C*r.volume := by
  classical
  let S := Finset.univ.filter (fun i : Fin M => (liftRound e r).wiring i ≠ i)
  let T := Finset.univ.filter (fun j : Fin R => r.wiring j ≠ j)
  have himage (i : S) : ∃ p, e p = i.val := by
    by_contra h
    have hout : ∀ p, e p ≠ i.val := fun p hp => h ⟨p,hp⟩
    have hfix := extend_outside e (prodPerm fun _ => r.wiring) i.val hout
    exact (Finset.mem_filter.mp i.property).2 hfix
  let chosen (i : S) := Classical.choose (himage i)
  have hchosen (i : S) : e (chosen i) = i.val := Classical.choose_spec (himage i)
  have hmoved (i : S) : r.wiring (chosen i).2 ≠ (chosen i).2 := by
    intro h
    have he := liftRound_wiring e r (chosen i).1 (chosen i).2
    have hf : (liftRound e r).wiring i.val = i.val := by rw [← hchosen i,he,h]
    exact (Finset.mem_filter.mp i.property).2 hf
  let g (i : S) : Fin C × T := ((chosen i).1,⟨(chosen i).2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmoved i⟩⟩)
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← hchosen a,← hchosen b]
    congr 1
    exact Prod.ext (congrArg (fun z : Fin C × T => z.1) hab) (congrArg (fun x : Fin C × T => x.2.val) hab)
  have hc := Fintype.card_le_of_injective g hg
  change S.card ≤ C*T.card
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using hc

theorem liftNetwork_volume {N M R C : Nat} (e : (Fin C × Fin R) ↪ Fin M)
    (net : Network N R) : volume (liftNetwork e net) ≤ C*volume net := by
  induction net with
  | nil => simp [liftNetwork,volume]
  | cons r net ih =>
    change (liftRound e r).volume + volume (liftNetwork e net) ≤ C*(r.volume+volume net)
    rw [Nat.mul_add]
    exact Nat.add_le_add (liftRound_volume e r) ih

theorem volume_append {N M} (a b : Network N M) :
    volume (a++b) = volume a + volume b := by simp [volume]

theorem permRound_volume {N M} (p : Equiv.Perm (Fin M)) :
    volume ([permRound (N:=N) p] : Network N M) ≤ M := by
  change (Finset.univ.filter (fun i : Fin M => p i ≠ i)).card + 0 ≤ M
  simpa using Finset.card_filter_le (s:= (Finset.univ : Finset (Fin M))) (fun i => p i ≠ i)

theorem fourPass_volume {N R C K : Nat} (hR : C*K=R) (hC : 0<C)
    (child : Network N R) : volume (fourPass hR hC child) ≤ 4*C*volume child+2*(C*R) := by
  simp only [fourPass,volume_append]
  have h1 := liftNetwork_volume (colEmbed C R) child
  have h2 := liftNetwork_volume (shiftedEmbed C R hC) child
  have h3 := permRound_volume (N:=N) (cyclicPerm C R K hR)
  have h4 := permRound_volume (N:=N) (rowReadPerm C R)
  have h5 := Nat.mul_le_mul_right (volume child) (Nat.sub_le C 1)
  nlinarith

end
end LongSort

namespace LongSort
noncomputable section
theorem Network.run_perm {N M : Nat} {α : Type*} (net : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (f : Fin M → α) :
    ∃ p : Equiv.Perm (Fin M), net.run sortN f = f ∘ p := by
  induction net generalizing f with
  | nil => exact ⟨Equiv.refl _,rfl⟩
  | cons r net ih =>
    obtain ⟨p,hp⟩ := ih (r.run sortN f)
    refine ⟨p.trans (r.reorder sortN f),?_⟩
    exact hp

def BlockSortOp {α : Type*} [LinearOrder α] {C R M : Nat}
    (e : (Fin C × Fin R) ↪ Fin M)
    (F : (Fin M → α) → Fin M → α) : Prop :=
  ∀ f, (∀ c, Monotone (fun j => F f (e (c,j)))) ∧
    (∀ c, ∃ p : Equiv.Perm (Fin R), ∀ j, F f (e (c,j)) = f (e (c,p j))) ∧
    (∀ i, (∀ p, e p ≠ i) → F f i = f i)

theorem liftNetwork_spec {N M R C : Nat} {α : Type u} [LinearOrder α]
    (e : (Fin C × Fin R) ↪ Fin M) (child : Network N R) (hc : Network.Correct.{u} child)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N))
    (hs : ∀ f : Fin N → α, Monotone (fun j => f (sortN f j))) :
    BlockSortOp e ((liftNetwork e child).run sortN) := by
  intro f
  refine ⟨?_,?_,?_⟩
  · intro c
    have he : (fun j => (liftNetwork e child).run sortN f (e (c,j))) =
      child.run sortN (fun j => f (e (c,j))) := funext (liftNetwork_run e child sortN f c)
    rw [he]
    exact hc α sortN hs _
  · intro c
    obtain ⟨p,hp⟩ := child.run_perm sortN (fun j => f (e (c,j)))
    refine ⟨p,?_⟩
    intro j
    rw [liftNetwork_run,hp]
    rfl
  · exact liftNetwork_outside e child sortN f

def ColumnStageCorrect (C R K : Nat) (hR : C*K=R) (hC : 0<C) : Prop :=
  ∀ (α : Type u) [LinearOrder α]
    (col shift : (Fin (C*R) → α) → Fin (C*R) → α),
      BlockSortOp (colEmbed C R) col → BlockSortOp (shiftedEmbed C R hC) shift →
        ∀ f, Monotone (shift (col (col (col f ∘ cyclicPerm C R K hR) ∘ rowReadPerm C R)))

theorem fourPass_correct {N R C K : Nat} (hR : C*K=R) (hC : 0<C)
    (child : Network N R) (hc : Network.Correct.{u} child) (hstage : ColumnStageCorrect.{u} C R K hR hC) :
    Network.Correct.{u} (fourPass hR hC child) := by
  intro α inst sortN hs f
  rw [fourPass_run]
  exact hstage α _ _ (liftNetwork_spec _ _ hc sortN hs) (liftNetwork_spec _ _ hc sortN hs) f

end
end LongSort

namespace LongSort
noncomputable section
def permStep {N M : Nat} {α : Type*}
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (key : Fin M → α)
    (p : Equiv.Perm (Fin M)) (r : Round N M) : Equiv.Perm (Fin M) :=
  (r.reorder sortN (key ∘ p)).trans p

def Network.trace {N M : Nat} {α : Type*} (net : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (key : Fin M → α)
    (r : Fin (rounds net+1)) : Equiv.Perm (Fin M) :=
  (net.take r.val).foldl (permStep sortN key) (Equiv.refl _)

theorem trace_zero {N M : Nat} {α : Type*} (net : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (key : Fin M → α) :
    net.trace sortN key 0 = Equiv.refl _ := rfl

theorem trace_succ {N M : Nat} {α : Type*} (net : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (key : Fin M → α)
    (r : Fin (rounds net)) :
    net.trace sortN key (Fin.succ r) =
      permStep sortN key (net.trace sortN key (Fin.castSucc r)) (net.get r) := by
  unfold Network.trace
  simp only [Fin.val_succ,Fin.val_castSucc]
  rw [List.take_succ_eq_append_getElem (show r.val < net.length from r.isLt), List.foldl_append]
  rfl

theorem trace_transition {N M : Nat} {α : Type*} (net : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (key : Fin M → α)
    (r : Fin (rounds net)) :
    let tr := net.trace sortN key
    let afterWiring := fun i : Fin M => tr (Fin.castSucc r) (wiring net r i)
    (∀ (b : Fin (calls net r)) (j : Fin N),
      let f := fun s : Fin N => key (afterWiring (blocks net r (b,s)))
      tr (Fin.succ r) (blocks net r (b,j)) = afterWiring (blocks net r (b,sortN f j))) ∧
    (∀ i : Fin M, (∀ p : Fin (calls net r) × Fin N, blocks net r p ≠ i) →
       tr (Fin.succ r) i = afterWiring i) := by
  dsimp only
  rw [trace_succ]
  constructor
  · intro b j
    simp only [permStep,Round.reorder,Equiv.trans_apply,blocks,wiring]
    rw [extend_image]
    rfl
  · intro i h
    have h' : ∀ p, (net.get r).blocks p ≠ i := h
    simp [permStep,Round.reorder,wiring,extend_outside _ _ _ h']

theorem run_eq_foldPerm {N M : Nat} {α : Type*} (net : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (key : Fin M → α) (p : Equiv.Perm (Fin M)) :
    net.run sortN (key ∘ p) = key ∘ ⇑(net.foldl (permStep sortN key) p) := by
  induction net generalizing p with
  | nil => rfl
  | cons r net ih => exact ih (permStep sortN key p r)

theorem trace_final {N M : Nat} {α : Type*} (net : Network N M)
    (sortN : (Fin N → α) → Equiv.Perm (Fin N)) (key : Fin M → α) :
    net.run sortN key = key ∘ net.trace sortN key (Fin.last (rounds net)) := by
  have h := run_eq_foldPerm net sortN key (Equiv.refl _)
  simpa [Network.trace,rounds,Function.comp_def] using h

end
end LongSort

namespace LongSort
noncomputable section
theorem totalCalls_fin {N M} (net : Network N M) :
    (∑ r : Fin (rounds net), calls net r) = totalCalls net := by
  rw [← List.sum_ofFn]
  unfold totalCalls calls rounds
  exact congrArg List.sum (List.ofFn_getElem_eq_map net Round.calls)

theorem volume_fin {N M} (net : Network N M) :
    (∑ r : Fin (rounds net),
      (Finset.univ.filter (fun i => wiring net r i ≠ i)).card) = volume net := by
  rw [← List.sum_ofFn]
  unfold volume wiring rounds
  change (List.ofFn (fun i : Fin net.length => (net.get i).volume)).sum =
    (net.map Round.volume).sum
  exact congrArg List.sum (List.ofFn_getElem_eq_map net Round.volume)

def splitExp (k n : Nat) := min (n-k) ((n-2)/3)

theorem splitExp_facts (k n : Nat) (hk : 4≤k) (hkn : k<n) :
    let c := splitExp k n
    0<c ∧ k≤n-c ∧ n-c<n ∧ 3*c+2≤n := by
  dsimp only [splitExp]
  have ha : 0<n-k := by omega
  have hb : 0<(n-2)/3 := by omega
  have hc : 0 < min (n-k) ((n-2)/3) := Nat.lt_min.mpr ⟨ha,hb⟩
  have hd := Nat.min_le_left (n-k) ((n-2)/3)
  have he := Nat.min_le_right (n-k) ((n-2)/3)
  have hf := Nat.div_mul_le_self (n-2) 3
  omega

theorem splitExp_powers (k n : Nat) (hk : 4≤k) (hkn : k<n) :
    let c := splitExp k n
    let C := 2^c
    let R := 2^(n-c)
    let K := 2^(n-2*c)
    2≤C ∧ C*K=R ∧ C*R=2^n ∧ 2^k≤R ∧ 4*C^2≤R := by
  obtain ⟨hc,hlo,hhi,hthree⟩ := splitExp_facts k n hk hkn
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 1 ≤ splitExp k n by omega)
  · rw [←pow_add]; congr 1 <;> omega
  · rw [←pow_add]; congr 1 <;> omega
  · exact Nat.pow_le_pow_right (by decide) hlo
  · rw [←pow_mul,show (4:Nat)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end
end LongSort

namespace LongSort
noncomputable section

def splitDepth (k n : Nat) : Nat :=
  if h : k<n ∧ 0<splitExp k n then splitDepth k (n-splitExp k n)+1 else 0
termination_by n
decreasing_by
  have hb : splitExp k n ≤ n := (Nat.min_le_left _ _).trans (Nat.sub_le _ _)
  omega

theorem splitDepth_self (k : Nat) : splitDepth k k = 0 := by
  rw [splitDepth]
  simp

theorem splitDepth_step (k n : Nat) (hk : 4≤k) (hkn : k<n) :
    splitDepth k n = splitDepth k (n-splitExp k n)+1 := by
  rw [splitDepth, dif_pos ⟨hkn,(splitExp_facts k n hk hkn).1⟩]

def castNetwork {N M M'} (h : M=M') (net : Network N M) : Network N M' := h ▸ net

theorem castNetwork_correct {N M M'} (h : M=M') (net : Network N M)
    (hc : Network.Correct.{u} net) : Network.Correct.{u} (castNetwork h net) := by subst M'; exact hc

theorem castNetwork_rounds {N M M'} (h : M=M') (net : Network N M) :
    rounds (castNetwork h net) = rounds net := by subst M'; rfl

theorem castNetwork_calls {N M M'} (h : M=M') (net : Network N M) :
    totalCalls (castNetwork h net) = totalCalls net := by subst M'; rfl

theorem castNetwork_volume {N M M'} (h : M=M') (net : Network N M) :
    volume (castNetwork h net) = volume net := by subst M'; rfl

theorem recursive_exists (k n : Nat) (hk : 4≤k) (hkn : k≤n)
    (stage : ∀ (C R K : Nat) (hR : C*K=R) (hC : 0<C),
      2≤C → 4*C^2≤R → ColumnStageCorrect.{u} C R K hR hC) :
    ∃ net : Network (2^k) (2^n), Network.Correct.{u} net ∧
      rounds net+1 ≤ 2*4^(splitDepth k n) ∧
      totalCalls net ≤ 4^(splitDepth k n)*2^(n-k) ∧
      volume net+2^n ≤ 2*(2^n)*4^(splitDepth k n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n=k
    · subst n
      refine ⟨base (2^k),base_correct _,?_⟩
      simp [base,oneRound,rounds,totalCalls,volume,Round.volume,splitDepth_self]
    · have hlt : k<n := by omega
      let c := splitExp k n
      let C := 2^c
      let R := 2^(n-c)
      let K := 2^(n-2*c)
      obtain ⟨hc,hlo,hhi,hthree⟩ := splitExp_facts k n hk hlt
      obtain ⟨hC,hR,hM,hN,hlarge⟩ := splitExp_powers k n hk hlt
      change 2≤C at hC
      change C*K=R at hR
      change C*R=2^n at hM
      change 4*C^2≤R at hlarge
      have hCpos : 0<C := by omega
      obtain ⟨child,hcorrect,hround,hcall,hvol⟩ := ih (n-c) hhi hlo
      let big : Network (2^k) (C*R) := fourPass (K:=K) hR hCpos child
      have hbig : Network.Correct.{u} big := fourPass_correct hR hCpos child hcorrect
        (stage C R K hR hCpos hC hlarge)
      refine ⟨castNetwork hM big,castNetwork_correct hM big hbig,?_⟩
      simp only [castNetwork_rounds,castNetwork_calls,castNetwork_volume]
      have hdepth : splitDepth k n = splitDepth k (n-c)+1 := splitDepth_step k n hk hlt
      rw [hdepth,pow_succ]
      refine ⟨?_,?_,?_⟩
      · dsimp [big]
        rw [fourPass_rounds]
        omega
      · have hb := fourPass_calls (N:=2^k) hR hCpos child
        have hmul := Nat.mul_le_mul_left (4*C) hcall
        have hp : C*2^(n-c-k)=2^(n-k) := by
          dsimp [C]
          rw [←pow_add]; congr 1 <;> omega
        calc
          totalCalls big ≤ 4*C*totalCalls child := hb
          _ ≤ 4*C*(4^(splitDepth k (n-c))*2^(n-c-k)) := hmul
          _ = (4^(splitDepth k (n-c))*4)*(C*2^(n-c-k)) := by ring
          _ = _ := by rw [hp]
      · have hb := fourPass_volume (N:=2^k) hR hCpos child
        have hmul := Nat.mul_le_mul_left (4*C) hvol
        change volume child + R ≤ 2*R*4^(splitDepth k (n-c)) at hvol
        have hm := Nat.mul_le_mul_left (4*C) hvol
        calc
          volume big+2^n ≤ 4*C*volume child + 2*(C*R) + 2^n := Nat.add_le_add_right hb _
          _ ≤ 4*C*(volume child+R) := by rw [←hM]; nlinarith
          _ ≤ 4*C*(2*R*4^(splitDepth k (n-c))) := hm
          _ = 2*(C*R)*(4^(splitDepth k (n-c))*4) := by ring
          _ = _ := by rw [hM]
end
end LongSort
/- Proof of Lemma A.10 resource recurrence and stable output (Sources/paper.tex
7685–7722). Independently proved in Mathlib. Actual OpenAI math sources
25d68c071b4859f800ddbe07a3d51f37830104d2 verified in this round: Apache-2.0,
GridWiringNetwork railPin/source_read/network_eval blob
c67720db8961fde7986b245c540224f329bb5cbe, RAMTranscript localRecords/Validator/
validators_iff blob a1a07cdde3d589f9b45ac200b695fdfeaa2c416e, license blob
261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64. Explicit wire indices and finite
permutation composition are architectural inspiration only; recurrence and
stable-order proof follow source and Mathlib, no imported/copied OpenAI code.
-/
namespace SortingResource
def split (k n : Nat) := min (n-k) ((n-2)/3)
theorem split_pos {k n : Nat} (hk : 4 ≤ k) (hn : k < n) : 0 < split k n := by
  unfold split
  omega
theorem split_le {k n : Nat} : split k n ≤ n-k := Nat.min_le_left _ _
theorem split_thrice {k n : Nat} (hk : 4 ≤ k) (hn : k < n) :
    3*split k n+2 ≤ n := by
  unfold split
  have h := Nat.min_le_right (n-k) ((n-2)/3)
  omega
theorem split_props {k n : Nat} (hk : 4≤k) (hn : k<n) :
    let c := split k n
    let C := 2^c
    let R := 2^(n-c)
    2≤C ∧ 2^k≤R ∧ C∣R ∧ 4*C^2≤R ∧ C*R=2^n ∧ n-c<n := by
  let c := split k n
  have hp : 0<c := split_pos hk hn
  have hl : c ≤ n-k := split_le
  have ht : 3*c+2≤n := split_thrice hk hn
  dsimp only
  change 2≤2^c ∧ 2^k≤2^(n-c) ∧ 2^c∣2^(n-c) ∧ 4*(2^c)^2≤2^(n-c) ∧ 2^c*2^(n-c)=2^n ∧ n-c<n
  refine ⟨?_,?_,?_,?_,?_,by omega⟩
  · change 2^1 ≤ 2^c
    exact Nat.pow_le_pow_right (by decide) hp
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact pow_dvd_pow 2 (by omega)
  · rw [← pow_mul]
    have he : 4*2^(c*2) = 2^(2+c*2) := by rw [pow_add]; rfl
    rw [he]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_add, show c+(n-c)=n by omega]

def resource (k n : Nat) : Nat :=
  if h : 4≤k ∧ k<n then 4*resource k (n-split k n)+2 else 1
termination_by n
decreasing_by
  have hp := split_pos h.1 h.2
  have hl : split k n ≤ n-k := split_le
  omega

theorem resource_pos (k n : Nat) : 0 < resource k n := by
  rw [resource]
  split <;> omega
theorem resource_base {k n : Nat} (h : n≤k) : resource k n=1 := by
  rw [resource]; simp [show ¬ k<n by omega]
theorem resource_step {k n : Nat} (hk : 4≤k) (hn : k<n) :
    resource k n = 4*resource k (n-split k n)+2 := by rw [resource]; simp [hk,hn]

theorem split_seventh {k n : Nat} (hk : 4≤k) (hn : k<n)
    (hh : k < n-split k n) : n ≤ 7*split k n := by
  unfold split at *
  have h : (n-2)/3 < n-k := by
    by_contra! h
    rw [min_eq_left h] at hh
    omega
  rw [min_eq_right h.le]
  omega

theorem resource_bound (k n : Nat) (hk : 4≤k) (hn : k≤n) :
    (resource k n : ℝ) ≤ 6*(1+(n:ℝ)/(k:ℝ))^32 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have hnon : 0 ≤ (n:ℝ)/(k:ℝ) := by positivity
    by_cases h : n≤k
    · rw [resource_base h]
      have hh : (1:ℝ) ≤ (1+(n:ℝ)/(k:ℝ))^32 := one_le_pow₀ (by linarith)
      norm_num
      linarith
    · have hkn : k<n := by omega
      let s := split k n
      have hs : 0<s := split_pos hk hkn
      have hsl : s≤n-k := split_le
      have hnk : k≤n-s := by omega
      rw [resource_step hk hkn]
      by_cases he : n-s≤k
      · rw [resource_base he]
        have hh : (1:ℝ) ≤ (1+(n:ℝ)/(k:ℝ))^32 := one_le_pow₀ (by linarith)
        norm_num
        linarith
      · have hsev : n≤7*s := split_seventh hk hkn (by omega)
        have hratio : 14*(1+((n-s:Nat):ℝ)/(k:ℝ)) ≤ 13*(1+(n:ℝ)/(k:ℝ)) := by
          have hsub : ((n-s:Nat):ℝ)=(n:ℝ)-(s:ℝ) := by exact_mod_cast Nat.cast_sub (show s≤n by omega)
          rw [hsub]
          field_simp
          have hsevR : (n:ℝ) ≤ 7*(s:ℝ) := by exact_mod_cast hsev
          have hknR : (k:ℝ)≤n := by exact_mod_cast hn
          nlinarith
        have hpow : (1+((n-s:Nat):ℝ)/(k:ℝ))^32 ≤
            ((13:ℝ)/14)^32*(1+(n:ℝ)/(k:ℝ))^32 := by
          rw [← mul_pow]
          apply pow_le_pow_left₀ (by positivity)
          linarith
        have hconst : 6*((13:ℝ)/14)^32 ≤ 1 := by norm_num
        have hrec := ih (n-s) (by omega) hnk
        have hpos : (1:ℝ) ≤ resource k (n-s) := by exact_mod_cast resource_pos k (n-s)
        have hb := mul_le_mul_of_nonneg_right hconst (show 0≤(1+(n:ℝ)/(k:ℝ))^32 by positivity)
        push_cast
        change (4*(resource k (n-s):ℝ)+2) ≤ _
        calc
          _ ≤ 6*(resource k (n-s):ℝ) := by linarith
          _ ≤ 6*(6*(1+((n-s:Nat):ℝ)/(k:ℝ))^32) := by linarith
          _ ≤ 6*(6*(((13:ℝ)/14)^32*(1+(n:ℝ)/(k:ℝ))^32)) := by gcongr
          _ ≤ 6*(1+(n:ℝ)/(k:ℝ))^32 := by nlinarith
end SortingResource

namespace SortingResource
theorem clog_width {L : Nat} (hL : 1 < L) :
    L ≤ 2^(Nat.clog 2 L) ∧ 2^(Nat.clog 2 L) ≤ 2*L := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have hp := Nat.pow_pred_clog_lt_self 2 hL
  change 2^(Nat.clog 2 L-1) < L at hp
  have hn : 0 < Nat.clog 2 L := by
    by_contra! h
    have h' := Nat.le_pow_clog (b:=2) (by decide) L
    simp [Nat.eq_zero_of_le_zero h] at h'
    omega
  have he : Nat.clog 2 L = (Nat.clog 2 L-1)+1 := by omega
  conv_lhs => rw [he,pow_succ]
  omega

theorem clog_le_ratio {k L : Nat} (hk : 4≤k) (hL : 2^k≤L) :
    (Nat.clog 2 L:ℝ)/(k:ℝ) ≤ 1+Real.logb 2 (L:ℝ)/(k:ℝ) := by
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hL1 : 1 ≤ L := (Nat.one_le_pow _ _ (by decide)).trans hL
  have hlog : 0 ≤ Real.logb 2 (L:ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hL1)
  have hc := Nat.ceil_lt_add_one hlog
  have he : ⌈Real.logb 2 (L:ℝ)⌉₊ = Nat.clog 2 L := Real.natCeil_logb_natCast 2 L
  rw [he] at hc
  apply (div_le_iff₀ hkR).2
  rw [add_mul,one_mul,div_mul_cancel₀ _ hkR.ne']
  have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  linarith

theorem logb_power_of_two (k : Nat) :
    Real.logb 2 ((2^k:Nat):ℝ) = k := by
  push_cast
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

theorem resource_ratio {k L : Nat} (hk : 4≤k) (hL : 2^k≤L) :
    (resource k (Nat.clog 2 L):ℝ) ≤
      (6*2^32:ℕ) * (1+Real.logb 2 (L:ℝ)/Real.logb 2 ((2^k:Nat):ℝ))^32 := by
  have hn : k≤Nat.clog 2 L := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 hL
  have h := resource_bound k _ hk hn
  rw [logb_power_of_two]
  have hx : (0:ℝ)≤Real.logb 2 (L:ℝ)/(k:ℝ) := by
    apply div_nonneg
    · apply Real.logb_nonneg (by norm_num)
      exact_mod_cast (Nat.one_le_pow _ _ (by decide)).trans hL
    · positivity
  have hr := clog_le_ratio hk hL
  calc
    _ ≤ 6*(1+(Nat.clog 2 L:ℝ)/(k:ℝ))^32 := h
    _ ≤ 6*(2*(1+Real.logb 2 (L:ℝ)/(k:ℝ)))^32 := by
      gcongr
      linarith
    _ = _ := by push_cast; rw [mul_pow]; ring

def workConstant : Nat := 12*2^32
noncomputable def cap (c : ℝ) : ℝ := (6*2^32:ℕ)*(1+max 0 c)^32
noncomputable def layerConstant (c : ℝ) : Nat := ⌈2*cap c⌉₊
noncomputable def callConstant (c : ℝ) : Nat := ⌈2*cap c⌉₊

theorem outer_budget (k L rounds calls volume : Nat) (hk : 4≤k) (hL : 2^k≤L)
    (hround : rounds≤resource k (Nat.clog 2 L))
    (hwork : 2^k*calls+volume ≤ 2^(Nat.clog 2 L)*resource k (Nat.clog 2 L)) :
    ((2^k*calls+volume:Nat):ℝ) ≤ (workConstant:ℝ)*(L:ℝ)*
      (1+Real.logb 2 (L:ℝ)/Real.logb 2 ((2^k:Nat):ℝ))^32 ∧
    ∀ c : ℝ, (L:ℝ) ≤ Real.rpow ((2^k:Nat):ℝ) c →
      2*rounds≤layerConstant c ∧ (calls:ℝ) ≤ (callConstant c:ℝ)*(1+(L:ℝ)/((2^k:Nat):ℝ)) := by
  have hN : 1 < 2^k := by
    have h : 2^1≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hwidth := (clog_width (hN.trans_le hL)).2
  have hwR : ((2^(Nat.clog 2 L):Nat):ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast hwidth
  have hres := resource_ratio hk hL
  have hcostR : ((2^k*calls+volume:Nat):ℝ) ≤
      ((2^(Nat.clog 2 L):Nat):ℝ)*(resource k (Nat.clog 2 L):ℝ) := by exact_mod_cast hwork
  constructor
  · calc
      _ ≤ _ := hcostR
      _ ≤ (2*(L:ℝ))*((6*2^32:ℕ)*(1+Real.logb 2 (L:ℝ)/Real.logb 2 ((2^k:Nat):ℝ))^32) := by
        gcongr
      _ = _ := by unfold workConstant; push_cast; ring
  · intro c hc
    have hNp : (0:ℝ)<((2^k:Nat):ℝ) := by exact_mod_cast (show 0<2^k by omega)
    have hLp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
    have hlog := Real.logb_le_logb_of_le (b:=2) (by norm_num) hLp hc
    change Real.logb 2 (L:ℝ) ≤ Real.logb 2 (((2^k:Nat):ℝ)^c) at hlog
    rw [Real.logb_rpow_eq_mul_logb_of_pos hNp,logb_power_of_two] at hlog
    have hkp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have hratio : Real.logb 2 (L:ℝ)/(k:ℝ) ≤ max 0 c :=
      ((div_le_iff₀ hkp).2 hlog).trans (le_max_right _ _)
    rw [logb_power_of_two] at hres
    have hcap : (resource k (Nat.clog 2 L):ℝ) ≤ cap c := by
      refine hres.trans ?_
      unfold cap
      gcongr
      apply add_nonneg zero_le_one
      apply div_nonneg
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤L by omega))
      · positivity
    have hceil : 2*cap c ≤ (layerConstant c:ℝ) := Nat.le_ceil _
    have hrR : (rounds:ℝ) ≤ resource k (Nat.clog 2 L) := by exact_mod_cast hround
    constructor
    · exact_mod_cast (show 2*(rounds:ℝ) ≤ (layerConstant c:ℝ) by linarith)
    · have hcv : (((2^k:Nat):ℝ)*(calls:ℝ)) ≤ ((2^(Nat.clog 2 L):Nat):ℝ)*(resource k (Nat.clog 2 L):ℝ) := by
        push_cast at hcostR ⊢
        linarith [show 0≤(volume:ℝ) by positivity]
      have hcc : (((2^k:Nat):ℝ)*(calls:ℝ)) ≤ 2*(L:ℝ)*cap c := by
        exact hcv.trans (mul_le_mul hwR hcap (by positivity) (by positivity))
      have hcall : (calls:ℝ) ≤ 2*cap c*((L:ℝ)/((2^k:Nat):ℝ)) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hNp).2
        simpa [mul_comm,mul_left_comm,mul_assoc] using hcc
      have hcapPos : 0≤cap c := by unfold cap; positivity
      have hceil' : 2*cap c ≤ (callConstant c:ℝ) := Nat.le_ceil _
      have hdiv : 0≤(L:ℝ)/((2^k:Nat):ℝ) := by positivity
      exact hcall.trans (mul_le_mul hceil' (by linarith) hdiv (by positivity))
end SortingResource

namespace SortingResource
theorem four_le_exponent {N k : Nat} (hN : 16≤N) (hk : N=2^k) : 4≤k := by
  by_contra! h
  have hp : 2^k<2^4 := Nat.pow_lt_pow_right (by decide) h
  rw [hk] at hN
  norm_num at hp
  omega
end SortingResource
namespace SortingStable
def base {α : Type*} [LinearOrder α] {L padding : Nat} (key : Fin L→α) :
    Fin (L+padding) → WithBot (WithTop α) :=
  Fin.addCases (fun i=>((key i : WithTop α):WithBot (WithTop α)))
    (fun _=>((⊤ : WithTop α):WithBot (WithTop α)))

def tagged {α : Type*} [LinearOrder α] {L padding : Nat} (key : Fin L→α) :
    Fin (L+padding) → Lex (WithBot (WithTop α) × Fin (L+padding)) :=
  fun i=>toLex (base key i,i)

theorem tagged_inj {α : Type*} [LinearOrder α] {L padding : Nat} (key : Fin L→α) :
    Function.Injective (tagged (padding:=padding) key) := by
  intro i j h
  exact congrArg (fun p : Lex (WithBot (WithTop α) × Fin (L+padding))=>(ofLex p).2) h

def extendSort {α : Type*} [LinearOrder α] {L padding : Nat} (key : Fin L→α) :
    Equiv.Perm (Fin (L+padding)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Tuple.sort key) (Equiv.refl (Fin padding))).trans finSumFinEquiv)

@[simp] theorem extendSort_left {α : Type*} [LinearOrder α] {L padding : Nat} (key : Fin L→α) (i : Fin L) :
    extendSort (padding:=padding) key (i.castAdd padding) = (Tuple.sort key i).castAdd padding := by
  simp [extendSort,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_apply_left]

@[simp] theorem extendSort_right {α : Type*} [LinearOrder α] {L padding : Nat} (key : Fin L→α) (i : Fin padding) :
    extendSort (padding:=padding) key (i.natAdd L) = i.natAdd L := by
  simp [extendSort,finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_apply_right]

theorem extendSort_monotone {α : Type*} [LinearOrder α] {L padding : Nat} (key : Fin L→α) :
    Monotone ((tagged (padding:=padding) key) ∘ extendSort key) := by
  intro i j
  refine Fin.addCases ?_ ?_ i <;> refine fun a=>Fin.addCases ?_ ?_ j <;> intro b hab
  · simp only [Function.comp_apply,extendSort_left,tagged,base,Fin.addCases_left]
    apply Prod.Lex.toLex_le_toLex'.2
    have hh : a≤b := by exact hab
    have hm := Tuple.monotone_sort key hh
    constructor
    · change (((key (Tuple.sort key a):WithTop α):WithBot (WithTop α))) ≤ (((key (Tuple.sort key b):WithTop α):WithBot (WithTop α)))
      exact_mod_cast hm
    · intro he
      change (((key (Tuple.sort key a):WithTop α):WithBot (WithTop α))) = (((key (Tuple.sort key b):WithTop α):WithBot (WithTop α))) at he
      have hkey : key (Tuple.sort key a) = key (Tuple.sort key b) := by exact_mod_cast he
      have ht := Tuple.isStable_sort key hh hkey
      exact ht
  · simp only [Function.comp_apply,extendSort_left,extendSort_right,tagged,base,Fin.addCases_left,Fin.addCases_right]
    apply Prod.Lex.toLex_le_toLex.2
    exact Or.inl (by change (((key (Tuple.sort key a):WithTop α):WithBot (WithTop α))) < ((⊤:WithTop α):WithBot (WithTop α)); exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
  · exfalso
    have h1 := a.isLt
    have h2 := b.isLt
    exact (show False by simp [Fin.le_iff_val_le_val] at hab; omega)
  · simp only [Function.comp_apply,extendSort_right,tagged,base,Fin.addCases_right]
    exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl,hab⟩)

theorem stable_output {α : Type*} [LinearOrder α] {L padding : Nat}
    (key : Fin L→α) (σ : Equiv.Perm (Fin (L+padding)))
    (h : Monotone (tagged (padding:=padding) key ∘ σ)) :
    ∀ j : Fin L, σ (j.castAdd padding) = (Tuple.sort key j).castAdd padding := by
  have he := Tuple.unique_monotone h (extendSort_monotone (padding:=padding) key)
  intro j
  have hh := congrFun he (j.castAdd padding)
  exact (tagged_inj key hh).trans (extendSort_left key j)
end SortingStable
namespace LongSort
noncomputable section
theorem col_eq_straight (C R : Nat) (a : Fin C) (j : Fin R) :
    colEmbed C R (a,j) = ColumnCleanup.straightIndex a j := by
  apply Fin.ext
  simp [colEmbed,finProdFinEquiv_apply_val,ColumnCleanup.straightIndex]; ring
theorem shift_eq (C R : Nat) (hC : 0<C) (a : Fin (C-1)) (j : Fin R) :
    shiftedEmbed C R hC (a,j) = ColumnCleanup.shiftIndex a j := by
  apply Fin.ext
  change R/2+(finProdFinEquiv (a,j)).val = R/2+a.val*R+j.val
  rw [finProdFinEquiv_apply_val]
  ring
theorem cyclic_eq (C K : Nat) : cyclicPerm C (C*K) K rfl = LongerColumn.permP C K := by
  ext i
  obtain ⟨⟨q,a,k⟩,rfl⟩ := (cyclicNewCode C (C*K) K rfl).surjective i
  have he : cyclicNewCode C (C*K) K rfl (q,a,k) = LongerColumn.newEquiv C K (q,a,k) := by
    apply Fin.ext
    rw [cyclicNewCode_val,LongerColumn.newIndex_val]
  rw [cyclicPerm_val]
  rw [he,LongerColumn.P_spec,LongerColumn.oldIndex_val]
theorem row_eq (C R : Nat) : rowReadPerm C R = LongerColumn.permQ C R := by
  ext i
  obtain ⟨⟨r,q⟩,rfl⟩ := (rowsCode C R).surjective i
  have he : rowsCode C R (r,q) = LongerColumn.rowEquiv C R (r,q) := by
    apply Fin.ext
    rw [rowsCode_val,LongerColumn.rowIndex_val]
  rw [rowReadPerm_val]
  rw [he,LongerColumn.Q_spec,LongerColumn.colIndex_val]
theorem block_global {α : Type*} [LinearOrder α] {C R M : Nat}
    (e : (Fin C × Fin R) ↪ Fin M) (F : (Fin M → α) → Fin M → α)
    (h : BlockSortOp e F) (f : Fin M → α) :
    ∃ p : Equiv.Perm (Fin M), ∃ σ : Fin C→Equiv.Perm (Fin R),
      (∀ i, F f i = f (p i)) ∧
      (∀ a j, p (e (a,j)) = e (a,σ a j)) ∧
      (∀ i, (∀ a j, e (a,j) ≠ i) → p i=i) := by
  classical
  choose σ hσ using (h f).2.1
  let p := extend e (prodPerm σ)
  have hperm : ∀ a j, p (e (a,j)) = e (a,σ a j) := by
    intro a j
    simp [p,extend_image,prodPerm]
  have hfixed : ∀ i, (∀ a j, e (a,j) ≠ i) → p i=i := by
    intro i hi
    apply extend_outside
    intro a
    exact hi a.1 a.2
  refine ⟨p,σ,?_,hperm,hfixed⟩
  intro i
  by_cases hi : ∃ a j, e (a,j)=i
  · obtain ⟨a,j,rfl⟩ := hi
    rw [hperm]
    exact hσ a j
  · rw [hfixed i (by push_neg at hi; exact hi)]
    apply (h f).2.2 i
    intro a ha
    exact hi ⟨a.1,a.2,ha⟩
set_option maxHeartbeats 1000000 in
theorem columnStage (C R K : Nat) (hR : C*K=R) (hC : 0<C) (hCC : 2≤C)
    (hlarge : 4*C^2≤R) (hEven : R%2=0) : ColumnStageCorrect.{u} C R K hR hC := by
  subst R
  intro α inst col shift hc hs f
  let old := col f
  let sorted := col (old ∘ cyclicPerm C (C*K) K rfl)
  let x := sorted ∘ rowReadPerm C (C*K)
  let y := col x
  let z := shift y
  have hpR : 0<C*K := by nlinarith
  have hm1 : ∀ a : Fin C, Monotone (fun r : Fin (C*K) => old (LongerColumn.colEquiv C (C*K) (a,r))) := (hc f).1
  have hm2 : ∀ q : Fin C, Monotone (fun r : Fin (C*K) => sorted (LongerColumn.colEquiv C (C*K) (q,r))) := (hc (old ∘ cyclicPerm C (C*K) K rfl)).1
  have hm3 : ∀ q : Fin C, ∃ e : Equiv.Perm (Fin (C*K)), ∀ r,
      sorted (LongerColumn.colEquiv C (C*K) (q,r)) =
        old (LongerColumn.permP C K (LongerColumn.colEquiv C (C*K) (q,e r))) := by
    intro q
    obtain ⟨e,he⟩ := (hc (old ∘ cyclicPerm C (C*K) K rfl)).2.1 q
    refine ⟨e,fun r=>?_⟩
    have hh := he r
    change sorted (LongerColumn.colEquiv C (C*K) (q,r)) = old (cyclicPerm C (C*K) K rfl (LongerColumn.colEquiv C (C*K) (q,e r))) at hh
    rw [cyclic_eq] at hh
    exact hh
  obtain ⟨p,σ,hp,hpperm,hpfixed⟩ := block_global _ _ hc x
  obtain ⟨q,τ,hq,hqperm,hqfixed⟩ := block_global _ _ hs y
  have hstraight : ColumnCleanup.BlockSort (ColumnCleanup.straightBlock (C*K)) x y := by
    apply ColumnCleanup.straight_blockSort hpR x y p σ hp
    · simpa only [col_eq_straight] using hpperm
    · simpa only [col_eq_straight] using (hc x).1
  have hshift : ColumnCleanup.BlockSort (ColumnCleanup.shiftedBlock (C*K)) y z := by
    apply ColumnCleanup.shifted_blockSort hC hpR hEven y z q τ hq
    · simpa only [shift_eq] using hqperm
    · simpa only [shift_eq] using hqfixed
    · simpa only [shift_eq] using (hs y).1
    · obtain ⟨_,_,_,h⟩ := hstraight
      exact h
  change Monotone z
  intro i j hij
  by_contra! hji
  let cut : α → Bool := fun a=>decide (z i ≤ a)
  have hcut : Monotone cut := by
    intro a b hab
    by_cases h : z i ≤ a
    · simp [cut,h,h.trans hab]
    · simp [cut,h]
  obtain ⟨lo,hi,hlo,hhi,hlen,hpre,hpost⟩ := LongerColumn.four_pass_threshold_window hC old sorted (z i) hm1 hm2 hm3
  have hb : ColumnCleanup.boundedDisorder lo hi (cut ∘ x) := by
    constructor
    · intro t ht
      have h := hpre t ht
      simp only [cut,Function.comp_apply,x,row_eq,decide_eq_false_iff_not]
      exact not_le.mpr h
    · intro t ht
      have h := hpost t ht
      simp only [cut,Function.comp_apply,x,row_eq,decide_eq_true_eq]
      exact le_of_not_gt h
  have hl : hi-lo≤(C*K)/2 := by
    have hh : 2*(hi-lo)≤C*K := by nlinarith
    omega
  have hh := ColumnCleanup.two_pass_cleanup hpR hl hb
    (ColumnCleanup.blockSort_map hstraight cut hcut)
    (ColumnCleanup.blockSort_map hshift cut hcut)
  have hbad := hh hij
  simp [cut,not_le.mpr hji] at hbad
  exact (by decide : ¬ true ≤ false) hbad
end
end LongSort
namespace LongSort
noncomputable section
set_option maxHeartbeats 1000000 in
theorem network_resource (k n : Nat) (hk : 4≤k) (hkn : k≤n) :
    ∃ net : Network (2^k) (2^n), Network.Correct.{u} net ∧
      rounds net ≤ SortingResource.resource k n ∧
      2^k*totalCalls net+volume net ≤ 2^n*SortingResource.resource k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n=k
    · subst n
      refine ⟨base (2^k),base_correct _,?_⟩
      rw [SortingResource.resource_base (Nat.le_refl k)]
      simp [base,oneRound,rounds,totalCalls,volume,Round.volume]
    · have hlt : k<n := by omega
      let c := splitExp k n
      let C := 2^c
      let R := 2^(n-c)
      let K := 2^(n-2*c)
      obtain ⟨hc,hlo,hhi,hthree⟩ := splitExp_facts k n hk hlt
      obtain ⟨hC,hR,hM,hN,hlarge⟩ := splitExp_powers k n hk hlt
      change 2≤C at hC
      change C*K=R at hR
      change C*R=2^n at hM
      change 4*C^2≤R at hlarge
      have hCpos : 0<C := by omega
      have hEven : R%2=0 := by
        dsimp [R]
        have he : n-c=(n-c-1)+1 := by omega
        rw [he,pow_succ]
        simp
      obtain ⟨child,hcorrect,hround,hwork⟩ := ih (n-c) hhi hlo
      let big : Network (2^k) (C*R) := fourPass (K:=K) hR hCpos child
      have hbig : Network.Correct.{u} big := fourPass_correct hR hCpos child hcorrect
        (columnStage C R K hR hCpos hC hlarge hEven)
      refine ⟨castNetwork hM big,castNetwork_correct hM big hbig,?_⟩
      simp only [castNetwork_rounds,castNetwork_calls,castNetwork_volume]
      have hres : SortingResource.resource k n = 4*SortingResource.resource k (n-c)+2 :=
        SortingResource.resource_step hk hlt
      rw [hres]
      constructor
      · dsimp [big]
        rw [fourPass_rounds]
        omega
      · have hcall := fourPass_calls (N:=2^k) hR hCpos child
        have hvol := fourPass_volume (N:=2^k) hR hCpos child
        have hmul := Nat.mul_le_mul_left (2^k) hcall
        have hwork' := Nat.mul_le_mul_left (4*C) hwork
        change 2^k*totalCalls child+volume child ≤ R*SortingResource.resource k (n-c) at hwork
        calc
          2^k*totalCalls big+volume big ≤ 2^k*(4*C*totalCalls child)+(4*C*volume child+2*(C*R)) := Nat.add_le_add hmul hvol
          _ = 4*C*(2^k*totalCalls child+volume child)+2*(C*R) := by ring
          _ ≤ 4*C*(R*SortingResource.resource k (n-c))+2*(C*R) := Nat.add_le_add_right (Nat.mul_le_mul_left (4*C) hwork) _
          _ = (C*R)*(4*SortingResource.resource k (n-c)+2) := by ring
          _ = _ := by rw [hM]
end
end LongSort

set_option maxHeartbeats 2000000 in
theorem longerSortingProof :
∃ (workConstant exponent : Nat) (layerConstant callConstant : Real → Nat),
  ∀ N L : Nat, 16 ≤ N → (∃ k : Nat, N = 2 ^ k) → N ≤ L →
    ∃ (padding rounds : Nat) (lowerSentinel : Fin padding → Bool),
      let width := L + padding
      ∃ (output : Fin L ↪o Fin width) (calls : Fin rounds → Nat)
        (wiring : Fin rounds → Equiv.Perm (Fin width))
        (blocks : (r : Fin rounds) → (Fin (calls r) × Fin N) ↪ Fin width),
        let totalCalls := Finset.sum (Finset.univ : Finset (Fin rounds)) calls
        let permutationVolume :=
          Finset.sum (Finset.univ : Finset (Fin rounds)) (fun r =>
            (Finset.filter (fun i => wiring r i ≠ i)
              (Finset.univ : Finset (Fin width))).card)
        ((N * totalCalls + permutationVolume : Nat) : Real) ≤
          (workConstant : Real) * (L : Real) *
            (1 + Real.logb 2 (L : Real) / Real.logb 2 (N : Real)) ^ exponent ∧
        (∀ c : Real, (L : Real) ≤ Real.rpow (N : Real) c →
          2 * rounds ≤ layerConstant c ∧
          (totalCalls : Real) ≤ (callConstant c : Real) * (1 + (L : Real) / (N : Real))) ∧
        ∀ (α : Type*) [LinearOrder α],
          let Key := Lex (WithBot (WithTop α) × Fin width)
          ∀ sortN : (Fin N → Key) → Equiv.Perm (Fin N),
            (∀ f : Fin N → Key, Monotone (fun j => f (sortN f j)) ∧
              IsStable f (sortN f)) →
            ∀ key : Fin L → α,
              let baseKey : Fin width → WithBot (WithTop α) :=
                Fin.addCases (fun i => ((key i : WithTop α) : WithBot (WithTop α)))
                  (fun i => if lowerSentinel i then ⊥ else ((⊤ : WithTop α) : WithBot (WithTop α)))
              let taggedKey : Fin width → Key := fun i => toLex (baseKey i, i)
              ∃ trace : Fin (rounds + 1) → Equiv.Perm (Fin width),
                trace 0 = Equiv.refl (Fin width) ∧
                (∀ r : Fin rounds,
                  let afterWiring := fun i : Fin width => trace (Fin.castSucc r) (wiring r i)
                  (∀ (b : Fin (calls r)) (j : Fin N),
                    let f := fun s : Fin N => taggedKey (afterWiring (blocks r (b, s)))
                    trace (Fin.succ r) (blocks r (b, j)) =
                      afterWiring (blocks r (b, sortN f j))) ∧
                  (∀ i : Fin width, (∀ p : Fin (calls r) × Fin N, blocks r p ≠ i) →
                    trace (Fin.succ r) i = afterWiring i)) ∧
                ∀ j : Fin L,
                  trace (Fin.last rounds) (output j) = Fin.castAdd padding (Tuple.sort key j)
 := by
  classical
  refine ⟨SortingResource.workConstant,32,SortingResource.layerConstant,SortingResource.callConstant,?_⟩
  intro N L hN hpow hL
  obtain ⟨k,rfl⟩ := hpow
  have hk := SortingResource.four_le_exponent hN (show 2^k=2^k by rfl)
  let n := Nat.clog 2 L
  have hLp : 1<L := by omega
  have hwidth := (SortingResource.clog_width hLp).1
  have hkn : k≤n := by
    by_contra! h
    have hh := Nat.pow_lt_pow_right (by decide : 1<(2:Nat)) h
    exact (not_lt_of_ge (hL.trans hwidth)) hh
  obtain ⟨net,hcorrect,hround,hwork⟩ := LongSort.network_resource k n hk hkn
  have hb := SortingResource.outer_budget k L (LongSort.rounds net) (LongSort.totalCalls net) (LongSort.volume net) hk hL hround hwork
  let padding := 2^n-L
  have hw : 2^n=L+padding := by
    have hwidth' : L≤2^n := hwidth
    dsimp only [padding]
    omega
  let net' := LongSort.castNetwork hw net
  have hc' := LongSort.castNetwork_correct hw net hcorrect
  let output : Fin L ↪o Fin (L+padding) := Fin.castAddOrderEmb padding
  refine ⟨padding,LongSort.rounds net',fun _=>false,output,LongSort.calls net',LongSort.wiring net',LongSort.blocks net',?_⟩
  dsimp only
  rw [LongSort.totalCalls_fin,LongSort.volume_fin]
  have hr' := LongSort.castNetwork_rounds hw net
  have hcall' := LongSort.castNetwork_calls hw net
  have hv' := LongSort.castNetwork_volume hw net
  refine ⟨?_,?_,?_⟩
  · simpa only [net',hcall',hv'] using hb.1
  · simpa only [net',hr',hcall'] using hb.2
  · intro α inst sortN hs key
    let Key := Lex (WithBot (WithTop α) × Fin (L+padding))
    let taggedKey : Fin (L+padding) → Key := SortingStable.tagged (padding:=padding) key
    let tr := net'.trace sortN taggedKey
    refine ⟨tr,LongSort.trace_zero _ _ _,fun r=>LongSort.trace_transition _ _ _ r,?_⟩
    have hsorted := hc' Key sortN (fun f=>(hs f).1) taggedKey
    rw [LongSort.trace_final] at hsorted
    exact SortingStable.stable_output (padding:=padding) key (tr (Fin.last (LongSort.rounds net'))) hsorted



theorem SortingLongerLists : (
∃ (workConstant exponent : Nat) (layerConstant callConstant : Real → Nat),
  ∀ N L : Nat, 16 ≤ N → (∃ k : Nat, N = 2 ^ k) → N ≤ L →
    ∃ (padding rounds : Nat) (lowerSentinel : Fin padding → Bool),
      let width := L + padding
      ∃ (output : Fin L ↪o Fin width) (calls : Fin rounds → Nat)
        (wiring : Fin rounds → Equiv.Perm (Fin width))
        (blocks : (r : Fin rounds) → (Fin (calls r) × Fin N) ↪ Fin width),
        let totalCalls := Finset.sum (Finset.univ : Finset (Fin rounds)) calls
        let permutationVolume :=
          Finset.sum (Finset.univ : Finset (Fin rounds)) (fun r =>
            (Finset.filter (fun i => wiring r i ≠ i)
              (Finset.univ : Finset (Fin width))).card)
        ((N * totalCalls + permutationVolume : Nat) : Real) ≤
          (workConstant : Real) * (L : Real) *
            (1 + Real.logb 2 (L : Real) / Real.logb 2 (N : Real)) ^ exponent ∧
        (∀ c : Real, (L : Real) ≤ Real.rpow (N : Real) c →
          2 * rounds ≤ layerConstant c ∧
          (totalCalls : Real) ≤ (callConstant c : Real) * (1 + (L : Real) / (N : Real))) ∧
        ∀ (α : Type*) [LinearOrder α],
          let Key := Lex (WithBot (WithTop α) × Fin width)
          ∀ sortN : (Fin N → Key) → Equiv.Perm (Fin N),
            (∀ f : Fin N → Key, Monotone (fun j => f (sortN f j)) ∧
              IsStable f (sortN f)) →
            ∀ key : Fin L → α,
              let baseKey : Fin width → WithBot (WithTop α) :=
                Fin.addCases (fun i => ((key i : WithTop α) : WithBot (WithTop α)))
                  (fun i => if lowerSentinel i then ⊥ else ((⊤ : WithTop α) : WithBot (WithTop α)))
              let taggedKey : Fin width → Key := fun i => toLex (baseKey i, i)
              ∃ trace : Fin (rounds + 1) → Equiv.Perm (Fin width),
                trace 0 = Equiv.refl (Fin width) ∧
                (∀ r : Fin rounds,
                  let afterWiring := fun i : Fin width => trace (Fin.castSucc r) (wiring r i)
                  (∀ (b : Fin (calls r)) (j : Fin N),
                    let f := fun s : Fin N => taggedKey (afterWiring (blocks r (b, s)))
                    trace (Fin.succ r) (blocks r (b, j)) =
                      afterWiring (blocks r (b, sortN f j))) ∧
                  (∀ i : Fin width, (∀ p : Fin (calls r) × Fin N, blocks r p ≠ i) →
                    trace (Fin.succ r) i = afterWiring i)) ∧
                ∀ j : Fin L,
                  trace (Fin.last rounds) (output j) = Fin.castAdd padding (Tuple.sort key j)
) :=
(by exact longerSortingProof)
