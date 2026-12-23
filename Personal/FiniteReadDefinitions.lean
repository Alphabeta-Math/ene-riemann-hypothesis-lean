import Mathlib
import Personal.FixedContext

/-!
Definitions for the retained-label model in §§10 and 15 of hexagon:2612.02867v1.

The View, Holds, and additive-share constructions are locally adapted from
OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2:
ExtendedRiemannHypothesis/Price/View/Defs.lean, Label/Holds.lean,
Label/Read.lean, and Read/Cost.lean. Apache-2.0; see
LICENSES/OpenAI-reference-APACHE-2.0.txt and INSPIRATION.md.

Only Mathlib and checked local definitions are imported. No external theorem
is imported or assumed. This file defines concrete views and normalized read
costs; it supplies neither the sharing theorem nor an article endpoint proof.
The actual integer-circuit schedule and its source connection remain separate
translation obligations. In particular an arbitrary View is not asserted to
be the article's full retained circuit context.
-/

noncomputable section
namespace EnePaper.FiniteRead

abbrev Plane := FixedContext.Plane
local instance (p : Prop) : Decidable p := Classical.propDecidable p

structure View (E : Type) where
  rel : Plane → E → E → Prop
  equivalence (s : Plane) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View

variable {E D : Type}

def Has (V : View E) (s : Plane) {A : Type} (x : E → A) : Prop :=
  ∀ e e', V.rel s e e' → x e = x e'

def retains (V : View E) (W : View D) (j : D → E) : Prop :=
  ∀ s e e', W.rel s e e' → V.rel s (j e) (j e')

def empty (E : Type) : View E where
  rel := fun _ _ _ => True
  equivalence := fun _ => ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  fin := by simp

def combine (V W : View E) : View E where
  rel := fun s e e' => V.rel s e e' ∧ W.rel s e e'
  equivalence := fun s =>
    ⟨fun e => ⟨(V.equivalence s).refl e, (W.equivalence s).refl e⟩,
      fun h => ⟨(V.equivalence s).symm h.1, (W.equivalence s).symm h.2⟩,
      fun h k => ⟨(V.equivalence s).trans h.1 k.1,
        (W.equivalence s).trans h.2 k.2⟩⟩
  fin := (V.fin.union W.fin).subset (by
    rintro s ⟨e, e', h⟩
    rcases not_and_or.mp h with h | h
    · exact Or.inl ⟨e, e', h⟩
    · exact Or.inr ⟨e, e', h⟩)

def copies {A : Type} (sites : Finset Plane) (x : E → A) : View E where
  rel := fun s e e' => s ∈ sites → x e = x e'
  equivalence := fun _ =>
    ⟨fun _ _ => rfl, fun h hs => (h hs).symm,
      fun h k hs => (h hs).trans (k hs)⟩
  fin := sites.finite_toSet.subset (by
    rintro s ⟨e, e', h⟩
    exact (Classical.not_imp.mp h).1)

def center (V : View E) : View E := V.combine (copies {0} (id : E → E))

def comap (V : View E) (j : D → E) : View D where
  rel := fun s e e' => V.rel s (j e) (j e')
  equivalence := fun s =>
    ⟨fun e => (V.equivalence s).refl (j e),
      fun h => (V.equivalence s).symm h,
      fun h k => (V.equivalence s).trans h k⟩
  fin := V.fin.subset (by rintro s ⟨e, e', h⟩; exact ⟨j e, j e', h⟩)

def join {I : Type} [Fintype I] (V : I → View E) : View E where
  rel := fun s e e' => ∀ i, (V i).rel s e e'
  equivalence := fun s =>
    ⟨fun e i => ((V i).equivalence s).refl e,
      fun h i => ((V i).equivalence s).symm (h i),
      fun h k i => ((V i).equivalence s).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨e, e', h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, e, e', hi⟩)

inductive Holds (V : View E) : Plane → {A : Type} → (E → A) → Prop where
  | actual {s : Plane} {A : Type} {x : E → A} (h : V.Has s x) : V.Holds s x
  | combine {s : Plane} {A B C : Type} {x : E → A} {y : E → B} {z : E → C}
      (hx : V.Holds s x) (hy : V.Holds s y)
      (h : ∀ e e', x e = x e' → y e = y e' → z e = z e') : V.Holds s z
  | segment {s t : Plane} {A : Type} {x : E → A}
      (hs : V.Holds s x) (ht : V.Holds t x)
      {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      V.Holds (a • s + b • t) x

def sites (V : View E) : Finset Plane := V.fin.toFinset

def localSetoid (V : View E) (s : Plane) : Setoid E :=
  ⟨V.rel s, V.equivalence s⟩

abbrev LocalAlphabet (V : View E) (s : Plane) := Quotient (V.localSetoid s)

def tensor {k : Type} [CommRing k] [Fintype E] (V : View E) : FixedContext.Tensor k ↥V.sites := by
  classical
  letI (s : ↥V.sites) : Fintype (V.LocalAlphabet s.val) := Fintype.ofFinite _
  exact ⟨fun s => Fintype.card (V.LocalAlphabet s.val), fun a =>
    Finset.sum Finset.univ (fun e : E =>
      if ∀ s : ↥V.sites,
        (Fintype.equivFin (V.LocalAlphabet s.val)).symm (a s) =
          Quotient.mk (V.localSetoid s.val) e then 1 else 0)⟩

def cost {k : Type} [CommRing k] [Fintype E] (J : FixedContext.Values k) (V : View E) : EReal :=
  J V.sites (V.tensor (k := k))

def centeredCost {k : Type} [CommRing k] [Fintype E]
    (J : FixedContext.Values k) (V : View E) : EReal :=
  V.center.cost J

end View

abbrev Shares {E G I : Type} [Fintype I] [AddCommGroup G] (x : E → G) :=
  {a : E × (I → G) // Finset.sum Finset.univ a.2 = x a.1}

namespace Shares

def base {E G I : Type} [Fintype I] [AddCommGroup G] {x : E → G}
    (a : Shares (I := I) x) : E := a.val.1

def part {E G I : Type} [Fintype I] [AddCommGroup G] {x : E → G}
    (a : Shares (I := I) x) : I → G := a.val.2

end Shares

def View.read {E G I : Type} [Fintype I] [AddCommGroup G]
    (V : View E) (x : E → G) (holdings : I → Finset Plane) : View (Shares (I := I) x) :=
  (V.comap Shares.base).combine
    ((View.copies {0} Shares.part).combine
      (View.join fun i => View.copies (holdings i) (fun a => a.part i)))

def support (s : Finset Plane) (P : Plane) : Real :=
  (insert 0 s).sup' (Finset.insert_nonempty 0 s) (fun a => inner Real a P)

def mask {I : Type} [Fintype I] [Nonempty I]
    (holdings : I → Finset Plane) (P : Plane) : Real :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => support (holdings i) P)

def normalizedCost {k E G I : Type} [CommRing k] [Fintype E] [Fintype I]
    [AddCommGroup G] [Fintype G] (J : FixedContext.Values k)
    (V : View E) (x : E → G) (holdings : I → Finset Plane) : EReal :=
  (V.read x holdings).centeredCost J - V.centeredCost J -
    ((View.empty Unit).read (fun _ => (0 : G)) holdings).centeredCost J

/-- Semantic zero increment in every extension, for every representing list.
This is not an assumption of certificate soundness. -/
def Valid {k E G : Type} [CommRing k] [AddCommGroup G] [Fintype G]
    (J : FixedContext.Values k) (V : View E) (x : E → G) (f : Plane → Real) : Prop :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (W : View D) (j : D → E),
    V.retains W.center j →
      ∀ (I : Type) [Fintype I] [Nonempty I] (holdings : I → Finset Plane),
        mask holdings = f → normalizedCost J W (x ∘ j) holdings = 0

/-- Independent packet tails retain one common old assignment. This is the
joint context, with all of the per-packet copies on the same base variables. -/
def View.parallelRetained {E P : Type} [Fintype P] (fresh : P → Type)
    (old : View E) (packet : ∀ p, View (E × fresh p)) :
    View (E × ((p : P) → fresh p)) :=
  ((old.comap Prod.fst).combine
    (View.join fun p => (packet p).comap
      (fun (a : E × ((p : P) → fresh p)) => (a.1, a.2 p)))).center

end EnePaper.FiniteRead
