import Mathlib
import Personal.ReadCertificates

/-!
The sharewise additive-homomorphism scope of hexagon:2612.02867v1,
§10.2 (paper.tex 3394–3433). Certificates may pass through finite cyclic
share groups, while the eñe product constructor below is restricted to
actual multiplication in G_e = ZMod(q^e) for the fixed prime q.

This extends the local certificate format, attributed in
Personal/ReadCertificates.lean to OpenAI/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
No external module or theorem is imported. These are syntactic definitions;
zero normalized J increment in arbitrary retaining extensions is a separate
soundness obligation, not an additional certificate hypothesis.
-/

noncomputable section
namespace EnePaper.FiniteRead

structure CyclicShareGroup where
  Carrier : Type
  add : AddCommGroup Carrier
  finite : Fintype Carrier
  cyclic : letI : AddCommGroup Carrier := add; IsAddCyclic Carrier

attribute [instance] CyclicShareGroup.add CyclicShareGroup.finite

def residueShareGroup (q : Nat) (hq : Nat.Prime q) (e : Nat) : CyclicShareGroup := by
  letI : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  exact ⟨ZMod (q ^ e), inferInstance, inferInstance, ZMod.instIsAddCyclic (q ^ e)⟩

inductive GroupKnows {E : Type} (V : View E) (q : Nat) (hq : Nat.Prime q) :
    (G : CyclicShareGroup) → (E → G.Carrier) → (Plane → Real) → Prop where
  | const (G : CyclicShareGroup) (c : G.Carrier) (f : Plane → Real)
      (hf : GenuineProfile f) : GroupKnows V q hq G (fun _ => c) f
  | holds (G : CyclicShareGroup) {x : E → G.Carrier} (sites : Finset Plane)
      (h : ∀ s ∈ sites, V.center.Holds s x) :
      GroupKnows V q hq G x (support sites)
  | decrease {G : CyclicShareGroup} {x : E → G.Carrier} {f g : Plane → Real}
      (h : GroupKnows V q hq G x f) (profile : GenuineProfile g)
      (hg : ∀ P, g P ≤ f P) : GroupKnows V q hq G x g
  | add {G : CyclicShareGroup} {x y : E → G.Carrier} {f g : Plane → Real}
      (hx : GroupKnows V q hq G x f) (hy : GroupKnows V q hq G y g) :
      GroupKnows V q hq G (x + y) (fun P => min (f P) (g P))
  | neg {G : CyclicShareGroup} {x : E → G.Carrier} {f : Plane → Real}
      (hx : GroupKnows V q hq G x f) : GroupKnows V q hq G (-x) f
  | map {G H : CyclicShareGroup} {x : E → G.Carrier} {f : Plane → Real}
      (hx : GroupKnows V q hq G x f) (a : G.Carrier →+ H.Carrier) :
      GroupKnows V q hq H (a ∘ x) f
  | mul (e : Nat) {x y : E → ZMod (q ^ e)} {f g h : Plane → Real}
      (hx : GroupKnows V q hq (residueShareGroup q hq e) x f)
      (hy : GroupKnows V q hq (residueShareGroup q hq e) y g)
      (profile : GenuineProfile h)
      (bound : ∀ P Q, h (P + Q) ≤ f P + g Q) :
      GroupKnows V q hq (residueShareGroup q hq e) (x * y) h
  | maximum {G : CyclicShareGroup} {x : E → G.Carrier} {f g : Plane → Real}
      (hf : GroupKnows V q hq G x f) (hg : GroupKnows V q hq G x g) :
      GroupKnows V q hq G x (fun P => max (f P) (g P))

def GroupCertified {E : Type} (V : View E) (q : Nat) (hq : Nat.Prime q)
    (N : Nat) (x : E → ZMod (q ^ N)) (f : Plane → Real) : Prop :=
  GenuineProfile f ∧ GroupKnows V q hq (residueShareGroup q hq N) x f

end EnePaper.FiniteRead
