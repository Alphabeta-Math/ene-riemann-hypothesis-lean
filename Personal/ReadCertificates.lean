import Mathlib
import Personal.FiniteReadDefinitions

/-!
Certificates for the §15.5 use of §10.2, on concrete retained assignments
with the fixed prime q and residue signal group G_N=ZMod(q^N).

The inductive certificate format is adapted from
OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Certificates.lean
(Apache-2.0). The constructors below use the Hexagon finite-read operations.
See INSPIRATION.md and LICENSES/OpenAI-reference-APACHE-2.0.txt.

This is a definition only. No implication from a certificate to Valid is
assumed or proved here. The source-J soundness and the actual integer-circuit
view must still be translated and proved before these definitions can be
used in an accepted manuscript endpoint.
-/

noncomputable section
namespace EnePaper.FiniteRead

def GenuineProfile (f : Plane → Real) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (holdings : I → Finset Plane),
    mask holdings = f

inductive Knows {E : Type} (V : View E) (q : Nat) (hq : Nat.Prime q) (N : Nat) :
    (E → ZMod (q ^ N)) → (Plane → Real) → Prop where
  | const (c : ZMod (q ^ N)) (f : Plane → Real) (hf : GenuineProfile f) :
      Knows V q hq N (fun _ => c) f
  | holds {x : E → ZMod (q ^ N)} (sites : Finset Plane)
      (h : ∀ s ∈ sites, V.center.Holds s x) :
      Knows V q hq N x (support sites)
  | decrease {x : E → ZMod (q ^ N)} {f g : Plane → Real}
      (h : Knows V q hq N x f) (profile : GenuineProfile g)
      (hg : ∀ P, g P ≤ f P) : Knows V q hq N x g
  | add {x y : E → ZMod (q ^ N)} {f g : Plane → Real}
      (hx : Knows V q hq N x f) (hy : Knows V q hq N y g) :
      Knows V q hq N (x + y) (fun P => min (f P) (g P))
  | neg {x : E → ZMod (q ^ N)} {f : Plane → Real}
      (hx : Knows V q hq N x f) : Knows V q hq N (-x) f
  | map {x : E → ZMod (q ^ N)} {f : Plane → Real}
      (hx : Knows V q hq N x f) (a : ZMod (q ^ N) →+ ZMod (q ^ N)) :
      Knows V q hq N (a ∘ x) f
  | mul {x y : E → ZMod (q ^ N)} {f g h : Plane → Real}
      (hx : Knows V q hq N x f) (hy : Knows V q hq N y g)
      (profile : GenuineProfile h)
      (bound : ∀ P Q, h (P + Q) ≤ f P + g Q) :
      Knows V q hq N (x * y) h
  | maximum {x : E → ZMod (q ^ N)} {f g : Plane → Real}
      (hf : Knows V q hq N x f) (hg : Knows V q hq N x g) :
      Knows V q hq N x (fun P => max (f P) (g P))

def Certified {E : Type} (V : View E) (q : Nat) (hq : Nat.Prime q) (N : Nat)
    (x : E → ZMod (q ^ N)) (f : Plane → Real) : Prop :=
  GenuineProfile f ∧ Knows V q hq N x f

end EnePaper.FiniteRead
