import Personal.RoutingProcessorSemantics
import Personal.DelayedLiftCompiler
/- Source §A.7, pp. 113–114, exact shared retained Block. No theorem of
   compiler existence is asserted. Per-parent ranges and shifted radix-bank
   layouts address a single cell Block. Inspired by OpenAI math Apache-2.0
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2, exact inspected
   TaggedRadixChainCalls.lean blob eae4aacdca174b2a7a06ee4c79cc73c8a0d1f8b4
   (install_chain orders banked calls) and RAMSuccessor.lean blob
   bcde56cb0b057f0c3583e854779a2b7959734334 (SiteCheck/Cut.advance).
   Neither code nor proofs imported. -/
namespace EnePaper.ParentBlockDomain
open RoutingControlInterface RoutingControlCompiler RoutingTraceWireBinding
open RoutingProcessorSemantics DelayedRadixVerifier DelayedLiftCompiler

def parentFirst {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (per : Nat) (h : a = m*per) (parent : Fin m) (i : Fin per) : Fin a :=
  ⟨parent.val*per+i.val, by
    rw [h]
    have hh := Nat.mul_le_mul_right per (Nat.succ_le_of_lt parent.isLt)
    rw [Nat.succ_mul] at hh
    omega⟩

def parentDelayed {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (per : Nat) (h : b = m*per) (parent : Fin m) (i : Fin per) : Fin b :=
  ⟨parent.val*per+i.val, by
    rw [h]
    have hh := Nat.mul_le_mul_right per (Nat.succ_le_of_lt parent.isLt)
    rw [Nat.succ_mul] at hh
    omega⟩

def countParent {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (per : Nat) (h : a = m*per) (p : Fin m)
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1) : Nat :=
    (Finset.univ.filter fun i : Fin per =>
      firstBit B x setting internal (parentFirst B per h p i) (.inr ()) = true).card

def parentOutputCheck {m g w N a b g₁ w₁ g₂ w₂ : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (per : Nat) (h : a = m*per) (p : Fin m)
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1) (P : Parameters) (I : Input) (d : Descriptor)
    (word initSlots rowSlots cap : Nat)
    (layout : TraceLayout B 1 cap (word*initSlots) (word*rowSlots))
    (payload : Fin a → Transport → BitRef → Bool) : Prop :=
  ∃ rows f o, I.addresses = parentAddresses x p ∧
    P.advice.parentHeight = g ∧ recordedExecution P (initial P I) rows f ∧
    compoundTrace word initSlots rowSlots cap I rows = some (readTrace layout internal) ∧
    f.pc.phase = .halt ∧ f.memory.output = some o ∧
    P.childHeight = g₁ ∧ P.childWidth = w₁ ∧ o.children.length = per ∧
    sameDescriptor o.description d = true ∧
    countParent B per h p x setting internal = d.enabledChildren ∧
    ∀ i : Fin per, match o.children[i.val]? with
      | none => False
      | some c => ∀ bit, some (firstBit B x setting internal (parentFirst B per h p i) bit) =
        childCall g₁ w₁ (payload (parentFirst B per h p i)) c.transports c.src c.dst bit

def shiftPass (off : Nat) (l : PassLayout) : PassLayout :=
  { l with offset := l.offset + off }

def parentChain {m g w N a b g₁ w₁ g₂ w₂ word tw init cap slots state : Nat}
    (B : Block m g w N a b g₁ w₁ g₂ w₂)
    (per : Nat) (h : b = m*per) (p : Fin m)
    (L : TraceLayout B init cap (2+3*word+tw)
      (4+word+2*state+slots*(2+3*word+tw)))
    (x : CellPin m g w N → Bool) (setting : BitsOf B.2.2.2.1)
    (internal : BitsOf B.2.2.1) (bits pack enlarged fuel : Nat)
    (ls : List PassLayout) : Prop :=
  chainLayout g₂ bits pack enlarged fuel (word+tw) (init+cap*slots) = some ls ∧
  fixedChainIncidence B (ls.map (shiftPass (p.val*per))) pack enlarged (2+3*word+tw) ∧
  let xs := DelayedRadixVerifier.tiles L internal
  match chainBank g₂ w₂ bits pack enlarged fuel xs with
  | none => False
  | some (bank,ys) =>
    terminalCheck init xs ys = true ∧
    referenceResultCheck xs ys = true ∧
    match padBank g₂ w₂ ((word+tw+bits-1)/bits) per bank with
    | none => False
    | some padded => padded.length = per ∧
      ∀ i : Fin per, match padded[i.val]? with
      | none => False
      | some entry => entry.call.check g₂ = true ∧
        readCall B x setting internal (parentDelayed B per h p i) = entry.call

#print axioms parentFirst
#print axioms parentDelayed
#print axioms parentOutputCheck
#print axioms parentChain
end EnePaper.ParentBlockDomain
