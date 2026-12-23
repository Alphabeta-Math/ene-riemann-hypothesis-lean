import Mathlib
import Personal.HighDigitRecurrenceDefinitions

/-!
Source H_i, descending application of inverse windows, and correction
coefficient extraction from §§15.2–15.4 of hexagon:2612.02867v1.
New local definitions, not an external proof adaptation.

These definitions complete more of the symbolic program. They do not supply
the selected seed plan, numerical fan policy, source-view connection, or any
cancellation, tag, size or resource proof. Review of this realization remains
required before a manuscript statement may rely on it.
-/

noncomputable section
namespace EnePaper.HighDigitAssembly

open EnePaper.FiniteRead
open EnePaper.HighDigitCoefficients
open EnePaper.HighDigitRecurrence

def bitPolynomial (k : Nat) : Polynomial Int :=
  Finset.sum (Finset.Icc k (2 * k - 1)) (fun u =>
    Polynomial.C (Nat.choose (2 * k - 1) u : Int) * Polynomial.X ^ u *
      (1 - Polynomial.X) ^ (2 * k - 1 - u))

def bitCoefficient (k i : Nat) : Int := (bitPolynomial k).coeff i

def applyH {cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells) (k i : Nat)
    (bit : Scalar) (x : Fin cells → Scalar) : StateM (Trace cells initialVariables) (Vector cells) := do
  let a := bitCoefficient k i
  let rightBit := (1 + (-1 : Int) ^ i) * a
  if rightBit = 0 then
    pure (fun c => Polynomial.C (MvPolynomial.C (-a) * x c))
  else
    let pieces ← emitFan policy (bit * Finset.sum Finset.univ x)
    pure (fun c => Polynomial.C
      (MvPolynomial.C (-a) * x c + MvPolynomial.C rightBit * pieces c))

def inverseOnVector {scales cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (v : Real) (letters : Color scales → YPolynomial)
    (base target : Count scales) (x : Vector cells) :
    StateM (Trace cells initialVariables) (Vector cells) := do
  let mut output : Vector cells := 0
  for start in List.ofFn (fun c : Fin cells => c) do
    let W ← inverseWindow policy time start v letters base target (x start)
    output := output + W target
  pure output

/-- Divided-power convolution for one actual inverse window. Compute the
full inverse table once for each stored input count and starting cell, then
reuse every coefficient of that table. Degree-zero entries act by identity
without an auxiliary split, as in §§15.6–15.7. -/
def composeWindow {scales cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (v : Real) (letters : Color scales → YPolynomial)
    (target : Count scales) (input : Table scales cells) :
    StateM (Trace cells initialVariables) (Table scales cells) := by
  classical
  exact do
    let mut output : Table scales cells := 0
    for base in countsBelow target do
      let remainder : Count scales := fun c => target c - base c
      for start in List.ofFn (fun c : Fin cells => c) do
        let W ← inverseWindow policy time start v letters base remainder (input base start)
        for eta in countsBelow target do
          if ∀ c, base c ≤ eta c then
            let rho : Count scales := fun c => eta c - base c
            let coefficient : YPolynomial :=
              Polynomial.C (MvPolynomial.C (binomial eta base : Int))
            output := Function.update output eta
              (output eta + fun c => coefficient * W rho c)
    pure output

def sourceWindowLetter {scales : Nat} (q r₀ : Nat) (bit : Scalar)
    (pad : Fin scales → Scalar) (c : Color scales) : YPolynomial :=
  Fin.cases (Polynomial.C bit)
    (fun d => Polynomial.C (MvPolynomial.C ((q : Int) ^ r₀) * bit + pad d) -
      Polynomial.X * Polynomial.C (pad d)) c

def alpha (m k scales i : Nat) : Count scales :=
  Fin.cases (i - k) (fun _ => 2 * m)

def correctedTable {cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (q m r₀ : Nat) (xi : Real) (i : Nat)
    (bit : Scalar)
    (pad : Fin (HighDigitInputs.windowCount q m xi) →
      Fin (HighDigitInputs.scaleCount m xi) → Scalar)
    (anchor : Fin cells → Scalar) :
    StateM (Trace cells initialVariables) (Table (HighDigitInputs.scaleCount m xi) cells) := do
  let k := HighDigitInputs.slotCount m xi
  let initial ← applyH policy k i bit anchor
  let target := alpha m k (HighDigitInputs.scaleCount m xi) i
  let mut table : Table (HighDigitInputs.scaleCount m xi) cells :=
    fun eta => if degree eta = 0 then initial else 0
  for w in (List.ofFn (fun h : Fin (HighDigitInputs.windowCount q m xi) => h)).reverse do
    let v := (2 : Real) ^ w.val * HighDigitInputs.minimumSpeed q m xi
    table ← composeWindow policy time v (sourceWindowLetter q r₀ bit (pad w)) target table
  pure table

def correctionForBit {cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (ends : Finset (Fin cells))
    (q m r₀ : Nat) (xi : Real) (bit : Scalar)
    (pad : Fin (HighDigitInputs.windowCount q m xi) →
      Fin (HighDigitInputs.scaleCount m xi) → Scalar)
    (anchor : Fin cells → Scalar) : StateM (Trace cells initialVariables) Scalar := do
  let k := HighDigitInputs.slotCount m xi
  let mut correction : Scalar := 0
  for i in (Finset.Icc k (2 * k - 1)).toList do
    let table ← correctedTable policy time q m r₀ xi i bit pad anchor
    let target := alpha m k (HighDigitInputs.scaleCount m xi) i
    correction := correction + Finset.sum (Finset.Icc m k)
      (fun r => Finset.sum ends (fun c => (table target c).coeff r))
  pure correction

/-- One packet, with a separate source bit coefficient and reused pad family
for each bit. Original signs and lane permutations are restored outside this
packet expression, as prescribed after (15.7). -/
def packet {cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (ends : Finset (Fin cells))
    (q m r₀ j : Nat) (xi : Real) (w y : Scalar) (bits : Nat)
    (bit : Fin bits → Scalar) (coefficient : Fin bits → Int)
    (pad : Fin bits → Fin (HighDigitInputs.windowCount q m xi) →
      Fin (HighDigitInputs.scaleCount m xi) → Scalar) : StateM (Trace cells initialVariables) Scalar := do
  let anchor ← emitFan policy y
  let mut correction : Scalar := 0
  for b in List.ofFn (fun b : Fin bits => b) do
    let value ← correctionForBit policy time ends q m r₀ xi (bit b) (pad b) anchor
    correction := correction + MvPolynomial.C (coefficient b) * value
  let k := HighDigitInputs.slotCount m xi
  pure (MvPolynomial.C ((q : Int) ^ j) * w -
    MvPolynomial.C ((q : Int) ^ (j - k * r₀)) * correction)

end EnePaper.HighDigitAssembly
