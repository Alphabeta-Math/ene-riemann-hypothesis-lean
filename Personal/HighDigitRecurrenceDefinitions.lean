import Mathlib
import Personal.HighDigitCoefficientDefinitions

/-!
An explicit finite integer-circuit builder for equation (15.10) and the
inverse-window recursion of hexagon:2612.02867v1, §15.6. New local definitions.

Scalar expressions are integer polynomials in the old signals and independent
fresh split labels. A fan call records the actual input, fresh alphabets and
output holdings, and creates the binary-half label and the interior boundary
labels. Outputs are the successive differences within each semicircle.
Polynomial fan calls allocate
labels for zero coefficients too. Tables are visited in increasing count degree.

These definitions have not yet received source correspondence review. In
particular the actual seed plan, fan policy/geometry, input H_i and ordered
composition across windows still have to be connected. No circuit correctness,
cancellation, confinement, resource, or soundness theorem is assumed here.
-/

noncomputable section
namespace EnePaper.HighDigitRecurrence

open EnePaper.FiniteRead
open EnePaper.HighDigitCoefficients

abbrev Scalar := MvPolynomial Nat Int
abbrev YPolynomial := Polynomial Scalar
abbrev Vector (cells : Nat) := Fin cells → YPolynomial
abbrev Table (scales cells : Nat) := Count scales → Vector cells

structure FanSpec (cells : Nat) where
  cellsAtLeastTwo : 2 ≤ cells
  antipodal : Nat
  antipodalPositive : 0 < antipodal
  antipodalInside : antipodal < cells
  alphabet : Fin (cells - 1) → Finset Int
  nonempty (i : Fin (cells - 1)) : (alphabet i).Nonempty
  holdings : Fin cells → Finset Plane
  containsOrigin (c : Fin cells) : (0 : Plane) ∈ holdings c

structure FanStep (cells : Nat) where
  start : Nat
  input : Scalar
  spec : FanSpec cells

structure Trace (cells initialVariables : Nat) where
  alphabets : List (Finset Int) := []
  steps : List (FanStep cells) := []

def Trace.next {cells initialVariables : Nat} (s : Trace cells initialVariables) : Nat :=
  initialVariables + s.alphabets.length

def fanOutput {cells : Nat} (step : FanStep cells) (c : Fin cells) : Scalar :=
  IntegerSplit.successiveDifference step.input
    (fun i => MvPolynomial.X (step.start + i))
    step.spec.antipodal cells c.val

def emitFan {cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells) (input : Scalar) :
    StateM (Trace cells initialVariables) (Fin cells → Scalar) := do
  let s : Trace cells initialVariables ← get
  let spec := policy s.steps.length
  let step : FanStep cells := ⟨s.next, input, spec⟩
  let updated : Trace cells initialVariables := { s with
    alphabets := s.alphabets ++ List.ofFn spec.alphabet
    steps := s.steps ++ [step] }
  set updated
  pure (fanOutput step)

def emitPolynomialFan {cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (markerLimit : Nat) (input : YPolynomial) : StateM (Trace cells initialVariables) (Vector cells) := do
  let mut output : Vector cells := fun _ => 0
  for r in List.range (markerLimit + 1) do
    let pieces ← emitFan policy (input.coeff r)
    output := fun c => output c + Polynomial.monomial r (pieces c)
  pure output

def total {cells : Nat} (X : Vector cells) : YPolynomial :=
  Finset.sum Finset.univ X

def projectFast {cells : Nat} (time : Fin cells → Real) (start : Fin cells)
    (threshold : Real) (h : Nat) (X : Vector cells) : Vector cells :=
  fun c => if threshold * (h : Real) ≤ time c - time start then X c else 0

def projectSlow {cells : Nat} (time : Fin cells → Real) (start : Fin cells)
    (threshold : Real) (h : Nat) (X : Vector cells) : Vector cells :=
  fun c => if threshold * (h : Real) ≤ time c - time start then 0 else X c

def supportedAt {cells : Nat} (start : Fin cells) (x : YPolynomial) : Vector cells :=
  fun c => if c = start then x else 0

def countsBelow {scales : Nat} (target : Count scales) : List (Count scales) := by
  classical
  exact (List.ofFn (fun i : Fin (Fintype.card (Subcount target)) =>
    subcountValue ((Fintype.equivFin (Subcount target)).symm i))).mergeSort
      (fun rho sigma => degree rho ≤ degree sigma)

def zeroTable {scales cells : Nat} (start : Fin cells) (x : YPolynomial) :
    Table scales cells := fun eta => if degree eta = 0 then supportedAt start x else 0

def countAdd {scales : Nat} (eta rho : Count scales) : Count scales :=
  fun c => eta c + rho c

def markerLimit {scales : Nat} (base eta : Count scales) : Nat :=
  scaledDegree (countAdd base eta)

/-- The scalar first line of (15.10), before its single split per marker
coefficient. Lower table entries are used without introducing extra splits. -/
def fastInput {scales cells : Nat} (letters : Color scales → YPolynomial)
    (F : Table scales cells) (eta : Count scales) : YPolynomial := by
  classical
  exact Finset.sum Finset.univ (fun rho : Subcount eta =>
    if degree (subcountValue rho) = 0 then 0 else
      Polynomial.C (MvPolynomial.C (binomial eta (subcountValue rho) : Int)) *
        Finset.prod Finset.univ (fun c => (-letters c) ^ (rho c).val) *
        total (F (remainder rho)))

def fastTable {scales cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (start : Fin cells) (threshold : Real)
    (letters : Color scales → YPolynomial) (base target : Count scales)
    (x : YPolynomial) : StateM (Trace cells initialVariables) (Table scales cells × Table scales cells) := by
  classical
  exact do
    let mut F := zeroTable start x
    let mut R := zeroTable start x
    for eta in countsBelow target do
      if degree eta ≠ 0 then
        let X ← emitPolynomialFan policy (markerLimit base eta) (fastInput letters F eta)
        F := Function.update F eta (-projectFast time start threshold (degree eta) X)
        R := Function.update R eta (projectSlow time start threshold (degree eta) X)
    pure (F, R)

/-- Apply the requested fast coefficient separately to each starting cell,
then sum the actual vectors before the outer inverse-window projection. -/
def fastOnVector {scales cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (threshold : Real)
    (letters : Color scales → YPolynomial) (base target : Count scales)
    (x : Vector cells) : StateM (Trace cells initialVariables) (Vector cells) := do
  let mut output : Vector cells := 0
  for start in List.ofFn (fun c : Fin cells => c) do
    let tables ← fastTable policy time start threshold letters base target (x start)
    output := output + tables.1 target
  pure output

def inverseWindow {scales cells : Nat} {initialVariables : Nat} (policy : Nat → FanSpec cells)
    (time : Fin cells → Real) (start : Fin cells) (v : Real)
    (letters : Color scales → YPolynomial) (base target : Count scales)
    (x : YPolynomial) : StateM (Trace cells initialVariables) (Table scales cells) := by
  classical
  exact do
    let mut W := zeroTable start x
    for eta in countsBelow target do
      if degree eta ≠ 0 then
        let mut sum : Vector cells := 0
        for rho in countsBelow eta do
          if degree rho ≠ 0 then
            let lower : Count scales := fun c => eta c - rho c
            let result ← fastOnVector policy time v letters (countAdd base lower) rho (W lower)
            let coefficient : YPolynomial :=
              Polynomial.C (MvPolynomial.C (binomial eta rho : Int))
            sum := sum + fun c => coefficient * result c
        W := Function.update W eta (-projectSlow time start (2 * v) (degree eta) sum)
    pure W

/-- Complete joint assignments for this trace. Old assignments are retained;
every appended alphabet is independent of them and of every other index. -/
abbrev Assignments (E : Type) {cells initialVariables : Nat} (s : Trace cells initialVariables) :=
  E × ((i : Fin s.alphabets.length) →
    {z : Int // z ∈ s.alphabets[i.val]'i.isLt})

def valuation {E : Type} {cells initialVariables : Nat} (s : Trace cells initialVariables)
    (old : E → Fin initialVariables → Int) (a : Assignments E s) (i : Nat) : Int :=
  if hi : i < initialVariables then old a.1 ⟨i, hi⟩
  else if hj : i - initialVariables < s.alphabets.length then
    (a.2 ⟨i - initialVariables, hj⟩).val
  else 0

def realize {E : Type} {cells initialVariables : Nat} (s : Trace cells initialVariables)
    (old : E → Fin initialVariables → Int) (f : Scalar) : Assignments E s → Int :=
  fun a => MvPolynomial.eval (valuation s old a) f

/-- Copies and identities of all recorded splits are realized on the same
final joint assignment space. Its origin copy keeps the entire tuple. -/
def view {E : Type} {cells initialVariables : Nat} (s : Trace cells initialVariables) (V : View E)
    (old : E → Fin initialVariables → Int) : View (Assignments E s) :=
  ((V.comap Prod.fst).combine
    (View.join fun i : Fin s.steps.length =>
      let step := s.steps[i.val]'i.isLt
      View.join fun c => View.copies (step.spec.holdings c)
        (realize s old (fanOutput step c)))).center

end EnePaper.HighDigitRecurrence
