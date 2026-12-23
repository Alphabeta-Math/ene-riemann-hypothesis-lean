# External Lean proofs and existing repository dependencies

Base library: [mathlib](https://github.com/leanprover-community/mathlib4/tree/6174942a3eb82a0cae809731eeda21bf09eece8c), commit 6174942a3eb82a0cae809731eeda21bf09eece8c (Apache-2.0).

- **PowerSeriesUnitInverse**: [PowerSeries.mul_invOfUnit](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/RingTheory/PowerSeries/Inverse.lean#L80-L81);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for ordinary reciprocals: set the constant-coefficient unit to 1. The lemma works over an arbitrary ring and requires the stated equality of the constant coefficient with the chosen unit. The Euler factor recursion and eñe multiplication are new.

Import module `Mathlib.RingTheory.PowerSeries.Inverse`. Lean checked signature follows.
```lean
PowerSeries.mul_invOfUnit : ∀ {R : Type u_1} [inst : Ring R] (φ : PowerSeries R) (u : Rˣ),
  PowerSeries.constantCoeff φ = ↑u → φ * φ.invOfUnit u = 1
```
  Used by: EneRingOverArbitraryBase, DigitSummandCoefficientDetermination.
- **PowerSeriesDerivative**: [PowerSeries.derivative](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/RingTheory/PowerSeries/Derivative.lean#L50);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct as the formal derivation over a commutative semiring, instantiated at the article's commutative ring. Its Leibniz law supplies the derivative part of ghost additivity.

Import module `Mathlib.RingTheory.PowerSeries.Derivative`. Lean checked signature follows.
```lean
PowerSeries.derivative : {R : Type u_1} → [inst : CommSemiring R] → Derivation R (PowerSeries R) (PowerSeries R)
```
  Used by: EneRingOverArbitraryBase.
- **PowerSeriesDerivativePower**: [PowerSeries.derivative_pow](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/RingTheory/PowerSeries/Derivative.lean#L164-L165);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for ordinary q-th powers over a commutative semiring. The factor q vanishes in characteristic q; the coefficient carry uses the digit-summand result.

Import module `Mathlib.RingTheory.PowerSeries.Derivative`. Lean checked signature follows.
```lean
PowerSeries.derivative_pow : ∀ {R : Type u_1} [inst : CommSemiring R] (g : PowerSeries R) (n : ℕ),
  PowerSeries.derivative (g ^ n) = ↑n * g ^ (n - 1) * PowerSeries.derivative g
```
  Used by: CarryInvisibleToGhosts.
- **PowerSeriesFrobenius**: [PowerSeries.map_frobenius_expand](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/RingTheory/PowerSeries/Expand.lean#L127-L128);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Adapt with R = ZMod q, q ≠ 0 and exponential characteristic q. Trivialize the coefficient Frobenius by ZMod.frobenius_zmod and identify expansion with substitution to obtain the ordinary q-th power identity.

Import module `Mathlib.RingTheory.PowerSeries.Expand`. Lean checked signature follows.
```lean
PowerSeries.map_frobenius_expand : ∀ {R : Type u_1} [inst : CommRing R] (p : ℕ) (hp : p ≠ 0) [inst_1 : ExpChar R p]
  {f : PowerSeries R}, (PowerSeries.map (frobenius R p)) ((PowerSeries.expand p hp) f) = f ^ p
```
  Used by: DigitIdempotentSummand.
- **PowerSeriesExpansion**: [PowerSeries.expand_apply](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/RingTheory/PowerSeries/Expand.lean#L38);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct over the commutative ring ZMod q for the nonzero exponent q or q^j, to express expansion as substitution X ↦ X^q or X ↦ X^(q^j).

Import module `Mathlib.RingTheory.PowerSeries.Expand`. Lean checked signature follows.
```lean
PowerSeries.expand_apply : ∀ {R : Type u_1} [inst : CommRing R] (p : ℕ) (hp : p ≠ 0) (f : PowerSeries R),
  (PowerSeries.expand p hp) f = PowerSeries.subst (PowerSeries.X ^ p) f
```
  Used by: DigitIdempotentSummand.
- **ZModFrobeniusIdentity**: [ZMod.frobenius_zmod](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/FieldTheory/Finite/Basic.lean#L570);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct with Fact q.Prime for coefficients in the prime field. The Frobenius on a finite extension must retain its coefficient action unless an appropriate iterate is used.

Import module `Mathlib.FieldTheory.Finite.Basic`. Lean checked signature follows.
```lean
ZMod.frobenius_zmod : ∀ (p : ℕ) [inst : Fact (Nat.Prime p)], frobenius (ZMod p) p = RingHom.id (ZMod p)
```
  Used by: DigitIdempotentSummand.
- **PrimeFieldPolynomialFrobenius**: [MvPolynomial.expand_zmod](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/FieldTheory/Finite/Polynomial.lean#L40);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct with Fact p.Prime on multivariate polynomials over ZMod p. The variable type is arbitrary. The connection between those polynomials and the article's placed tensor reads requires a proof.

Import module `Mathlib.FieldTheory.Finite.Polynomial`. Lean checked signature follows.
```lean
MvPolynomial.expand_zmod : ∀ {σ : Type u_1} {p : ℕ} [inst : Fact (Nat.Prime p)] (f : MvPolynomial σ (ZMod p)),
  (MvPolynomial.expand p) f = f ^ p
```
  Used by: APrimeFieldRead, PolynomialFirstTruncationAndFrobenius.
- **LegendreFactorial**: [multiplicity_factorial](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean#L682-L683);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for prime p with a summation bound b > Nat.log p n. Relate multiplicity of n! to the article's valuation and derive the digit-sum variant.

Import module `Mathlib.NumberTheory.Padics.PadicVal.Basic`. Lean checked signature follows.
```lean
multiplicity_factorial : ∀ {p n b : ℕ} [hp : Fact (Nat.Prime p)],
  Nat.log p n < b → multiplicity p n.factorial = ∑ i ∈ Finset.Ico 1 b, n / p ^ i
```
  Used by: SlopeFiltration.
- **RationalValuationMul**: [padicValRat.mul](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean#L228-L229);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for nonzero rationals with Fact p.Prime. Extend to a valuation assigning infinity to zero and prove the weighted Gauss minimum by the article's noncancellation argument.

Import module `Mathlib.NumberTheory.Padics.PadicVal.Basic`. Lean checked signature follows.
```lean
padicValRat.mul : ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {q r : ℚ},
  q ≠ 0 → r ≠ 0 → padicValRat p (q * r) = padicValRat p q + padicValRat p r
```
  Used by: SlopeFiltration.
- **RationalValuationAdd**: [padicValRat.min_le_padicValRat_add](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean#L318-L319);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Use the inequality for prime p and nonzero sum, treating coefficient zeros separately in the article's extended valuation.

Import module `Mathlib.NumberTheory.Padics.PadicVal.Basic`. Lean checked signature follows.
```lean
padicValRat.min_le_padicValRat_add : ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {q r : ℚ},
  q + r ≠ 0 → min (padicValRat p q) (padicValRat p r) ≤ padicValRat p (q + r)
```
  Used by: SlopeFiltration.
- **MatrixBlockDeterminant**: [Matrix.det_fromBlocks_zero₂₁](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L702-L703);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct on the finite matrix indices, with classical decidable equality and the commutative coefficient ring of polynomials or power series. Take the off-diagonal upper-right block also zero.

Import module `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`. Lean checked signature follows.
```lean
Matrix.det_fromBlocks_zero₂₁ : ∀ {m : Type u_2} {n : Type u_3} [inst : DecidableEq n] [inst_1 : Fintype n]
  [inst_2 : DecidableEq m] [inst_3 : Fintype m] {R : Type u_1} [inst_4 : CommRing R] (A : Matrix m m R)
  (B : Matrix m n R) (D : Matrix n n R), (Matrix.fromBlocks A B 0 D).det = A.det * D.det
```
  Used by: MatrixDirectSumTensorProductAndGhostTrace.
- **MatrixTraceKronecker**: [Matrix.trace_kronecker](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/LinearAlgebra/Matrix/Kronecker.lean#L398-L399);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for finite square indices over a semiring. Apply to powers of the two matrices in the ghost calculation.

Import module `Mathlib.LinearAlgebra.Matrix.Kronecker`. Lean checked signature follows.
```lean
Matrix.trace_kronecker : ∀ {α : Type u_1} {m : Type u_2} {n : Type u_3} [inst : Fintype m] [inst_1 : Fintype n]
  [inst_2 : Semiring α] (A : Matrix m m α) (B : Matrix n n α),
  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B).trace = A.trace * B.trace
```
  Used by: MatrixDirectSumTensorProductAndGhostTrace.
- **MatrixKroneckerProductCompatibility**: [Matrix.mul_kronecker_mul](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/LinearAlgebra/Matrix/Kronecker.lean#L382-L384);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Apply over a commutative semiring with finite inner indices. Use induction on positive powers, or combine with the identity Kronecker rule for the zero exponent, before applying trace multiplicativity.

Import module `Mathlib.LinearAlgebra.Matrix.Kronecker`. Lean checked signature follows.
```lean
Matrix.mul_kronecker_mul : ∀ {α : Type u_1} {l : Type u_2} {m : Type u_3} {n : Type u_4} {l' : Type u_5}
  {m' : Type u_6} {n' : Type u_7} [inst : Fintype m] [inst_1 : Fintype m'] [inst_2 : CommSemiring α] (A : Matrix l m α)
  (B : Matrix m n α) (A' : Matrix l' m' α) (B' : Matrix m' n' α),
  Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (A * B) (A' * B') =
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A A' * Matrix.kroneckerMap (fun x1 x2 => x1 * x2) B B'
```
  Used by: MatrixDirectSumTensorProductAndGhostTrace.
- **ZetaDefinition**: [riemannZeta](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L120);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct as the complex zeta function. State the article endpoint with zero, open-strip and critical-line hypotheses and conclusion as given in Theorem 1.1.

Import module `Mathlib.NumberTheory.LSeries.RiemannZeta`. Lean checked signature follows.
```lean
riemannZeta : ℂ → ℂ
```
  Used by: EnePaperRiemannHypothesis, ZetaContinuationAndFunctionalEquation.
- **ZetaHolomorphicAwayFromOne**: [differentiableAt_riemannZeta](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L138);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct on the punctured plane with s ≠ 1. Assemble meromorphic continuation with the residue statement.

Import module `Mathlib.NumberTheory.LSeries.RiemannZeta`. Lean checked signature follows.
```lean
differentiableAt_riemannZeta : ∀ {s : ℂ}, s ≠ 1 → DifferentiableAt ℂ riemannZeta s
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **ZetaCompletedRelation**: [riemannZeta_def_of_ne_zero](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L153-L154);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Adapt at s ≠ 0 to convert the article's completed product to s(s−1)/2 times completedRiemannZeta, using the nonzero Gamma factor on the open strip and separately extending at the pole locations.

Import module `Mathlib.NumberTheory.LSeries.RiemannZeta`. Lean checked signature follows.
```lean
riemannZeta_def_of_ne_zero : ∀ {s : ℂ}, s ≠ 0 → riemannZeta s = completedRiemannZeta s / s.Gammaℝ
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **ZetaCompletedEntire**: [differentiable_completedZeta₀](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L89);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for the entire, pole-subtracted completed function. Multiply by s(s−1)/2 and rewrite the rational pole terms to recover the article's entire Xi.

Import module `Mathlib.NumberTheory.LSeries.RiemannZeta`. Lean checked signature follows.
```lean
differentiable_completedZeta₀ : Differentiable ℂ completedRiemannZeta₀
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **ZetaCompletedPoleTerms**: [completedRiemannZeta_eq](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L84-L85);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct as an algebraic identity of totalized functions. Use off s = 0,1 to compare the normalizations and then extend Xi by the resulting entire expression.

Import module `Mathlib.NumberTheory.LSeries.RiemannZeta`. Lean checked signature follows.
```lean
completedRiemannZeta_eq : ∀ (s : ℂ), completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **ZetaCompletedSymmetry**: [completedRiemannZeta₀_one_sub](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L99-L100);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct at all complex s for the pole-subtracted completion; translate via the symmetric polynomial prefactor and constant term for Xi.

Import module `Mathlib.NumberTheory.LSeries.RiemannZeta`. Lean checked signature follows.
```lean
completedRiemannZeta₀_one_sub : ∀ (s : ℂ), completedRiemannZeta₀ (1 - s) = completedRiemannZeta₀ s
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **ZetaResidueAtOne**: [riemannZeta_residue_one](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L242);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for the punctured-neighborhood limit of (s−1)ζ(s).

Import module `Mathlib.NumberTheory.LSeries.RiemannZeta`. Lean checked signature follows.
```lean
riemannZeta_residue_one : Filter.Tendsto (fun s => (s - 1) * riemannZeta s) (nhdsWithin 1 {1}ᶜ) (nhds 1)
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **ZetaValueAtZero**: [riemannZeta_zero](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L150);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for the value −1/2 at zero.

Import module `Mathlib.NumberTheory.LSeries.RiemannZeta`. Lean checked signature follows.
```lean
riemannZeta_zero : riemannZeta 0 = -1 / 2
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **ZetaEulerProduct**: [riemannZeta_eulerProduct_hasProd](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean#L87-L88);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct on Re s > 1 for the product over the prime subtype with the complex power convention.

Import module `Mathlib.NumberTheory.EulerProduct.DirichletLSeries`. Lean checked signature follows.
```lean
riemannZeta_eulerProduct_hasProd : ∀ {s : ℂ}, 1 < s.re → HasProd (fun p => (1 - ↑↑p ^ (-s))⁻¹) (riemannZeta s)
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **ZetaTrivialZeros**: [riemannZeta_eq_zero_iff_of_re_nonpos](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L483-L484);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct at Re s ≤ 0 to exclude spurious zeros between −1/2 and 0 and on Re s = 0 when shifting the contour for ζ'/ζ.

Import module `Mathlib.NumberTheory.LSeries.Nonvanishing`. Lean checked signature follows.
```lean
riemannZeta_eq_zero_iff_of_re_nonpos : ∀ {s : ℂ}, s.re ≤ 0 → (riemannZeta s = 0 ↔ ∃ n, s = -2 * (↑n + 1))
```
  Used by: CommonPrimeExplicitFormula.
- **ZetaLineNonvanishing**: [riemannZeta_ne_zero_of_one_le_re](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L417-L418);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct with Re s ≥ 1. For the paper's analytic statement treat s = 1 as the pole supplied by continuation, since Lean's zeta function takes a totalized value there.

Import module `Mathlib.NumberTheory.LSeries.Nonvanishing`. Lean checked signature follows.
```lean
riemannZeta_ne_zero_of_one_le_re : ∀ ⦃s : ℂ⦄, 1 ≤ s.re → riemannZeta s ≠ 0
```
  Used by: ZetaContinuationAndFunctionalEquation, ZetaNonvanishingOnOne.
- **ZetaLogDerivativeDirichletSeries**: [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/Dirichlet.lean#L433-L434);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct with Re s > 1 at s = 1+z for the series over all prime powers. Subtract the k ≥ 2 tail and prove its independent convergence and the residue claims.

Import module `Mathlib.NumberTheory.LSeries.Dirichlet`. Lean checked signature follows.
```lean
ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div : ∀ {s : ℂ},
  1 < s.re → LSeries (fun n => ↑(ArithmeticFunction.vonMangoldt n)) s = -deriv riemannZeta s / riemannZeta s
```
  Used by: PrimeDirichletSeriesContinuation.
- **VonMangoldtPrimePowerSupport**: [ArithmeticFunction.vonMangoldt_apply](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean#L73);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Use the prime-power support formula, minFac for a prime power, and the geometric tail to evaluate the subtraction; its input is a natural number.

Import module `Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt`. Lean checked signature follows.
```lean
ArithmeticFunction.vonMangoldt_apply : ∀ {n : ℕ},
  ArithmeticFunction.vonMangoldt n = if IsPrimePow n then Real.log ↑n.minFac else 0
```
  Used by: PrimeDirichletSeriesContinuation.
- **CompactProduct**: [isCompact_pi_infinite](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/Topology/Compactness/Compact.lean#L1169-L1170);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for a dependent product of compact coordinate subsets with arbitrary index type and coordinate topologies. Establish the closed spectral or local-evaluation constraints separately.

Import module `Mathlib.Topology.Compactness.Compact`. Lean checked signature follows.
```lean
isCompact_pi_infinite : ∀ {ι : Type u_1} {X : ι → Type u_2} [inst : (i : ι) → TopologicalSpace (X i)]
  {s : (i : ι) → Set (X i)}, (∀ (i : ι), IsCompact (s i)) → IsCompact {x | ∀ (i : ι), x i ∈ s i}
```
  Used by: SpectralCompactnessAndFlattenings, SimultaneousSelection.
- **SymmetricAlgebraMonomialBasis**: [Module.Basis.symmetricAlgebra](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/LinearAlgebra/SymmetricAlgebra/Basis.lean#L71-L72);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Use the monomial basis induced by a module basis over a commutative semiring with an additive commutative monoid. Restrict to the homogeneous degree, then prove the placement, weights, and limiting pressure.

Import module `Mathlib.LinearAlgebra.SymmetricAlgebra.Basis`. Lean checked signature follows.
```lean
Module.Basis.symmetricAlgebra : {κ : Type u_1} →
  {R : Type u_2} →
    {M : Type u_3} →
      [inst : CommSemiring R] →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : Module R M] → Module.Basis κ R M → Module.Basis (κ →₀ ℕ) R (SymmetricAlgebra R M)
```
  Used by: SymmetricAlgebraPressure.
- **VandermondeDeterminantNonzero**: [Matrix.det_vandermonde_ne_zero_iff](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/LinearAlgebra/Vandermonde.lean#L234-L235);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct over the finite extension field for a vector of pairwise distinct nodes indexed by Fin n. Reindex each finite fiber to Fin n and iterate the single-coordinate Vandermonde argument.

Import module `Mathlib.LinearAlgebra.Vandermonde`. Lean checked signature follows.
```lean
Matrix.det_vandermonde_ne_zero_iff : ∀ {R : Type u_1} [inst : CommRing R] {n : ℕ} [IsDomain R] {v : Fin n → R},
  (Matrix.vandermonde v).det ≠ 0 ↔ Function.Injective v
```
  Used by: DigitMomentBasis.
- **RationalPadicUltrametric**: [padicNorm.nonarchimedean](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/Padics/PadicNorm.lean#L191-L192);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for rationals at a prime, then apply entrywise to finite arrays and extend to finite sums. The geometric cost and integral trace estimates still require proofs.

Import module `Mathlib.NumberTheory.Padics.PadicNorm`. Lean checked signature follows.
```lean
padicNorm.nonarchimedean : ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {q r : ℚ},
  padicNorm p (q + r) ≤ max (padicNorm p q) (padicNorm p r)
```
  Used by: SimultaneousRounding, LocalDecompositionEnvelope, LabelledHeightInequality.
- **RationalPadicPrimeNorm**: [padicNorm.padicNorm_p_of_prime](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/Padics/PadicNorm.lean#L92);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct with Fact p.Prime to normalize |p|_p = 1/p. Define the array norm as the maximum of the scalar norms.

Import module `Mathlib.NumberTheory.Padics.PadicNorm`. Lean checked signature follows.
```lean
padicNorm.padicNorm_p_of_prime : ∀ {p : ℕ} [Fact (Nat.Prime p)], padicNorm p ↑p = (↑p)⁻¹
```
  Used by: FinitePrimeHeightBound, LocalDecompositionEnvelope.
- **FeketeSubadditive**: [Subadditive.tendsto_lim](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/Analysis/Subadditive.lean#L155-L156);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for a subadditive real sequence with bounded-below normalized range. Use the rational local norm lower bound for nonzero X, and handle the zero case separately.

Import module `Mathlib.Analysis.Subadditive`. Lean checked signature follows.
```lean
Subadditive.tendsto_lim : ∀ {u : ℕ → ℝ} (h : Subadditive u),
  BddBelow (Set.range fun n => u n / ↑n) → Filter.Tendsto (fun n => u n / ↑n) Filter.atTop (nhds h.lim)
```
  Used by: LocalDecompositionEnvelope.
- **ZetaGammaFactorNonvanishing**: [Complex.Gammaℝ_ne_zero_of_re_pos](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/Analysis/SpecialFunctions/Gamma/Deligne.lean#L73);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct for Re s > 0 to identify Xi and ζ zeros with multiplicity in the open strip, using analyticity of the nonzero factor there.

Import module `Mathlib.Analysis.SpecialFunctions.Gamma.Deligne`. Lean checked signature follows.
```lean
Complex.Gammaℝ_ne_zero_of_re_pos : ∀ {s : ℂ}, 0 < s.re → s.Gammaℝ ≠ 0
```
  Used by: ZetaContinuationAndFunctionalEquation.
- **JensenZeroCount**: [AnalyticOnNhd.sum_divisor_le](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/Analysis/Complex/JensenFormula.lean#L538-L542);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Adapt with c = 0 and positive radii 3R and 6R. Prove that Xi is analytic on a neighborhood of the outer closed disk, Xi(0) ≠ 0, and its norm on the outer sphere is bounded by exp(C R²) ≥ 1. This supplies the zero-count part; bounds away from the zeros still require the article's argument.

Import module `Mathlib.Analysis.Complex.JensenFormula`. Lean checked signature follows.
```lean
AnalyticOnNhd.sum_divisor_le : ∀ {c : ℂ} {r R M : ℝ} {f : ℂ → ℂ},
  0 < |r| →
    |r| < |R| →
      1 ≤ M →
        AnalyticOnNhd ℂ f (Metric.closedBall c |R|) →
          f c ≠ 0 →
            (∀ z ∈ Metric.sphere c |R|, ‖f z‖ ≤ M) →
              ↑(∑ᶠ (u : ℂ), (MeromorphicOn.divisor f (Metric.closedBall c |r|)) u) ≤
                Real.log (M / ‖f c‖) / Real.log (R / r)
```
  Used by: ZetaContourBounds.
- **MeromorphicLocalFactorization**: [meromorphicOrderAt_eq_int_iff](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/Analysis/Meromorphic/Order.lean#L97-L98);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Use for a meromorphic function at the pole or zero with an integer order. Differentiate the local factorization by an analytic, nonvanishing factor to derive the logarithmic derivative residue and check the sign and shift.

Import module `Mathlib.Analysis.Meromorphic.Order`. Lean checked signature follows.
```lean
meromorphicOrderAt_eq_int_iff : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜} {n : ℤ},
  MeromorphicAt f x →
    (meromorphicOrderAt f x = ↑n ↔
      ∃ g, AnalyticAt 𝕜 g x ∧ g x ≠ 0 ∧ ∀ᶠ (z : 𝕜) in nhdsWithin x {x}ᶜ, f z = (z - x) ^ n • g z)
```
  Used by: PrimeDirichletSeriesContinuation.
- **MellinInversion**: [mellinInv_mellin_eq](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/Analysis/MellinInversion.lean#L93-L95);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Apply to f(x) = W(log x) on x > 0. Prove Mellin convergence, vertical integrability of its transform and continuity at the point of evaluation. Translate to the bilateral Laplace inversion in the paper and prove summation interchange and contour shift separately.

Import module `Mathlib.Analysis.MellinInversion`. Lean checked signature follows.
```lean
mellinInv_mellin_eq : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (σ : ℝ) (f : ℝ → E) {x : ℝ},
  0 < x →
    MellinConvergent f ↑σ →
      Complex.VerticalIntegrable (mellin f) σ MeasureTheory.volume → ContinuousAt f x → mellinInv σ (mellin f) x = f x
```
  Used by: CommonPrimeExplicitFormula.
- **VonMangoldtAbsoluteConvergence**: [ArithmeticFunction.LSeriesSummable_vonMangoldt](https://github.com/leanprover-community/mathlib4/blob/6174942a3eb82a0cae809731eeda21bf09eece8c/Mathlib/NumberTheory/LSeries/Dirichlet.lean#L378);  [repository](https://github.com/leanprover-community/mathlib4); revision `6174942a3eb82a0cae809731eeda21bf09eece8c`; license: Apache-2.0. Direct with Re s > 1 for summability of the von Mangoldt Dirichlet series. Bound the integral of the absolute series along the starting line using summability there and decay of the transform.

Import module `Mathlib.NumberTheory.LSeries.Dirichlet`. Lean checked signature follows.
```lean
ArithmeticFunction.LSeriesSummable_vonMangoldt : ∀ {s : ℂ},
  1 < s.re → LSeriesSummable (fun n => ↑(ArithmeticFunction.vonMangoldt n)) s
```
  Used by: CommonPrimeExplicitFormula.
