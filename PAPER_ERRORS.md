# Mathematical error and correction ledger

Source: Antoine-Auguste Le Blanc, *The eñe product and the Riemann hypothesis*, [2612.02867v1](https://hexagonmath.org/pdf/2612.02867v1). The pinned manuscript is unchanged. The aim is a faithful repaired proof of the original main results, not a weaker substitute or a claim of RH based on statement acceptance.

The [machine-readable ledger](audit/paper-errors.json) distinguishes original-source defects, source-faithful translation corrections, and unresolved proof gaps. A failed Lean build is not by itself an error in the paper. For each new possible source error, record the precise source statement/locator, violated hypothesis or inference, explicit admissible witness, exact Lean counterexample (or explanation why only a mathematical counterexample is available), minimal proposed correction, downstream uses and current review/proof status. Do not change an original English endpoint without the native source-amendment gate. Preserve the original claim and identify any owner-approved amendment as such, not an author erratum.

## Original-paper mathematical defects

### PE-001 — Missing nonnegative log-width domain in Lemma 13.3

**Source:** §5.1 p.22, definition of log width; Lemma 13.3 pp.62–63, equation (13.3), paper.tex lines 1601, 4655–4677, 4770.

The manuscript permits log width h whenever |x| ≤ exp(h) labelwise. The zero signal allows h = −2. Choose two semicircles (b=2, with antipodal cuts), D₀=ε=1. These satisfy the printed assumptions but Q=(2+h)bD₀/ε=0. The ordinary real logarithm in the asserted width bound is then undefined; the subsequent argument also uses Q≥4. This demonstrates a missing parameter-domain restriction, not a complete disproof of the splitting conclusion.

**Minimal correction:** Require h≥0 as in adjacent Lemma 13.2; the other hypotheses then imply Q≥4. [Lean arithmetic/domain witness](audit/counterexamples/FanLogDomainCheck.lean) checks the concrete witness and repaired bound using standard axioms only. The owner previously approved the explicit source amendment, and the corrected Lean statement passed independent native review. Its full proof is still pending; every use must establish nonnegative log width (particularly zero signals and high-digit/zero-coefficient cases). No claim of a published author erratum.

### PE-002 — Reversed exponential weight in the common-prime formula

**Source:** p. 10, “One contour for both prime estimates”, equation `commonprime` and `paper.tex` lines 723–749 (especially 746–749). The printed omitted-power bound claims

\[|W(\log p^k-t)|\le e^{-\alpha t}p^{\alpha k}\sup_v e^{\alpha v}|W(v)|.\]

Putting \(v=\log p^k-t\), the factor on the right is \(e^{\alpha v}\), whereas the indicated positive-exponent weighted supremum gives the factor \(e^{-\alpha v}\).

**Explicit admissible counterexample:** Set \(\alpha=1/4, p=2, k=2, t=\log 4+2\). Let \(W(v)=\exp(1-1/(1-(v+2)^2))\) for \(|v+2|<1\), and zero elsewhere. This smooth compactly supported bump satisfies \(0\le W\le1\), \(W(-2)=1\), and support in \([-3,-1]\). Hence the weighted supremum is at most \(e^{-1/4}\), and at \(\log4-t=-2\) the printed RHS is at most \(e^{-3/4}<1\), while the LHS equals 1. The actual source constraints are satisfied.

**Minimal repair:** replace the positive-exponent weighted supremum by \(\sup_v e^{-\alpha v}|W(v)|\). The stated factor \(e^{-\alpha t}p^{\alpha k}\) and majorant \(R(-\alpha)\) then follow immediately. The corresponding Lean endpoint currently uses the printed positive exponent. The exact native source-amendment gate must be followed for any change to this mathematical statement. Downstream audit: the Gaussian weight in Lemma (Prime excess), lines 797–815, has support interval [0,b] before convolution, with b=log q>0. Its corrected weighted supremum is at most exp(cT₀α²/2), by the same Gaussian exponential moment, because exp(−αu)≤1 on [0,b]. This is no larger than the printed bound and preserves the stated asymptotic error estimate. The fixed compact test function at lines 902–915 still has a finite weighted supremum with constants depending on that test function. Full downstream proof verification remains pending. This is a **counterexample to the printed intermediate inequality**, not yet a complete disproof of the explicit-formula theorem or any claim about RH. **Formal Lean witness:** [PrimeWeightSignCounterexample.lean](audit/counterexamples/PrimeWeightSignCounterexample.lean) checks a second smooth compactly supported weight: take a Mathlib bump B centered at −1 with inner radius 1 and outer radius 2, and W(v)=exp(−v/4)B(v). At α=1/4, p=2, k=2, t=log 4+1, the weighted supremum is exactly 1, and the printed inequality would require exp(1/4)≤exp(−1/4). All four audited declarations compile with standard axioms only. **Full uniform formula formally refuted:** [FullRefute2.lean](audit/counterexamples/PrimeFormulaUniformRefute/FullRefute2.lean) with [checked support](audit/counterexamples/PrimeFormulaUniformRefute/Base.lean) proves CPFRefuteActual.not_original : ¬ CPFUniformRefute.Original using standard axioms only. The definition of Original exactly matches the accepted Lean endpoint byte for byte. For a fixed nonnegative smooth bump W₀, translate W_M(v)=W₀(v+M) and t=s+M. The prime and zero expressions and first error term are invariant, whereas the wrongly signed second error term tends to zero as M→∞. With the uniform constant fixed before W and t, this forces an O(exp(−3s/2)) prime discrepancy. The checked all-prime-power contour identity gives the same error rate. At s=k log 2 the omitted power 2^k alone contributes at least log(2)·2^(−k), contradicting O(2^(−3k/2)). The entire reviewed uniform formula is therefore false. This does not refute a weakened W-dependent big-O interpretation, which would not supply the variable-Gaussian uniform estimate used downstream, or any claim about RH. Ian explicitly approved the minimal sign correction on December 24, 2026, at 16:34 AEDT. The amendment was then registered through the native owner-decision gate and accepted by two fresh independent reviewers; [reviewed corrected type](audit/corrections/CommonPrimeExplicitFormula.json) changes only the sign. The exact corrected theorem has now compiled and passed the native standard-axiom audit. The pinned manuscript and original statement remain unchanged in the audit.

## Translation defects (not original paper errors)

### TE-001 — Reversed inclusion monotonicity in Lemma 4.3 translation

The initial Lean statement reversed one inequality. The source convention and actual proof concern operations that do not increase Q; the corrected direction is Q(inclusion X)≤Q(X). The initial formulation has a [formal counterexample](audit/counterexamples/DirectSumsTranslationCounterexample.lean): for two parties, Q is the log of the product of format dimensions, W=0, σ=2, and nonzero tensors of formats (1,2) and (2,1); the wrong translation forces 3=2√2. This is not a refutation of the manuscript's intended result.

Both fresh native reviewers accepted the minimal source-faithful correction; see [reviewed correction](audit/corrections/DirectSumsOnASubset.json). The full corrected theorem has since compiled and passed the native axiom audit. No new axiom, imported external proof or altered English source was needed.

### TE-002 — Selection: normalized prescribed values must be spectral (Lemma 4.5)

The exact reviewed Lean translation asserts, as a conclusion, that the normalized prescribed values H/w form a log spectral point on a subset B. The source says “Here H/w is a log spectral point on B,” and the proof evaluates the absolute-value trick at H. Reading the latter as a premise is consistent with that proof.

**Verified counterexample to the translation:** Let k=ℚ, J=Fin 3, B={0,1}, and K be the singleton actual flattening-rank spectral point for the cut B versus its complement. Every nonzero tensor from B, extended by a singleton outside B, has rank 1. Prescribe exact value 1 on those rank-one classes, so H=1 on the nonzero subset classes, and w=1/log 2>0. Every permitted upper/lower product has F-value 1; the strict-comparison antecedent is vacuous. Yet a log spectral point must have log value 0 on the multiplicative unit, whereas H(unit)/w=log 2. See [exact Lean witness](audit/counterexamples/SelectionTranslationCounterexample.lean), including the actual spectral point, rank-one extension, and negation of the reviewed endpoint. Native helper compile exit 0 and standard axioms only. A second independent [singleton-subset witness](audit/counterexamples/SelectionSingletonCounterexample.lean) uses Fin 2 parties and also formally negates the reviewed statement with standard axioms only.

**Proposed repair:** explicitly treat H/w being a log spectral point as a **hypothesis**, not the asserted conclusion, preserving the simultaneous-selection conclusion and proportionality. Two fresh independent native reviewers have since accepted the [exact source-faithful correction](audit/corrections/Selection.json), with pinned Lean elaboration and standard axioms. The corrected exact theorem now compiled and passed the native standard-axiom audit. This counterexample does not establish that the original paper's intended lemma is false; it justifies correcting the reviewed interpretation.

## Translation elaboration corrections (not mathematical counterexamples)

### TEC-001 — Implicit polynomial variable type in Lemma 6.2

The accepted Lean translation left the type of the variable index in `MvPolynomial.C (coeff j)` implicit inside the n-ary linear combination. Isolated exact declaration checking reproduced a stuck multiplication typeclass instance; the minimal correction explicitly specifies `(σ := Sum R M)`. Both independent native reviewers accepted and compiled the corrected statement. The mathematical statement in the manuscript is unchanged; this is an elaboration issue, not a mathematical counterexample. See [reviewed correction](audit/corrections/TapsAndProfiles.json). The corrected exact endpoint has now passed the full native proof compiler and standard-axiom audit.

## Unresolved original-source errors

None independently justified beyond PE-001 and the PE-002 intermediate inequality as of this checkpoint. Missing proofs remain proof obligations, not identified source errors. Keep any new candidate explicitly provisional until independently checked.
