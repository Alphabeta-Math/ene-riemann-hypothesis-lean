# The eñe product and the Riemann hypothesis — Lean formalization

This project targets Antoine-Auguste Le Blanc, *The eñe product and the Riemann hypothesis*, hexagon:2612.02867v1, December 16, 2026 (CC BY 4.0).

Imported existing Lean proof modules are restricted to the pinned mathlib revision. The owner permits OpenAI Lean proofs associated with the cited inspiration as proof-strategy and local-adaptation inspiration, with provenance recorded in `INSPIRATION.md`. All local proofs must compile and pass the axiom audit using Mathlib and verified local prerequisites. The paper claims the Riemann hypothesis; this repository does not establish that claim until the complete proof and its dependencies pass compilation and axiom auditing.

Source copies and provenance are under `Sources/`. See [reviewed statements](audit/manifest.json), [Step 4 checkpoint](audit/step4.json), and [mathematical error and correction ledger](PAPER_ERRORS.md). Raw operational state and logs are not published.

**189/189 statements independently reviewed; 57/189 exact proofs passed the native compiler and standard-axiom audit. Step 4 is still in progress, and this is not a proof of the full paper or RH.**

[Article](https://hexagonmath.org/pdf/2612.02867v1) · [Alphabeta Math](https://hexagonmath.org/2612.02867v1)

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](audit/proof-graph.json).

```mermaid
graph TD
  EnePaperRiemannHypothesis["Theorem 1.1 (Riemann hypothesis)"]
  WittProductAndGhostLaws["The eñe product realizes big Witt<br/>multiplication"]
  UniformGhostDistanceBound["One test for a neighborhood"]
  EneRingOverArbitraryBase["Witt’s multiplication law and the<br/>eñe ring over arbitrary rings"]
  ArtinHasseEneProjector["Integral Artin–Hasse idempotent"]
  DigitIdempotentSummand["Proposition 2.3 (Digit idempotent<br/>and the residue ring)"]
  ZetaContinuationAndFunctionalEquation["Zeta continuation, functional<br/>equation and zeros of the<br/>completed function"]
  PrimeExcess["Lemma 3.2 (Prime excess, cf.<br/>[OAI], Lemma 3.3)"]
  SpectralCompactnessAndFlattenings["Compactness and nonemptiness of<br/>the spectrum"]
  Separation["Lemma 4.1 (Separation)"]
  FinitePrimeComparison["Theorem 4.8 (Finite-prime<br/>comparison)"]
  JointMotion["Lemma 4.9 (Joint convexity and<br/>translation invariance)"]
  Reduction["Lemma 4.11 (Reduction)"]
  AdmissibleLocalSupremumBound["Lemma 4.12 (Admissible local<br/>suprema and the integer height<br/>bound)"]
  ArithmeticUpperBound["The arithmetic upper bound for<br/>every admissible family"]
  GeodesicSpectralExtension["Lemma 12.2 (Complete geodesic<br/>spectral extension)"]
  EuclideanNormObstruction["Lemma 12.4 (Euclidean norm of an<br/>embedded normed plane)"]
  AssembledFamilyAdmissibility["Admissibility of the assembled<br/>family"]
  GeometricLowerBound["Cancellation of the full sharing<br/>term and the lower bound"]
  FinitePrimeHeightBound["Lemma B.5 (Finite-prime height<br/>bound)"]
  ArithmeticUpperBound --> EnePaperRiemannHypothesis
  GeometricLowerBound --> EnePaperRiemannHypothesis
  EneRingOverArbitraryBase --> WittProductAndGhostLaws
  WittProductAndGhostLaws --> UniformGhostDistanceBound
  EneRingOverArbitraryBase --> ArtinHasseEneProjector
  ArtinHasseEneProjector --> DigitIdempotentSummand
  WittProductAndGhostLaws --> PrimeExcess
  ZetaContinuationAndFunctionalEquation --> PrimeExcess
  SpectralCompactnessAndFlattenings --> Separation
  FinitePrimeHeightBound --> FinitePrimeComparison
  UniformGhostDistanceBound --> JointMotion
  FinitePrimeComparison --> Reduction
  FinitePrimeComparison --> AdmissibleLocalSupremumBound
  ArtinHasseEneProjector --> ArithmeticUpperBound
  PrimeExcess --> ArithmeticUpperBound
  Reduction --> ArithmeticUpperBound
  AdmissibleLocalSupremumBound --> ArithmeticUpperBound
  Separation --> GeodesicSpectralExtension
  JointMotion --> GeodesicSpectralExtension
  DigitIdempotentSummand --> AssembledFamilyAdmissibility
  PrimeExcess --> AssembledFamilyAdmissibility
  GeodesicSpectralExtension --> AssembledFamilyAdmissibility
  EuclideanNormObstruction --> AssembledFamilyAdmissibility
  AssembledFamilyAdmissibility --> GeometricLowerBound
  GeodesicSpectralExtension --> FinitePrimeHeightBound
  EuclideanNormObstruction --> FinitePrimeHeightBound
```

[Proof dependency graph](audit/proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- Proofs/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.

## Replaying this checkpoint

Use the pinned Lean and Mathlib versions. Each accepted theorem is in its exact `Proofs/<ItemId>.lean` file; the public Step 4 manifest identifies its SHA-256, native compilation receipt hash, standard axiom report and dependencies. Individual verified modules can be built using `lake build Proofs.<ItemId>`; the aggregate root and final-library verification are reserved for completion of the native workflow. The current checkpoint does not claim an aggregate build of all 189 results.
