# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](audit/proof-graph.json).

```mermaid
graph TD
  EnePaperRiemannHypothesis["EnePaperRiemannHypothesis"]
  ZetaContinuationAndFunctionalEquation --> EnePaperRiemannHypothesis
  PrimeExcess --> EnePaperRiemannHypothesis
  FinitePrimeComparison --> EnePaperRiemannHypothesis
  Reduction --> EnePaperRiemannHypothesis
  ArithmeticUpperBound --> EnePaperRiemannHypothesis
  AssembledFamilyAdmissibility --> EnePaperRiemannHypothesis
  GeometricLowerBound --> EnePaperRiemannHypothesis
  WittProductAndGhostLaws["WittProductAndGhostLaws"]
  EneRingOverArbitraryBase --> WittProductAndGhostLaws
  MatrixDirectSumTensorProductAndGhostTrace["MatrixDirectSumTensorProductAndGhostTrace"]
  WittProductAndGhostLaws --> MatrixDirectSumTensorProductAndGhostTrace
  CarryInvisibleToGhosts["CarryInvisibleToGhosts"]
  DigitIdempotentSummand --> CarryInvisibleToGhosts
  LargestBasisWeightFromGhosts["LargestBasisWeightFromGhosts"]
  WittProductAndGhostLaws --> LargestBasisWeightFromGhosts
  UniformGhostDistanceBound["UniformGhostDistanceBound"]
  WittProductAndGhostLaws --> UniformGhostDistanceBound
  EneRingOverArbitraryBase["EneRingOverArbitraryBase"]
  ArtinHasseEneProjector["ArtinHasseEneProjector"]
  EneRingOverArbitraryBase --> ArtinHasseEneProjector
  SlopeFiltration["SlopeFiltration"]
  EneRingOverArbitraryBase --> SlopeFiltration
  TwoCorrectionGhosts["TwoCorrectionGhosts"]
  WittProductAndGhostLaws --> TwoCorrectionGhosts
  ArtinHasseEneProjector --> TwoCorrectionGhosts
  SlopeFiltration --> TwoCorrectionGhosts
  OptimalSlopeAndLeastLogarithmicDegree["OptimalSlopeAndLeastLogarithmicDegree"]
  ArtinHasseEneProjector --> OptimalSlopeAndLeastLogarithmicDegree
  SlopeFiltration --> OptimalSlopeAndLeastLogarithmicDegree
  TwoCorrectionGhosts --> OptimalSlopeAndLeastLogarithmicDegree
  DigitIdempotentSummand["DigitIdempotentSummand"]
  EneRingOverArbitraryBase --> DigitIdempotentSummand
  ArtinHasseEneProjector --> DigitIdempotentSummand
  DigitSummandCoefficientDetermination --> DigitIdempotentSummand
  DigitSummandCoefficientDetermination["DigitSummandCoefficientDetermination"]
  EneRingOverArbitraryBase --> DigitSummandCoefficientDetermination
  ArtinHasseEneProjector --> DigitSummandCoefficientDetermination
  ZetaContinuationAndFunctionalEquation["ZetaContinuationAndFunctionalEquation"]
  ZetaContourBounds["ZetaContourBounds"]
  ZetaContinuationAndFunctionalEquation --> ZetaContourBounds
  PrimeWeightFirstGhost["PrimeWeightFirstGhost"]
  WittProductAndGhostLaws --> PrimeWeightFirstGhost
  PrimeDirichletSeriesContinuation["PrimeDirichletSeriesContinuation"]
  ZetaContinuationAndFunctionalEquation --> PrimeDirichletSeriesContinuation
  PrimeWeightFirstGhost --> PrimeDirichletSeriesContinuation
  CommonPrimeExplicitFormula["CommonPrimeExplicitFormula"]
  ZetaContinuationAndFunctionalEquation --> CommonPrimeExplicitFormula
  ZetaContourBounds --> CommonPrimeExplicitFormula
  PrimeDirichletSeriesContinuation --> CommonPrimeExplicitFormula
  PrimeExcess["PrimeExcess"]
  ZetaContinuationAndFunctionalEquation --> PrimeExcess
  CommonPrimeExplicitFormula --> PrimeExcess
  NonrealZerosInOpenStrip --> PrimeExcess
  ZetaNonvanishingOnOne --> PrimeExcess
  NonrealZerosInOpenStrip["NonrealZerosInOpenStrip"]
  ZetaContinuationAndFunctionalEquation --> NonrealZerosInOpenStrip
  ZetaNonvanishingOnOne["ZetaNonvanishingOnOne"]
  FixedWeightPrimeEstimates["FixedWeightPrimeEstimates"]
  ZetaContourBounds --> FixedWeightPrimeEstimates
  CommonPrimeExplicitFormula --> FixedWeightPrimeEstimates
  ZetaNonvanishingOnOne --> FixedWeightPrimeEstimates
  RiemannHypothesisBoundOnPrimeExcess["RiemannHypothesisBoundOnPrimeExcess"]
  FixedWeightPrimeEstimates --> RiemannHypothesisBoundOnPrimeExcess
  SpectralCompactnessAndFlattenings["SpectralCompactnessAndFlattenings"]
  Separation["Separation"]
  SpectralCompactnessAndFlattenings --> Separation
  StrictComparison["StrictComparison"]
  SpectralCompactnessAndFlattenings --> StrictComparison
  Separation --> StrictComparison
  DirectSumsOnASubset["DirectSumsOnASubset"]
  SpectralSubsetWidths["SpectralSubsetWidths"]
  DirectSumsOnASubset --> SpectralSubsetWidths
  EneExactValueAndDistanceTest["EneExactValueAndDistanceTest"]
  WittProductAndGhostLaws --> EneExactValueAndDistanceTest
  UniformGhostDistanceBound --> EneExactValueAndDistanceTest
  DirectSumsOnASubset --> EneExactValueAndDistanceTest
  SpectralSubsetWidths --> EneExactValueAndDistanceTest
  Selection["Selection"]
  StrictComparison --> Selection
  EneExactValueAndDistanceTest --> Selection
  FieldChangeAndClosure["FieldChangeAndClosure"]
  Selection --> FieldChangeAndClosure
  SpectralIndexMotion["SpectralIndexMotion"]
  DirectSumsOnASubset --> SpectralIndexMotion
  SpectralSubsetWidths --> SpectralIndexMotion
  EneExactValueAndDistanceTest --> SpectralIndexMotion
  SpectralMetricLimits["SpectralMetricLimits"]
  SpectralIndexMotion --> SpectralMetricLimits
  FinitePrimeComparison["FinitePrimeComparison"]
  ModularPlane --> FinitePrimeComparison
  BlockedSemiringPreorder --> FinitePrimeComparison
  MinimalHomogeneousBlockedPlane --> FinitePrimeComparison
  FinitePrimeHeightBound --> FinitePrimeComparison
  FreeBinaryLabels --> FinitePrimeComparison
  LabelledHeightInequality --> FinitePrimeComparison
  SimultaneousSelection --> FinitePrimeComparison
  SimultaneousLocalWidthCalibration --> FinitePrimeComparison
  TensorMoveFoldAndCoincidence["TensorMoveFoldAndCoincidence"]
  SpectralSubsetWidths --> TensorMoveFoldAndCoincidence
  SpectralIndexMotion --> TensorMoveFoldAndCoincidence
  JointMotion["JointMotion"]
  SpectralIndexMotion --> JointMotion
  TensorMoveFoldAndCoincidence --> JointMotion
  TapsAndProfiles --> JointMotion
  WittLiftOfEvaluations["WittLiftOfEvaluations"]
  WittProductAndGhostLaws --> WittLiftOfEvaluations
  Reduction["Reduction"]
  FinitePrimeComparison --> Reduction
  TensorMoveFoldAndCoincidence --> Reduction
  AdmissibleLocalSupremumBound["AdmissibleLocalSupremumBound"]
  FinitePrimeComparison --> AdmissibleLocalSupremumBound
  TwoPoints["TwoPoints"]
  DirectSumsOnASubset --> TwoPoints
  AdmissibleLocalSupremumBound --> TwoPoints
  WittAdelicComparison["WittAdelicComparison"]
  WittLiftOfEvaluations --> WittAdelicComparison
  AdmissibleLocalSupremumBound --> WittAdelicComparison
  Reveal["Reveal"]
  TensorMoveFoldAndCoincidence --> Reveal
  JointMotion --> Reveal
  RevealCorollaries["RevealCorollaries"]
  Reveal --> RevealCorollaries
  FirstGhostSummandForMultiplicity["FirstGhostSummandForMultiplicity"]
  WittProductAndGhostLaws --> FirstGhostSummandForMultiplicity
  PrimeExcess --> FirstGhostSummandForMultiplicity
  HowAProductAccumulatesTags["HowAProductAccumulatesTags"]
  FirstGhostSummandForMultiplicity --> HowAProductAccumulatesTags
  CountingTagsAlongAPath["CountingTagsAlongAPath"]
  FirstGhostSummandForMultiplicity --> CountingTagsAlongAPath
  HowAProductAccumulatesTags --> CountingTagsAlongAPath
  TagOriginIdempotentCounterexample["TagOriginIdempotentCounterexample"]
  FirstGhostSummandForMultiplicity --> TagOriginIdempotentCounterexample
  CountingTagsAlongAPath --> TagOriginIdempotentCounterexample
  SectorPressureRepetitionAndAdditivity["SectorPressureRepetitionAndAdditivity"]
  SectorComparison["SectorComparison"]
  SectorPressureRepetitionAndAdditivity --> SectorComparison
  TapsAndProfiles["TapsAndProfiles"]
  SectorComparison --> TapsAndProfiles
  TranslationOfIndependentVariables["TranslationOfIndependentVariables"]
  SectorComparison --> TranslationOfIndependentVariables
  OneWirePressure["OneWirePressure"]
  TapsAndProfiles --> OneWirePressure
  WirePressureMeasure["WirePressureMeasure"]
  OneWirePressure --> WirePressureMeasure
  SymmetricAlgebraPressure["SymmetricAlgebraPressure"]
  WittProductAndGhostLaws --> SymmetricAlgebraPressure
  LargestBasisWeightFromGhosts --> SymmetricAlgebraPressure
  Reduction --> SymmetricAlgebraPressure
  SectorComparison --> SymmetricAlgebraPressure
  TapsAndProfiles --> SymmetricAlgebraPressure
  WirePressureMeasure --> SymmetricAlgebraPressure
  CommonTranslateBasisAndPressure["CommonTranslateBasisAndPressure"]
  TapsAndProfiles --> CommonTranslateBasisAndPressure
  TranslationOfIndependentVariables --> CommonTranslateBasisAndPressure
  WirePressureMeasure --> CommonTranslateBasisAndPressure
  JointMotion --> CommonTranslateBasisAndPressure
  InsertingFormBasisWeight["InsertingFormBasisWeight"]
  TapsAndProfiles --> InsertingFormBasisWeight
  TranslationOfIndependentVariables --> InsertingFormBasisWeight
  WirePressureMeasure --> InsertingFormBasisWeight
  MaskEstimate["MaskEstimate"]
  TranslationOfIndependentVariables --> MaskEstimate
  SymmetricAlgebraPressure --> MaskEstimate
  CommonTranslateBasisAndPressure --> MaskEstimate
  InsertingFormBasisWeight --> MaskEstimate
  MaskBasisSeriesQuotient["MaskBasisSeriesQuotient"]
  WittProductAndGhostLaws --> MaskBasisSeriesQuotient
  SymmetricAlgebraPressure --> MaskBasisSeriesQuotient
  Envelopes["Envelopes"]
  MaskEstimate --> Envelopes
  APrimeFieldRead["APrimeFieldRead"]
  Reduction --> APrimeFieldRead
  SectorComparison --> APrimeFieldRead
  MaskEstimate --> APrimeFieldRead
  PressureAtTheFullSlope["PressureAtTheFullSlope"]
  TwoCorrectionGhosts --> PressureAtTheFullSlope
  MarkedRowExchange --> PressureAtTheFullSlope
  PairedRowsPressure --> PressureAtTheFullSlope
  MarkedRowExchange["MarkedRowExchange"]
  WirePressureMeasure --> MarkedRowExchange
  APrimeFieldRead --> MarkedRowExchange
  PairedRowsPressure["PairedRowsPressure"]
  SectorComparison --> PairedRowsPressure
  TapsAndProfiles --> PairedRowsPressure
  SymmetricAlgebraPressure --> PairedRowsPressure
  APrimeFieldRead --> PairedRowsPressure
  MarkedRowExchange --> PairedRowsPressure
  ArbitraryMaskEnvelopeComparison["ArbitraryMaskEnvelopeComparison"]
  TapsAndProfiles --> ArbitraryMaskEnvelopeComparison
  MaskEstimate --> ArbitraryMaskEnvelopeComparison
  Envelopes --> ArbitraryMaskEnvelopeComparison
  PressureAtTheFullSlope --> ArbitraryMaskEnvelopeComparison
  Transfer["Transfer"]
  RevealCorollaries --> Transfer
  FirstGhostSummandForMultiplicity --> Transfer
  WirePressureMeasure --> Transfer
  APrimeFieldRead --> Transfer
  SimultaneousTransfer["SimultaneousTransfer"]
  Transfer --> SimultaneousTransfer
  SensorActivationHeight["SensorActivationHeight"]
  WirePressureMeasure --> SensorActivationHeight
  Envelopes --> SensorActivationHeight
  ActivationOnAnInterval["ActivationOnAnInterval"]
  AdmissibleLocalSupremumBound --> ActivationOnAnInterval
  WittAdelicComparison --> ActivationOnAnInterval
  RevealCorollaries --> ActivationOnAnInterval
  MaskEstimate --> ActivationOnAnInterval
  Envelopes --> ActivationOnAnInterval
  ArbitraryMaskEnvelopeComparison --> ActivationOnAnInterval
  SimultaneousTransfer --> ActivationOnAnInterval
  SensorActivationHeight --> ActivationOnAnInterval
  EligibleCoordinateCertificate["EligibleCoordinateCertificate"]
  PrimeExcess --> EligibleCoordinateCertificate
  FixedWeightPrimeEstimates --> EligibleCoordinateCertificate
  Reduction --> EligibleCoordinateCertificate
  RevealCorollaries --> EligibleCoordinateCertificate
  FirstGhostSummandForMultiplicity --> EligibleCoordinateCertificate
  SectorComparison --> EligibleCoordinateCertificate
  MaskEstimate --> EligibleCoordinateCertificate
  APrimeFieldRead --> EligibleCoordinateCertificate
  Transfer --> EligibleCoordinateCertificate
  ActivationOnAnInterval --> EligibleCoordinateCertificate
  ArithmeticUpperBound["ArithmeticUpperBound"]
  PrimeExcess --> ArithmeticUpperBound
  FixedWeightPrimeEstimates --> ArithmeticUpperBound
  WittAdelicComparison --> ArithmeticUpperBound
  ActivationOnAnInterval --> ArithmeticUpperBound
  EligibleCoordinateCertificate --> ArithmeticUpperBound
  SharingFormula["SharingFormula"]
  TensorMoveFoldAndCoincidence --> SharingFormula
  JointMotion --> SharingFormula
  Reveal --> SharingFormula
  FreeOperationsOnFiniteReads["FreeOperationsOnFiniteReads"]
  TapsAndProfiles --> FreeOperationsOnFiniteReads
  SharingFormula --> FreeOperationsOnFiniteReads
  DigitMomentBasis["DigitMomentBasis"]
  DigitIdempotentSummand --> DigitMomentBasis
  LinearFormMarginalCost["LinearFormMarginalCost"]
  FieldChangeAndClosure --> LinearFormMarginalCost
  Reveal --> LinearFormMarginalCost
  FreeOperationsOnFiniteReads --> LinearFormMarginalCost
  DigitMomentBasis --> LinearFormMarginalCost
  MaximumOfTwoReadProfiles["MaximumOfTwoReadProfiles"]
  SharingFormula --> MaximumOfTwoReadProfiles
  LinearFormMarginalCost --> MaximumOfTwoReadProfiles
  PolynomialFirstTruncationAndFrobenius["PolynomialFirstTruncationAndFrobenius"]
  EneRingOverArbitraryBase --> PolynomialFirstTruncationAndFrobenius
  ProbeComparisons["ProbeComparisons"]
  TagOriginIdempotentCounterexample --> ProbeComparisons
  TapsAndProfiles --> ProbeComparisons
  WirePressureMeasure --> ProbeComparisons
  PolynomialFirstTruncationAndFrobenius --> ProbeComparisons
  RealizationOfDerivedDepths["RealizationOfDerivedDepths"]
  TagOriginIdempotentCounterexample --> RealizationOfDerivedDepths
  MaskEstimate --> RealizationOfDerivedDepths
  SharingFormula --> RealizationOfDerivedDepths
  PolynomialFirstTruncationAndFrobenius --> RealizationOfDerivedDepths
  ProbeComparisons --> RealizationOfDerivedDepths
  CopyRecoveryFromShell["CopyRecoveryFromShell"]
  MaskEstimate --> CopyRecoveryFromShell
  APrimeFieldRead --> CopyRecoveryFromShell
  ProbeComparisons --> CopyRecoveryFromShell
  RealizationOfDerivedDepths --> CopyRecoveryFromShell
  ExactCostForOneIndependentLabel["ExactCostForOneIndependentLabel"]
  EneExactValueAndDistanceTest --> ExactCostForOneIndependentLabel
  ProbeComparisons --> ExactCostForOneIndependentLabel
  CopyRecoveryFromShell --> ExactCostForOneIndependentLabel
  MirrorBound["MirrorBound"]
  StrictComparison --> MirrorBound
  Reveal --> MirrorBound
  SelectedVectorCost --> MirrorBound
  PermutedTensorLimit --> MirrorBound
  PermutedWireCost --> MirrorBound
  ReflectedSpectralStrip --> MirrorBound
  MidpointInsertionCriterion["MidpointInsertionCriterion"]
  SpectralSubsetWidths --> MidpointInsertionCriterion
  EneExactValueAndDistanceTest --> MidpointInsertionCriterion
  Selection --> MidpointInsertionCriterion
  MidpointPowerRestriction["MidpointPowerRestriction"]
  MidpointInsertionCriterion --> MidpointPowerRestriction
  GeodesicSpectralExtension["GeodesicSpectralExtension"]
  StrictComparison --> GeodesicSpectralExtension
  SpectralMetricLimits --> GeodesicSpectralExtension
  JointMotion --> GeodesicSpectralExtension
  MidpointInsertionCriterion --> GeodesicSpectralExtension
  MidpointPowerRestriction --> GeodesicSpectralExtension
  ShiftedCrossingIdentity["ShiftedCrossingIdentity"]
  CrossingRationalExpansions["CrossingRationalExpansions"]
  ShiftedCrossingIdentity --> CrossingRationalExpansions
  ExteriorGradingAsymptotic["ExteriorGradingAsymptotic"]
  CrossingRationalExpansions --> ExteriorGradingAsymptotic
  EuclideanNormObstruction["EuclideanNormObstruction"]
  ShiftedCrossingIdentity --> EuclideanNormObstruction
  CrossingRationalExpansions --> EuclideanNormObstruction
  ExteriorGradingAsymptotic --> EuclideanNormObstruction
  GeodesicDistanceConvexity["GeodesicDistanceConvexity"]
  GeodesicSpectralExtension --> GeodesicDistanceConvexity
  SectorsAndCurvature["SectorsAndCurvature"]
  EuclideanNormObstruction --> SectorsAndCurvature
  GeodesicDistanceConvexity --> SectorsAndCurvature
  PlanarWidthFormula["PlanarWidthFormula"]
  FieldChangeAndClosure --> PlanarWidthFormula
  Reveal --> PlanarWidthFormula
  PolygonDifferenceBody["PolygonDifferenceBody"]
  SelectedVectorCost["SelectedVectorCost"]
  Selection --> SelectedVectorCost
  GeodesicSpectralExtension --> SelectedVectorCost
  SectorsAndCurvature --> SelectedVectorCost
  PlanarWidthFormula --> SelectedVectorCost
  PolygonDifferenceBody --> SelectedVectorCost
  PermutedTensorLimit["PermutedTensorLimit"]
  Selection --> PermutedTensorLimit
  SpectralMetricLimits --> PermutedTensorLimit
  SelectedVectorCost --> PermutedTensorLimit
  PermutedWireCost["PermutedWireCost"]
  PolygonDifferenceBody --> PermutedWireCost
  PermutedTensorLimit --> PermutedWireCost
  ReflectedSpectralStrip["ReflectedSpectralStrip"]
  Selection --> ReflectedSpectralStrip
  GeodesicSpectralExtension --> ReflectedSpectralStrip
  PermutedTensorLimit --> ReflectedSpectralStrip
  PermutedWireCost --> ReflectedSpectralStrip
  IndividualDigitAtReducedPrecision["IndividualDigitAtReducedPrecision"]
  DigitIdempotentSummand --> IndividualDigitAtReducedPrecision
  Reveal --> IndividualDigitAtReducedPrecision
  RevealCorollaries --> IndividualDigitAtReducedPrecision
  FilteredPowerResidueEstimate --> IndividualDigitAtReducedPrecision
  HighDigitCorrectionKnown --> IndividualDigitAtReducedPrecision
  HighDigitCorrectionSize --> IndividualDigitAtReducedPrecision
  ReadIncrementChangeOfOrder["ReadIncrementChangeOfOrder"]
  SharingFormula --> ReadIncrementChangeOfOrder
  BinarySplit["BinarySplit"]
  SharingFormula --> BinarySplit
  ReadIncrementChangeOfOrder --> BinarySplit
  SimultaneousFanSplit["SimultaneousFanSplit"]
  RevealCorollaries --> SimultaneousFanSplit
  SharingFormula --> SimultaneousFanSplit
  BinarySplit --> SimultaneousFanSplit
  FilteredCircuitWidthAndError["FilteredCircuitWidthAndError"]
  BinarySplit --> FilteredCircuitWidthAndError
  SimultaneousFanSplit --> FilteredCircuitWidthAndError
  SeedComparisonAndMirrorEstimate["SeedComparisonAndMirrorEstimate"]
  MirrorBound --> SeedComparisonAndMirrorEstimate
  SimultaneousFanSplit --> SeedComparisonAndMirrorEstimate
  FilteredCircuitWidthAndError --> SeedComparisonAndMirrorEstimate
  HighSeedPacketBounds["HighSeedPacketBounds"]
  SimultaneousFanSplit --> HighSeedPacketBounds
  FilteredCircuitWidthAndError --> HighSeedPacketBounds
  SeedComparisonAndMirrorEstimate --> HighSeedPacketBounds
  RetainedPacketFractionBound["RetainedPacketFractionBound"]
  SimultaneousFanSplit --> RetainedPacketFractionBound
  HighSeedPacketBounds --> RetainedPacketFractionBound
  HorizontalBandPropagation["HorizontalBandPropagation"]
  RevealCorollaries --> HorizontalBandPropagation
  SharingFormula --> HorizontalBandPropagation
  LinearFormMarginalCost --> HorizontalBandPropagation
  MaximumOfTwoReadProfiles --> HorizontalBandPropagation
  SimultaneousFanSplit --> HorizontalBandPropagation
  RetainedPacketFractionBound --> HorizontalBandPropagation
  FilteredPowerTangentDepth["FilteredPowerTangentDepth"]
  MaximumOfTwoReadProfiles --> FilteredPowerTangentDepth
  PolynomialFirstTruncationAndFrobenius --> FilteredPowerTangentDepth
  DisjointSlopeSubalgebras["DisjointSlopeSubalgebras"]
  HorizontalBandPropagation --> DisjointSlopeSubalgebras
  FilteredPowerTangentDepth --> DisjointSlopeSubalgebras
  FilteredProductIdentity["FilteredProductIdentity"]
  ProbeComparisons --> FilteredProductIdentity
  MirrorBound --> FilteredProductIdentity
  SimultaneousFanSplit --> FilteredProductIdentity
  SeedComparisonAndMirrorEstimate --> FilteredProductIdentity
  RetainedPacketFractionBound --> FilteredProductIdentity
  HorizontalBandPropagation --> FilteredProductIdentity
  FilteredPowerTangentDepth --> FilteredProductIdentity
  DisjointSlopeSubalgebras --> FilteredProductIdentity
  FilteredPowerResidueEstimate["FilteredPowerResidueEstimate"]
  RevealCorollaries --> FilteredPowerResidueEstimate
  ProbeComparisons --> FilteredPowerResidueEstimate
  SimultaneousFanSplit --> FilteredPowerResidueEstimate
  SeedComparisonAndMirrorEstimate --> FilteredPowerResidueEstimate
  HighSeedPacketBounds --> FilteredPowerResidueEstimate
  FilteredProductIdentity --> FilteredPowerResidueEstimate
  OrderedSlopeFactorization["OrderedSlopeFactorization"]
  FilteredPowerResidueEstimate --> OrderedSlopeFactorization
  OneSlotCancellation["OneSlotCancellation"]
  OrderedSlopeFactorization --> OneSlotCancellation
  BitPolynomialIdentity["BitPolynomialIdentity"]
  OneSlotCancellation --> BitPolynomialIdentity
  DividedPowerExponentialLaw["DividedPowerExponentialLaw"]
  BitPolynomialIdentity --> DividedPowerExponentialLaw
  CompactifiedMomentumDirection["CompactifiedMomentumDirection"]
  SeedComparisonAndMirrorEstimate --> CompactifiedMomentumDirection
  OrderedSlopeFactorization --> CompactifiedMomentumDirection
  IntegralLinearCircuitAgreement["IntegralLinearCircuitAgreement"]
  BitPolynomialIdentity --> IntegralLinearCircuitAgreement
  CompactifiedMomentumDirection --> IntegralLinearCircuitAgreement
  FewerThanMPadsTagBound["FewerThanMPadsTagBound"]
  CountingTagsAlongAPath --> FewerThanMPadsTagBound
  FilteredPowerResidueEstimate --> FewerThanMPadsTagBound
  DividedPowerExponentialLaw --> FewerThanMPadsTagBound
  IntegralLinearCircuitAgreement --> FewerThanMPadsTagBound
  LocalUniqueness["LocalUniqueness"]
  OrderedSlopeFactorization --> LocalUniqueness
  FewerThanMPadsTagBound --> LocalUniqueness
  ConfinedGateQuotientVanishing["ConfinedGateQuotientVanishing"]
  LocalUniqueness --> ConfinedGateQuotientVanishing
  PadDisplacementBound["PadDisplacementBound"]
  FilteredPowerResidueEstimate --> PadDisplacementBound
  LocalUniqueness --> PadDisplacementBound
  ConfinedGateQuotientVanishing --> PadDisplacementBound
  CancellationWithoutAuxiliarySplits["CancellationWithoutAuxiliarySplits"]
  DividedPowerExponentialLaw --> CancellationWithoutAuxiliarySplits
  IntegralLinearCircuitAgreement --> CancellationWithoutAuxiliarySplits
  FewerThanMPadsTagBound --> CancellationWithoutAuxiliarySplits
  LocalUniqueness --> CancellationWithoutAuxiliarySplits
  ConfinedGateQuotientVanishing --> CancellationWithoutAuxiliarySplits
  PadDisplacementBound --> CancellationWithoutAuxiliarySplits
  HighDigitCorrectionKnown["HighDigitCorrectionKnown"]
  CancellationWithoutAuxiliarySplits --> HighDigitCorrectionKnown
  HighDigitSplitCount["HighDigitSplitCount"]
  ReflectedSpectralStrip --> HighDigitSplitCount
  SimultaneousFanSplit --> HighDigitSplitCount
  PadDisplacementBound --> HighDigitSplitCount
  HighDigitCorrectionKnown --> HighDigitSplitCount
  HighDigitCorrectionSize["HighDigitCorrectionSize"]
  ReflectedSpectralStrip --> HighDigitCorrectionSize
  SeedComparisonAndMirrorEstimate --> HighDigitCorrectionSize
  DividedPowerExponentialLaw --> HighDigitCorrectionSize
  HighDigitCorrectionKnown --> HighDigitCorrectionSize
  HighDigitSplitCount --> HighDigitCorrectionSize
  BoundedExactCarry["BoundedExactCarry"]
  Reveal --> BoundedExactCarry
  IndividualDigitAtReducedPrecision --> BoundedExactCarry
  HighDigitCorrectionSize --> BoundedExactCarry
  AssembledFamilyAdmissibility["AssembledFamilyAdmissibility"]
  FirstGhostSummandForMultiplicity --> AssembledFamilyAdmissibility
  HighDigitCorrectionSize --> AssembledFamilyAdmissibility
  BoundedExactCarry --> AssembledFamilyAdmissibility
  SuccessiveCarryReadEquivalence["SuccessiveCarryReadEquivalence"]
  DigitIdempotentSummand --> SuccessiveCarryReadEquivalence
  IndividualDigitAtReducedPrecision --> SuccessiveCarryReadEquivalence
  BoundedExactCarry --> SuccessiveCarryReadEquivalence
  CostOfAPerturbedDigit["CostOfAPerturbedDigit"]
  SharingFormula --> CostOfAPerturbedDigit
  FreeOperationsOnFiniteReads --> CostOfAPerturbedDigit
  MaximumOfTwoReadProfiles --> CostOfAPerturbedDigit
  GeometricLowerBound["GeometricLowerBound"]
  IndividualDigitAtReducedPrecision --> GeometricLowerBound
  HighDigitCorrectionSize --> GeometricLowerBound
  AssembledFamilyAdmissibility --> GeometricLowerBound
  SuccessiveCarryReadEquivalence --> GeometricLowerBound
  CostOfAPerturbedDigit --> GeometricLowerBound
  ModularComparison["ModularComparison"]
  Separation --> ModularComparison
  StrictComparison --> ModularComparison
  EvenRadixModularComparison["EvenRadixModularComparison"]
  StrictComparison --> EvenRadixModularComparison
  SpectralSubsetWidths --> EvenRadixModularComparison
  SpectralIndexMotion --> EvenRadixModularComparison
  SpectralMetricLimits --> EvenRadixModularComparison
  ModularComparison --> EvenRadixModularComparison
  ModularGeodesicExtension["ModularGeodesicExtension"]
  MidpointInsertionCriterion --> ModularGeodesicExtension
  MidpointPowerRestriction --> ModularGeodesicExtension
  GeodesicSpectralExtension --> ModularGeodesicExtension
  ModularComparison --> ModularGeodesicExtension
  ModularPlane["ModularPlane"]
  ModularTreeObstruction --> ModularPlane
  ModularIdentityRankObstruction --> ModularPlane
  AccelerationIfThePlaneIsAbsent --> ModularPlane
  ControllerIdentityDecomposition --> ModularPlane
  ModularTreeObstruction["ModularTreeObstruction"]
  SectorsAndCurvature --> ModularTreeObstruction
  ModularGeodesicExtension --> ModularTreeObstruction
  ModularIdentityRankObstruction["ModularIdentityRankObstruction"]
  AccelerationIfThePlaneIsAbsent["AccelerationIfThePlaneIsAbsent"]
  ModularTreeObstruction --> AccelerationIfThePlaneIsAbsent
  SignedTraceVerification --> AccelerationIfThePlaneIsAbsent
  Compression --> AccelerationIfThePlaneIsAbsent
  SparseCompaction --> AccelerationIfThePlaneIsAbsent
  SortingLongerLists --> AccelerationIfThePlaneIsAbsent
  OneCompressionStep --> AccelerationIfThePlaneIsAbsent
  ReductionOfTaggedPermutations --> AccelerationIfThePlaneIsAbsent
  OneDescent --> AccelerationIfThePlaneIsAbsent
  SubstitutedCellRankCut --> AccelerationIfThePlaneIsAbsent
  BenesSlotPermutationNetwork --> AccelerationIfThePlaneIsAbsent
  SignedTraceVerification["SignedTraceVerification"]
  WireSubstitutions["WireSubstitutions"]
  ModularComparison --> WireSubstitutions
  ModularTreeObstruction --> WireSubstitutions
  PrecisionForASimultaneousSubstitution["PrecisionForASimultaneousSubstitution"]
  WireSubstitutions --> PrecisionForASimultaneousSubstitution
  Compression["Compression"]
  DistanceToWireWidthSubstitution --> Compression
  SixVertexEnergyInequality --> Compression
  CompressionEnergyDecrease --> Compression
  TreePortGraph --> Compression
  IteratedCompressionBlock --> Compression
  CompressionLoadHalving --> Compression
  DistanceToWireWidthSubstitution["DistanceToWireWidthSubstitution"]
  WireSubstitutions --> DistanceToWireWidthSubstitution
  SixVertexEnergyInequality["SixVertexEnergyInequality"]
  DistanceToWireWidthSubstitution --> SixVertexEnergyInequality
  CompressionEnergyDecrease["CompressionEnergyDecrease"]
  SixVertexEnergyInequality --> CompressionEnergyDecrease
  TreePortGraph["TreePortGraph"]
  DistanceToWireWidthSubstitution --> TreePortGraph
  CompressionEnergyDecrease --> TreePortGraph
  IteratedCompressionBlock["IteratedCompressionBlock"]
  TreePortGraph --> IteratedCompressionBlock
  CompressionLoadHalving["CompressionLoadHalving"]
  PrecisionForASimultaneousSubstitution --> CompressionLoadHalving
  IteratedCompressionBlock --> CompressionLoadHalving
  SparseCompaction["SparseCompaction"]
  SortingLongerLists["SortingLongerLists"]
  SparseCompaction --> SortingLongerLists
  OneCompressionStep["OneCompressionStep"]
  Compression --> OneCompressionStep
  SortingLongerLists --> OneCompressionStep
  TaggedCallTraceVerification --> OneCompressionStep
  PackedTaskVerification --> OneCompressionStep
  TaggedCallTraceVerification["TaggedCallTraceVerification"]
  SortingLongerLists --> TaggedCallTraceVerification
  PackedTaskVerification["PackedTaskVerification"]
  Compression --> PackedTaskVerification
  TaggedCallTraceVerification --> PackedTaskVerification
  ReductionOfTaggedPermutations["ReductionOfTaggedPermutations"]
  LinearControlRoutingLayout --> ReductionOfTaggedPermutations
  ConstrainedColumnCoordinates --> ReductionOfTaggedPermutations
  ParallelLineDistanceIdentity --> ReductionOfTaggedPermutations
  RoutingProbeDivergenceBound --> ReductionOfTaggedPermutations
  FailingBallWireSubstitution --> ReductionOfTaggedPermutations
  RoutingPotentialVariation --> ReductionOfTaggedPermutations
  RoutingProbeRoundSaving --> ReductionOfTaggedPermutations
  BoundedRoutingRoundsAndCost --> ReductionOfTaggedPermutations
  DelayedTaggedCallVolume --> ReductionOfTaggedPermutations
  LinearControlRoutingLayout["LinearControlRoutingLayout"]
  SignedTraceVerification --> LinearControlRoutingLayout
  ConstrainedColumnCoordinates["ConstrainedColumnCoordinates"]
  ModularTreeObstruction --> ConstrainedColumnCoordinates
  LinearControlRoutingLayout --> ConstrainedColumnCoordinates
  ParallelLineDistanceIdentity["ParallelLineDistanceIdentity"]
  ConstrainedColumnCoordinates --> ParallelLineDistanceIdentity
  RoutingProbeDivergenceBound["RoutingProbeDivergenceBound"]
  ConstrainedColumnCoordinates --> RoutingProbeDivergenceBound
  ParallelLineDistanceIdentity --> RoutingProbeDivergenceBound
  FailingBallWireSubstitution["FailingBallWireSubstitution"]
  WireSubstitutions --> FailingBallWireSubstitution
  RoutingProbeDivergenceBound --> FailingBallWireSubstitution
  RoutingPotentialVariation["RoutingPotentialVariation"]
  RoutingProbeDivergenceBound --> RoutingPotentialVariation
  FailingBallWireSubstitution --> RoutingPotentialVariation
  RoutingProbeRoundSaving["RoutingProbeRoundSaving"]
  RoutingProbeDivergenceBound --> RoutingProbeRoundSaving
  RoutingPotentialVariation --> RoutingProbeRoundSaving
  BoundedRoutingRoundsAndCost["BoundedRoutingRoundsAndCost"]
  PrecisionForASimultaneousSubstitution --> BoundedRoutingRoundsAndCost
  SparseCompaction --> BoundedRoutingRoundsAndCost
  RoutingProbeRoundSaving --> BoundedRoutingRoundsAndCost
  DelayedTaggedCallVolume["DelayedTaggedCallVolume"]
  SortingLongerLists --> DelayedTaggedCallVolume
  OneCompressionStep --> DelayedTaggedCallVolume
  BoundedRoutingRoundsAndCost --> DelayedTaggedCallVolume
  OneDescent["OneDescent"]
  Compression --> OneDescent
  SparseCompaction --> OneDescent
  OneCompressionStep --> OneDescent
  ReductionOfTaggedPermutations --> OneDescent
  SubstitutedCellRankCut --> OneDescent
  BenesSlotPermutationNetwork --> OneDescent
  SubstitutedCellRankCut["SubstitutedCellRankCut"]
  OneCompressionStep --> SubstitutedCellRankCut
  ReductionOfTaggedPermutations --> SubstitutedCellRankCut
  BenesSlotPermutationNetwork["BenesSlotPermutationNetwork"]
  ControllerReplacementErrorBound["ControllerReplacementErrorBound"]
  AccelerationIfThePlaneIsAbsent --> ControllerReplacementErrorBound
  SignedTraceVerification --> ControllerReplacementErrorBound
  OneDescent --> ControllerReplacementErrorBound
  LinearSelectedPortRouter["LinearSelectedPortRouter"]
  Compression --> LinearSelectedPortRouter
  BenesSlotPermutationNetwork --> LinearSelectedPortRouter
  JointTaskLoadBalancing["JointTaskLoadBalancing"]
  LinearSelectedPortRouter --> JointTaskLoadBalancing
  ControllerIdentityDecomposition["ControllerIdentityDecomposition"]
  ModularIdentityRankObstruction --> ControllerIdentityDecomposition
  ControllerReplacementErrorBound --> ControllerIdentityDecomposition
  LinearSelectedPortRouter --> ControllerIdentityDecomposition
  JointTaskLoadBalancing --> ControllerIdentityDecomposition
  BlockedComparisonRationalMapRounding["BlockedComparisonRationalMapRounding"]
  BlockedSemiringPreorder["BlockedSemiringPreorder"]
  ModularComparison --> BlockedSemiringPreorder
  BlockedComparisonRationalMapRounding --> BlockedSemiringPreorder
  BlockedComparisonBatching["BlockedComparisonBatching"]
  BlockedSemiringPreorder --> BlockedComparisonBatching
  BlockedComparison["BlockedComparison"]
  Separation --> BlockedComparison
  StrictComparison --> BlockedComparison
  ModularComparison --> BlockedComparison
  BlockedSemiringPreorder --> BlockedComparison
  BlockedComparisonBatching --> BlockedComparison
  BlockedGeodesicExtension["BlockedGeodesicExtension"]
  MidpointInsertionCriterion --> BlockedGeodesicExtension
  MidpointPowerRestriction --> BlockedGeodesicExtension
  GeodesicSpectralExtension --> BlockedGeodesicExtension
  SectorsAndCurvature --> BlockedGeodesicExtension
  ModularGeodesicExtension --> BlockedGeodesicExtension
  BlockedComparison --> BlockedGeodesicExtension
  MinimalHomogeneousBlockedPlane["MinimalHomogeneousBlockedPlane"]
  SpectralIndexMotion --> MinimalHomogeneousBlockedPlane
  PlanarWidthFormula --> MinimalHomogeneousBlockedPlane
  ModularPlane --> MinimalHomogeneousBlockedPlane
  BlockedSemiringPreorder --> MinimalHomogeneousBlockedPlane
  FinitePrimeHeightBound["FinitePrimeHeightBound"]
  SpectralIndexMotion --> FinitePrimeHeightBound
  JointMotion --> FinitePrimeHeightBound
  PlanarWidthFormula --> FinitePrimeHeightBound
  MinimalHomogeneousBlockedPlane --> FinitePrimeHeightBound
  BoundaryComparison --> FinitePrimeHeightBound
  SimulationOnBoundedBlocks --> FinitePrimeHeightBound
  SmallTileTermNormBound --> FinitePrimeHeightBound
  SimultaneousRounding --> FinitePrimeHeightBound
  SquareEstimates["SquareEstimates"]
  SpectralIndexMotion --> SquareEstimates
  SectorsAndCurvature --> SquareEstimates
  BarycenterConvexity --> SquareEstimates
  SmoothedPlacementConvergence --> SquareEstimates
  ShortDisplacementEstimates --> SquareEstimates
  BarycenterConvexity["BarycenterConvexity"]
  SectorsAndCurvature --> BarycenterConvexity
  SmoothedPlacementConvergence["SmoothedPlacementConvergence"]
  SpectralIndexMotion --> SmoothedPlacementConvergence
  BarycenterConvexity --> SmoothedPlacementConvergence
  ShortDisplacementEstimates["ShortDisplacementEstimates"]
  SpectralSubsetWidths --> ShortDisplacementEstimates
  SpectralIndexMotion --> ShortDisplacementEstimates
  SpectralMetricLimits --> ShortDisplacementEstimates
  SmoothedPlacementConvergence --> ShortDisplacementEstimates
  BoundaryComparison["BoundaryComparison"]
  EneExactValueAndDistanceTest --> BoundaryComparison
  BlockedComparison --> BoundaryComparison
  MinimalHomogeneousBlockedPlane --> BoundaryComparison
  SquareEstimates --> BoundaryComparison
  SimulationOnBoundedBlocks["SimulationOnBoundedBlocks"]
  StrictComparison --> SimulationOnBoundedBlocks
  BoundaryComparison --> SimulationOnBoundedBlocks
  SmallTileTermNormBound["SmallTileTermNormBound"]
  SimulationOnBoundedBlocks --> SmallTileTermNormBound
  SimultaneousRounding["SimultaneousRounding"]
  ControllerIdentityDecomposition --> SimultaneousRounding
  BlockedComparison --> SimultaneousRounding
  BoundaryComparison --> SimultaneousRounding
  SimulationOnBoundedBlocks --> SimultaneousRounding
  SmallTileTermNormBound --> SimultaneousRounding
  DirectionalBinaryCodeBound["DirectionalBinaryCodeBound"]
  JointMotion --> DirectionalBinaryCodeBound
  Reveal --> DirectionalBinaryCodeBound
  FreeBinaryLabels["FreeBinaryLabels"]
  MinimalHomogeneousBlockedPlane --> FreeBinaryLabels
  FinitePrimeHeightBound --> FreeBinaryLabels
  DirectionalBinaryCodeBound --> FreeBinaryLabels
  ParityCodeExactPrice --> FreeBinaryLabels
  ParityCodeExactPrice["ParityCodeExactPrice"]
  TensorMoveFoldAndCoincidence --> ParityCodeExactPrice
  MinimalHomogeneousBlockedPlane --> ParityCodeExactPrice
  DirectionalBinaryCodeBound --> ParityCodeExactPrice
  LocalDecompositionEnvelope["LocalDecompositionEnvelope"]
  WittProductAndGhostLaws --> LocalDecompositionEnvelope
  MinimalHomogeneousBlockedPlane --> LocalDecompositionEnvelope
  LabelledHeightInequality["LabelledHeightInequality"]
  FreeBinaryLabels --> LabelledHeightInequality
  LocalDecompositionEnvelope --> LabelledHeightInequality
  SimultaneousSelection["SimultaneousSelection"]
  LocalDecompositionEnvelope --> SimultaneousSelection
  LabelledHeightInequality --> SimultaneousSelection
  SimultaneousLocalWidthCalibration["SimultaneousLocalWidthCalibration"]
  DirectSumsOnASubset --> SimultaneousLocalWidthCalibration
  SpectralSubsetWidths --> SimultaneousLocalWidthCalibration
  SimultaneousSelection --> SimultaneousLocalWidthCalibration
```
