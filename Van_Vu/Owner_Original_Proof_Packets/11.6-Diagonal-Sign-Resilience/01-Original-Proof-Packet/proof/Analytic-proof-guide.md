# Analytic conditional-atom lemma: actual checked proof chain

For independent fair sign rows/columns of dimension N, choose a unit normal to
a prefix of N−1 of them. For fixed positive compressibility parameters ν,δ
in the admissible ranges, there is a fixed L for which the probability that
an incompressible normal has more than ceil(L N^90) zero-atom sign vectors is
at most 4^-N for sufficiently large N. The pointwise bound and this
exceptional probability are the only new probabilistic ingredients needed by
the clean-span multiplication. Here is the actual dependency chain.

1. **Model and exact density.** StubbornDensityFourier proves the normalized
   Gaussian finite-sign-density Fourier identity at variance N using angular
   frequency, and the low/intermediate/far splitting inequality.
   StubbornLowBox uses the actual moderate spread subset and a Gaussian
   cosine suppression bound. StubbornIntermediateBoxes,
   StubbornIntermediateMoment, StubbornCosineAverage and
   StubbornIntermediateTail prove the uniform exponential intermediate event
   bound from normalized product intervals and an explicit fixed high power.
2. **Far signed even moment.** StubbornUniformBoxes, StubbornFarMoment,
   StubbornMomentExchange, and StubbornSincExpansion verify the exact
   integral, Fubini and normalized interval characteristic kernel. The
   signed even power matters: this does not replace it by an unjustified
   absolute moment of the high-frequency Fourier integrand.
3. **Geometric combinatorics.** The frequency lattice has spacing 1/(Nk).
   Each centered cell gives integer approximate relations b·t in a fixed
   integer shell. StubbornSlackEncoding encodes that residual with a
   constant coordinate and binary sign digits; the lifted span annihilates
   an exact augmented normal, so the admissible grid indices are in a genuine
   affine subspace with injective coordinate projection. There is no
   approximate interpolation determinant hidden here. StubbornAxisQuotient,
   StubbornLittlewoodOfford and coordinate projection give the bounded-loss
   dimension/codimension inequality.
4. **Eight-base density compression and counting.** StubbornBasePacking,
   StubbornAugmentPath, StubbornVectorPacking, StubbornCollisionCount,
   StubbornEightFiber, StubbornCompressionScheme, StubbornBasisCounting,
   StubbornInterpolationCount, StubbornInterpolationGraph and
   StubbornSubspaceEntropy check the linear exchange, finite collision and
   dense-span encoding. In the sign cube a single-coordinate eight-fold
   collision count is exactly 70, checked by Lean kernel reduction. The
   actual selected-shell class count and arithmetic are checked in
   StubbornClassAssembly, StubbornClassEntropyArithmetic,
   StubbornSelectedCodimension, StubbornSelectedClassTail, and
   StubbornMomentParameters; they pay the full class entropy, keep the
   cap exponent 90, and choose an actual eventual even integer moment. The
   supplemental derivation explains the earlier six-base mathematical route
   and the verified simpler codimension lemma; the certified source uses
   the eight-base variant.
5. **Actual measure integration and exceptional probability.**
   StubbornGridMeasure partitions all R^k by disjoint measurable half-open
   cells of exact volume. StubbornFarIntegral checks the full countable
   integral; extreme shells use an exact Gaussian domination. The finite
   class arithmetic and actual uniform box result are composed in
   StubbornActualFarTail, StubbornFarFiniteTail and
   StubbornEventualFarTail.eventual_uniform_far_tail. This yields the
   normalized far moment and Markov-event bound 2^(-MN) for arbitrary fixed
   M at all allowed scales. StubbornBoxRarity, StubbornOccupiedRarity and
   StubbornUnconditionalRarity combine all frequency ranges and the
   finite center union with actual continuous uniform box geometry.
6. **From continuous rarity to a finite prefix.** StubbornRounding,
   StubbornRoundingSlabs, StubbornJitter*, StubbornBoxes,
   StubbornFiniteNet*, StubbornIntegerNetCount and related modules
   check the exact rounded-vector count, disjoint jitter cells, their
   volume and normalized product-box measures. StubbornPrefixNet checks
   the independent-row Laplace/Markov estimate and finite net union.
   StubbornOperatorNorm proves the exceptional norm probability at most
   (1/2)4^-N, using the explicit integer mesh and signed mgf.
   StubbornPrefixAssembly gives the exact prefix conditional estimate,
   and StubbornUnconditionalPrefix discharges its actual rarity premise.
7. **Exact finite conclusion.** StubbornSourceGeometry defines the genuine
   chosen unit normal on every finite prefix and ties the zero atom to
   cardinality. StubbornStructuredTwins verifies the finite one-sided
   structured event and pair subtraction. StubbornXieModel and
   StubbornXieLimits match row/column orientation, exact cube cardinality
   and limits; StubbornCap90 pays 90 against 99. The checked conclusion
   StubbornVu116Assembly.stubborn_whp_of_xie_interfaces consumes exactly
   the three separately proven Xie statements.

The formal proof uses only finite count or explicit measurable integral
definitions, not an asserted abstract independence or external concentration
postulate. Intermediate development notes are included for transparency but
their old partial-status lines do not override the final check and the
actual certified source.
