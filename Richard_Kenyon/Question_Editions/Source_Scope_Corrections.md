# Additional source-question scope corrections

**30 December 2026.** These revisions distinguish the specific written results and checked Lean declarations from the complete original source questions. The original files are retained in the historical DOI versions. The revised files are on GitHub; the old DOI remains identified until the new version is published. Original formal sources and historical verification receipts remain unchanged; no new kernel replay or proof of a stronger theorem is claimed.

## K021

**Spanning-tree maxima at fixed size and an effective planar growth bound.** [Original question](https://arxiv.org/pdf/math/9411215v1#page=19) · [Revised PDF](kenyon-021/kenyon-021.pdf) · [Lean package](kenyon-021/Kenyon021.zip) · [Current DOI (v4)](https://doi.org/10.5281/zenodo.25830669) · [Prior DOI](https://doi.org/10.5281/zenodo.25830121) · [Prior DOI](https://doi.org/10.5281/zenodo.25811060) · [Original v1 DOI](https://doi.org/10.5281/zenodo.25731990).

Fixed-edge-count exact enumeration and an effective planar growth enclosure. Unrestricted sharp rate credited to Majchrzak. The planar extremal value and square-grid sharpness are not determined. Supporting rate and recursion bounds; planar embedding and separately cited unrestricted sharpness theorem not independently formalized here.

Credited independent prior preprint by Majchrzak (Dec 15, 2026, DOI 10.5281/zenodo.25242968) gives a stronger general planar bound 1.804993720^m; official exact rational finite verifier independently replayed. The separate portfolio 1.826127605319 bound is weaker, not an improvement over that literature. Exact planar extremum remains open. [Scoped supplement](kenyon-021/Prior_Planar_Bound_Attribution/K021_prior_planar_rate_check.md). Original Lean package unchanged.

## K062

**Normal motion at a polymer contact and recovery from two measurements.** [Original question](https://arxiv.org/pdf/0709.2325v1#page=16) · [Revised PDF](kenyon-062/kenyon-062.pdf) · [Lean package](kenyon-062/Kenyon062.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829306) · [Prior DOI](https://doi.org/10.5281/zenodo.25732178). · [Fresh verified supporting Lean](kenyon-062/K062-Global-Contact-Metric-Supporting-Lean.zip).

Affirmative answer to the broader published 2009 Q1: global contact-based metric-measure geometry for anchored polymer configurations, compatible with ambient topology and exact angular Hausdorff measure, including singular strata and a regular-wall coarea flux identity. Extends to centers in any dimension ≥2; independent written proof review. No novelty or full end-to-end Lean claim. Fresh official Lean 4.37 proof of rational pairwise variance identity, Cauchy path bound and squared displacement bound; checked supporting finite analogue. Real semialgebraic topology, Hausdorff geometry and wall calculus are written proofs.

## K113

**Four Alternating Poles and Marked Toroidal Bipolar Maps.** [Original question](https://arxiv.org/pdf/1511.04068v2#page=29) · [Revised PDF](kenyon-113/kenyon-113.pdf) · [Lean package](kenyon-113/Kenyon113.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829316) · [Prior DOI](https://doi.org/10.5281/zenodo.25732492).

Four-pole disk triangulation encoding, enumeration and scaling analysis; marked torus construction with specified seams. Unmarked toroidal classification and general surface scaling theory are not established. Arms113.saddle, Arms113.tableau, Arms113.lifted, Arms113.limiting and ArmTails.tail check supporting finite identities and estimates; written geometry and continuum correspondence not end-to-end formalized.

## K120

**Aggregate Conformal Tiles with Oscillating or Collapsing Shapes.** [Original question](https://arxiv.org/pdf/1703.04371v1#page=12) · [Revised PDF](kenyon-120/kenyon-120.pdf) · [Lean package](kenyon-120/Kenyon120.zip) · [Current DOI (v3)](https://doi.org/10.5281/zenodo.25830770) · [Prior DOI](https://doi.org/10.5281/zenodo.25829322) · [Prior DOI](https://doi.org/10.5281/zenodo.25732534).

Counterexamples to universal convergence and a classification for synchronous rectangular refinements; general combinatorial subdivision limiting behavior is not classified. The Lean direct theorem verifies the restricted rectangle result. Direct theorem on restricted alternating and collapsed rectangles, not a general subdivision classification. Retains actual flat-grid proof supplement.

Internally reviewed deterministic flat-grid S-tetromino rule with continuum-many nondegenerate Jordan similarity limits; exact finite-state phase cluster classification (finite or continuum) for proper exponentially growing flat square-grid substitutions with simple aggregate boundaries. Includes translational one-type spectral cases. Nonflat general conformal rules and non-exponential cases remain open. [Scoped supplement](kenyon-120/General_Flat_Phase_Classification/K120_GENERAL_FLAT_EXPONENTIAL_PHASE_CLASSIFICATION.md). Original Lean package unchanged.

Further independently reviewed exact polynomial-growth flat classification completes finite-state flat-grid simple-boundary shape cluster sets; exact fractal boundary dimension and expanding topology addenda; nonflat finite-oriented in-situ geometric subdivision H-homogenization proves finite Jordan cluster limits (primitive affine) without rotated-pair assumption. Arbitrary general non-geometrically-realizable combinatorial subdivisions remain open. [Scoped supplement](kenyon-120/General_Flat_Phase_Classification/K120_Complete_Classifications.md). Original Lean package unchanged.

Further independently reviewed full geometric in-situ finite-prototype subdivision classification: arbitrary rotations and unchanged-tile recurrent classes, finite peripheral periods from side alignment, summable conductivity deficits and H-convergence give finite Jordan limit family. Geometrically nonrealizable abstract nonflat rules remain open; no universal original source upgrade. [Scoped supplement](kenyon-120/General_Flat_Phase_Classification/K120_GEOMETRIC_SUBSTITUTION_ARBITRARY_ROTATIONS.md). Original Lean package unchanged.

Independently reviewed nonflat cone of angle 1042 pi (valence 2084) has a continuum of distinct unmarked Jordan similarity limits; explicit harmonic-measure branch-order certificate independently replayed. Reviewed normalized {4,6} genuinely hyperbolic finite-state synchronous rectangular subclass classified into finite shape phases or segment collapse; robust oscillation survives arbitrary disk automorphisms. Disk normalization ambiguity noted. Arbitrary combinatorial rules remain unclassified. [Scoped supplement](kenyon-120/Nonflat_Cone_And_Hyperbolic_Classification/K120_NONFLAT_BRANCHED_CONE_CONTINUUM.md). Original Lean package unchanged.

## K218

**Tests and sharp thresholds for KPZ universality.** [Original question](https://www.ipam.ucla.edu/wp-content/uploads/2024/07/White-Paper-for-IPAM-Spring-GSI2024.pdf#page=11) · [Revised PDF](kenyon-218/kenyon-218.pdf) · [Lean package](kenyon-218/Kenyon218.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829334) · [Prior DOI](https://doi.org/10.5281/zenodo.25733088).

Directed-landscape convergence criteria and restricted thresholds, sparse rewards, local observations and clock results. General range of KPZ universality and an endpoint tail condition remain open. Supporting comparison, threshold, projection and martingale identities; written stochastic estimates and convergence not end-to-end formalized.

## K221

**When does a critical model admit a common conformal geometry?.** [Original question](https://www.ipam.ucla.edu/wp-content/uploads/2024/07/White-Paper-for-IPAM-Spring-GSI2024.pdf#page=11) · [Revised PDF](kenyon-221/kenyon-221.pdf) · [Lean package](kenyon-221/Kenyon221.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829343) · [Prior DOI](https://doi.org/10.5281/zenodo.25733106).

Obstructions to particular common planar conformal charts and an incidence construction; the broader undefined discrete-geometry outlook is not resolved. Supporting algebraic and geometric identities for specified obstruction examples, not unrestricted outlook.

New independently internally reviewed obstruction for every fixed Euclidean dimension d to a common scalar power-law distance chart with arbitrary pointwise normalizations; d+5 sites suffice via Ptolemy and strict negative type. General non-Euclidean or infinite-dimensional geometry and undefined broad source remain open. [Reviewed supplement](kenyon-221/Finite_Dimensional_Chart_Obstruction/K221_any_finite_dimension_chart_obstruction.md).

Internally reviewed positive continuous rotated-chart mixture representation for every analytic positive homogeneous planar matrix covariance, with one common ellipticity ratio and uniqueness of fixed-r mixing measure. Sharpens distinction from finite-chart obstruction; original vague general discrete geometry outlook is not resolved. [Scoped supplement](kenyon-221/Continuous_Elliptic_Chart_Mixtures/K221_continuous_elliptic_chart_mixture.md). Original Lean package unchanged.

## K222

**Higher-rank dimer limits and W-algebra current insertions.** [Original question](https://www.ipam.ucla.edu/wp-content/uploads/2024/07/White-Paper-for-IPAM-Spring-GSI2024.pdf#page=21) · [Revised PDF](kenyon-222/kenyon-222.pdf) · [Lean package](kenyon-222/Kenyon222.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829354) · [Prior DOI](https://doi.org/10.5281/zenodo.25733121).

Multicolor currents and marked pairwise transition limits on specified half-plane lattices. General reduced branching-web interfaces and higher-rank SLE remain open. Supporting current and algebraic identities, not the claimed joint continuum limit end to end.

New independently reviewed all-rank separated bulk Miura W-current correlations using credited height moments and planar trace ratios, exact higher-spin constants, naive unscaled continuum Wick-mollified W-current non-tightness and radially mollified δ^(k−1)-rescaled continuum white-noise joint limit. Successive limits and continuum model only, not uniform microscopic or geometric branching/SLE convergence. [Reviewed supplement](kenyon-222/Bulk_W_Currents/K222_bulk_W_current_correlations.md).

## K223

**Real Schubert solutions from a semiclassical web transfer family.** [Original question](https://www.ipam.ucla.edu/wp-content/uploads/2024/07/White-Paper-for-IPAM-Spring-GSI2024.pdf#page=21) · [Revised PDF](kenyon-223/kenyon-223.pdf) · [Lean package](kenyon-223/Kenyon223.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829388) · [Prior DOI](https://doi.org/10.5281/zenodo.25733128).

Rational spectral realization using Schubert reality and Gaudin correspondence as inputs. General higher-rank Loewner evolution and stochastic semiclassical web scaling are not established. Supporting finite operator identities, not full spectral and analytic correspondence.

## Second correction batch

## K057

**Fluctuations across frozen facets and the effect of a single layer.** [Original question](https://arxiv.org/pdf/math-ph/0405052v2#page=6) · [Revised PDF](kenyon-057/kenyon-057.pdf) · [Lean package](kenyon-057/Kenyon057.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829401) · [Prior DOI](https://doi.org/10.5281/zenodo.25732142).

Expectation-centered height fluctuations in stated regular interlacing/polygonal classes, with connected-liquid and obstacle hypotheses; general faceted-domain fluctuation law remains open. Supporting row moments and covariance estimates; general field convergence not formalized.

Internally reviewed exact mean-centered L2 area test bound C K sqrt(B)/n for lattice disk slab thickness K and boundary count B; arbitrary admissible O(1/n) coordinate-plane wire approximants vanish at O(n^{-1/2}), independent of microscopic boundary pattern. Mixed liquid/facet or arbitrary-rate fluctuation law remains open. [Scoped supplement](kenyon-057/Bounded_Slab_Planar_Facets/K057_PLANAR_FACET_ALL_BOUNDARY_APPROXIMATIONS.md). Original Lean package unchanged.

## K069

**All-order dimer expansions and a parity gap for polygonal regions.** [Original question](https://arxiv.org/pdf/0910.3129v1#page=54) · [Revised PDF](kenyon-069/kenyon-069.pdf) · [Lean package](kenyon-069/Kenyon069.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829442) · [Prior DOI](https://doi.org/10.5281/zenodo.25732249). · [Fresh verified supporting Lean](kenyon-069/K069-Rectangle-Parity-Supporting-Lean.zip).

Additional exact simple-polygon obstruction: tiled 2n×n square-grid domino rectangles have parity-dependent constant terms in the expansion. Figure 16 and cut-hexagon expansions remain; arbitrary polygon asymptotics unresolved. Fresh official Lean 4.37 core verifies rectangle recurrence closed form and negative-power parity; full asymptotic analysis written, not end-to-end Lean.

New independently reviewed fixed integral rhombic-hole polygon with fixed positive two-valued strip weight, exact flux tilt, irrational equilibrium filling, and nonconstant theta finite part on every arithmetic progression via credited Borot–Guionnet multicut theorem. Twenty exact finite weighted enumeration checks. Not an unweighted rational polygon construction or all-order classification. [Reviewed supplement](kenyon-069/Aperiodic_Weighted_Polygon/K069_aperiodic_weighted_exact_polygon.md).

New independently reviewed actual unweighted rational translated-hole geometry, genus-one equilibrium spectral curve and rational residues; rational filling iff an integral multiple of explicit differential is a meromorphic logarithmic derivative, via A/B periods and free-gap equality. No rational shift with irrational filling exhibited; literal unweighted aperiodic obstruction remains open. [Reviewed supplement](kenyon-069/Unweighted_Elliptic_Period_Criterion/K069_unweighted_elliptic_period_criterion.md).

New independently reviewed fixed exact rational unweighted polygon family with arbitrarily many rhombic holes, 2r+2 regular soft bands and all-order genus 2r+1 theta expansion, via exact section enumeration, scaled charge equilibrium and quadrature plus credited BG matrix-model theorem. Six exact finite checks. No specific irrational unweighted filling nor arbitrary-polygon classification. [Reviewed supplement](kenyon-069/Unweighted_Multihole_Theta_Expansion/K069_unweighted_arbitrary_genus_theta_polygons.md).

New independently reviewed exact arithmetic characterization in the rational regular unweighted shifted-hole genus-one family: rational filling iff accessory spectral polynomial algebraic iff integral residue divisor torsion, through bounded-degree meromorphic ansatz, semialgebraic isolation and credited Scholl theorem on canonical third-kind differentials. No specific rational polygon with transcendental P or irrational filling certified. [Reviewed supplement](kenyon-069/Spectral_Algebraicity_Equivalence/K069_accessory_algebraicity_equivalence.md).

## K089

**A common-noise coupling of a bundle Gaussian field and random forests.** [Original question](https://arxiv.org/pdf/1211.6974v2#page=32) · [Revised PDF](kenyon-089/kenyon-089.pdf) · [Lean package](kenyon-089/Kenyon089.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829451) · [Prior DOI](https://doi.org/10.5281/zenodo.25732370).

The original source asks for a relation with the bundle Gaussian free field and expects loops at all scales for a choice of infinite curvature. The revised paper provides an exact conditional-GFF sequential magnetic-forest sampler, explicit conditional forest density, full joint cycle inclusion law in terms of Gaussian zero densities, and an explicit fixed L1 singular connection with distributional curvature of infinite total variation. Its mesh-discretizations have subsequential joint window-contained simple-multiloop laws with loops at every sufficiently fine geometric scale almost surely. Independent internal review reconstructed the finite Gaussian and determinant arguments, local loop-intensity bounds and product tightness without identifying a gap, and supplied the fixed singular connection strengthening. This is a complete written candidate for those precise source interpretations; a unique full infinite-curvature ensemble, canonical continuum operator, and GFF-level-line identification are not claimed. Published annulus results and projection-DPP sampling ingredients credited; specialist review remains pending. Original Lean archive byte-identical, certifying earlier finite common-noise/determinant identities. The new Gaussian-driven sampler and singular connection/continuum window theorem are written, not end-to-end Lean. No specialist endorsement claimed.

## K090

**The full loop-count law by determinant interpolation.** [Original question](https://arxiv.org/pdf/1211.6974v2#page=32) · [Revised PDF](kenyon-090/kenyon-090.pdf) · [Lean package](kenyon-090/Kenyon090.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829477) · [Prior DOI](https://doi.org/10.5281/zenodo.25732380).

The source asks for a Levi–Civita continuum framework and its count distribution. The manuscript combines its existing finite determinant interpolation and total-variation limit with exact direct continuum annular SLE and scalar heat-trace integrals from the revised K086 proof candidate. The exact count coefficients and entire probability generating function, with locally uniform convergence on the complex plane and convergence of all derivatives, follow by the published superexponential loop-count tail. Internal cross-check passed; this candidate depends on the written K086 identification, not an independently specialist-validated closed elementary formula. Original Lean archive byte-identical: finite interpolation and conditional count convergence, not the K086 analytic continuum theorem or its complete direct count-law consequence. No end-to-end formalization claim.

## K092

**Microscopic cycles obstruct finite multiloop limits in higher dimensions.** [Original question](https://arxiv.org/pdf/1211.6974v2#page=32) · [Revised PDF](kenyon-092/kenyon-092.pdf) · [Lean package](kenyon-092/Kenyon092.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829489) · [Prior DOI](https://doi.org/10.5281/zenodo.25732399).

Nonexistence of finite simple multiloop limit in stated uniform/magnetic regimes; smooth magnetic d=3 and alternative topology limits remain open. Supporting overwrite probabilities and conditional topology implication, not all scaling limits.

Internally reviewed critical dimension four logarithmically many collapsing magnetic cycles with high probability, elementary plaquette marked Poisson law at d=4, d>4 normalized deterministic plaquette density. Exact loop/determinant and bridge inputs credited. General higher-dimensional continuum trace limit and d=3 uniqueness remain open. [Scoped supplement](kenyon-092/Critical_Microcycle_Limits/K092_critical_four_dimensional_microcycle_limit.md). Original Lean package unchanged.

## K116

**A Three-Block Entropy Witness Against Every Bipodal Competitor.** [Original question](https://arxiv.org/pdf/1701.04444v2#page=2) · [Revised PDF](kenyon-116/kenyon-116.pdf) · [Lean package](kenyon-116/Kenyon116.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829500) · [Prior DOI](https://doi.org/10.5281/zenodo.25732503).

The literal universal symmetry-family prediction in Kenyon–Radin–Ren–Sadun 1701.04444v2 is false. An exact rational three-podal asymmetric graphon at edge density 10^-12 strictly exceeds the entropy of every finite-step graphon in at most two groups of equal-size exchangeable pods at the same densities, uniformly over all group sizes and arbitrary pod counts. The proof supplies a nonempty open undersaturated region excluding every A(n,0), B(n,1), C(n,2) family, not just symmetric bipodal examples. The actual optimal states and alternative phase portrait remain undetermined. The general localized core construction of DiCarlo–Sadun is credited; new all-family exclusion is supported by independent written review and exact polynomial checks, not specialist peer review or certified novelty. Historical finite bipodal comparison Lean remains unchanged. Fresh K116AllFamilies.lean checks six exact supporting scalar arithmetic identities axiom-free with Lean 4.37.0 trust-zero and separate kernel checker. Independent exact rational tests and written proof reviews passed. The full entropy/graphon theorem is not end-to-end Lean formalized.

## K154

**Exact Dimer Counts on Three-Dimensional Lattice Regions.** [Original question](https://proceedings.centre-mersenne.org/item/10.5802/xups.2001-03.pdf#page=17) · [Revised PDF](kenyon-154/kenyon-154.pdf) · [Lean package](kenyon-154/Kenyon154.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829513) · [Prior DOI](https://doi.org/10.5281/zenodo.25732758).

Exact finite lattice dimer count algorithm; source lecture's statistical-mechanical context concerns thermodynamic asymptotics, which are not determined. The finite enumeration question is completely addressed, not a bulk solution. Direct finite theorem on integer lattice enumeration; no asymptotic theorem.

Reviewed nonnegative orientation weights and explicit O(N^{-1/2}) normalized open-boundary error by refined shell. Prior portfolio already contains reflected signature and capping method; Friedland–Peled spectral computability credited. Standard cubic leading thermodynamic limit was already controlled, broader lattice and closed form remain outside scope. [Scoped supplement](kenyon-154/Nonnegative_Activity_Refinement/K154_nonnegative_weight_refinement.md). Original Lean package unchanged.

## K155

**Counting Lattice Trimers by a Finite Transfer.** [Original question](https://proceedings.centre-mersenne.org/item/10.5802/xups.2001-03.pdf#page=17) · [Revised PDF](kenyon-155/kenyon-155.pdf) · [Lean package](kenyon-155/Kenyon155.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829518) · [Prior DOI](https://doi.org/10.5281/zenodo.25732764).

Exact finite lattice trimer count algorithm and written complexity result; source lecture's broader thermodynamic free energy remains open. Direct finite theorem on lattice trimer counts; complexity result written separately.

Internally reviewed exact free-sided compatible skyline theorem, constructive linear-height transitions and sharp-order linear lower bound even in neutral irreducible sector. Classical irreducible word credited. Does not establish straight-only unrestricted pressure or entropy sector dominance. [Scoped supplement](kenyon-155/Straight_Trimer_Sector_Connectivity/K155_straight_trimer_sector_connectivity.md). Original Lean package unchanged.

Further exact reviewed inverse-word sector padding gives log rho/(3(m+2k))≤box pressure and binomial row upper bound excluding extreme defect density. No neutral-sector dominance or unrestricted straight-trimer pressure proved. [Scoped supplement](kenyon-155/Straight_Trimer_Sector_Connectivity/K155_sector_entropy_padding_bounds.md). Original Lean package unchanged.

## K156

**Monomer-Dimer Counts and Interpolation on Cubic-Lattice Regions.** [Original question](https://proceedings.centre-mersenne.org/item/10.5802/xups.2001-03.pdf#page=17) · [Revised PDF](kenyon-156/kenyon-156.pdf) · [Lean package](kenyon-156/Kenyon156.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829528) · [Prior DOI](https://doi.org/10.5281/zenodo.25732767).

The finite enumeration and spatial interpolation are retained. A new weighted thermodynamic treatment for every finite-range periodic lattice, positive periodic monomer and nonnegative dimer activities supplies explicit block pressure error O(1/L), and an exact convergent weighted path-tree moment series with a certified geometric remainder. This gives finite exact counting plus effective leading partition-function asymptotics for the monomer-dimer mixture addressed by Kenyon §8, not an elementary closed form or efficient exact count for arbitrary finite graphs. Prior Friedland–Peled and Abért–Csikvári–Hubai results are explicitly credited; no priority claim. Independent written review and exact rational tests passed. Historical finite weighted matching and coefficient Lean declarations unchanged. Two independent exact Python checks cover 232 finite weighted graphs and 100 periodic block cases; the new thermodynamic and spectral identities are written proofs, not end-to-end Lean-verified.

## K219

**Gaussian fluctuation classes for higher differences of random heights.** [Original question](https://www.ipam.ucla.edu/wp-content/uploads/2024/07/White-Paper-for-IPAM-Spring-GSI2024.pdf#page=11) · [Revised PDF](kenyon-219/kenyon-219.pdf) · [Lean package](kenyon-219/Kenyon219.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829537) · [Prior DOI](https://doi.org/10.5281/zenodo.25733095).

Specific higher-difference height family yields Gaussian limits and other examples, not general universality classification. Same mathematical body as K220, two question associations. Supporting orthogonality and comparison estimates, not complete field convergence.

Internally reviewed hard-conditioned stable local elliptic Gibbs height family with explicit characteristic ratio, domain-of-attraction universality, Sobolev tightness/convergence and sharp weak limit-shape threshold contrasting failure of uniform height/N in all dimensions. Cauchy special case, classical stable bridges and existing Levy field regularity credited. No universal universality-class classification. [Scoped supplement](kenyon-219/Stable_Microcanonical_Height_Fields/K219_K220_stable_microcanonical_height_shapes.md). Original Lean package unchanged.

## K220

**A dimension threshold for deterministic interface shapes.** [Original question](https://www.ipam.ucla.edu/wp-content/uploads/2024/07/White-Paper-for-IPAM-Spring-GSI2024.pdf#page=11) · [Revised PDF](kenyon-220/kenyon-220.pdf) · [Lean package](kenyon-220/Kenyon220.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829549) · [Prior DOI](https://doi.org/10.5281/zenodo.25733099).

Threshold for stated higher-difference height family, not general higher-dimensional limit-shape theory. Same mathematical body as K219, two question associations. Supporting minimization and dimension comparisons, not general probabilistic convergence.

Internally reviewed stable hard-conditioned height family gives sharp distributional deterministic threshold d(1−1/alpha)>m−1 and uniform normalized height divergence in every dimension, with explicit attraction and Sobolev control. Uses common K219 supplement. No general higher-dimensional limit-shape classification. [Scoped supplement](kenyon-219/Stable_Microcanonical_Height_Fields/K219_K220_stable_microcanonical_height_shapes.md). Original Lean package unchanged.

## K239

**Exact area probabilities and sharp length tails for a spanning unicycle.** [Original question](https://arxiv.org/pdf/1203.4858v1#page=3) · [Revised PDF](kenyon-239/kenyon-239.pdf) · [Lean package](kenyon-239/Kenyon239.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829564) · [Prior DOI](https://doi.org/10.5281/zenodo.25733223). · [Fresh exact arithmetic supplement](kenyon-239/K239_Exact_Arithmetic_Supplement.zip).

Resolves the explicit long-tail predictions in Kassel–Kenyon–Wu arXiv:1203.4858v1 p.3 (not present in v2), with the probabilistic length interpretation: in the infinite square-grid shape law P(A=k)~2/(πk²), E[L|A=k] is bounded above and below by constant multiples of k^(5/8), and the scaled conditional perimeter is tight above and away from zero. Also exact survival tail K P(A≥K)→2/π, fixed multiplicative area windows, bounded logarithmic remainder, and unconditional perimeter tail order ℓ^(-8/5). The proof replaces previously speculative thin-shell estimates with a sharp independently reviewed primal/dual weighted diameter-shell estimate, a uniform all-pattern annulus determinant comparison, Schramm trunk separation, marked Wilson conditional resampling and Fourier inversion, plus a Laplace-weighted lower length argument. Multiple separate internal adversarial reviews passed; exact source and cited UST/LERW ingredients checked. The deterministic every-polygon length interpretation is refuted by thin rectangles. Speculative natural parametrization/moment and stretched-tail claims from the earlier edition are omitted, not asserted. Specialist review and priority audit remain pending. Original Kenyon239 Lean archive and K239_Exact_Arithmetic_Supplement.zip byte-identical, supporting finite determinant arithmetic, perimeter inequality and conditional algebra. New pointwise local-limit, probabilistic geometry and exact-area perimeter proofs are written with internal review, not end-to-end Lean.

## K251

**Conditional influence along a hextree boundary: exponential decay and a singular counterexample.** [Original question](https://arxiv.org/pdf/1503.05510v1#page=8) · [Revised PDF](kenyon-251/kenyon-251.pdf) · [Lean package](kenyon-251/Kenyon251.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829576) · [Prior DOI](https://doi.org/10.5281/zenodo.25733266).

Exact conditional mean-total-variation formulation of the hextree distant-dependence question (Kenyon arXiv:1503.05510v1, Section 3.4). Previous positive proof for the distinguished density and all continuous strictly positive densities is retained. New independently internally reviewed counterexample: one fixed full-support singular continuous law has mean exact conditional TV at least c d^{-12} along sparse cuts for both finite two-new-observation and full-tail conditioning; triangle inequality gives the same polynomial obstruction to the mean effect of one newly revealed far observation given all earlier observations. Finite bridge recovery with both hidden endpoints, one-endpoint nonatomic posterior, and diagonal rare-event localization are fully written in the revision. This settles the universal exponential assertion negatively at this explicit natural formulation while preserving the distinguished-law affirmative theorem; the source does not specify a metric, so no claim about every alternate conditioning or weaker dependence metric, omitted-from-full lower bound, actual nonconvergence, or nontrivial full conditioned posterior. Separate internal adversarial reviews passed, not external specialist endorsement or exhaustive priority verification. Original Lean archive byte-identical and limited to supporting likelihood factorization, finite comparison and contraction identities. The new principal probability counterexample and finite bridge theorems are written proofs, not end-to-end Lean formalized.

[Counterexample proof and independent reviews](kenyon-251/Diagonal_Tail_Counterexample/README.md).


## K263

**Random Beltrami Coefficients in Small Disks on a Torus.** [Original question](https://aimath.org/WWN/randomzeros/arcc2.pdf#page=2) · [Revised PDF](kenyon-263/kenyon-263.pdf) · [Lean package](kenyon-263/Kenyon263.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829589) · [Prior DOI](https://doi.org/10.5281/zenodo.25733322).

A specified disk deformation addressing a collective workshop research direction; no general model or probability law was specified by source. Supporting finite derivative/geometry identities, not generalized workshop research direction.

## K268

**The Size and Perimeter Law of a Typical Spanning-Tree Bush.** [Original question](https://arxiv.org/pdf/1001.4028v3#page=4) · [Revised PDF](kenyon-268/kenyon-268.pdf) · [Lean package](kenyon-268/Kenyon268.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829603) · [Prior DOI](https://doi.org/10.5281/zenodo.25733353).

Answers Kenyon arXiv:1001.4028v3 p.4 exact bush-size question: the infinite-volume edge Palm law has every mass as an explicit boundary cofactor polynomial, with exact unicycle length-bias identity. New independently internally reviewed written candidate derives the previously missing joint natural-length vague law, exact-integer-area conditional weak law and first-moment uniform integrability via weighted L² UST finite-net projection, primary Barlow–Croydon–Kumagai and Benoist–Dumaz–Werner natural-subtree results, and reviewed K239 shell/Fourier/area estimates. Hence P(B=k)~m1/(4π) k^(-11/8), P(B≥k)~2m1/(3π) k^(-3/8) with exact positive finite continuum-defined constant m1, and weak conditional perimeter limit xρ(dx)/m1. This is conditional on correctness of K239's reviewed candidate, not assumed all-moment convergence. Li–Liu–Shiraishi 2026 prior 3/8 exponent explicitly credited; no exhaustive novelty claim, no elementary constant or all-positive-perimeter-moment claim. The exact finite source answer does not depend on K239 scaling. Original supporting exact finite Palm cut, transfer-current and conditional tail transfer Lean archive remains byte-identical. New natural-length and exact asymptotics proof is written and separately internally reviewed, not end-to-end Lean and not specialist validated.

## K256

**Double-dimer paths between corners of the even square.** [Original question](https://arxiv.org/pdf/math/0106036#page=46) · [Revised PDF](kenyon-256/kenyon-256.pdf) · [Lean package](kenyon-256/Kenyon256.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829608) · [Prior DOI](https://doi.org/10.5281/zenodo.25733313).

Exact Rohde–Schramm Problem 9.8 asks weak convergence modulo reparametrization of an even-square two-corner double-dimer path. Independent structural reviews of the marked transfer and companion K187 cofactor and field argument found no concrete gap, conditional on the expressly cited September 2026 ordinary half-plane double-dimer loop theorem. The proof candidate covers the literal source question, but is not independently peer-reviewed and is not a complete Lean formalization. Finite marked-current and comparison estimates are checked; the ordinary loop theorem is an external literature input, and analytic path transfer, GFF identification and conformal limit are written arguments.

## K264

**Exponent Growth in Cyclically Colored Plane Partitions.** [Original question](https://arxiv.org/pdf/0802.3948v2#page=27) · [Revised PDF](kenyon-264/kenyon-264.pdf) · [Lean package](kenyon-264/Kenyon264.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829615) · [Prior DOI](https://doi.org/10.5281/zenodo.25733331). · [Fresh supporting Lean](kenyon-264/K264_PrimitiveLineCover_Lean.zip).

Source Young arXiv:0802.3948v2 §8 reports Kenyon's informal prediction of no nice product formula. New coefficient-independent theorem rules out every finite affine-line-supported binomial product, even arbitrary complex coefficient/power growth and Laurent monomial shifts in positive total grading; thus no finite product or quotient of standard shifted/weighted monomial MacMahon blocks. Primitive face-log coefficients and finite-line obstruction independently checked. This is a decisive written negative for the standard comparable monomial-product class, not all imaginable meanings of 'nice' or nonmonomial arguments. Original finite combinatorial and arithmetic evidence retained. Fresh standalone Lean 4.37 finite-affine-line noncoverage of the primitive cone, independently kernel checked, with formal coefficient extraction written.

## K014

**The joint law and conditional area tail of square-grid double-dimer loops.** [Source](https://arxiv.org/pdf/0910.3129v1#page=54) · [Revised paper](kenyon-014/kenyon-014.pdf) · [Lean package](kenyon-014/Kenyon014.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829625) · [Prior DOI](https://doi.org/10.5281/zenodo.25731959).

Unconditional finite joint loop distribution extends Kenyon’s credited one-loop method. Large-area coefficient and spatial law are conditional on Goel v2 whole-plane spherical CLE4 convergence; continuum proof and preprint not independently established here. Direct finite two-sample probability and conditional limit statements; full continuum result not end-to-end Lean. Original historical sources and reports retained.

## K159

**Rational Realization of Marked Maps and the Cost of Exact Coefficients.** [Source](https://personal.math.vt.edu/wfloyd/research/papers/ratsub.pdf#page=24) · [Revised paper](kenyon-159/kenyon-159.pdf) · [Lean](kenyon-159/Kenyon159.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829635) · [Prior DOI](https://doi.org/10.5281/zenodo.25732788).

Rational realization degree obstruction excludes polynomial-time dense exact coefficient output, but broader succinct or approximate output and general marking-recognition efficiency remain unresolved. Checked CriticalDegree.irreducible/degreeR supporting coefficient-field degree bound; general efficiency theorem not formalized.

Two independently reviewed constructive polynomial-in-explicit-degree/input-size/precision algorithms for affine and cellular (2,2,2,2) pillowcase orbifold realization. Exact classical criterion and Weierstrass/Vélu formulas credited; absolute coefficient approximations, not arbitrary-map algorithm or dense exact algebraic output. [Scoped supplement](kenyon-159/Affine_Pillowcase_Efficient_Realization/K159_AFFINE_PILLOWCASE_POLYNOMIAL_PRECISION.md). Original Lean package unchanged.

Further independently reviewed polynomial decision and p-bit numerical marked rational realization for all six parabolic orbifold signatures under explicit cellular input: finite cyclic torus lifts, exact degree-D pole/quotient data and safe interpolation, powers and signed Chebyshev. Classical Douady–Hubbard and Euclidean cover constructions credited; arbitrary hyperbolic and stronger exact algebraic-output cases remain. [Scoped supplement](kenyon-159/Affine_Pillowcase_Efficient_Realization/K159_ALL_PARABOLIC_ORBIFOLD_POLYNOMIAL_CONSTRUCTION.md). Original Lean package unchanged.

Reviewed polynomial-bit exact marked rational realization under existence promise for three postcritical points containing the critical set (including hyperbolic family); polynomial-size algebraic candidate list for fixed total critical-plus-postcritical cardinality and hyperbolic orbifold via cofactor elimination/fixed-dimensional sampling. Marking selection among candidates and growing cardinality remain open. Supporting ramification arithmetic freshly Lean checked in shared K081 packet, not principal theorem. [Scoped supplement](kenyon-159/Fixed_Marked_Portrait_Realization/K159_FIXED_POSTCRITICAL_LINEAR_REALIZATION.md). Original Lean package unchanged.

## K126

**Random and deterministic limits of boxed five-vertex paths.** [Source](https://arxiv.org/pdf/2101.04195v3#page=26) · [Revised paper](kenyon-126/kenyon-126.pdf) · [Lean](kenyon-126/Kenyon126.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829657) · [Prior DOI](https://doi.org/10.5281/zenodo.25732592).

Homogeneous-box five-vertex path ensemble with specified free/fixed endpoint prescriptions and aspect threshold; general periodic inhomogeneous weights and arbitrary microscopic boundary prescriptions remain open. Free126 and Aspect126 supporting finite interlacing and threshold identities; variational and probabilistic convergence are written proofs.

New reviewed synthetic opposite inverse plateau examples under identical macroscopic shape and local deterministic inequalities (not actual conditioned-law counterexamples), exact rank deletion and exp(-Cℓn) cap-conditioned surgery, exact finite rank-layer transfer partition-ratio inverse-tail law for arbitrary Bernoulli odds given other rank labels. 54,730 exact small transfer checks. Random rank environment and macroscopic inverse-edge selection remain open. [Reviewed supplement](kenyon-126/Rank_Layer_Inverse_Edge/K126_exact_rank_layer_transfer_law.md).

Reviewed full periodic fixed north-first/west-last and complementary boxed height convergence for every positive finite product period and all caps, including bulk-active caps; unique full unprojected reference strict-chain limit transferred to actual conditioned fields. Exact geometric-to-Schur cap representation and finite local embedding checker. Variational data alone do not force randomness; free inverse-axis plateaux and general microscopic conventions remain open. [Scoped supplement](kenyon-126/Periodic_Fixed_Directions_and_Reference_Field/K126_periodic_fixed_directions_reference_profile.md). Original Lean package unchanged.

## K137

**Scaling Limits of Gaussian Multinomial Edge Fields.** [Source](https://arxiv.org/pdf/2506.12171v3#page=66) · [Revised paper](kenyon-137/kenyon-137.pdf) · [Lean](kenyon-137/Kenyon137.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829662) · [Prior DOI](https://doi.org/10.5281/zenodo.25732669). · [Fresh supporting Lean](kenyon-137/K137_CellProjection_Fresh_Lean.zip).

Question 10.3 does not specify a graph sequence, embedding or normalization. The revised source-facing answer gives exact general current-energy and orthogonal potential-projection covariance, arbitrary-normalization Hilbert Gaussian trace-tightness criteria, variational Gamma/Mosco compactness and necessary/sufficient covariance convergence characterization, all cell-constant periodic degeneracy rates via normalized Pluecker minors, and an explicit massive crossover. Two simple connected uniformly 3-regular bipartite sequences with identical local marked data and constant critical weight 1/3 have distinct exact full spatial Gaussian limits, proving that no universal scaling law can depend only on the local data. Explicit regular periodic homogenization results retained. Separate internal adversarial review passed with terminology/transpose repairs. This is a complete written framework candidate for the open-ended unspecified source question, not a unique universal geometric limit or classification of all realizable coefficients. Specialist review pending. Both original supporting Lean archives retained byte-identically; old finite projection and rational arithmetic evidence only. The new general variational, probabilistic and degeneration results are internally reviewed written proofs, not end-to-end Lean.

## K111

**Analytic Phases for Two Graph Densities: Above-Curve Result and General Candidate.** [Source](https://arxiv.org/pdf/1509.05370v1#page=2) · [Revised paper](kenyon-111/kenyon-111.pdf) · [Lean](kenyon-111/Kenyon111.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829675) · [Prior DOI](https://doi.org/10.5281/zenodo.25732474).

The revised 18-page manuscript supplies a full candidate proof of Kenyon–Radin–Ren–Sadun's exact open-dense maximal-entropy analyticity conjecture for edge density and one arbitrary fixed simple graph, both above and below the independent-edge curve. Two separate internal adversarial written reviews reconstructed the nonlinear row equation, PSD analytic extension, proper analytic curve, omitted-value/harmonic and Green extraction, valuation contradiction, finite-root stability and dense analytic stratification without identifying an unresolved step. The revisions expand the critical arguments. This is an internally reviewed complete written proof candidate, not independent specialist endorsement or a certified novelty claim. The above-curve theorem has a separate positive-multiplier proof; the full general analytic proof still merits specialist review. The cited source defines phase by entropy analyticity, not uniqueness of optimizers. The original supporting Lean archive is byte-identical and no new principal theorem formalization is claimed; the complete graphon theorem remains written. Formal statements verify abstract support/contact, finite-dimensional estimates and conditional contradiction rather than the entire analytic theorem.

## K023

**Optimal rates for successive rectangle cuts.** [Source](https://arxiv.org/pdf/math/9411215v1#page=6) · [Revised paper](kenyon-023/kenyon-023.pdf) · [Lean](kenyon-023/Kenyon023.zip) · [Current DOI (v4)](https://doi.org/10.5281/zenodo.25830979) · [Prior DOI](https://doi.org/10.5281/zenodo.25830736) · [Prior DOI](https://doi.org/10.5281/zenodo.25829699) · [Prior DOI](https://doi.org/10.5281/zenodo.25731996).

Sharp optima for stated two-move menu and prefactor conventions; wider transverse-strip limiting envelope and strict lower-bound result. Does not optimize arbitrary multiactive rectangles or non-strip square placement; exact broader strip numerical optimum remains unresolved. Checked finite algebra and supporting inequalities for stated moves and strips; no universal optimization theorem.

Independently internally reviewed all-shape finite-prefix electrical conductance approximation with arbitrary connected or disconnected residuals, leading to badly approximable-input overall geometric-decrease lower bound λ≥S^(-2)≈0.299873 using K021 written bound. This is not the golden-rate unrestricted theorem or exact optimum; conditional conductance-count approach remains unproved. [Reviewed supplement](kenyon-023/Arbitrary_Prefix_Conductance/K023_ARBITRARY_PREFIX_PRESSURE.md).

Reviewed written golden squared lower rate lambda>=phi^(-2) for arbitrary many nonrectangular residual components touching the horizontal boundary along infinitely many prefixes, and for corner-localized tails of matching geometric depth. Includes the original source-style shrinking-corner class, sharp on the golden rectangle; arbitrary interior islands and the exact best uniform rate over all input ratios remain unresolved. [Scoped supplement](kenyon-023/Boundary_Residual_Golden_Rate/K023_boundary_residual_golden_lower.md). Original Lean package unchanged.

New exact double-reviewed 53-square strictly interior self-similar macro for one irrational aspect has overall-prefactor area-decay lambda<0.371510<phi^(-2), with independent exact coordinate and Laplacian checks. Two certified parametric macros (53 and 54 squares) further give a common .38 rate and prefactor for a compact uncountable Cantor set of entirely irrational ratios; independent parametric certificate and irrationality proof. Refutes unrestricted individual-ratio lower bound when interior residuals permitted, not source uniform shrinking-corner conjecture; optimal all-input rate remains open. [Scoped supplement](kenyon-023/Interior_Golden_Rate_Counterexample/K023_interior_golden_counterexample.md). Original Lean package unchanged.

The 18 fresh Lean 4.37.0 supporting declarations certify both explicit macro tile-coordinate listings, endpoint sign/containment/shape/disjointness/area polynomial identities, contraction and exact rate inequalities with zero axioms; independent trust-zero replay and kernel PASS. Infinite geometric/Cantor implication remains written. [Fresh supporting Lean archive](kenyon-023/Interior_Golden_Rate_Counterexample/K023-Interior-Macros-Supporting-Lean.zip).

Classical finite continued-fraction prefix maps the all-irrational certified interior Cantor family into every open aspect interval. A dense set of individual ratios admits the same faster .38 area factor with prefix-dependent prefactors; still no uniform all-input or corner-preserving faster algorithm. [Scoped supplement](kenyon-023/Dense_Interior_Family_Corollary/K023_dense_irrational_corollary.md). Original Lean package unchanged.

## K203

**Extremal blue facets in a quadratic five-vertex example.** [Source](https://arxiv.org/pdf/1812.11934v3#page=29) · [Revised paper](kenyon-203/kenyon-203.pdf) · [Lean](kenyon-203/Kenyon203.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829107) · [Prior DOI (v1)](https://doi.org/10.5281/zenodo.25733002). · [Fresh supporting Lean](kenyon-203/K203-InducedWedge-Lean.zip).

The original quadratic wedge data in de Gier–Kenyon–Watson §7.5.1 do not determine a unique actual blue/white boundary. The new proof uses the exact induced lattice graph and original homogeneous weights with weight one at boundary terminals, same geometric domains and limiting outer/ray trace, different admissible microscopic pin roundings. Global grey-map diffeomorphism and convex calibration, exact decreasing forward/reverse Bernoulli representations and Harris path comparison give two full-wedge exhaustions selecting tangent y=1−q+qx ending (1,1) and parabola y=(1+qx)^2/(4q) ending (1/q,1/q). Complete negative counterexample to determinacy from the stated data; no claim to identify an additionally specified fixed microscopic law or classify all possible limits. Multiple internal adversarial reviews passed, no external specialist review. Original RedCharacteristics Lean archive remains byte-identical. Fresh standalone Lean 4.37.0 integer induced-graph/core boundary, no-through-path, five-state, gate legality, monotonicity and pin-equality checks passed at trust 0 and leanchecker exit 0; supporting statements only, not the full principal analytic/probabilistic theorem.

[Full wedge proof](kenyon-203/Full_Wedge_Nonunique_Selection/K203_full_wedge_nonunique_selection.md) · [Exact induced lattice addendum](kenyon-203/Exact_Induced_Wedge/K203_exact_induced_wedge_boundary_convention.md) · [Independent review](kenyon-203/Exact_Induced_Wedge/K203_exact_induced_independent_review.md).

## K038

**Subdivision of slit increments and the interior Schwarzian variation.** [Source](https://arxiv.org/pdf/math-ph/0011042v1#page=34) · [Revised paper](kenyon-038/kenyon-038.pdf) · [Lean](kenyon-038/Kenyon038.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829717) · [Prior DOI](https://doi.org/10.5281/zenodo.25732029).

The literal printed Lemma 7 fixed-index endpoint estimate is impossible by exact physical-cutoff subdivision. New intrinsic terminal matched-wedge proof establishes both endpoint constants 18/pi and 46/(3pi), both starting profiles and uniform renormalized energy expansions; quasiconformal parameter dependence removes the interior differentiability assumption; signed infinity term corrected. Proportional cutoff first and last constants are universal for the chosen local geometry. Independent internal mathematical review found no concrete gap. This answers the precise source request negatively as printed and gives an intrinsic proof of its corrected integrated energy formula, not a claim about separate Lemma 6 or peer-reviewed full formal proof. Original subdivision, uniqueness and jet identities retained, five new endpoint coefficient identities freshly trust-zero and independently leanchecker verified. Wedge comparisons, Ahlfors–Bers deformation and analytic energy formula are written mathematical arguments.

## K241

**Spanning Unicycles on the Triangular and Honeycomb Lattices.** [Source](https://arxiv.org/pdf/1203.4858v1#page=31) · [Revised paper](kenyon-241/kenyon-241.pdf) · [Lean](kenyon-241/Kenyon241.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829733) · [Prior DOI](https://doi.org/10.5281/zenodo.25734394).

Cross-lattice finite spanning-unicycle identities and mean cycle lengths, including explicit Kassel–Wilson 2016 citation and Kassel–Kenyon–Wu title. No sharp tail asymptotic claim. Original supporting Lean statements, archive unchanged; literature-derived finite moments not new discovery.

## K068

**Scaling of the square-grid dimer height exponential.** [Source](https://arxiv.org/pdf/0910.3129v1#page=54) · [Revised paper](kenyon-068/kenyon-068.pdf) · [Lean](kenyon-068/Kenyon068.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829741) · [Prior DOI](https://doi.org/10.5281/zenodo.25732238).

New independent half-charge proof replaces the earlier proposed determinant-defect route. The local face-flip projects the two unrepresented face classes onto the represented Ising order/disorder fields in L²; published bosonization and mixed correlations, a new uniform integrated collision estimate, and pure-order pair isolation determine all neutral moments with exact normalization. Together with the previously reviewed strict-subcritical proof and integer modulation, this describes the distributional scaling limit for every constant charge in the exact uniform full-plane square-grid setting of Kenyon's source question (Lectures on Dimers, §12 item 1), modulo a common phase; unmodulated integer residues are explicitly described. The written argument has two separate internal AI-assisted reviews, not specialist peer review. Published prior input is credited; no first-priority claim is made. Historical Lean archive remains intact. EndpointLocal.lean freshly verifies the finite majority and all four integer charge-residue identities with Lean 4.37.0 --trust=0 and separate leanchecker. The bosonization, correlation asymptotics, probability limit, and full principal theorem are written or cited, not end-to-end Lean-verified.

## K072

**Curvature and the probability of a cycle in a surface network.** [Source](https://arxiv.org/pdf/1001.4028v3#page=35) · [Revised paper](kenyon-072/kenyon-072.pdf) · [Lean](kenyon-072/Kenyon072.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829748) · [Prior DOI](https://doi.org/10.5281/zenodo.25732260).

Source §14 item 1 asks probabilistic consequences of a naturally associated connection on a finite geodesic network. New results extend earlier one-cycle comparison to all cycles on arbitrary oriented finite networks using principal holonomy: sharp ratio bound, exact covariance response for any observable under arbitrary global connection one-form perturbation, and disk small-curvature expansion including multicycle probability. This directly answers the source's open-ended finite question; continuum laws or exhaustive classification of all natural connections are not claimed. Original sharp tilt and scalar inequalities retained; fresh standalone arbitrary-list rational product ratio theorem with any upper bound on cycle count, Lean 4.37.0 trust-zero + leanchecker pass. Real-factor extension, curvature expansion and all-surface geometric response are written arguments, not end-to-end Lean.

## K082

**Marked paths and proposed higher area moments from marked loop-erased paths.** [Source](https://arxiv.org/pdf/1203.4858v2#page=9) · [Revised paper](kenyon-082/kenyon-082.pdf) · [Lean](kenyon-082/Kenyon082.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829758) · [Prior DOI](https://doi.org/10.5281/zenodo.25732305).

Answers Kassel–Kenyon–Wu's exact closing question 1 in arXiv:1203.4858v2: for every integer k≥2 and precision p, a specified deterministic algorithm terminates with a rational interval containing C_k of width at most 2^(-p). The original exact finite marked Wilson recursion is retained, and a new reviewed appendix establishes moving-slit conditional convergence (including nearest lattice target repair), computable Loewner hulls by compact capacity singleton, effective slit potential theory and terminal-tail bounds, localized Girsanov integrals, computable branch laws, and bounded integration via fair-bit cylinder lower integrals. Independent mathematical review passed with rounding and full-past Brownian repairs adopted. Classical continuum inputs credited. This is an arbitrary-precision computability theorem, not an efficient implemented numerical method or closed forms for C_k beyond the prior C_2 series; no new certified numbers for k>2 are claimed. Specialist review and principal Lean remain pending. Original Lean supporting finite marked identities, limit implications and reconstruction checks preserved byte-for-byte; the principal continuum and computability proof is written, independently internally reviewed, not end-to-end Lean.

## K020

**Optimal constants for square tilings of rectangles.** [Source](https://arxiv.org/pdf/math/9411215v1#page=19) · [Revised paper](kenyon-020/kenyon-020.pdf) · [Lean](kenyon-020/Kenyon020.zip) · [Current DOI (v3)](https://doi.org/10.5281/zenodo.25830643) · [Prior DOI](https://doi.org/10.5281/zenodo.25829772) · [Prior DOI](https://doi.org/10.5281/zenodo.25731979).

Upper sharp coefficient in integer-size convention identified; lower constant is characterized by certified arbitrary-precision enclosures, not explicitly evaluated. No closed-form lower value claimed. Encoding, upper bound and error estimates checked; geometric and network arguments written.

Independently reviewed written cofacial modular-uniqueness assembly and primitive Laurent-Laplacian criterion give full per-edge tree entropy as a primitive rectangle-height rate for arbitrary doubly periodic plane unit lattices with primitive determinant. General planar supremum and nonprimitive periodic obstructions remain open. [Scoped supplement](kenyon-020/Periodic_Primitive_Height/K020_PRIMITIVE_PERIODIC_LATTICE_HEIGHT.md). Original Lean package unchanged.

## K053

**A geodesic-ray construction of a dimer tiling.** [Source](https://arxiv.org/pdf/math/0310326v1#page=26) · [Revised paper](kenyon-053/kenyon-053.pdf) · [Lean](kenyon-053/Kenyon053.zip) · [Current DOI (v3)](https://doi.org/10.5281/zenodo.25831081) · [Prior DOI](https://doi.org/10.5281/zenodo.25829785) · [Prior DOI](https://doi.org/10.5281/zenodo.25732124).

Complete unreﬂected geodesic flow has no invariant probability; rooted forward digit decoder samples specified dimer cylinder law at stated information cost. Intrinsic canonical entropy-preserving dynamical geometric identification remains open. Coding/countable-orbit statements, not intrinsic geometric equivalence.

Independent written review of finite KS entropy for the regular specular hyperbolic billiard in the periodic ideal-polyhedron quotient, using finite wall flux, finite Shannon itinerary entropy and local flow expansion. No nonzero dimer translation can be a fixed-time factor under normalized Liouville. Arbitrary non-equivariant canonical geometric constructions remain open. [Scoped supplement](kenyon-053/Reflected_Billiard_Entropy/K053_reflected_billiard_finite_entropy.md). Original Lean package unchanged.

Reviewed regular continuous invertible orbitwise geodesic time-change obstruction: Liouville preserving ordered orbit maps are invariant time translations (or reversing involutions), and two such state-dependent translations have zero Z² area entropy even for unbounded invariant times. Discontinuous orbit equivalences and non-equivariant samplers remain open. [Scoped supplement](kenyon-053/Ordered_Orbit_Time_Change/K053_ordered_orbit_time_change_entropy_obstruction.md). Original Lean package unchanged.

## K024

**A finite column exchange for the 12-6-4 lattice and directed square trees.** [Source](https://arxiv.org/pdf/math/9903025v2#page=28) · [Revised paper](kenyon-024/kenyon-024.pdf) · [Lean](kenyon-024/Kenyon024.zip) · [Current DOI (v3)](https://doi.org/10.5281/zenodo.25831030) · [Prior DOI](https://doi.org/10.5281/zenodo.25829804) · [Prior DOI](https://doi.org/10.5281/zenodo.25731998).

Finite weighted exchange under explicit annular/wired boundary conventions, stationary line-mark cylinder identity and proposed nonlocal Borel coding preserve a line. Full sitewise geometric correspondence and full exchange/forest assembly remain unreviewed. Finite matching and column-exchange statements, not universal sitewise correspondence.

Reviewed exact unmatched covariance interval for one horizontal flagged 6/4 pair; all 420 nearby square-tree displacements and all distant ones rigorously excluded by integer path coefficients/geometric tails. No coupling can preserve even these two marks under any deterministic site assignment, including non-equivariant or noninjective assignments. General configuration-dependent weighted correspondence remains open. [Scoped supplement](kenyon-024/Unmatched_Covariance/K024_unmatched_covariance_obstruction.md). Original Lean package unchanged.

Reviewed aperiodic reversible all-flux bulk-local conversion obstruction: fractional matching polygons must agree up to translation even with subextensive bounded-displacement defects. The six-versus-four vertex count excludes this class. Fresh eight-declaration supporting Lean archive verifies exact finite covariance exclusions and four representative convolution coefficients; independent Python table regeneration and trust-zero/kernel replay PASS. General configuration-dependent or selected-boundary law correspondence remains open. [Scoped supplement](kenyon-024/Aperiodic_Bulk_and_Covariance_Lean/K024_aperiodic_bulk_local_obstruction.md). Original Lean package unchanged.

## K081

**Toric periods, dimer lattices and the index of the boundary normals.** [Source](https://arxiv.org/pdf/1107.5588v2#page=15) · [Revised paper](kenyon-081/kenyon-081.pdf) · [Lean](kenyon-081/Kenyon081.zip) · [Current DOI (v3)](https://doi.org/10.5281/zenodo.25830764) · [Prior DOI](https://doi.org/10.5281/zenodo.25829811) · [Prior DOI](https://doi.org/10.5281/zenodo.25732296).

Literal canonical total-space rank obstruction and specified compact three-cycle model obstruction; mirror lattice comparison under stated conventions. Other physical or enriched relative or noncompact period constructions and general IIB/quantum identification are not settled. Finite lattice arguments, not full IIB duality.

Reviewed compact-period torus/Jacobian nonisomorphism in every positive even genus with all boundary coefficients fixed and one transcendental interior coefficient varied. Exact symmetric monodromy, credited Zarhin criterion and cyclic isogeny yield even unpolarized obstruction. Full IIB physical charge interpretation remains open. [Scoped supplement](kenyon-081/Fixed_Boundary_Higher_Genus_Periods/K081_FIXED_BOUNDARY_HIGHER_GENUS_PERIOD_OBSTRUCTION.md). Original Lean package unchanged.

Reviewed generic quantum division-field nonisomorphism as abstract C-algebras even allowing arbitrary rational center reparameterization (intrinsic center C(q), scalar commutator forces q to ±q^±1, determinant contradiction). Shared fresh Lean core for K081/K120/K159 finite support passed trust-zero and independent kernel; not the principal algebraic/analytic proofs. Standard Borel-Moore and full-boundary relative H3 also vanish on the same smooth semiprojective toric resolutions. Physical enriched charge interpretation remains open. [Scoped supplement](kenyon-081/Quantum_Center_Reparametrization/K081_QUANTUM_CENTER_REPARAMETRIZATION_OBSTRUCTION.md). Original Lean package unchanged.

## K086

**Surface loop laws from annular explorations and heat traces.** [Source](https://arxiv.org/pdf/1211.6974v2#page=32) · [Revised paper](kenyon-086/kenyon-086.pdf) · [Lean](kenyon-086/Kenyon086.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829818) · [Prior DOI](https://doi.org/10.5281/zenodo.25732338).

The revised manuscript gives a direct continuum definition of all three nondegenerate Kassel–Kenyon surface loop laws in the source's stated domains, using annular SLE2 reference explorations, scalar relative heat traces and holonomy/curvature weights. Repairs the previously incomplete acute triangulation, common geodesic embedding, physical boundary charts, moving-slit Mosco convergence and relative heat trace estimates. Internal review found no remaining specific gap after these repairs. The written identification relies on published convergence and annular-loop theorems and merits specialist review; the flat trivial-holonomy law is undefined, and no unrestricted sphere curvature-square claim is made. Original finite supporting Lean archive retained byte-identically; finite determinant/energy/cancellation and conditional integral/gluing lemmas, not full geometric and analytic continuum theorem. No new end-to-end Lean claim.

## K110

**Entropy and All Maximizing Permutons for Two Increasing Patterns.** [Source](https://arxiv.org/pdf/1506.02340v2#page=32) · [Revised paper](kenyon-110/kenyon-110.pdf) · [Lean](kenyon-110/Kenyon110.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829828) · [Prior DOI](https://doi.org/10.5281/zenodo.25732465).

The revised article proves the source's observed analytic-density phenomenon for every interior constrained 12/123 entropy optimizer, including the previously missing low-density supporting-direction degeneracy, via localized positive normal Hessian and exact entropy repair. Finite multipliers and a Volterra Banach ODE yield positivity and joint spatial analyticity. Optimizer compactness and finite-dimensional analytic Fredholm charts imply local entropy subanalyticity, open dense analyticity and local semiconvexity, with exact directional derivatives described by optimizer multipliers. A terminating certified two-sided value algorithm supplies exactly feasible computable near-optimal step permutons and effective outer compact descriptions of every optimizer for computable interior targets. Separate internal adversarial review passed; full proof appendices and source files included. This is a complete written candidate for the global analytic and computational interpretation of the source, not elementary closed analytic formulas or a classification of phase identities/multiplicity/transition curves, and no arbitrary exact optimizer selection or effective Hausdorff modulus is claimed. Specialist review and independent priority audit remain pending. Original Lean archive byte-identical, covering prior finite approximations/directional selection/local algebra; the new global positivity, analytic structure, and terminating computation theorem are written and internally reviewed, not principal end-to-end Lean proofs.

## K097

**Finite Graphon Types at Quadratic Entropy Contacts.** [Source](https://arxiv.org/pdf/1405.0599v3#page=27) · [Revised paper](kenyon-097/kenyon-097.pdf) · [Lean](kenyon-097/Kenyon097.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829844) · [Prior DOI](https://doi.org/10.5281/zenodo.25732417).

The purported analytic-phase proof addresses the literal source question when an analytic entropy phase supplies quadratic support. Two internal reviews found no concrete gap in the variational and analytic mechanism, but external specialist validation is outstanding. Credit Alvarado–Ramon–Wang (arXiv:2607.22383, July 2026) for almost-everywhere multipodality in a related broader constraint framework; do not claim priority over overlapping results. The Lean results establish auxiliary contradiction/selection implications under rate and differential hypotheses. The written graphon variation, analytic continuation, valuation and compactness arguments are not fully formalized.

## K131

**Positive Definiteness of the Three-Web Meander Matrix.** [Source](https://arxiv.org/pdf/2312.14761v1#page=26) · [Revised paper](kenyon-131/kenyon-131.pdf) · [Lean](kenyon-131/Kenyon131.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829861) · [Prior DOI](https://doi.org/10.5281/zenodo.25732625).

Use Kuperberg's classical signed web-basis independence, as stated in the original Kenyon–Shi paper, and reflection gluing to identify the signed boundary pairing as a positive-definite Gram matrix; this answers the stated invertibility conjecture in writing. Retain the separate integral minor bounds under their orbit hypotheses. Explicitly credit the basis theorem. Web131.gram proves the sign-corrected Gram identity; Web131.invertible_of_web_basis assumes row independence, and the cut-based theorems assume abstract cuts. The external spider-basis theorem and identification with the source pairing are written literature inputs rather than a full Lean derivation.

## K157

**Typical and expected diameter of two glued polygon triangulations.** [Source](https://publications.mfo.de/bitstream/handle/mfo/3305/OWR_2012_34.pdf?isAllowed=y&sequence=1#page=55) · [Revised paper](kenyon-157/kenyon-157.pdf) · [Lean](kenyon-157/Kenyon157.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829879) · [Prior DOI](https://doi.org/10.5281/zenodo.25732772).

The claimed glued independent Catalan polygon triangulation diameter exponent is supported by two internal source-to-proof reviews, including the Brownian record-excursion and finite walk transfer. The induced mated-CRT interval exponent at gamma=sqrt(2) already follows from Gwynne–Pfeffer, arXiv:1901.06860 Theorem 3.1, with the Gwynne–Holden–Sun coupling; credit that prior result. The new polygon model transfer is distinguished from it without an asserted priority claim or external specialist endorsement. The archived Lean check covers the finite/supporting estimates stated in the package; the analytic scaling exponent and polygon walk transfer are written arguments rather than fully formalized.

## K147

**The Brownian threshold for weighted bipolar maps.** [Source](https://arxiv.org/pdf/1511.04068v2#page=14) · [Revised paper](kenyon-147/kenyon-147.pdf) · [Lean](kenyon-147/Kenyon147.zip) · [Current DOI (v3)](https://doi.org/10.5281/zenodo.25830781) · [Prior DOI](https://doi.org/10.5281/zenodo.25829893) · [Prior DOI](https://doi.org/10.5281/zenodo.25732732).

Source 1511.04068v2 Remark 1 contains distinct finite-second-moment and broad exceptional-regime characterization questions. The finite-second-moment Brownian excursion result, Brownian versus non-Brownian dichotomy, empirical frequencies and escaped degree were independently structurally reviewed without concrete defect; finer scaling limits and law-by-law characterization in exceptional regimes remain open. Both clauses share this catalog entry. The archive supports the specified renewal and finite inequalities, but the conditioned excursion convergence, escape analysis and exceptional-map characterization are written arguments, not end-to-end Lean.

New independently reviewed written theorem for a_k=(k!)^κ for every κ>0: two giant faces and interior contour law; κ>1/2 exact two-face concentration with first-order failure 2^κ N^(1−2κ), κ=1/2 Poisson(√2) excess digons, κ<1/2 exact LLN for excess faces and log-normalizer, almost all excess faces digons. Two exact enumerations support combinatorial inequalities. Arbitrary-weight macro classification remains open. [Reviewed supplement](kenyon-147/Factorial_Face_Weights/K147_factorial_two_giant_faces.md).

New independently reviewed strictly positive zero-radius single weight law with no nontrivial deterministic scalar contour normalization, explicit subsequences for every fixed finite q≥2 equal macroscopic giant faces with uniform polytope jump law, and credited finite-moment Brownian subsequence. Arbitrary-weight macro classification remains open. [Reviewed supplement](kenyon-147/Irregular_Weight_Subsequences/K147_arbitrary_giant_count_subsequences.md).

New independently reviewed stronger universal single zero-radius law realizing every possible deterministic sorted normalized degree-profile cluster in compact product space (each degree ≤1, total mass ≤2), with explicit varying-width finite-profile contour polytope laws, and every probability measure on that compact profile space as a weak subsequential distributional limit via simultaneous disjoint spike families. Complete profile-cluster description for this constructed law, not arbitrary-law geometrical classification. [Reviewed supplement](kenyon-147/Universal_Profile_Laws/K147_universal_profile_distribution.md).

Independently reviewed full fixed-endpoint Brownian excursion and sharp killed transition kernels for all centered Gaussian-domain-of-attraction tandem laws, including irregular infinite variance, using credited arithmetic renewal theorem. Separate exact fixed-start survival asymptotic h(x) f_alpha(0)/(N b_N) for every centered stable or Gaussian marginal attraction domain 1<alpha<=2 via credited Bousquet-Melou–Fusy–Raschel formula and Lagrange inversion. Reviewed sharp two-fixed-boundary partition probability in every centered nonGaussian stable domain ~g h(0,b)h(0,c) C_alpha/(N² b_N⁴) with C_alpha>0, exact CT finite checks independently replayed. Conditioned nonGaussian paths and arbitrary exceptional weights remain unresolved. [Scoped supplement](kenyon-147/Gaussian_Boundary_And_Stable_Survival/K147_arbitrary_gaussian_domain_excursion.md). Original Lean package unchanged.

Reviewed full functional fixed-boundary cadlag J1 contour and partition limits for every centered critical stable-domain alpha in (1,2), with explicit marked Vervaat entrance law from credited BFR involution and verified kernel/endpoint bounds. Together with Gaussian domain covers all ordinary critical stable domains. Constructed strictly positive radius-one exactly critical infinite-variance weights with incompatible Brownian and stable excursion subsequences, no nonzero full-sequence scalar normalization. Fresh ten supporting algebraic declarations (boundary polynomial, divided difference, derivative/phase/CT identities) independently replayed Lean trust-zero/kernel, not analytic theorem. General noncritical and no-attraction classification remains open. [Scoped supplement](kenyon-147/Stable_Functional_Excursion_And_Irregular_Critical_Laws/K147_stable_fixed_boundary_functional_excursion.md). Original Lean package unchanged.

Reviewed noncritical positive-drift regularly varying per-split law theorem: exactly two macroscopic face widths delta N, endpoint times and essentially vertical/horizontal jumps, deterministic interior contour (delta t,delta(1−t)). Irregular strictly positive radius-one noncritical law constructed with incompatible sublinear Brownian and deterministic linear-condensation subsequences. Five fresh supporting uniform split arithmetic Lean declarations pass trust-zero/kernel, not principal stochastic proof. General arbitrary exceptional-law classification remains open. [Scoped supplement](kenyon-147/Noncritical_Regular_And_Irregular_Condensation/K147_positive_drift_regular_two_giant_faces.md). Original Lean package unchanged.

Reviewed sharp regular noncritical two-giant partition asymptotic with explicit positive boundary-sum constant and total-variation convergence to independent microscopic prefix/suffix layer laws. BFR exact generating identity and classical Lagrange inversion credited. Broader arbitrary exceptional weights and principal stochastic Lean formalization remain unresolved. [Scoped supplement](kenyon-147/Sharp_Noncritical_Boundary_Layers/K147_noncritical_sharp_partition_and_boundary_layers.md). Original Lean package unchanged.

## K181

**Sharp uniform windows for critical resonance.** [Source](https://arxiv.org/pdf/math/0111199v4#page=12) · [Revised paper](kenyon-181/kenyon-181.pdf) · [Lean](kenyon-181/Kenyon181.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829912) · [Prior DOI](https://doi.org/10.5281/zenodo.25732887).

Independently reviewed expanded parameter theory for Kenyon–Wilson pre-Lemma 1: negative uniform cube-root extension, sharp separated thresholds, growing detuning and joint singular order-zero windows, exact radial activity correction throughout near-critical regime with sharp fixed-q endpoints, all-A order-zero classification under stated mesh and tiny-factor conditions including a tuned far-supercritical root, fixed-q arbitrary activity/detuning classification under tiny-factor condition, singular subcritical A≤1 finite signed alias criterion across the whole h→0 regime, and exact negative-binomial Fourier alias characterization for nonsingular subcritical activity with polynomially growing q, including all detuning. Six written appendices and independent cross-reviews supplied. Uniform simultaneous arbitrary growing q with singular A approaching 1 outside the mesh regime, higher derivatives at singular factors, and arbitrary tiny-factor failures remain open. The far-supercritical cancellation is outside the original physical critical-resonance regime. No claim that all possible parameter trajectories have been classified. Original Kenyon181.zip retained byte-identically. Fresh supporting finite arithmetic checks ResonanceDetuning/ResonanceActivity are included in source bundle with trust-zero Lean and independent kernel passes, not analytic asymptotics. Principal new results are internally independently reviewed written proofs.

Internally reviewed full arithmetic alias error cluster formula in the nonsingular near-critical subcritical q comparable n^{1/3}, compact B<0, bounded alpha window. Every trajectory has a nonvanishing simultaneous fixed-derivative error; uniform finite-order bound. Other activities and detuning regimes remain distinct. [Scoped supplement](kenyon-181/Cube_Root_Lattice_Endpoint/K181_CUBEROOT_LATTICE_ENDPOINT.md). Original Lean package unchanged.

Reviewed explicit necessary-and-sufficient signed entropy/polylog alias criterion for every subcritical 0<A<=1, even superpolynomial activity approach, any polynomial q and detuning, all fixed nonsingular derivatives and source-allowed singular logarithm. Unique near-critical ray gives sharp scalar all-order conditions and concrete high-derivative failures even q=1. Reviewed explicit all-fixed-order Gaussian-polynomial Fourier alias criterion for every compact supercritical 1<=A<=Amax, polynomial q and arbitrary detuning with a sparse exact radial-band correction. Together covers bounded positive activity, polynomial q. Unbounded activity and superpolynomial denominator classification remain unresolved. [Scoped supplement](kenyon-181/All_Subcritical_Alias_Classification/K181_all_orders_unique_ray.md). Original Lean package unchanged.

Reviewed unrestricted moving-parameter finite circular-convolution approximation with explicit radial separation, boundedly many exact near factors, adaptive truncations and uniform additive error; all positive activity and denominator scales with source-allowed derivatives. Gives computational equivalence test, not efficient scalar growth-rate classification of arbitrary trajectories. Prior analytic compact-activity sharp criteria remain strongest explanatory results. [Scoped supplement](kenyon-181/Unrestricted_Circular_Alias_Criterion/K181_unrestricted_circular_alias_criterion.md). Original Lean package unchanged.

## K191

**Dense double-dimer chords and the Dirichlet arc loop ensemble.** [Source](https://arxiv.org/pdf/1007.2006v2#page=17) · [Revised paper](kenyon-191/kenyon-191.pdf) · [Lean](kenyon-191/Kenyon191.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829923) · [Prior DOI](https://doi.org/10.5281/zenodo.25732940).

Answers the original Kenyon–Wilson Figure 6 dense-square chord invariance question, not only sequential continuum nodes: the unordered endpoint-pair point measure off the diagonal converges to the conformally invariant Dirichlet arc loop ensemble endpoint law for the full even square and independently matched perimeter-stripped square. The revised proof supplies a direct square-specific mixed inverse argument and a fiberwise conditional L² harmonic remainder repair. Two separate internal adversarial reviews audited the finite glued-board covariance, cited 2026 half-plane CLE4 convergence theorem's scope, companion 187 exterior-uniform Ward identity and companion 256 odd-height comparison, compactness, mixed parity covariance, tightness, separation and endpoint reconstruction; no specific remaining gap identified. The external theorem is credited, not itself re-proved; same-author companion arguments and the joint proof await specialist validation. No assertion of full arc curve-topology convergence. Original finite covariance and cut-reconstruction Lean archive byte-identical; principal simultaneous analytic theorem is a reviewed written candidate, not end-to-end Lean or external specialist-confirmed.

## K114

**Path and graph metric limits of uniform bipolar maps.** [Source](https://arxiv.org/pdf/1511.04068v2#page=24) · [Revised paper](kenyon-114/kenyon-114.pdf) · [Lean](kenyon-114/Kenyon114.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829936) · [Prior DOI](https://doi.org/10.5281/zenodo.25732499).

KMSW §4.2 asks stronger uniform embedded-path convergence and a separate ordinary graph-metric GHPU convergence. The coarse conformal embedding transfer, based on the express Holden–Yu theorem, was independently reviewed. The original graph-metric candidate's local passage rigidity and extensive subsequent conditioning chain still lack complete independent proof review. Preserve both the supported conformal result and explicit unverified candidate for the stronger metric claim. Finite coupling, counting and comparison lemmas. No end-to-end formalization of the conformal or graph-metric scaling theorem.

## K254

**Algebraic relations among dimer and Ising energy correlations.** [Source](https://arxiv.org/pdf/1404.1354v2#page=2) · [Revised paper](kenyon-254/kenyon-254.pdf) · [Lean](kenyon-254/Kenyon254.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829946) · [Prior DOI](https://doi.org/10.5281/zenodo.25733303).

Kenyon–Pemantle 1404.1354v2 p2 deliberately asks in what sense local identities exhaust relations. The fixed-graph toric support, universal dimer ideal with urban-renewal auxiliary charts, and Ising energy ideal via Pfaffian condensation answer the expressly stated algebraic interpretation. No assertion that physical Yang–Baxter moves suffice for arbitrary marked interior bonds. Supporting algebraic identities in the Lean archive; the full geometric and universal ideal construction is written.

## K148

**Gibbs laws, torus limits and coexistence in the periodic five-vertex model.** [Source](https://arxiv.org/pdf/2101.04195v3#page=4) · [Revised paper](kenyon-148/kenyon-148.pdf) · [Lean](kenyon-148/Kenyon148.zip) · [Current DOI (v3)](https://doi.org/10.5281/zenodo.25830790) · [Prior DOI](https://doi.org/10.5281/zenodo.25829963) · [Prior DOI](https://doi.org/10.5281/zenodo.25732736).

Kenyon–Prause arXiv:2101.04195v3 §§2.1–2.2 asks existence, uniqueness and selection across fixed-winding/field ensembles. Independently checked Part I concrete answers include coordinate-side nonuniqueness, explicit smooth-field nonuniqueness, positive-diagonal equal mixture, approach to full occupancy and distinct full/one-vacancy limits above one, including a floor-sector nonconvergence counterexample. Parts II–VI have since received substantive separate internal written review, including the full open pure-liquid chain. Individual gate, finite comparison and algebraic supporting statements are verified. Long-range Gibbs uniqueness, contour selection and ensemble limit theorems are written candidate arguments, rather than end-to-end Lean.

All Parts I–VI have now received separate internal written review, including entire open below-one pure-liquid marked-contour, conditional-gate and deterministic-response/spectral uniqueness chain, above-one and curved-boundary pure phases, fixed-sector coexistence selection, boundary fields, nonselection examples and association/variance. The scope summary records a reflected-saddle chart conjugation erratum and exact remaining scalar zero-field mixture reduction. Principal pure-phase conjecture has an internally reviewed written candidate, but array-by-array zero-field scalar weak cluster classification in the broader original question remains unresolved. Existing Lean covers supporting statements, not the full infinite-volume theorem; no external endorsement or novelty claim. [Reviewed supplement](kenyon-148/Periodic_Gibbs_And_Mixture_Reviews/K148_scope_summary.md).

New independently reviewed all-product-period zero-field selection: rational sparse endpoint lower and interior/irrational endpoint sub-sqrt(N) upper, mixed rational/irrational velocities select explicit west/north law; dense Gδ genuinely periodic fixed arrays have every north/west mixture subsequential, symmetric rational factor multisets select half/half, relative existential open classes of asymmetric doubly-rational arrays select a single endpoint. Remaining all-array asymmetric both-rational competition and full both-irrational scalar cluster law not determined. [Reviewed supplement](kenyon-148/Two_Period_Zero_Field_Selection/K148_new_selection_summary.md).

Internally reviewed sharp q^{-3/2} rational-denominator order of endpoint-near sqrt(N)-scale pressure, with fixed denominator asymptotics and compact fixed-period constants, plus near-rational windows. Does not compute exact competing endpoint coefficients, arbitrary rational comparison or irrational selection. [Scoped supplement](kenyon-148/Sharp_Rational_Pressure/K148_sharp_rational_denominator_pressure.md). Original Lean package unchanged.

Reviewed explicit Diophantine finite-type endpoint pressure power saving O(N^(1/2−tau/3)), tau=1/[1000(nu+1)], and pure Liouville frozen endpoint selection along explicit compatible subsequences against a finite-type competitor. All arrays remain in the exact periodic small-r zero-field setting; full cluster-law classification remains open. [Scoped supplement](kenyon-148/Finite_Type_Power_Saving/K148_finite_type_quantitative_endpoint_selection.md). Original Lean package unchanged.

## K001

**An exact minimum for square tilings of an integer rectangle.** [Source](https://web.archive.org/web/20250905225905id_/https://gauss.math.yale.edu/~rwk25/openprobs/index.html) · [Revised paper](kenyon-001/kenyon-001.pdf) · [Lean](kenyon-001/Kenyon001.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25829995) · [Prior DOI](https://doi.org/10.5281/zenodo.25731785).

Recovered exact original author-hosted Yale problem-list archive at the exact 2025-09-05 URL, cross-checked with 2020-05-08 and 2022-01-22 snapshots and CDX content digests. Literal item now verified. Complete effective answer: the reviewed plane-network enumeration and independent coordinate-elimination decision theorem give the exact minimum number of arbitrary real square tiles for every integer-sided rectangle, including the two source examples. Prior Kenyon logarithmic bound and classical electrical correspondence credited. No elementary closed formula required. Original Direct theorem coverage retained; archived executable MinimumSquares and arbitrary-orientation result, no fresh replay performed.

## K003

**A determinant criterion for signed ternary expansions.** [Source](https://web.archive.org/web/20250905225905id_/https://gauss.math.yale.edu/~rwk25/openprobs/index.html) · [Revised paper](kenyon-003/kenyon-003.pdf) · [Lean](kenyon-003/Kenyon003.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25830000) · [Prior DOI](https://doi.org/10.5281/zenodo.25731893).

Recovered exact original author-hosted Yale problem-list archive at the exact 2025-09-05 URL, cross-checked with 2020-05-08 and 2022-01-22 snapshots and CDX content digests. Literal item now verified. Complete exact decision classification of signed base-three digit triples: congruence, parity and determinant criterion, plus executable finite division test and rooted-tree description. All four source examples match. Prior Matula/Lagarias division method credited; no claim of priority for that algorithm. Original Direct theorem coverage retained; archived CompleteTernary classification relates the test to all integer representations. No fresh replay performed.

## K004

**Finiteness of equal-area triangulations of a fixed triangle.** [Source](https://web.archive.org/web/20250905225905id_/https://gauss.math.yale.edu/~rwk25/openprobs/index.html) · [Revised paper](kenyon-004/kenyon-004.pdf) · [Lean](kenyon-004/Kenyon004.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25830014) · [Prior DOI](https://doi.org/10.5281/zenodo.25731905).

Recovered exact original author-hosted Yale problem-list archive at the exact 2025-09-05 URL, cross-checked with 2020-05-08 and 2022-01-22 snapshots and CDX content digests. Literal item now verified. Complete negative answer to uncountability and affirmative geometric rigidity: finite number at every fixed equal-area edge-to-edge tile count even with extra outer-side vertices, hence countable union. Internal reviewed signed-area pole proof handles zero-area auxiliary boundary fans. Frolov 2023/2025 fixed-area finiteness theorem explicitly excludes additional outer-boundary vertices and is credited. No novelty claim for his result. Original Lean archive verifies supporting finite oriented systems and arithmetic/rigidity lemmas. Principal general geometric valuation proof is written; no fresh replay or external specialist review.

## K214

**Square Tilings and the Invariant of a Branched Torus Cover.** [Source](https://web.archive.org/web/20080425152823id_/http://www.math.brown.edu/~rkenyon/papers/squares.ps.Z) · [Revised paper](kenyon-214/kenyon-214.pdf) · [Lean](kenyon-214/Kenyon214.zip) · [Current DOI (v2)](https://doi.org/10.5281/zenodo.25830024) · [Prior DOI](https://doi.org/10.5281/zenodo.25733065).

Recovered the author-hosted archived compressed PostScript of Kenyon, Tiling with squares and square-tileable surfaces, 25 April 2008 capture, exact CDX digest verified. Printed p17 Theorem 11 necessity and p19 Section 5 closing sufficiency conjecture explicitly matched; square convention includes boundary identifications and no edge-to-edge hypothesis. The independently internally reviewed genus-three branched square-torus double cover has J=2(1⊗1) and no square tiling in that precise convention. Complete negative written answer to original sufficiency conjecture, with explicit topology and rational-phase obstruction. Original Lean archive checks supporting branch-pattern, rational tensor, phase and genus arithmetic; principal geometric proof written. No fresh replay or external specialist review.

## K063

**Certified angular-volume enclosures for an individual planar polymer tree.** [Source](https://arxiv.org/pdf/0709.2325v1#page=16) · [Revised paper](kenyon-063/kenyon-063.pdf) · [Lean](kenyon-063/Kenyon063.zip) · [Current DOI (v3)](https://doi.org/10.5281/zenodo.25829181) · [Prior DOI](https://doi.org/10.5281/zenodo.25810591).

New exact adjacent-stratum reduction removes the implicit overlap indicator and gives an explicit collision-area quadrature for the complete fixed labelled 8-vertex tree; general nonconsecutive two-branch strata yield six rational formulas. Independent mathematical review passed. The arbitrary-tree volume evaluation and equal-radius rationality remain open. Original mesh, displacement and conditional window checks retained. Fresh Lean 4.37.0 standalone StratumMoments.lean exact six rational arithmetic certificates and separate leanchecker pass; analytic collision quadrature and geometric reduction in prose.

Exact theta-graph random-flight reduction, normalized radial Stieltjes identity and spanning-tree-constrained multiaffine coefficients. Internal review passed; total-volume invariance alone does not determine the unresolved six-vertex collision moment. Arbitrary equal-radius tree volume rationality remains open. [Scoped supplement](kenyon-063/Theta_Flight_Arithmetic/K063_theta_flight_identity_and_arithmetic_barrier.md). Original Lean package unchanged.

## K064

**Finite-size bounds for graph and Euclidean diameters of planar branched polymers.** [Source](https://arxiv.org/pdf/0709.2325v1#page=16) · [Revised paper](kenyon-064/kenyon-064.pdf) · [Lean](kenyon-064/Kenyon064.zip) · [Current DOI (v5)](https://doi.org/10.5281/zenodo.25831135) · [Prior DOI](https://doi.org/10.5281/zenodo.25830748) · [Prior DOI](https://doi.org/10.5281/zenodo.25829211) · [Prior DOI](https://doi.org/10.5281/zenodo.25810646).

New marked-path Bessel exponential Euclidean tail at 7n/12 and three-step turn transfer eigenfunction give an improved graph linear upper-tail threshold about 0.862854n, crediting Shin's prior local turn constraints. Independent review passed. Preserve prior sublinear Euclidean expectation bound and cut identities; geometric and graph asymptotic orders remain unresolved. Original finite diameter and geometry checks retained. Fresh Lean 4.37.0 standalone DiameterRational.lean exact rational certificates and separate leanchecker pass; marked-path and operator proofs in prose.

Internally reviewed sharp deterministic planar diameter packing constant, strict tree-contact realizations with positive angular neighborhoods, and exact excluded-area convolution identity. This does not establish the expected random tree or Euclidean diameter exponent. [Scoped supplement](kenyon-064/Geometric_Packing_And_Excluded_Area/K064_geometric_packing_sharpness_and_excluded_area.md). Original Lean package unchanged.

Reviewed exact all-radius marked-pair distance law by the credited arbitrary-length angular-volume theorem, including all positive radial moments. A separate reviewed conditional theorem excludes a full-sequence square-root occupation limit with compact positive-density support of finite expected perimeter (including convex support) and bounded E[D_n]/sqrt(n), using rotation-averaged Fourier convolution control and boundary strip geometry. Actual diameter exponent and other possible diffusive limits remain open. [Scoped supplement](kenyon-064/Pair_Distance_And_Diffusive_Obstruction/K064_review_and_compact_convex_limit_obstruction.md). Original Lean package unchanged.

Reviewed exact lacunary stripe-island bounded density example defeating unrestricted geometric o(r²) no-overlap estimate for arbitrary occupation supports. This is a barrier to removing the finite-perimeter condition, not an example of an actual polymer limit or a diameter theorem. [Scoped supplement](kenyon-064/Irregular_Stripe_Geometry_Barrier/K064_stripe_island_obstruction.md). Original Lean package unchanged.

## K115

Primary-source scope audit: Fig. 1 square ordinary chordal SLE12 interpretation excluded by existing half-turn/time-reversal proof; correct four-corner force-point and bulk Euclidean ordered-tour limits remain open. Recent height GFF results do not supply ordered-path tightness/slit boundary data. No new principal proof. [Scoped supplement](kenyon-115/Primary_Source_SLE_Audit/K115_primary_scope_and_gap.md). Original Lean package unchanged.
