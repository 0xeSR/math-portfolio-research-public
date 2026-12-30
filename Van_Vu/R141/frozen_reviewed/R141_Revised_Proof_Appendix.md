# R141 — updated proof and verification appendix (private review copy)
**Author:** Sai Suhas Rangineeni  
**Checkpoint:** 2026-12-28, following the strict Lean 4.33.0 replay of R141UniformActualThreshold.uniform_actual_fixed_hull_cdf.  
**Status:** The generic complete-ordered-field theorem with explicit ordinary geometric, measure, and probability models has compiled strictly. A named real/Lebesgue/probability instance has not been compiled. This appendix does not assert external priority, peer review, or an independently verified named real-model theorem. The separate root kernel receipt should be attached to the final checkpoint.

## 1. The exact result

Let $K\subset\mathbb R^d$ be compact convex, with nonempty interior and volume one. Write
$$
 t=1/n,\quad K(t)=\{x:\text{some closed cap of }K\text{ containing }x\text{ has volume }\le t\},
 \qquad V=|K(t)|/t.
$$
Let $H_n=|\operatorname{conv}(X_1,\ldots,X_n)|$ for independent uniform points in $K$, with empty hull volume zero.

The intended application is a uniform central limit theorem in every fixed $d\ge2$ and a matching variance estimate. The exact newly verified generic theorem is the following: for every $d>0$ and $\varepsilon>0$, there are $N_d(\varepsilon)\ge32$ and $V_d(\varepsilon)\ge1$, depending only on dimension and tolerance, such that for every volume-one body and legitimate ordinary model data specified in Section 9, if $n\ge N_d(\varepsilon)$, $nt=1$, $|K(t)|=tV$, and $V\ge V_d(\varepsilon)$, then
$$
 \alpha_d^2 t^2V\le4\operatorname{Var}H_n,
 \qquad \operatorname{Var}H_n\le4B_d^2t^2V,
$$
and for every threshold $z$,
$$
 \left|\Pr\!\left((H_n-\mathbb EH_n)/\sqrt{\operatorname{Var}H_n}\le z\right)-\Phi(z)\right|
 \le\varepsilon.
$$
Here $\alpha_d>0$ and $B_d$ are explicit dimension-only functions. The theorem is pointwise in $z$ and therefore implies a uniform CDF bound in an ordinary real interpretation. Its exact Lean declaration is **R141UniformActualThreshold.uniform_actual_fixed_hull_cdf**. It is uniform in the body and model objects, not a claim that all ordered fields possess such model objects.

The checked finite theorem **R141ActualModelFixedCLT.fixed_clt_from_actual_model** uses $n\ge32,V\ge1$ and the condition $4E\le\alpha_d^2$, where
$$
 E=A_d^2/\sqrt n+C_d^2tV+2\cdot64^4t^2.
$$
It yields the variance bounds above and the following estimate for every one-Lipschitz test $h$, with $\sigma_n^2=\operatorname{Var}H_n$ and $Z$ standard normal:
$$
 |\mathbb E h((H_n-\mathbb EH_n)/\sigma_n)-\mathbb Eh(Z)|
 \le L_d V^{-1/[2(2\cdot4^d+1)]}+2\sqrt E/\alpha_d. \tag{1}
$$
The exact constants are the dimension-only definitions familyA, familyB, familyAlpha, familyVarUpper, familyRate, and familyRateCoeff. Here $A_d$ is familyA, $C_d$ familyB, $B_d$ familyVarUpper, and $L_d$ familyRateCoeff. Lean uses posRoot rather than named real powers and Bound for two-sided inequalities. No cap cover, L² or higher-moment numerical bound is supplied to these final theorems.

The uniform lower wet-part estimate of Bárány and Larman gives $V\gtrsim_d(\log n)^{d-1}$ for sufficiently large $n$, uniformly in the body, when $d\ge2$. That established result supplies precisely the lower-growth prerequisite $V\ge V_d(\varepsilon)$. Its actual formal proof has not been included; neither has the named real-model instantiation. Consequently the final machine-checked theorem retains the lower threshold and explicitly typed model hypotheses. Dimension one is excluded from the unconditional conclusion: interval endpoint gaps have a gamma, not Gaussian, missed-length limit. Missing volume $1-H_n$ is equivalent to hull volume by reflection; face-number CLTs are not claimed.

Put $p_d=2+4^{-d}$ and $c_d=1/2-1/p_d=1/[2(2\cdot4^d+1)]$. The written consequence $V\lesssim_d n^{1-1/d}$ from the uniform upper wet bound makes the extra term of (1) $O_d(V^{-c_d})$: because $V\le n$, $n^{-1/2}\le V^{-2c_d}$, $t^2\le V^{-2c_d}$, and $tV\lesssim_d n^{-1/d}\le O_d(V^{-2c_d})$ as $2c_d\le1/d$. This comparison is now also a strict checked generic declaration: R141ActualRateComparison.family_fixed_rate_same_power. The verified CDF theorem directly proves the uniform threshold as well. The explicit same-power coefficient is familyTotalRateCoeff.

## 2. Actual geometric net

For a bounded convex body $L$, not necessarily volume one, put
$$
 w_L(x)=|L\cap(2x-L)|,\qquad S_x=(L-x)\cap(x-L).
$$
A cap is $C(L,u,b)=\{x\in L:u\cdot x\le b\}$, including full-body caps. A separated family at scale $s>0$ consists of finitely many caps $D_i$ of volume at most $hs$ with disjoint measurable parts $P_i\subset D_i$ of volume at least $\ell s$, for fixed $\ell,h>0$. Write $N_D(x)=\sum_i1_{D_i}(x)$. The arbitrary ratios are essential to the induction.

For each $s<|L|$ construct an actual net of the input caps of volumes in $[s/2,s]$. The formal construction uses cap centroids and a determinant-maximal affine frame, replacing the original draft's informal John-ellipsoid choices. Centered convex-volume estimates and the frame give uniform containment and volume comparisons for the symmetric region at a cap centroid. Select greedily until the half-shape regions intersected with their original caps exhaust the packing. Each such part has positive mass bounded below by a fixed multiple of $s$, and their disjoint union lies in $L$, so the selection is finite. Intersecting half-shapes give the uniform symmetric-body comparison used in covering. The actual net supplies enlarged caps $D_i=C(L,u_i,b_i)$ with actual support minimizers, and finitely many symmetric test bodies per cap. Every original input cap contains one test body and is contained in its associated enlarged cap. Filter the coordinate grid to tests contained in the body; padding any shorter list with the body itself preserves the covering choice and lower mass.

Exact constants are
$$
 k_d=2^{-d},\quad r_d=2/k_d,\quad U_d=(3r_d+3)^d,\quad
 c_d^{\rm test}=12^{-d}k_d(2r_d^d)^{-1},\quad \ell_d^{\rm part}=k_d/(4r_d^d).
$$
The enlarged cap masses are at most $U_ds$, disjoint parts at least $\ell_d^{\rm part}s$, and padded test masses at least $c_d^{\rm test}s$. There are at most $97^d$ tests per selected cap, with exact padding to $97^d$.

Principal formal sources include R141CentroidOutline, R141CentroidSymmetricCore, R141AffineFrame, R141GreedyCapNet, R141CapPartVolume, R141CapTranslateGrid, R141CompleteCapNetGivenOutline, R141ActualCapFamilies, R141ActualCapMetadataV2.actual_scale_family_with_metadata, and R141PaddedCapFamilies. The actual parts used in subsequent weighted and moment theorems are these half-shape–original-cap intersections, not new hypothesized pieces.

## 3. Pointwise polar incidence, slice lift, and vertical width

**Polar incidence.** Translate an interior point to the origin and restrict to the caps containing it. The actual normalized nonzero supporting functional has minimum at least $-1$. The expanded cap and its associated star set have volumes $O(s)$ by literal convex interpolation and dilation. In the polar body $P=\{p:p\cdot y\ge-2,\ y\in L-x\}$ construct a neighborhood $E_i$ of each normalized cap direction. Affine-volume product estimates from determinant-maximal frames yield $|E_i|\gtrsim s^{-1}$ and $|P|\lesssim w_L(x)^{-1}$. Each $E_i$ lies in a polar cap of mass $\lesssim s^{-1}$. Its simultaneous membership with other $E_j$ implies containment of the corresponding caps in a common expanded cap; the disjoint parts thus give bounded multiplicity. Applying the uniform upper wet-volume inequality to the polar body yields
$$
 N_D(x)^d\le C(d,\ell,h)(s/w_L(x))^{d-1}. \tag{2}
$$
The exact constant polarMultiplicityConstant and actual filtered-family theorem R141PointwiseMultiplicity.actual_pointwise_polar_bound prove this, including preservation of part separation under translation. The upper wet-volume inequality is derived using centroid-centered containment and affine volume scaling. The polar volume agreement is restricted to sets in the bounded union of a centered body and its polar (LocalPolarVolumeAgreement), not to all sets.

**Symmetric slice lift.** At height $z$ strictly between the extrema of a cap, let $a>0$ be the cap-sectional area, $b=w_{L_z}(x)>0$, and $h_0$ a positive lower bound on its distances to both extreme heights. The central symmetric slice body $B$ is contained in the doubled slice cap; their convex union has area $O(a)$. Cone comparison contains the slice cap in $C(a/b)B$. Connecting two actual cap points at heights $\pm h_0$ through convex interpolation creates antipodal points in the ambient symmetric region at heights $\gtrsim h_0b/a$. A symmetric prism lower estimate, using horizontal Fubini, gives
$$
 w_L(x)\gtrsim h_0b^2/a. \tag{3}
$$
The actual points and volume comparison are constructed by R141ActualSectionGeometry.actual_cap_slice_lift and R141ActualSliceData.actual_slice_point_lift_ratio, not assumed.

**Width and area.** Let $W_i$ be the actual vertical width of $D_i$ and $L_x$ the vertical width of $S_x$. The doubled cap contains $S_x$ and cone comparison puts $D_i$ inside a dilation of $S_x$. Hence on its positive-symmetry support,
$$
 L_x\le2W_i,\qquad W_i\le C(d,h)(s/w_L(x))L_x. \tag{4}
$$
The width extrema are attained by ordinary bounded-body compactness; the symmetric inner box ensures positive $L_x$. To obtain a section area bound, choose the more distant cap extreme. Along the interval from the given section toward that extreme, of length at least $W_i/4$ before the midpoint, convexity gives translated copies scaled by at least $1/2$. Therefore ordinary horizontal Fubini gives
$$
 |D_i|\ge (W_i/4)2^{-(d-1)}|D_i\cap H_z|_{d-1}. \tag{5}
$$
These are the checked actual statements R141ActualWidthGeometry.actual_active_width_compare, R141ActualWeightedGeometry.actual_cap_extrema, and R141SectionAreaBound.cap_width_section_bound. A positive-volume cap has positive width by nullness of coordinate hyperplanes. A cap with zero normal and positive mass is the full body; its nonzero coordinate-normal representation is constructed using the body's true support maximum (nonzero_cap_representation).

## 4. Actual weighted induction

Let $q_d=4^d$. For arbitrary positive $\ell,h,s$, the induction proves
$$
 \int N_D(x)^2(s/w_L(x))^{1/q_d}\,dx
 \le C_d(\ell,h)ms. \tag{6}
$$
The integral is initially over a bounded cutoff of the positive-symmetry part. The exact theorem R141WeightedRecursive.recursive_actual_weighted_bound has conclusion GeneralSeparatedBound, quantified over all finite caps and all measurable disjoint parts satisfying the two volume ratios. Its WeightedModelTree hypothesis contains ordinary volume/measure data at every recursive section, not the inequality or an external lower-dimensional induction hypothesis.

**Base dimension one.** An interval $[a,b]$ has symmetry length $2\min(x-a,b-x)$. A cap of length at most $hs$ lies in one of its two endpoint intervals of length $hs$, even for the full interval. The disjoint parts give $m\le2h/\ell$. Integrating the endpoint power weights by a geometric decomposition gives (6), with coefficient
$$
 C_1(\ell,h)=16h^2\ell^{-1}(h^{-1})^{1/4}.
$$
The part count uses ordinary full measure restricted to the base body (or its finite bounding interval), and the weighted integral uses the cutoff measure. This separation is essential because the cutoff can omit a separated part. The corrected LineVolumeModel explicitly requires each part to be contained in BodySupport, tied to the actual body by OrdinaryBaseData; it does not assert full-volume agreement on arbitrary unbounded unions of intervals. R141ActualIntervalBase.actual_interval_separated_bound and R141IntervalRestrictedBase.interval_weighted_caps_restricted supply the exact base.

**Step.** In dimension $d\ge2$, split into actual finite width groups $\rho W_j<W_i\le W_j$, $W_j=W\rho^j$, $\rho=2^{-q_d}$. The sum of group counts is exactly $m$. Enlarge the nominal scale from $s$ to $Ts$ with
$$
 T=1+4h(2^{-(d-1)}2^{-q_d})^{-1}.
$$
The new mass ratios $\ell/T,h/T$ satisfy $h/T\le 2^{-(d-1)}\rho/4$. Inequality (5) then gives slice area $\le Ts/W_j$ in that width group. The original weight is bounded by the rescaled one pointwise, with constant $T$ accounted for. Denote the rescaled scale again by $s$.

Within one width group, tag sections by the nearer extreme and slice area. Put $\gamma=2^{-dq_d}$, and select the actual geometric bins
$$
 \gamma^{i+1}<h_0/W_j\le\gamma^i=\delta,\quad
 \gamma^{k+1}<aW_j/s\le\gamma^k=r,\quad a_*=rs/W_j.
$$
R141ActualSliceTags proves these inequalities from distances and areas. Sections having zero area or at extreme height, and points with zero slice symmetry, are excluded. At any positive ambient-symmetry point strictly inside a cap's inequality an actual small contained cube gives positive slice area/symmetry and strict vertical interior. Conversely (3) gives positive ambient symmetry for an active slice point. Thus on the positive-symmetry domain the exclusions change counts only on the union of cap-defining hyperplanes. R141CapBoundaryAgreement.cap_boundary_energy_agreement proves the precise pointwise agreement away from those hyperplanes and uses ordinary hyperplane-null integration. It does not assume the energy equality.

At fixed height $z$ let $n_z$ denote the number of selected sections in a class. Each original index can occur only in one of two end intervals of length $\delta W_j$, so
$$
 \int n_z\,dz\le2m_j\delta W_j. \tag{7}
$$
The selected finite list preserves all labels, including repeated sections. Build a fresh slice cap net for masses between $\gamma a_*$ and $a_*$. Assign each section to an enlarged slice-net cap and one of its symmetric tests. The test center is in every assigned section and has slice symmetry $\gtrsim a_*$. Equation (3) gives ambient symmetry $\gtrsim\delta W_j a_*$ there. Applying the actual polar incidence (2) bounds the load per slice test, hence per net cap (including the finite tests), by $C(\delta r)^{-(d-1)/d}$. For every point in the active class (3) implies
$$
 (s/w_L(x))^{2/q_d}\lesssim
 (\delta r)^{-2/q_d}(a_*/w_{L_z}(x))^{1/q_{d-1}}. \tag{8}
$$
The exponent identity is $2(2/q_d)=1/q_{d-1}$.

Expand integer loads into layers: a slice-net cap of load $k$ appears in precisely $k$ layers. Write $F_l$ for the sum of enlarged indicators in layer $l$, $m_l$ for its cap count, and $N_z$ for the class count. Then $N_z\le\sum_l F_l$ and $\sum_lm_l=n_z$. Cauchy–Schwarz and the lower-dimensional inequality for each separated slice-net subfamily imply
$$
 \int_{L_z} N_z^2(s/w_L)^{2/q_d}
 \lesssim(\delta r)^{-2/q_d-(d-1)/d}\,a_* n_z. \tag{9}
$$
This actual slice certificate is R141ActualSliceCertificate.actual_slice_net_certificate, with R141ClassNetIH.layer_energy_from_separated and R141ActualClassAssembly.actual_class_slice_from_family. Empty selected lists use a zero-count certificate, not fictitious centers. Integrating (9) uses the numeric bounds only; no measurable choice of slice nets is needed.

Equations (7) and (9) yield the class energy bound $O(m_js)(\delta r)^{1/d-2/q_d}$. The square roots of the coefficients have a summable geometric double series because $1/d-2/q_d>0$. Sum finite rectangles in weighted L² and use monotone convergence of the finite-label counts. Exact checked assembly is R141ActualWidthFamily.actual_width_family_certificate and the weighted-dyadic modules.

At an active point put $X=s/w_L(x)$. Equation (4) constrains active group widths to a range of ratio $O(X)$, so their number is $O(X^{1/q_d})$. By Cauchy–Schwarz,
$$
 N_D^2 X^{1/q_d}\lesssim\sum_jN_j^2X^{2/q_d}.
$$
This ratio bound is needed **only where at least one group is active**; the global version need not hold where the count is zero. R141WidthAbsorptionActive.width_group_root_absorption_active makes that split explicitly. Integrate and sum exact group masses (R141WidthGrouping.grouped_count_sum and grouped_mass_sum). R141ActualWeightedStep.actual_weighted_step assembles the geometry; R141GeneralWeightedStep.arbitrary_scale_separated_step handles the rescaling and arbitrary $\ell,h$; R141WeightedRecursive recursively discharges all slice inequalities with the explicit coefficient recursiveConstant. This establishes (6) without supplied analytic multiplicity or induction assumptions.

## 5. Uncut moments and actual multiscale budgets

Use increasing cutoffs $E_k=\{x\in L:w_L(x)\ge1/(k+1)\}$. This avoids the erroneous assumption that the unbounded singular weight belongs to a domain of integrable functions closed under all products. Geometric cap/part volumes remain full volume; weighted integration uses restricted finite measure. Every descendant section inherits the cutoff. If $S$ is a centered symmetric convex set in a cube of radius $2R$, each section $S_z$ has a translated half copy in its central section: take the midpoint of a point of $S_z$ with the negative of one fixed point in the same section. Consequently
$$
 |S_z|\le2^{d-1}|S_0|,\qquad |S|\le4R\,2^{d-1}|S_0|. \tag{10}
$$
The central section of $(L-x)\cap(x-L)$ is precisely the symmetric region of the actual horizontal slice through $x$. R141CutoffSliceBoundedness.cutoff_symmetry_propagates proves this exact bound from ordinary Fubini. On each inherited cutoff the ambient and descendant symmetry volumes stay bounded below. Thus all weighted functions and their required products are essentially bounded with respect to the restricted finite measure, including the endpoint weights in the interval base.

A doubled cap containing $x$ also contains its centered symmetry region, so on the support $X=s/w_L(x)\ge(2^dh)^{-1}>0$. Equation (2) then implies $N_D\le C X$. Therefore pointwise
$$
 N_D^2\le C'N_D^2X^{1/q_d},\qquad
 N_D^{2+1/q_d}\le C''N_D^2X^{1/q_d}.
$$
Integrate on each cutoff; ordinary monotone convergence transfers the **bounded count moments** to the whole positive-symmetry set. Body-boundary nullness and zero count outside the body remove this restriction. The exact module R141CutoffMoments.actual_separated_multiplicity_moments proves
$$
 \int N_D^2\le B_2(d,\ell,h)ms,\qquad
 \int N_D^{p_d}\le B_p(d,\ell,h)ms. \tag{11}
$$
The constants are secondMomentConstant and higherMomentConstant. For the actual cap net, use $\ell=\ell_d^{\rm part}$ and $h=U_d$; R141ActualFamilyMoments.actual_family_moments gives the actual familySecond and familyHigher.

For $t=1/n$, the actual dyadic level theorem chooses $J$ with $1/4<t2^J\le1/2$ (the checked statement allows weak lower inequality). At every scale $s_i=t2^i$, construct the actual net and its padded tests. The scale-zero enlarged caps cover $K(t)$, so $m_0\ge V/U_d$. Each original scale-$i$ cap contains a smaller cap of volume exactly $t/2$ by actual cut-volume continuity, hence a subset of $K(t)$. Cauchy–Schwarz and (11) give
$$
 m_i t/2\le\int_{K(t)}N_i\le |K(t)|^{1/2}(B_2m_i s_i)^{1/2},\qquad
 m_i\le4B_2V2^i.
$$
R141PaddedCapFamilies.actual_wet_scale_count_local proves this with actual local agreement and cap resizing. Use $H_d=4B_2+1>0$. The actual base family supplies the selected centroid, inner symmetric box, disjoint parts, and cap masses required for the variance event. The entire finite cap certificate, including $q=97^d$, covers, masses, both moments, and selected count, is constructed in R141ActualFlatBudgets.actual_flat_budget. The geometric numeric premises have been removed from the final normal theorem.

## 6. Poisson identities and normal approximation for actual hulls

The continuous hull functional is treated via finite marks and the literal finite-tuple volumes. In the finite mark model with arbitrary positive or zero real probability weights and commuting insertions, the bounded Poisson count series is differentiated directly; the forward-difference derivative, uniform quadratic Taylor remainder and integrability of the shared-component covariance derivative are proved. Integrating the actual derivative yields the covariance representation and
$$
 \int(\mathbb ED_xF)^2\,d\mu\le\operatorname{Var} F\le\int\mathbb E(D_xF)^2\,d\mu.
$$
Finite mark thinning and shared/private component identities follow by finite sum interchanges. They yield an elementary second-order normal-test estimate: for normalized $F$, fourth-norm envelopes $a(x)$, $b(x,z)\le a(x)$ for the first and second insertion differences give a universal combination of
$$
 \left[\int\left(\int a(x)b(x,z)\,d\mu(x)\right)^2d\mu(z)\right]^{1/2},
 \qquad \int a(x)^{p_d}\,d\mu(x).
$$
The scalar Gaussian Stein solution and its Taylor bounds are constructed by actual improper-integral identities; no normal approximation theorem is a supplied field. See R141PoissonCovarianceIntegral, R141PoissonFiniteMarked, R141PoissonFinitePoincare, R141PoissonFiniteExpectationVariance, R141PoissonCoupledPoincare, R141PoissonFiniteSecondOrderStein, R141GaussianIntegral, R141GaussianSteinSolution and R141FiniteMarkedGaussianNormal.

For each fixed finite cap net, refine a fine coordinate grid by the **complete cap/test membership signature** and choose a representative inside each nonempty refined atom. This preserves every relevant membership indicator exactly, including boundary decisions. The displacement is uniformly small. Corresponding convex combinations give uniformly close hulls for every count; coordinate-slice Fubini gives a literal volume error independent of count. The pushforward marks have atom masses, and finite tuple expectations converge by uniform approximation and the bounded count-series tail. Standardization is stable once the positive variance lower bound is established. This replaces the earlier manuscript's boundary-sensitive convergence of nearby cap evaluations. Main checked sources: R141HullVolumeContinuity, R141HullQuantization, R141CapSignatureQuantization, R141ExactSignatureBudgets, R141QuantizedMarkIntegral, R141PoissonFiniteLimitTransfer, R141StandardizedHullLimit, R141ContinuousHullNormal, and R141ActualSignatureMesh. The named continuous uniform mark measure remains an ordinary-model interface.

Literal finite-hull separating functionals show that any nonzero first or second insertion change lies in an empty cap containing the changed point and insertion points; the second-order case combines two separating affine functionals. For the chosen multiscale net the small cap lies in an actual enlarged cap. Above level zero its test body is empty; oversized caps contain top-scale empty caps. Exact independent Poisson or fixed-count Bernoulli empty-event probabilities give exponential weights in $2^i$. A fourth-moment union/gated bound gives envelopes $a,b$. Using (11) and the actual count bounds, the integrated multiscale estimates bound the first, second, $p_d$ and mixed-row moments with the required intensity powers. The formal proof uses a summable dyadic majorant for the exponential weights; it does not assume a tail bound or Gram operator norm. R141ActualFlatIntegrals.actual_flat_integrated_budgets and R141IntegratedPoissonCLT.actual_uniform_poisson_normal_test establish the literal count-tuple Poisson bridge with the cap inputs now constructed by the preceding sections. Its normal-test error is $L_dV^{-c_d}$.

## 7. Matching variance, fixed-size transfer, and uniform limit

The Poisson upper variance follows from the first insertion Poincaré inequality and integrated second moment. The lower variance uses an actual small affine simplex event in each selected scale-zero cap. At its centroid, the contained symmetric region supplies an affine frame with a quantitative determinant and uniform dimension-only volume conversion. Place $d$ disjoint vertex cells and an insertion cell in the cap's selected part, with heights ensuring a fixed fraction of the simplex lies below the existing hull. The event of exactly one point in each vertex cell and none elsewhere in the cap has a positive dimension-only probability. Every insertion point in the insertion cell adds at least a positive multiple of $t$. The insertion cells are disjoint across selected caps, so the first-chaos lower variance inequality gives $\operatorname{Var}F\gtrsim t^2m_0\gtrsim t^2V$. The determinant/simplex event is checked using the literal Laplace-recursion determinant perturbation. Sources include R141LocalVolumeVariance (corrected local agreement), R141CapVarianceCells, R141ReachableMarkBounds, R141BodyVolumeVariance, and variance signature quantization. The exact positive lower coefficient is capAlpha, with $\kappa=U_d^{-1}$.

For fixed size couple the independent sequence and an independent Poisson count $J$. For $r\ge n/2$, actual fixed-count empty-event estimates and gated moments imply
$$
 \mathbb E(F_{r+k}-F_r)^2\le kA_d^2 t^3V+k^2(C_dt^2V)^2.
$$
The cross term does not assume a product of unconditional increment expectations: bound both increments using the common earlier sample's empty events, condition on the two new marks and integrate. R141FixedHullGrowth proves the literal finite result; R141ContinuousFixedGrowth and R141FlatFixedGrowth transfer by the signature mesh and nested independent tuples. The sequence law supplies only the exact required hull-cylinder laws. Poisson count moments and lower-tail estimates give the squared coupled transfer error at most fixedErrorSq, which satisfies
$$
 \Delta^2\le t^2V(A_d^2/\sqrt n+C_d^2tV+2\cdot64^4t^2)=t^2VE.
$$
For $4E\le\alpha_d^2$ this preserves variance comparability and transfers standardized normal tests as in (1). Exact checked modules include R141UniformFixedRates.normalized_error_threshold, R141ActualIntegratedFixedCLT.fixed_clt_with_actual_budget, and R141ActualModelFixedCLT.fixed_clt_from_actual_model.

The centroid upper wet estimate proves $tV\le C_d't^{1/d}$ using actual whole-body centroid data (actual_wet_root_upper). Thus the normalized error $E$ tends to zero uniformly with $n$. Choose a dimension-and-tolerance-only threshold $N_d$ making $4E\le\alpha_d^2$ and $2\sqrt E/\alpha_d\le\eta/2$; choose independently $V_d\ge1$ making $L_d V^{-c_d}\le\eta/2$. These are the exact scalar thresholds family_uniform_thresholds.

A Lipschitz ramp sandwich for CDF indicators gives
$$
 |\Pr(Y\le z)-\Phi(z)|\le R/h+h
$$
when the discrepancy on every one-Lipschitz test is at most $R$, by the elementary density upper bound one derived from Gaussian improper integrals. Take $R=\varepsilon^2/4$, $h=\varepsilon/2$. R141KolmogorovBridge.actual_tuple_kolmogorov_bound and the final R141UniformActualThreshold.uniform_actual_fixed_hull_cdf prove the stated uniform CDF conclusion. The classical lower wet estimate supplies $V\ge V_d$ uniformly for all fixed $d\ge2$ and large $n$ in the intended real setting. The named specialization remains uncompiled.

## 8. Verification provenance and exact scope

The original owner PDF is preserved unchanged; the new sources constitute a fresh complete-ordered-field development with explicit ordinary models. Strict Lean 4.33 compilation reports the final theorem's dependencies only as propext, Classical.choice, Quot.sound. A subsequent independent adversarial audit detected and corrected an overbroad base-coordinate full-volume agreement (the old Q0 was finite but compared all bounded intervals, including arbitrarily large ones). The worker reran the corrected entire concatenated 12-module chain through the final CDF endpoint and cutoff propagation: strict exit zero, all 14 named axiom reports standard only. The separate corrected module-by-module root kernel replay remains separately documented. The old source remains preserved as superseded evidence, not a valid ordinary model. The root package should include fresh warning-as-error compilation and separate kernel-checker logs for the exact source and dependency closure, including R141UniformActualThreshold. Older broad-domain statements are not silently substituted or counted as extra results. A successful generic theorem is not a proof of every typed model hypothesis. No external referee has confirmed the claimed new high-dimensional result or historical priority.

## 9. Named ordinary real-model audit (uncompiled)

The models in the exact theorem are not numerical black boxes: the following are their legitimate ordinary mathematical realizations. Their named Lean instances have not been compiled. Preserve this distinction in any abstract or communication.

- **Field and body geometry.** Use ordinary real numbers with field/order and least-upper-bound property SupExists. Vectors are finite-coordinate real functions. A compact convex body is represented by all its supporting closed half-spaces (ordinary finite-dimensional separation); support attainment and determinant-maximal frames are proved generically. A named Real/typeclass adapter and the identity between the generic exponential series and ordinary real exp are required.
- **Affine and linear measure.** For AffineVolumeModel take valid sets to be bounded Borel sets, with finite Lebesgue volume. This scope guarantees all horizontal sections are Borel at every height, unlike arbitrary Lebesgue-completed measurable sets. The axioms are monotonicity, nonnegativity, difference/additivity, and translation, reflection and dilation scaling. LinearVolume is determinant change of variables. HorizontalVolume and HorizontalUpperVolume are ordinary Fubini lower/upper estimates. PositiveCubeVolume and hyperplane-null interfaces are the usual finite-dimensional Lebesgue facts. VolumeCentroid is normalized Lebesgue integration on a positive-volume cap; ordinary compact convexity gives its inner symmetric box. PolarBodyData uses the bounded centered body/polar and their ordinary volumes; LocalPolarVolumeAgreement is restricted to the bounded union of body and polar. Wet sets are measurable via continuous cap cuts and compact support directions. These named instances remain uncompiled.
- **Coordinate span and local volume.** SliceVolumeModel for radius $R$ uses the finite outer volume of the set clipped to $[-R,R]^d$ to ensure monotonicity even on arbitrary sets. On bounded convex sets, each coordinate line intersects in an interval with length equal to its span; integrate over the $(d-1)$-dimensional base box on the coordinate hyperplane. Convex sets are Lebesgue measurable even with arbitrary boundary choices, and the section lengths are Lebesgue measurable; ordinary Fubini yields equality. SliceAgreement is only required on the bounded valid convex sets. The enlarged hull box uses radius $R+d$. Named instances and measurable span facts remain uncompiled.
- **Cutoff recursion.** Use finite measure restricted to $E_k=\{w_L\ge1/(k+1)\}$, with a domain of essentially bounded measurable functions. The algebra closure under constants, addition, multiplication and scaling is legitimate. Every descendant measure is restricted to the inherited actual horizontal section of the cutoff. Equation (10), now checked generically, guarantees reciprocal symmetry weights and all powers remain essentially bounded even on descendants. Full affine cap and part volumes remain uncut. At each vertical decomposition, the height measure is restricted to a fixed bounding interval and the slice measure inherits the actual cutoff; ordinary Fubini supplies the FiberIntegral equality for the bounded class integrands. Near-end/area tags are unique geometric bins, hence measurable from actual distances and sectional volumes. Empty fibers have zero restricted measure. MonotoneVolume uses only eventual-constant nonnegative finite-label partial sums; CutoffVolume is integration of a bounded measurable moment times the cutoff indicator followed by monotone convergence. The BodyBoundaryAE and HyperplaneAE agreements are ordinary null-boundary facts. The corrected interval base takes Q0 as Lebesgue measure restricted to the actual line body [a,b] (empty if a>b), and P0 as the coordinate pushforward of the inherited cutoff. It compares part volumes only for sets contained in that body. The VerticalVolume interface requires only an upper interval-length bound, consistent with either restriction. The tree is mathematically consistent under these choices; the named construction of WeightedModelTree, OrdinaryStepData, OrdinaryBaseData, bin measurability and cutoff/Fubini adapters remains uncompiled.
- **Uniform marks and sequence.** Pmark integrates against normalized Lebesgue measure on the body subtype. Since volume is one, indicator masses equal geometric volumes. Use domains of essentially bounded measurable functions. Literal finite hull volume is continuous in each finite tuple jointly by the checked coordinate expansion inequality; its squares, growth squares, standardized Lipschitz tests and CDF indicators are bounded measurable. Product-measure Fubini supplies the required tupleAdmissible and iterated integrals. HullCylinderLaw is restricted to exact hull mean, square, growth and normal-test laws for the iid infinite sequence. It is not the false claim that arbitrary separately measurable functions have interchangeable iterated integrals. pClosure is the ordinary validity of the bounded rational-root power of a bounded measurable function. The independent finite count laws and convergence have already been derived; the named continuous mark and sequence probability construction remains uncompiled.
- **Gaussian scalar model.** TailIntegral is the improper integral on $[0,\infty)$ for functions properly Riemann integrable on every compact interval and absolutely integrable on the tail. This domain is closed under sums and scalar multiples; ordinary FTC holds for derivatives in this domain with antiderivative tending to zero. Every needed Gaussian kernel, polynomial-weighted Gaussian, shifted/reflected centered Lipschitz test times Gaussian, and piecewise constant CDF indicator times Gaussian belongs to this domain. TailPieces is ordinary finite segment integration and translated/reflected tail identities. HalfLineIntervals gives ordinary interval lengths. No Stein identity, anti-concentration or normal approximation is a field. The generic proof derives those statements, but the named improper integral adapters and Gaussian-validity proofs remain uncompiled.
- **Classical lower wet volume.** The only additional numerical geometric input for the unconditional real uniform limit is the established bound $|K(t)|\gtrsim_d t(\log(1/t))^{d-1}$. It is cited, not new, and its formal proof is not included. The exact generic final theorem leaves the resulting $V$ threshold explicit.

Thus no remaining supplied cap-count, cap covering, weighted induction, second/higher moment, variance, Stein bound, de-Poissonization, or CDF numerical inequality stands between the generic actual-model theorem and the intended conclusion. The remaining work is the named ordinary real/measure/field/probability/scalar implementation and formal use of the established lower wet theorem. It is inappropriate to advertise a fully end-to-end named real theorem until that work passes.

## 10. References and priority

The candidate's substantive novelty is higher-dimensional unrestricted-container volume normal approximation via the dimension-inductive weighted multiplicity bound, not the classical wet lower bound or standard Stein method. Compare:
- I. Bárány and D. G. Larman, *Convex bodies, economic cap coverings, random polytopes*, Mathematika 35 (1988), 274–291.
- I. Bárány, *Random points and lattice points in convex bodies*, Bull. Amer. Math. Soc., Theorem 6.3, https://www.renyi.hu/~barany/cikkek/113.pdf; *Random polytopes, convex bodies, and approximation*, LNM 1892 (2007), 77–118; lecture notes https://www.renyi.hu/~barany/cikkek/lect.pdf, Thm. 11.1, Cor. 11.4, §13 (classical lower wet-volume proof).
- I. Bárány and M. Reitzner, *On the variance of random polytopes*, Adv. Math. 225 (2010), 1986–2001; *Poisson polytopes*, Ann. Probab. 38 (2010), 1507–1531.
- V. Vu, *Central limit theorems for random polytopes in a smooth convex set*, Adv. Math. 207 (2006), 221–243.
- J. Pardon, *Central limit theorems for random polygons in an arbitrary convex set*, Ann. Probab. 39 (2011), 881–903; *Central limit theorems for uniform model random polygons*, J. Theoret. Probab. 25 (2012), 823–833.
- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge (2017), Ch. 20; G. Last, G. Peccati and M. Schulte, *Normal approximation on Poisson spaces: Mehler's formula, second order Poincaré inequalities and stabilization*, PTRF 165 (2016), 667–723.
- C. Thäle, *Uniform Berry–Esseen bounds for random polygons*, arXiv:2612.00369v1 (30 November 2026), https://arxiv.org/abs/2612.00369. The planar unrestricted case and sharper planar rates are prior. Current novelty requires a fresh external search and specialist assessment.

**AI assistance.** I relied heavily on AI to develop and revise this manuscript, explore proof strategies, check arguments, and prepare verification materials. I directed the research and take responsibility for the claims in this manuscript. Historical priority and external mathematical review remain unconfirmed.

