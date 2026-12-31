# K221: finite-chart obstruction is sharply different from a continuous geometric mixture

## Exact source scope

I retrieved the original collective IPAM white paper (2024), https://www.ipam.ucla.edu/wp-content/uploads/2024/07/White-Paper-for-IPAM-Spring-GSI2024.pdf . The executive-summary outlook p.3 and §2.6 p.11 ask for an appropriate discrete geometry underlying arbitrary critical models. Section 1.2 p.4 specifically discusses t-, s-, isoradial and Tutte embeddings to reveal conformal structure; §1.3 p.4 includes incidences of geometric objects, dynamical incidence and integrability. The executive summary includes hyperbolic, Lorentzian and symplectic geometry as well. There is no definition or necessary criterion of appropriateness, nor a requirement of a single chart, finite-dimensional Euclidean realization, fixed separability rank, or reversible geometric encoding.

Consequently neither the current K221 no-common-chart theorem, nor its all finite-dimensional Euclidean extension, nor a no-finite-rank separator result refutes the literal existential outlook. The existing conditional-expectation incidence construction is a valid exact algebraic geometry on any spatial Markov law but cannot alone establish the sort of geometric integrability or conformal phenomena discussed in the report. This source remains partial. One should not replace the undefined predicate by a post hoc choice and claim a negative solution.

Below is a new scoped complementary theorem: the current Gaussian finite-mixture obstruction does *not* extend to a continuous positive family of linear geometries. In fact even their aspect ratios can be held fixed and finite.

## Theorem (continuous positive elliptic-chart decomposition)

Let q≥1, and H(θ) be a real symmetric q×q matrix, real-analytic and π-periodic on the circle, with H(θ) strictly positive definite for every θ. Let B(ξ)=|ξ|^{-2}H(arg ξ) for ξ∈R²\{0}. This is a covariance multiplier for a centered scale-invariant Gaussian vector distribution modulo constants. There exists a single r∈(0,1) and real-analytic π-periodic, pointwise positive definite matrix W(φ) such that

    B(ξ) = (1/π) ∫_0^π W(φ) / Q_{r,φ}(ξ) dφ,

where

    Q_{r,φ}(ξ) = |ξ|² (1+r²−2r cos(2(arg ξ−φ))) / (1−r²).

Every Q is a real positive definite quadratic form, with eigenvalues (1−r)/(1+r) and (1+r)/(1−r). In particular the aspect ratio is uniformly bounded (depending on H). The corresponding multiplier is that of a unit determinant linear deformation of the planar Gaussian free field. Hence this defines an exact continuous positive mixture of linear-chart GFF covariances; the Gaussian law itself can be realized by a direct integral of independently scattered Gaussian noises in the angle parameter.

At any prescribed r for which the Fourier deconvolution below is positive definite, the matrix-valued angular mixing measure is unique among finite matrix-valued measures at that fixed aspect ratio and is absolutely continuous. In particular at such an r no finite or countably atomic mixture of those fixed-aspect-ratio charts gives exactly B.

## Proof

Use periodic Fourier expansion H(θ)=Σ_(n∈Z) H_n e^(2inθ), H_n=(1/π)∫H(θ)e^(−2inθ)dθ. Real analyticity on the compact circle gives a complex strip in which H analytically extends, bounded on each narrower closed strip: finitely many local analytic neighborhoods cover a period and agree by analytic uniqueness. Contour translation on a rectangle and cancellation of its periodic vertical sides show ||H_n||≤Cρ^|n| for some fixed ρ<1. The coefficients are symmetric and conjugate paired. Let λ=min_θ smallest eigenvalue H(θ)>0 by compactness.

For any r∈(ρ,1), define W_r(φ)=Σ_n r^(−|n|) H_n e^(2inφ). This absolutely uniformly converges (and analytically extends to a possibly narrower strip), yielding real symmetric matrices. Taking r↑1, uniform convergence W_r→H follows by dominated convergence of the coefficient sums, choosing fixed r0>ρ and using C(ρ/r0)^|n|. Choose r close enough to 1 that sup||W_r−H||<λ/2; then W_r≥λI/2 pointwise.

The elementary Poisson kernel identity

    (1−r²)/(1+r²−2r cos(2t)) = Σ_(n∈Z) r^|n| e^(2int)

follows by summing two geometric series. It converges absolutely uniformly. Multiplying expansions and integrating over one period eliminates unequal conjugate frequencies, proving exactly that its convolution with W_r is H. This gives the formula including normalization 1/π. In coordinates along the direction φ and perpendicular to it, Q equals [(1−r)/(1+r)] ξ_parallel² + [(1+r)/(1−r)] ξ_perpendicular². Thus Q(ξ)=|L^{-T}ξ|² for an invertible real L with determinant +1, and pulling back the standard planar GFF by L produces Fourier multiplier |det L|^{-1}|L^{-T}ξ|^{-2}=1/Q(ξ). No degenerate ellipse or unbounded eccentricity is used at the chosen r.

For a real vector Schwartz test f with integral of each component zero, define a Gaussian variable by an isonormal Gaussian process over the real (Hermitian Fourier-symmetric) L² space with measure dφ/π d²ξ/(2π)², tested against the vector function Q_{r,φ}(ξ)^{-1/2} W_r(φ)^{1/2} fhat(ξ). This is L² because Q is uniformly comparable to |ξ|², W_r bounded, fhat=O(|ξ|) at zero and decays rapidly at infinity. Joint covariance by polarization is exactly the B multiplier. Gaussian finite-dimensional distributions therefore equal the field in question, and continuity of the covariance quadratic form on mean-zero Schwartz tests gives the usual Gaussian random-distribution realization (or restrict to test-wise Gaussian law, sufficient for all claimed covariances). Each φ component uses the corresponding elliptic GFF kernel with positive field covariance W_r(φ), and the continuum parameter is integrated with an independently scattered Gaussian measure, not a pointwise uncountable sum of random functions.

Uniqueness at fixed aspect ratio: if a finite matrix-valued angular measure μ on R/πZ has the same multiplier, its Fourier coefficients after convolution are multiplied by r^|n|, which is nonzero for all n. Thus μ has exactly the Fourier coefficients of W_r(φ)dφ/π. Trigonometric polynomials uniformly approximate continuous functions on the circle (e.g. Fejér means), so componentwise finite measures equal. W_r≥λI/2 is everywhere positive and continuous, hence cannot be supported on a countable set. This proves the atomic exclusion with a fixed aspect ratio. It does not assert that countably many varying aspect ratios cannot work.

## Consequence for K221 current model

In the existing Gaussian model the positive definite homogeneous quadratic precision P(ξ), explicitly given in the main manuscript, has inverse B; H(θ)=P(cosθ,sinθ)^{-1} is analytic, π-periodic, uniformly positive definite. The theorem applies directly to the full two-component field and all its scalar projections. The manuscript's existing rational pole proof excludes every finite positive sum of smoothly varying local scalar chart GFF covariances even allowing different charts. Our continuous representation uses one common finite ellipticity and a positive continuum of chart angles, producing exactly the whole-plane modulo-constant distribution. This pinpoints a genuine boundary of that finite-chart obstruction. It does not settle the original existence question about discrete models, and the continuum mixture should not be mislabeled a discrete geometric embedding. It is a nontrivial continuum representation of the *same* limiting field, not an abstract relabeling of the probability sample space.

For comparison with the original Dirichlet-chart formulation, the distinction is local: on any bounded open disk in physical coordinates, replace each whole-plane GFF by the zero-boundary GFF on its linear image, pulled back. On any compact subdisk the difference in Green kernels is smooth jointly, and also smooth in angle with uniform bounds (e.g. harmonic correction solves fixed-domain uniformly elliptic Dirichlet equation whose boundary data are smooth uniformly away from the compact subdisk). The positive continuous mixture therefore also matches the original tangent covariance up to a continuous correction locally. This local observation is not needed for the exact full-plane theorem.

## Attribution

The Fourier/Poisson-kernel deconvolution is classical harmonic analysis, and no claim is made to invent it. Targeted primary/source search for anisotropic planar GFF angular spectral density mixtures found general log-correlated-field background (e.g. Duplantier–Rhodes–Sheffield–Vargas, *Log-correlated Gaussian fields: an overview*, arXiv:1407.5605) but no exact comparable K221 application in the returned results. No exhaustive priority assertion. The genuine contribution here is the explicit positive uniformly elliptic continuum decomposition alongside the existing K221 finite impossibility, not a universal discrete geometry or end-to-end Lean verification.

[Independent written review](../../kenyon-219/Stable_Microcanonical_Height_Fields/K219_K220_K221_independent_review.md). No principal Lean replay.
