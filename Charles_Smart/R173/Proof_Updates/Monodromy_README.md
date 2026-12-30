# R173 compact-extremum counterexample

Primary problem: Armstrong–Smart, *A finite difference approach to the infinity Laplace equation and tug-of-war games*, arXiv:0906.2871v4, Conjecture 7.2 and Definition 2.6, https://arxiv.org/pdf/0906.2871. The example disproves even the stronger compact-set interpretation on the planar open unit disk, not just point maxima. It is a sub/supersolution comparison counterexample, not a proof of nonuniqueness for two exact Dirichlet solutions with one-sign source.

- Spiral_Counterexample.tex: complete written derivation, exact scalar identity, flux change, monodromy positivity and IVT, mollification to smooth profiles, nonlinear perturbation and boundary/compact maximum tests.
- exact_monodromy.py / exact_monodromy.log: small exact rational interval certificate for k=5/2,m=3,c=4. No numerical ODE solver or phase grid used in assertions; only 100 rational spectral subintervals, 2×2 matrix exponentials, outward dyadic/Taylor enclosures. Run with Python 3 standard library only. Float conversion at output is display-only. All assertions passed twice, including parent independent replay.
- exact_monodromy_lipschitz.py: same proof with m=7/2,c=4,k=3 and λ bracket [2,21/10], 200 rational subintervals. Strict exact assertions pass. Since f is r^(k−2) times a smooth phase multiplier, its gradient away from zero is bounded by C r^(k−3); k=3 makes f Lipschitz on the disk. No primary script or TeX modifications made to incorporate this optional strengthening.
- arc.py, bracket.py, piecewise.py are exploratory floating-point diagnostics only, not proof artifacts and not necessary to deliver.

The source f must change sign: on the constant x1 plateau the exact normalized Laplacian coefficient is positive. Across a sufficiently narrow decreasing smoothed transition x1→x2, the term k x' x²/(1+x²) in that coefficient is negative and dominates the bounded undifferentiated terms at some x∈[-10,-1], yielding opposite sign. This is compatible with known one-sign comparison theorems and does not settle the separate one-sign uniqueness problem.

The principal real PDE/ODE/smoothing proof is written and the finite arithmetic certificate exact; no claim of end-to-end Lean formalization or external expert review. Novelty search found no direct prior spiral compact-set counterexample, but universal historical priority is unverified.
