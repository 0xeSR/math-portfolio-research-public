# Exact complete annealed Rényi entropy root spectrum for globally Haar-scrambled efficient instruments

Written December 24, 2026. Extends the independently audited and staged von Neumann theorem /agent_notes/quantum_dec24_global_haar_exact_efficient_instrument_entropy_exponent_330.md. Fixed finite physical D≥2, global independent Haar U(D) each step, the same finite efficient instrument {K_y:C^D→C^D, Σ_y K_y†K_y=I} with complete retained outcome/gate record, actual Born trajectories. Fixed initial normalized mixed state rank≥2. A classically randomized iid instrument independent of current Haar and history is allowed if the realized identity is retained; average all coefficients over its external randomness. This is not a native spatial circuit or a growing-D positive-rate memory theorem. Natural logarithms.

For 0<α<∞, α≠1, define the usual Rényi entropy S_α(ρ)=(1−α)^−1 ln Trρ^α, with von Neumann S_1, min entropy S_∞=−ln λ_max, Hartley S_0=ln rank. Define E_y=K_y†K_y. Draw orthonormal Haar columns u,w on C^D and for each nonzero E set
X_E=u†E u, W_E=w†E w−|u†E w|²/(u†E u).
A nonzero effect has X_E>0 almost surely. W_E≥0 by PSD Cauchy–Schwarz, and for rank-one E it is identically zero. Set γ_1 as in the prior theorem.

Then the exact temporal root spectrum is

lim_(t→∞) (E_actual S_α(ρ_t))^(1/t) = γ_α,

where

γ_α = Σ_{y:E_y≠0} E_{u,w} [X_{E_y}^{1−α} W_{E_y}^α]     (0<α<1),
γ_α = γ_1 = Σ_y E W_{E_y}                               (1≤α≤∞),
γ_0 = Σ_{y:rank E_y≥2} Tr E_y /D.

For a pure initial state entropy remains zero for every order; root zero then regardless of γ. The endpoints γ_α=0/1 have the obvious exactly pure/no-information interpretation for α>0 from the audited von Neumann theorem. Hartley γ_0 may equal 1 even when all positive-order roots are <1, as long as there are no rank-one effects. The root spectrum is continuous as α↑1 (then flat through infinity) and α↓0 with the rank-one convention in the formula. For 0<α<1, mean entropy is bounded on both sides by strictly positive constant multiples of γ_α^t for each fixed D and fixed mixed initial state. For α>1 we assert the root limit, not a constant-factor bound. Constants may depend on D, α and initial state; no general joint limit t,D→∞.

## 1. Rank-two spherical family and exact effect multiplier

For 0<α<1 let s=2(1−α)∈(0,2). For a positive rank-two matrix A with nonzero eigenvalues a,b write x=.5 ln(a/b) and set
g_α(A)=sqrt(ab) · sinh(sx)/(s sinh x),
where the factor is extended continuously to 1 at x=0. Give rank-one/zero matrices value zero, the continuous extension for 0<s<2. This is positive, symmetric, continuous, homogeneous of degree one. At α=1 use the previous potential g_1=√ab·x/sinh x. For a≥b>0 and r=b/a,
g_α(a,b)=a r^α (1−r^s)/(s(1−r)).
The last ratio extends positively continuously at r=0 (value 1/s) and r=1 (value1), so for constants m_α,M_α>0,
m_α a^(1−α)b^α ≤g_α(a,b)≤M_α a^(1−α)b^α.
In particular for normalized rank-two A with b≤1/2, the Rényi entropy S_α is comparable to g_α, since S_α(A)/b^α tends to 1/(1−α) as b↓0 and is continuous positive elsewhere. Homogeneity gives the comparison for entropy perspective Tr A S_α(A/Tr A).

We need coordinatewise monotonicity of g_α to dominate a pure-input limit. For a>b>0, differentiate its log with respect to ln a and ln b:
∂_(ln a) ln g_α=1/2+[s coth(sx)−coth x]/2,
∂_(ln b) ln g_α=1/2−[s coth(sx)−coth x]/2.
For fixed x>0, z coth(zx) increases with z>0 because coth t−t csch²t=(sinh t cosh t−t)/sinh²t≥0. Its limit at z=0 is 1/x. Therefore the bracket lies between 1/x−coth x≥−1 (from coth x=1+2/(e^(2x)−1)≤1+1/x) and 2 coth(2x)−coth x=tanh x≤1. Both derivatives are nonnegative. At a=b use continuity, and boundaries by continuity. This proves the required coordinatewise order, without asserting matrix operator monotonicity or concavity of this new function.

Let F=K U V for any fixed orthonormal 2-column input embedding V and E=K†K. Then B=F†F has right-unitary invariant law and B≤I; if rank E≥2 it is positive definite a.s. If rank E≤1 then g_α outputs zero. As in the previous g_1 proof, the determinant-normalized eigenvalues of F A F† give radial z with cosh z=cosh x cosh y+sinh x sinh y U_0, U_0 uniform in [-1,1], where x,y correspond to A,B. Put φ_s(x)=sinh(sx)/(s sinh x). When x,y>0,

E_{U_0} φ_s(z)
= [1/(2s sinh x sinh y)]∫_(|x−y|)^(x+y) sinh(sz) dz
= [cosh(s(x+y))−cosh(s(x−y))]/[2s² sinh x sinh y]
=φ_s(x)φ_s(y).

At x=0 or y=0 this is continuous. Multiplying determinant factors gives exact
E_U g_α(F A F†)=c_α(E) g_α(A),
c_α(E)=E g_α(B).
Singular A handled by continuity; rank-one effects give c_α=0.

Evaluate c_α by taking A_ε=diag(1,ε), ε↓0. Since A_ε^(1/2) B A_ε^(1/2)≤A_ε and g_α coordinatewise increasing, the ratio g_α(F A_ε F†)/g_α(A_ε) lies in [0,1]. For rank≥2 effect, B_11>0 and det B>0 almost surely. The output largest eigenvalue tends to B_11, with smaller eigenvalue ε det B divided by the larger. By the explicit r formula, the asymptotic factor 1/s cancels and the ratio tends to
B_11^(1−α) (det B/B_11)^α.
Dominated convergence yields c_α(E)=E X_E^(1−α) W_E^α. The rank-one and zero effect cases remain zero as noted. The rectangular single-effect result remains valid for arbitrary output dimension, but our repeated dynamics have fixed physical D.

For α↑1, c_α→E W_E by dominated convergence (X,W∈[0,1] and X>0 a.s. for nonzero E), giving the prior exact γ_1 effect formula. No projection outcomes have been forced: multiplying normalized pair g_α by each actual outcome probability yields its unnormalized value, so the sum of effects is exactly the Born-weighted one-step multiplier.

## 2. Fixed arbitrary-basis pair comparison for every mixed-state rank

Let A be a trace-one PSD matrix on a fixed D-dimensional reference basis, and let A_{ij} be the 2×2 principal compression for pair i<j. Put F_α(A)=Σ_{i<j}g_α(A_{ij}). This is not assumed spectral, and this proof needs no concavity of g_α. There exist positive constants c_{D,α},C_{D,α} such that for EVERY normalized A in that fixed basis

c_{D,α} F_α(A)≤ S_α(A)≤ C_{D,α} F_α(A).

Lower: for any pair projection P, purify A and perform the two-outcome reference projective measurement {P,I−P}. The opposite-side marginal is unchanged on average. Rényi S_α for 0<α<1 is concave: Trρ^α is concave and ln is increasing concave, with positive scaling 1/(1−α). Hence average entanglement entropy of the pure branches cannot exceed S_α(A). The single projected branch contributes Tr(PAP) S_α(PAP/Tr(PAP)), so S_α(A)≥c_α g_α(PAP) by rank-two comparison. Sum this inequality over binom(D,2) pairs and divide by their count. No physical reference measurement is actually performed; it is a mathematical inequality.

Upper: write ε=1−λ_max(A), D_{ij}=det A_{ij}≥0. If ε=0, A pure and every principal determinant zero, so both sides vanish. For 0<ε≤1/(2D), choose diagonal index i with A_ii≥1/D. If z is the principal eigenvector, positivity of the residual with total trace ε gives (1−ε)|z_i|²≥A_ii−ε≥1/(2D). Therefore
Σ_{j≠i}D_{ij}=(A−A²)_ii≥ε/(2D).
Each pair containing i has largest eigenvalue u≥1/(2D), and u≤1. By Section 1, g_α(A_{ij})≥m_α u^(1−2α) D_{ij}^α ≥c'_{D,α}D_{ij}^α. For zero determinant this is still valid. Since 0<α<1, Σ_j D_{ij}^α≥(Σ_j D_{ij})^α, so F_α(A)≥c''_{D,α} ε^α. On the other hand, the sum of α powers of the remaining D−1 eigenvalues is at most (D−1)^(1−α) ε^α by concavity. Thus S_α(A)≤(D−1)^(1−α) ε^α/(1−α), using (1−ε)^α≤1 and ln(1+z)≤z. This proves upper in the small-ε region. On ε≥1/(2D), compactness supplies a positive minimum for F_α: it is continuous and cannot vanish there because Σ_{i<j} det A_{ij}=(1−TrA²)/2≥ε/2, so some principal pair has positive determinant. Entropy is at most ln D. This completes the comparison. Constants apply for any orthonormal basis by unitary conjugation (not a changing-basis propagation).

## 3. Exact global entropy root for 0<α<1

Choose a fixed reference purification of ρ_0 with reference dimension≤D, pad to D, fix an eigenbasis of initial reference state, and retain these pair projections for all subsequent trajectories. A projected reference pair commutes with all future physical operations, leaving a possibly subnormalized pure vector of Schmidt rank≤2. Conditional on each past history, its physical Schmidt subspace is known before the fresh Haar. Apply Section 1 to each efficient effect and use homogeneity exactly as in the audited g_1 argument. For each fixed pair P,

E_actual[g_α(Pρ^R_(t+1)P)|past]=γ_α g_α(Pρ^R_tP).

More explicitly, the projected unnormalized reference posterior is P A_y P, where A_y is the full actual unnormalized posterior, and probability p_y of the full outcome cancels in p_y g_α(P A_y P/p_y)=g_α(P A_y P). If the rank-two projection has zero weight, both sides zero. No auxiliary postselection or change to the Born distribution.

Summing over pairs and iterating gives
E F_α(ρ^R_t)=γ_α^t F_α(ρ^R_0).
Since initial basis diagonalizes ρ^R_0 and at least two eigenvalues positive, F_α(ρ^R_0)>0. By Section 2, E S_α(ρ_t) lies between two strictly positive constant multiples of this expression, using equality of physical and reference branch spectra. This proves exact finite-D temporal root and the stronger constant-factor comparison. For iid random known instrument, condition on its identity then average the coefficient; independent time-dependent schedules similarly give products of their coefficients.

## 4. All orders α≥1 and Hartley endpoint

By Rényi order monotonicity, for 1≤α≤∞,
−ln λ_max(ρ_t)=S_∞(ρ_t)≤S_α(ρ_t)≤S_1(ρ_t).
The right side has the exact mean root γ_1 already proved. Let ε_t=1−λ_max(ρ_t), so S_∞≥ε_t. Also S_1(ρ)≤h(ε)+(ε ln(D−1))=:f_D(ε), where h is binary entropy in nats, f_D concave on ε∈[0,1−1/D]. Jensen gives E S_1≤f_D(E ε_t). For every fixed δ∈(0,1), f_D(x)≤C_{D,δ} x^(1−δ) on the allowed interval (f_D(x)~x ln(1/x) near zero). Since E S_1≥c(ρ_0,D) γ_1^t by the von Neumann theorem, it follows that
E S_α≥E ε_t≥c' γ_1^(t/(1−δ)).
If 0<γ_1<1, take temporal root liminf then δ↓0, giving ≥γ_1. Upper is ≤γ_1. If γ_1=0 all effects rank-one (almost surely in randomized case), entropy vanishes after step one. If γ_1=1 effects scalar, conditional entropy never changes. This includes min entropy α=∞. No assumption of Jensen for α>1 is needed.

For α=0, under a fresh Haar and an outcome with effect rank r≥1, the conditional state rank from any previous rank k equals min(k,r) almost surely. Indeed the Haar-rotated k-dimensional prior support is a generic subspace and its image under K has this rank (the complement is a proper algebraic incidence variety; one can equally use a Gaussian frame). Zero effects have probability zero. Thus for initial k≥2 the state stays rank≥2 exactly until the first rank-one effect, up to null events. For every previous state and fresh Haar, the marginal actual outcome probability averaged over Haar is Tr E_y/D. Therefore conditional survival probability of rank≥2 for each step, given survival so far, is the same scalar γ_0=Σ_{rank E_y≥2} Tr E_y/D. Consequently the probability of rank≥2 after t equals γ_0^t, and ln 2 times this probability ≤E ln rank≤ln D times this probability. This proves Hartley root, including survival certainty when no rank-one effect. For iid random instruments average this scalar.

## 5. Spectrum properties and closed projective example

For 0<α<1, Hölder jointly over effects and Haar frames gives
γ_α≤(Σ_y E X_{E_y})^(1−α)(Σ_y E W_{E_y})^α=γ_1^α≤1,
since the effects sum to identity. The function sinh(sx)/s is increasing in s≥0 for x≥0, by differentiation; therefore g_α(B)≥g_1(B) and decreases with α↑1 for each B of rank≥2. It is zero on rank-one B for all α>0. Thus γ_1≤γ_α and the spectrum is nonincreasing on [0,1], constant after 1. More precisely, for a non-scalar effect of rank≥2, its 2×2 compression B has unequal eigenvalues with positive Haar probability (choose two input eigenvectors with different eigenvalues, then a neighborhood, including in the case one effect eigenvalue is zero by choosing a nearby frame of rank2). This yields strict decline of c_α for that effect, and hence strict decline of γ_α on (0,1) if such an effect occurs with positive instrument probability. If every effect is scalar or rank-one, each term is constant across α>0 and spectrum is flat. Gamma zero and one cases for α>0 agree with g_1 via inequalities. As α↑1 dominated convergence gives γ_1. As α↓0, X_E^(1−α) W_E^α→X_E for rank≥2 E because W_E>0 almost surely, while rank-one effects contribute zero for every α>0. Hence the limit is Σ_{rank≥2} Tr E/D=γ_0. This is an exact order spectrum, not a statement of equality of finite-time mean Rényi entropies.

For a projective effect P of rank r with 2≤r≤D, X=||Pu||² has complex Haar beta law Beta(r,D−r) (deterministically 1 for r=D). Conditional on u, W is the squared overlap of uniform w in u^⊥ with the (r−1)-dimensional subspace range(P)∩(Pu)^⊥. Thus W has Beta(r−1,D−r) law, independent of u because its conditional distribution does not depend on u, again deterministically1 if r=D. Standard beta moments follow by Gaussian exponential sums, giving
c_α(P) = [Γ(r+1−α)Γ(D)/(Γ(r)Γ(D+1−α))]
           [Γ(r−1+α)Γ(D−1)/(Γ(r−1)Γ(D−1+α))].
Rank-one projection c_α=0; rank-D projection formula gives1. Sum over the nonzero projectors for an explicit closed form. At α=1, each rank-r≥2 term tends to (r−1)/(D−1) as before; at α↓0, r/D for rank≥2, zero for rank-one. For all α≥1 the common temporal root remains (D−m)/(D−1) where m is number of nonzero orthogonal projectors. These comparisons concern true mean Rényi entropy of normalized trajectories, not the annealed logarithm of an averaged purity.

## 6. Prior-art boundaries

Bulchandani–Sondhi–Chalker arXiv:2312.09216v2 primary Section II F.2 characterizes typical/forced-outcome long-time Rényi entropies from truncated-product Lyapunov spectra; Section IV explicitly excludes Born-rule weighted entropy averages. Their distinction between Rényi orders near purity is credited. Fidkowski–Haah–Hastings arXiv:2008.10611v3 treats actual Born purity dynamics and purification scaling. De Luca–Liu–Nahum–Zhou, Universality Classes for Purification in Nonunitary Quantum Processes, arXiv:2312.17744, primary Section II B Eq.22 and Appendix B Eqs.B13–B15, studies Born and independent-product universality scaling functions in the simultaneous t,q→∞ limit at fixed t/q; this is acknowledged and differs from fixed-D exact temporal roots. Gerbino–Kim–Giachetti–De Luca–Turkeshi arXiv:2603.10751, primary Eqs.11–12 and Sections II/III, studies Born and forced ensembles in large-time/large-dimension scaling for unitary/orthogonal symmetries, Gaussian and continuous weak monitoring. Neither is asserted to be wrong or superseded. The present exact spectrum addresses arbitrary finite efficient instruments under fresh global Haar and fixed finite dimension before t→∞, with complete actual Born weights and no replica continuation. Existing rank-two spherical harmonics, beta laws and entropy comparisons are credited mathematics. Focused priority search has not recovered this exact coefficient spectrum, but external priority remains unconfirmed. No local monitored-Haar threshold, native low-monitoring lifetime, or growing-dimensional universal scaling function follows.
