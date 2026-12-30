# Independent exact replay and extensive periodic extension of the V6 full-matching cycle reversal

Sai Suhas Rangineeni

## Priority and exact statement

**This is not a newly discovered finite witness.** Version 6, section “Deterministic measurement insertion can fail even on full perfect matchings” (sec:fullmask), already proves the ordinary Haar four-site four-layer example with open masks (6,1,1,6), closed masks (6,3,1,6). Reflection i -> 3-i sends these masks exactly to our independently rediscovered open (6,8,8,6), closed (6,12,8,6), preserves the two alternating matchings, and is the same mathematical example. The V6 lower bound is 0.00612 nats. The present proof is a reproducible alternative Schur-Weyl replay (with standard-library arbitrary-precision rational arithmetic and two-sided uniform polynomial tails); a new, straightforward tiling corollary follows at the end. No scientific impact or professor-outreach ranking should be raised on the basis of rediscovering this existing finite witness. External priority remains unclaimed.

The masks are measured-site bitsets, with site and layer indices zero-based, and bits equal to 2^i. The physical ring has L=4, d=2. The even layers 0,2 pair (0,1),(2,3); the odd layers 1,3 pair (1,2),(3,0). All pair gates are independent Haar U(4), not target-conditioned. Start at I/16 and retain actual Born outcomes. Let H_closed be the final expected reference entropy when the mask sequence is (6,12,8,6), and H_open the same expectation when the sequence is (6,8,8,6). Exactly site 2 at layer 1 changes from measured (closed) to unmeasured (open), since 12-8=4. The incident gates are connected in the forced-closed pattern by the other three unmeasured internal wires in the elementary diamond (the site1 wire from layer1 to layer2, then site1 from layer2 to layer3, then site2 from layer3 back to layer2). Therefore opening creates a cycle, not a bridge joining distinct components.

The exact comparison is H_closed - H_open > 0: **removing the measurement decreases the averaged residual entropy**. This is a fixed deterministic mask comparison, not a statement about homogeneous Bernoulli-p monotonicity or stationary phase ordering.

All calculations below use entropy in natural logarithms unless stated in bits.

## 1. Exact effective circuit and Born normalization

After layer 0, measurement mask 6 fixes sites 1,2 to pure computational states and leaves sites 0,3 maximally mixed independently, because the physical state before the first measurements is I/16 for every initial Haar draw. Pure computational labels absorb into later independent Haar gates by right invariance.

At layer 1, the gate on sites 1,2 acts on pure inputs and produces an independent Haar pure two-qubit vector Psi, represented as its normalized 2x2 coefficient matrix. The gate on sites 3,0 has maximally mixed input and preserves it. Both masks measure site 3, leaving site 0 as a maximally mixed logical qubit independent of the ancilla state. The closed mask also measures site 2, leaving the ancilla sites 1,2 as a product of pure conditional states. The open mask retains Psi. All outcomes in these statements are summed in their actual Born law; the resulting pure labels may be locally absorbed into independent next gates.

At layer 2, the gate on sites 2,3 (site 3 is a pure reset) followed by measuring site 3 gives a 2x2 block F of a Haar U(4), fixing a single one of its two possible outcomes. The gate U on sites 0,1 is independently Haar U(4). At layer 3, the gate on sites 1,2 followed by measuring both yields an independent Haar bra Phi^* on their two-qubit Hilbert space, fixing one of the four outcomes. The gate on sites 3,0 acts on the entire retained output and is therefore irrelevant to global entropy. It may be reordered beyond the disjoint measured gate on 1,2.

For the open mask the unnormalized ancilla coefficient matrix after the F branch is Psi F^T (appropriate row-column ordering). Contracting the remaining ancilla output with Phi^* gives the effective logical 2x2 matrix

K_{alpha,beta} = sum_{a,b=0}^1 M_{a,b} U_{(alpha,a),(beta,b)},

where M^T=Psi F^T Phi^dagger, up to harmless transposes of the names of independent Haar coefficient matrices. These transposes leave singular values unchanged. The random matrices Psi,F,Phi are mutually independent and independent of U; each is biunitarily invariant. Psi,Phi are reshaped normalized Haar pure vectors in complex dimension 4; F is a compression of Haar U(4) to a 2x2 subblock. This is a product of ordinary linear maps: embedding the logical input with normalized ancilla Psi, the contraction F, U, and normalized bra Phi^*. Hence ||K||_op<=1 for every realization, G=K^dagger K has eigenvalues in [0,1], and p=Tr G lies in [0,2].

The unnormalized logical input is pi_2, so branch trace is p/2. Fixing one outcome of layer-2 monitor and one outcome of layer-3 double monitor and multiplying by 2*4=8 exactly sums their gate-averaged contributions: each outcome has the same joint integrated law after independent Haar changes of basis. The use of fixed outcomes is not physical postselection; the branch trace supplies the actual Born weight and is not replaced by a constant. Define

F_entropy(G)=p ln p - Tr(G ln G),

with 0 ln0=0. The open expected entropy is exactly

H_open = 4 E F_entropy(G).

In the closed mask, condition on all actual earlier outcomes. The ancilla pair is a product pure state, so M has rank one. Its scalar norm can be separated by homogeneity F_entropy(c G)=c F_entropy(G). For completeness: fixing layer-2 and layer-3 outcomes as above, the squared norm of the unnormalized F-applied ancilla vector averages to 1/2 (Haar mean F^dagger F=I/2). Conditional on this vector, Haar Phi projection onto the two-dimensional partner subspace contributes expected factor 1/2. Thus E||M||_F^2=1/4. The normalized rank-one M can have its left and right singular vectors absorbed into Haar U on the ancillary input/output spaces; the distribution of its normalized K is the upper 2x2 block A of a Haar U(4). Therefore

H_closed = E F_entropy(A^dagger A).

This also follows by observing that normalized pure ancilla inputs in the closed conditional history are arbitrary but equivalent under Haar, and integrating the two following monitors one at a time.

## 2. Closed Jacobi evaluation (optional analytic crosscheck)

The unordered two squared singular values x,y of a 2x2 Haar U(4) subblock have complex Jacobi density 6(x-y)^2 on [0,1]^2. This standard truncated-Haar singular-value law can also be bypassed completely by the exact Schur moments of Section 4. In this law, E[x ln x+y ln y]=12 int_0^1 x ln x (x^2-x+1/3) dx=-5/12. The density of s=x+y is 2 min(s,2-s)^3 on [0,2]. Hence

H_closed = 2 int_0^1 s^4 ln s ds + 2 int_1^2 s(2-s)^3 ln s ds + 5/12
         = -53/30 + (16/5) ln 2
         = approximately 0.4514043111 nats.

This formula was independently checked. The main exact sign certificate below does not require the Jacobi density or any numerical approximation of ln2.

## 3. Exact Haar Schur moments of contracted K

Let lambda,mu be partitions of n of length at most two, nu partitions of n of length at most four. Write d_lambda=dim V_lambda(C^2), D_nu=dim V_nu(C^4), f_lambda=dim Specht module S_lambda of S_n, and g_{lambda mu nu} for the Kronecker multiplicities of S_lambda tensor S_mu. Schur-Weyl notation is fixed throughout. For any matrix T on the appropriate input space, the squared Hilbert-Schmidt norm of its induced Schur-functor matrix is s_lambda(T^dagger T), with polynomial extension to singular T.

The exact moment identity is

E_U s_lambda(K^dagger K)
 = sum_{mu,nu} (f_nu/f_lambda)^2 g_{lambda mu nu} (d_lambda^2/D_nu) s_mu(M^dagger M).

Proof. Write K=Tr_A[(I_L tensor M^T) U], where L,A are the two logical and ancillary qubit spaces. Tensor powers give the analogous trace over A^n. Group L^n and A^n separately into Schur-Weyl spaces V_lambda tensor S_lambda and V_mu tensor S_mu. Their diagonal simultaneous S_n action decomposes S_lambda tensor S_mu into the irreducibles S_nu with multiplicities g. Consequently V_nu(C^4), restricted to U(2) tensor U(2), decomposes into the direct sum of V_lambda tensor V_mu tensor C^{g_{lambda mu nu}}. Fix orthogonal isometric intertwiners T_a:S_nu -> S_lambda tensor S_mu for the different multiplicity labels. By Schur's lemma applied to the S_lambda action and taking the full trace,

Tr_{S_mu}(T_a T_b^dagger) = (f_nu/f_lambda) delta_{ab} I_{S_lambda}.

When taking the ancillary trace to form K^{tensor n}, offdiagonal ancillary mu blocks vanish, and the logical lambda block is scalar on S_lambda. The Specht trace just computed shows its Schur-functor factor S_lambda(K) is the sum, over mu,nu and multiplicity a, of

(f_nu/f_lambda) Tr_{V_mu}[(I tensor S_mu(M^T)) U_nu^{(lambda,mu,a),(lambda,mu,a)}],

where U_nu is the degree-n irreducible matrix representation of U(4). All distinct irreps are inequivalent; matrix-element Haar orthogonality gives covariance delta of irrep and both entries divided by D_nu. Thus cross terms between distinct mu or a vanish inside each nu as their matrix-index blocks are disjoint. For each term the expected squared Hilbert-Schmidt norm after the coefficient contraction is (d_lambda^2/D_nu) ||S_mu(M^T)||_F^2. Summing times the square Specht factor and g produces the identity. Transpose does not change the singular-value Schur polynomial.

## 4. Coefficient product moments and polynomial extraction

For reshaped normalized Haar pure Psi in C^2 tensor C^2,

E s_mu(Psi^dagger Psi) = d_mu^2 / [f_mu binom(n+3,3)].

Indeed the n-copy Haar pure state expectation is the normalized projector onto Sym^n(C^4). The simultaneous permutation trivial irrep occurs in S_lambda tensor S_mu iff lambda=mu, with multiplicity one, so the trace of the projector restricted to the logical mu-isotypic part is d_mu^2. The trace of (Psi Psi^dagger)^{tensor n} there is f_mu s_mu(Psi Psi^dagger), yielding the stated coefficient.

For a 2x2 Haar U(4) block F,

E s_mu(F^dagger F)=d_mu^2/D_mu^{(4)}.

The Schur functor of this compression is the corresponding rank-d_mu matrix block of the U(4) Schur representation, so Haar coefficient orthogonality gives its expected squared Hilbert-Schmidt norm as shown.

For independent biunitarily invariant square matrices A,B in dimension 2, irreducibility and averaging the intermediate orientation give

E s_mu((AB)^dagger AB) = E s_mu(A^dagger A) E s_mu(B^dagger B) / d_mu.

This follows immediately from S_mu(AB)=S_mu(A) S_mu(B) and the fact that E[S_mu(A)^dagger S_mu(A)] is its normalized trace times the identity by Schur's lemma. These facts remain valid under adjoints and transposes of the random matrices. Applying to M with its three independent factors yields exactly

E s_mu(M^dagger M)=d_mu^4 / [f_mu^2 binom(n+3,3)^2 D_mu^{(4)}].

For the closed normalized rank-one M, s_mu(M^dagger M) equals one for mu=(n) and zero otherwise, and g_{lambda,(n),nu}=delta_{lambda nu}. The preceding Haar contraction moment therefore reduces to d_lambda^2/D_lambda^{(4)} for the normalized closed Haar subblock.

The exact Schur moment of G in each case is computed by these finite sums. For n>=2,

E p^n = sum_{lambda length<=2} f_lambda E s_lambda(G),
E Tr G^n = E s_(n)(G) - E s_(n-1,1)(G).

At n=1 both equal E p, which is 1/4 in the unnormalized open model and 1 in the normalized closed model. At n=0 E p^0=1 and E Tr G^0=2 (constant polynomial evaluated on the two-dimensional space).

For deterministic exact computation of g, substitute two variables on each factor into the Schur character of nu:

s_nu(1,x,y,xy) = sum_{lambda,mu} g_{lambda mu nu} s_lambda(1,x)s_mu(1,y).

Writing lambda=(n-i,i), (1-x)s_lambda(1,x)=x^i-x^{n-i+1}. Thus coefficients in the lower quadrant i,j<=floor(n/2) of (1-x)(1-y)s_nu(1,x,y,xy) are exactly the needed g. The Weyl character determinant is the sum of 24 signed monomials with exponents l_i=nu_i+4-i; its denominator is xy(x-y)(1-x)^2(1-y)^2(1-xy), with variables in order 1,x,y,xy. After multiplying (1-x)(1-y), divide the numerator first by x-y (partial sums along total-degree diagonals), then shift by xy, then take cumulative sums along x, y, and the simultaneous diagonal to divide by (1-x)(1-y)(1-xy). This computes all g exactly using only integers. The supplied script also verifies for every n and each nu the restriction dimension identity sum g d_lambda d_mu=D_nu, and for each lambda,mu the Specht tensor dimension identity sum_nu g f_nu=f_lambda f_mu. It computes Weyl and Specht dimensions by the shifted Vandermonde formulas.

## 5. Exact entropy sign with uniform two-sided Chebyshev remainder

For x in [0,a] the Chebyshev expansion of x ln x in z=2x/a-1 has coefficients

c_0=(a/2)(ln(a/4)+1), c_1=(a/2)(ln(a/4)+3/2),
c_n=a(-1)^n/[n(n^2-1)] for n>=2.

They follow by multiplying the elementary log-cosine Fourier expansion by x; the resulting coefficients are absolutely summable, so the expansion extends uniformly to the endpoints by continuity from the open interval. The uniform truncation tail after degree N is bounded by a/[2N(N+1)] by telescoping. Apply a=2 to p in [0,2] and a=1 to the two eigenvalues of G in [0,1]. The exact constant and linear terms combine to p ln2. Hence

F_entropy(G) = p ln2 + sum_{n>=2} (-1)^n/[n(n^2-1)] *
 [2 T_n(p-1) - Tr T_n(2G-I)].

Each truncated expected sum is an exact rational combination of the moments computed above; Chebyshev polynomial coefficients are integral by the elementary recurrence. Its uniform remainder is at most 2/[N(N+1)] in nats for each unnormalized F_entropy. Multiplying by the open outcome factor 4 gives at most 8/[N(N+1)] for the open expectation. Closed has tail at most 2/[N(N+1)]. The known expected traces make both base ln2 terms identical, so they cancel exactly in the difference. The difference of rational truncated sums therefore gives a certified interval for H_closed-H_open of radius 10/[N(N+1)]. No transcendental approximations are needed for the entropy sign.

The companion standard-library Python source cycle_reversal_certificate.py implements these formulas using arbitrary precision integers and fractions, no floating-point decisions. It independently verifies the reflected V6 witness. The cutoff N=64 exact replay proves gap>1/200 nats and hence >1/140 bits by the elementary inequality ln2<7/10. The final independent standard-library exact replay at N=100 proves gap>67/10000 nats and hence >67/7000 bits. Diagnostic center 0.007706142272144535 nats, uniform tail 0.0009900990099009901, lower 0.006716043262243545, upper 0.008696241282045524. Exact rational interval SHA256 585ad800495b67ccd2398c108dfeb6c3b2fba598574464993c17baa6813d1a2e. No floating-point decisions were used.

## 6. Extensive periodic tiling corollary (new scoped extension)

For any L=4m with the same ordinary alternating full matchings on the periodic ring, group consecutive sites into cells j of size four with local indices 0,1,2,3. At each of the four layers repeat the preceding background masks within each cell, allowing the single target bit 2 of layer1 to be open or closed independently in each cell. The layer0 gates remain entirely in their cells, so after measuring local1,2 the physical states on all local0,3 are independent maximally mixed qubits and local1,2 are pure labelled qubits. In layer1, the pairing (local1,local2) stays within its cell, and every other pair crosses from local3 of cell j to local0 of cell j+1. The two inputs of each of these crossing gates are exactly pi tensor pi, so after always measuring local3 the retained local0 in every cell remains independent pi, and all local3 are pure recorded resets. Both the target mask choices preserve the required independent logical and ancilla states. No special crossing gate controls or favorable gate events are imposed.

Layer2 pairs (0,1),(2,3) within every cell and gives exactly the independent effective F,U maps of Section 1 in each cell. Layer3 measured pairs are (1,2) within cells, while the crossing (3_j,0_{j+1}) pairs have both their outputs retained. All latter gates are disjoint from the measured pairs and act, after reordering, by a global unitary on the entire retained physical subsystem, so cannot change its entropy. Before this final global unitary the conditional physical reduced density is a product of independent effective cell outputs: the earlier crossing mixed pairs left the exact product pi physical state and all later conditional instruments have acted within each cell until this final crossing layer. The initial purifying reference need not factorize after crossing; global entropy equals that of the physical reduced state, which is the input to the argument. Actual conditional Born outcome laws multiply across these independent cell operations.

Therefore expected global entropy is exactly the sum of the cell entropies, choosing H_open or H_closed by each cell's target bit. In particular if the target sublattice bits alone are independently measured with common Bernoulli(r) probability, while the other mask bits are kept at their specified deterministic periodic values, the fixed-depth entropy density in nats per physical site for every L=4m is

h_4^{periodic}(r) = [(1-r)H_open+r H_closed]/4.

It is strictly increasing affine in r, with a nonvanishing slope independent of L. This is an extensive fixed-depth periodic-sublattice rate reversal under full ordinary Haar and actual Born law, without any idle-site exceptions. It extends the already known finite V6 witness by elementary tiling; it is NOT spatially homogeneous Bernoulli-p monitoring, nor an infinite-time phase comparison.

For robustness, fix r1<r2 and separately perturb every background mask bit independently away from its deterministic probability by at most delta. Couple perturbed and deterministic masks by shared uniforms and the same target bit choices. The previously established fixed-mask single-site average entropy influence bound of ln2 per differing bit gives a per-site expectation difference at most 4 delta ln2 for each r (there are at most 4L background opportunities). Thus for delta < (r2-r1)(H_closed-H_open)/(32 ln2), the two-rate entropy density comparison remains strictly increasing, uniformly L. This allows all background rates strictly between zero and one while retaining a spatially and temporally inhomogeneous rate family. It makes no assertion about monotonicity when the same iid rate is imposed on all sites and layers.

## Verification and disclosure

Independent written-proof audits of the physical reduction and Schur/entropy certificate passed (including independent numerical replay with a distinct exact-Born outcome summation estimator, which is corroboration only). The elementary extensive tiling corollary was independently audited PASS by both reviewers. No complete Lean formalization is claimed. The exact proof relies on the established Schur-Weyl, Weyl character, and Haar orthogonality identities; novelty beyond the previously disclosed V6 example and the explicit extensive extension is unclaimed.

Disclosure: Developed with AI assistance.
