# Product decoupling bound on one full-Haar bridge entropy loss

Sai Suhas Rangineeni

## Exact scope

Use the independent-component, one-wire Haar Bell identity established in the companion bridge audit: a source and a sink have distinct gate components before opening one wire of dimension d >= 2. Conditional on their independent local fine Born records, the normalized interface-reference states are rho on R_A W and tau on R_B W', each W,W' of dimension d. All matrix logarithms and entropies in this note use natural logarithms. The continuous Bell outcome J is the Haar U(d) variable, with positive-operator-valued measure density M_U = d^2 |Phi_U><Phi_U| relative to normalized Haar, where Phi_U=(U tensor I)Phi_d and Phi_d is normalized. Its integral is the identity. The prior state rho tensor tau is independent. The cut comparison independently performs Haar random-basis rank-one interface measurements M_A,M_B. The exact conditional loss in joining is

D_loss = I(R_A R_B:J) - I(R_A:M_A) - I(R_B:M_B).

By the already audited marginal Bell POVM postprocessing, I(R_A:J)<=I(R_A:M_A) and I(R_B:J)<=I(R_B:M_B). The two references are independent before and nonselectively after J. The chain rule therefore gives

D_loss <= I(R_A:R_B|J).

This note bounds the right side by a product of two decoupling errors. It applies to each pair of independent conditional branch records, not merely to their unconditioned marginals.

## Theorem

Write sigma_A=rho_{R_A}, sigma_B=tau_{R_B}, z=sigma_A tensor sigma_B. Set

epsilon_A=||rho - sigma_A tensor rho_W||_1,
epsilon_B=||tau - sigma_B tensor tau_{W'}||_1,
xi=epsilon_A epsilon_B.

If xi=0, the Bell-conditioned references are product and the claimed conditional mutual information vanishes. For 0<xi<=1/4, define

s=sqrt(xi), L_s=ln((d+s)/s), C=d^4/s,
delta=min{2,d^2 xi+2d^4 xi L_s}.

Then

I(R_A:R_B|J) <= delta ln(C/xi) + h(xi)/(1-xi) + 2 xi L_s ln(d^2/s),

where h(x)=-x ln x-(1-x)ln(1-x). In particular it is O_d(xi [1+ln(1/xi)]^2), with no dependence on the reference dimensions.

For any xi outside this range the elementary bound I(R_A:R_B|J)<=2 ln d follows by data processing: I(R_A:R_B|J)<=I(R_A:J R_B)<=I(R_A:W)<=2 ln d. Thus the upper bound may everywhere be capped at 2 ln d. The same theorem bounds negative merger entropy effects after averaging over the actual independent local Born records. It is not a bound on those record-conditioned decoupling errors themselves.

## Proof

### 1. Exact unnormalized expansion

Let A_U be the unnormalized density on R_A R_B obtained by applying the Bell POVM density M_U to the two interfaces and tracing them out. It is positive and satisfies A_U<=d^2 z because M_U<=d^2 I. Let p_U=Tr A_U. Then p_U=d Tr(rho_W^T U' tau_{W'} U'^*) for a unitary U' equal to U up to harmless Haar transpose/conjugation convention. Normalize Haar throughout, so int p_U dU=1. In particular 0<=p_U<=d.

Let Delta_A=rho-sigma_A tensor rho_W and Delta_B=tau-sigma_B tensor tau_{W'}. Both of their marginals vanish. Distributing the tensor product before applying the Bell measurement gives exactly

A_U=p_U z + a_U tensor sigma_B + sigma_A tensor b_U + c_U,

where a_U is the Bell contraction of Delta_A tensor tau_{W'}, b_U the contraction of rho_W tensor Delta_B, and c_U the contraction of Delta_A tensor Delta_B. The trace of a_U,b_U is zero, and both partial traces of c_U are zero. The contraction is a completely positive map with trace bound at most d^2 for positive input, since its effect is bounded by d^2 I. For Hermitian input the Jordan decomposition gives trace-norm bound d^2 times the input trace norm. Consequently

||a_U||_1<=d^2 epsilon_A, ||b_U||_1<=d^2 epsilon_B, ||c_U||_1<=d^2 xi.

Also ||a_U||_1<=2p_U, ||b_U||_1<=2p_U, by comparing the actual positive reference marginals of trace p_U to p_U sigma_A and p_U sigma_B.

For p_U>0 define Omega_U = (Tr_{R_B} A_U) tensor (Tr_{R_A} A_U) / p_U, i.e. p_U times the product of the two normalized conditional reference marginals. Its trace is p_U, and its marginals agree with A_U. Direct expansion gives

A_U - Omega_U = c_U - a_U tensor b_U / p_U,

and hence

||A_U-Omega_U||_1 <= d^2 xi + d^4 xi/p_U.

At p_U=0 both unnormalized states are zero. If xi=0 the expansion is exactly product at every nonzero outcome and the theorem's zero case follows.

### 2. Haar likelihood small-tail estimate

For any s>0, convexity of x -> 1/(x+s) and spectral decompositions of both interface marginals give

int 1/(p_U+s) dU <= int 1/(d |<u|U|v>|^2+s) dU

for arbitrary fixed unit vectors u,v, because p_U is a convex mixture of these pure-pair likelihoods and their separate Haar integrals coincide. The squared overlap in the pure-pair case has Beta(1,d-1) law (normalized complex Gaussian construction of a Haar vector). The density of the scaled variable y=d |<u|U|v>|^2 is (d-1)/d times (1-y/d)^(d-2) on [0,d], at most one. Therefore the displayed integral is bounded by L_s=ln((d+s)/s).

It follows that Haar-measure{p_U<s} <= 2s L_s, and int_{p_U>=s} 1/p_U dU <= 2L_s. These are Haar measure estimates, not Born-probability estimates. The subsequent factors p_U implement the actual Born law.

### 3. Markovize only above likelihood cutoff

Define Omega'_U=Omega_U for p_U>=s and Omega'_U=A_U for p_U<s. This is again a normalized cq density relative to Haar (its total trace is one), with exactly the same classical densities and reference marginals as A_U on each outcome. It is measurable, including at zero likelihood. Its integrated trace distance from A is at most delta, by the previous norm estimate on p_U>=s, Haar integral bound, and the fact that both total states have trace one.

Both cq operator densities are bounded by C z pointwise. For A this was proved above. For high-likelihood Omega', the two partial traces of A_U are bounded by d^2 sigma_A and d^2 sigma_B, respectively, so Omega_U <= d^4 z/p_U <= C z. Low-likelihood Omega' is A. Here d>=2 and s<=1/2 imply C>=d^2. All operators are supported on supp(sigma_A) tensor supp(sigma_B); restrict to this fixed finite-dimensional support so z is positive definite.

The reference cq density is the constant z on Haar space, normalized. Relative entropy to it is defined as

D(A||z)=int Tr A_U (ln A_U - ln z) dU,

with the usual zero-eigenvalue convention. The same for Omega'. These integrals are finite by domination and fixed finite reference dimensions. For each U, the cross terms Tr A_U ln z and Tr Omega'_U ln z agree due to equal reference marginals. For p_U>=s, taking logarithms of normalized products and using equal traces gives

Tr A_U ln A_U - Tr Omega_U ln Omega_U = p_U I(R_A:R_B)_{A_U/p_U};

the p_U ln p_U terms cancel. Thus

D(A||z)-D(Omega'||z)=int_{p_U>=s} p_U I(R_A:R_B)_{A_U/p_U} dU.

No differential entropy of U is used.

### 4. Dimension-independent relative entropy continuity under common domination

For any such normalized cq densities X,Y bounded by C z, let eta in (0,1), X_eta=(1-eta)X+eta z, Y_eta similarly. Along the convex interpolation Z_eta between them one has eta z<=Z_eta<=C z. By operator monotonicity of ln on the restricted support,

ln eta I <= ln Z_eta - ln z <= ln C I.

Differentiating the integral trace functional D(Z_eta||z) along the interpolation gives the trace of the variation against ln Z_eta-ln z plus a trace term. The latter integrates to zero since the total trace is constant. The derivative formula for Tr X ln X follows by spectral functional calculus on positive definite matrices. Integration and differentiation are justified by a common positive lower bound eta lambda_min(z) and finite upper bound C||z|| on the restricted finite-dimensional support, for fixed z. The resulting difference is bounded by

|D(X_eta||z)-D(Y_eta||z)| <= (1-eta)||X-Y||_1 ln(C/eta),

where the cq trace norm is the integral of the density trace norms.

For each mixture, the exact relative entropy mixture identity is

D((1-eta)X+eta z||z)=(1-eta)D(X||z)-chi_X,

where chi_X=(1-eta)D(X||X_eta)+eta D(z||X_eta). This Holevo information satisfies 0<=chi_X<=h(eta): nonnegativity follows from relative entropy, and the upper bound follows directly from X_eta >=(1-eta)X and X_eta>=eta z with logarithm operator monotonicity (support approximation when necessary). The analogous identity holds for Y and continuous Haar densities. Therefore

|D(X||z)-D(Y||z)| <= ||X-Y||_1 ln(C/eta)+h(eta)/(1-eta).

Apply this to A and Omega', with eta=xi, to bound the high-likelihood contribution.

### 5. Low-likelihood contribution

For p_U>0, A_U/p_U <=(d^2/p_U) z. Quantum relative entropy is therefore at most ln(d^2/p_U) by operator monotonicity of ln. The chain decomposition of relative entropy to the product z shows I(R_A:R_B)_{A_U/p_U} <= D(A_U/p_U||z), because the two other terms are marginal relative entropies and nonnegative.

For 0<p_U<s<=1/2, x ln(d^2/x) is increasing as a function of x in [0,s]. Thus the integrated low-likelihood contribution is at most s ln(d^2/s) times Haar-measure{p_U<s}, bounded by 2 xi L_s ln(d^2/s). Adding the high-likelihood estimate proves the theorem. All constants above are explicit; the asymptotic order follows since s=sqrt(xi), C=d^4/s, and h(xi)=O(xi (1+ln(1/xi))).

## Limits and relevance

This bound is entirely independent of any minimum-output-entropy additivity conjecture. It strengthens the previous single-wire min-of-MI and separability bounds when both actual future-conditioned interface marginals decouple. It is not an assertion that both marginals in the Haar monitored circuit do decouple at the required rate: conditioning on each entire component history, including future measurements relative to its interface, can generate synergy invisible to chronological local marginals. The present theorem does not control cycle openings, simultaneously opened product-Haar bundles, homogeneous-p entropy monotonicity, or exponential passive lifetime.

Standard ingredients: Haar overlap law, relative entropy and its operator-log regularization, and cq mutual information. External priority for this particular product-tail estimate not yet reviewed. Written proof; no full Lean formalization. Independent written-proof audit PASS.

Disclosure: Developed with AI assistance.
