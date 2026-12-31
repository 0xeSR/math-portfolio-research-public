# K181 — entire nonsingular subcritical cube-root endpoint, and failure of simultaneous derivative asymptotics on every trajectory

Primary source Kenyon–Wilson, arXiv:math/0111199v4, §4.2 printed page 12 (https://arxiv.org/pdf/math/0111199v4#page=12). The question asks how much p,q,A,alpha may vary, specifically q,p at cube-root scale. The prior portfolio disproves a uniform guarantee by examples. Here we characterize all individual endpoint sequences in the nonsingular near-critical subcritical window with bounded detuning, and show that **none** can preserve the full all-fixed-derivative conclusion. This is stronger than an isolated counterexample. Other activity/detuning regimes, particularly B>=0 or unbounded alpha, are not asserted.

## Definitions and theorem

Use source/previous K181 normalization: m,n comparable; b in a fixed compact subset of (0,1); coprime p,q positive; beta=nb/[m(1-b)]=p/q+(alpha/pi)sqrt(epsilon/q), epsilon=2pi^2 nb/[m^2(1-b)^2], h=sqrt(q^3 epsilon). Let A=(c/(1-b))^n, B=q log A, eta=(-1)^(tau q+sigma p), and for each fixed integer ell>=0 write

    S_ell=h(qn)^(-ell)(c partial_c)^ell log|Z_{sigma,tau}|,
    I_ell=-sqrt(pi) sum_{k>=1} eta^k k^(ell-3/2) exp(B k-alpha^2 k).

Assume q is comparable to n^(1/3), B lies in a compact interval strictly below 0, and alpha remains bounded. Thus h is bounded above and below positively. Since q>1 eventually, choose unique integer 0<=s<q with p s=-1 mod q and put r=(1+p s)/q, so q r-p s=1. Define xi=s/q and zeta=(-1)^(tau s+sigma r). For each integer pair (k,a) put t=k+a xi and define

    E_ell(h,B,alpha,xi,eta,zeta)
      = -sqrt(pi) sum_{a != 0, k in Z, t>0}
            eta^k zeta^a t^(ell-3/2)
            exp(B t-(pi a/h-alpha t)^2/t).                         (1)

Then, uniformly over these compact assumptions for each fixed ell,

    S_ell-I_ell = E_ell(h,B,alpha,xi,eta,zeta)+o(1).               (2)

The series is absolutely convergent and continuous in the displayed parameters, extending to xi in [0,1]. Thus the exact error cluster set is the image of the parameter cluster set under (1); per-order validity iff E_ell vanishes at every cluster parameter. In addition, for each fixed limiting parameter tuple, at least one E_ell is nonzero. Consequently no endpoint sequence in this compact regime has S_ell-I_ell->0 simultaneously for every fixed ell. Indeed there exist finite L and delta>0 depending only on the compact bounds such that for all sufficiently large n, max_{0<=ell<=L}|S_ell-I_ell|>=delta.

## 1. Additive Gaussian approximation at the endpoint

The earlier uniformly subcritical negative-binomial argument used A bounded away from 1 and only relative approximation. Here A=exp(B/q) approaches 1 and many more Fourier orders contribute; we need additive error o(1).

Since A<1 and the exact product's scalar modulus is at most A, expand its logarithm and derivatives absolutely. Fourier summation over its original shifted m-grid gives, exactly apart from the exponentially negligible c-independent prefactor,

    S_ell = -h m q^(-ell) sum_{j>=1} (-1)^(tau j) A^j j^(ell-1)
                         sum_{v>=0} (-1)^(sigma v) P(X_{nj}=m v)+o(1),

where X_N is the sum of N independent geometric(b) variables on {0,1,...}. Its mean is N b/(1-b) and variance N b/(1-b)^2. The formula follows by expanding ((1-b)/(1-b exp(i theta)))^(nj) and then summing the shifted roots of unity: only integer multiples m v survive, with sign (-1)^(sigma v).

For fixed ell take J=ceil(K q log n) and truncate j>J. Since h=O(1), m=O(n), q^(-ell) sum_{j>J} A^j j^(ell-1)=O(n^(-c K) polylog(n)) for B<=-c<0 and each ell, and congruence probability sum <=1, this costs o(1) for K sufficiently large. Set N=nj and u=(mv-N b/(1-b))/sqrt(N b/(1-b)^2). Restrict |u|<=sqrt(H log n); geometric mgf Chernoff bounds outside give total probability O(n^(-c' H)) per j. Indeed centered log mgf has uniform quadratic bound on a fixed interval and the specified deviations are o(N); taking large H absorbs the polynomial prefactors and sum over j.

On the retained range exact negative-binomial mass and Stirling formula, uniformly in b, give

    P(X_N=mv) = exp(-u^2/2)/sqrt(2pi N b/(1-b)^2)
                    * [1+ O((1+|u|^3)/sqrt(N))].                  (3)

To justify the relative error, the mass is binom(N+mv-1,mv)(1-b)^N b^(mv). Stirling writes its exponent as N times a smooth strictly concave function of x=mv/N on a compact positive interval, with derivative zero at mean, second derivative producing -u^2/2, third bounded uniformly. The exponent remainder is O(|u|^3/sqrt(N)); the smooth prefactor relative error is O((1+|u|)/sqrt(N)). All these tend uniformly to zero for j>=1, so exponentiation yields (3). The retained values of v have spacing in u of m/sqrt(N b/(1-b)^2) >= c sqrt(n/J) -> infinity, so at most one is retained for large n. Restore all discarded Gaussian positions including v negative; their weight contributes o(1), using half the Gaussian exponential for the tail and bounding the remaining lattice Gaussian sum by C(1+sqrt(j/n)). For j<=J this is uniformly bounded; j>J is negligible with exp(Bj/q) even with this factor. This last Gaussian lattice bound is the elementary comparison between sum on an arithmetic progression and Gaussian integral plus maximum (the unimodal function split to either side of a maximum).

The error after insertion of (3), absolute-valued and including the j factors, is bounded by

    C q^(3/2-ell)/sqrt(n) sum_{j<=J} A^j j^(ell-2)
                          sum_{v retained}(1+|u|^3) exp(-u^2/2).   (4)

This uses the exact identity h m / sqrt(2pi N b/(1-b)^2)=sqrt(pi) q^(3/2) j^(-1/2). For ell=1, the sum of j^(-1) A^j is O(log(q+1)); for ell>=2 it is O_ell(q^(ell-1)). The bounded last v sum thus gives error O(q^(1/2)log(q+1)/sqrt n)=o(1). For ell=0 the prefactor q^(3/2)/sqrt(n)=O(1), and summable j^-2 controls the large fixed-j tail uniformly. For each fixed j, all standardized distances diverge: for q>j, coprimality gives |v-jp/q|>=1/q for every integer v, whereas |j(beta-p/q)|=O(j/sqrt(nq))=o(1/q). Thus |u|>=c sqrt(n/j)/q ->infinity. The retained Gaussian polynomial factor tends uniformly to zero for each fixed j, including when no retained value exists. Dominated summation proves (4)=o(1) also for ell=0. This step is why no first Edgeworth correction is needed under bounded detuning, despite the prefactor at the cube-root threshold.

We have proved the additive asymptotic

    S_ell = -sqrt(pi) sum_{j>0,v in Z} (-1)^(tau j+sigma v)
                 (j/q)^(ell-3/2) exp(B j/q-pi^2(v-j beta)^2/(j epsilon))
             + o(1).                                             (5)

All constants and vanishing estimates are uniform under the stated compact ranges, and no sign cancellation was required to bound the error.

## 2. Exact endpoint arithmetic lattice and continuity

The vectors (q,p),(s,r) are an integer unimodular basis, with determinant qr-ps=1. Thus (j,v)=k(q,p)+a(s,r) uniquely for integer k,a, and t=j/q=k+a xi. Direct algebra gives a=qv-pj and

    pi^2(v-j beta)^2/(j epsilon) = (pi a/h-alpha t)^2/t.

The parity is eta^k zeta^a. The a=0 terms of (5) are exactly I_ell by integrating the absolutely convergent polylog series (Gaussian Fourier integral); thus (2) follows from (5).

For continuity and absolute convergence, when 0<t<=1 and a!=0 the Gaussian factor is bounded by exp(-c a^2/t+C t), since (X-Y)^2>=X^2/2-Y^2. For each a at most two k fall in this interval. This controls every power of t and implies a continuous zero extension at t=0. For t in [R,R+1), integer R>=1, at most two k per a occur; for compact h,alpha the Gaussian factor is bounded by exp(-c (|a|-C(R+1))_+^2/(R+1)). Summing a costs O(R+1), and exp(Bt) supplies exponential tail uniformly. Therefore (1) converges uniformly after truncating R and a, by continuous term functions at t=0. Derivatives of any fixed order in B just insert t powers and satisfy the same estimates. More generally complex B in any compact subset Re B<0 has uniform convergence, so the function E_0 is analytic there, with E_ell=partial_B^ell E_0.

## 3. No all-order endpoint success

Fix h>0, alpha finite, xi in [0,1], eta,zeta in {±1}. We prove E_0 as a function of B is not identically zero on Re B<0. Regard the coefficients in (1) at each t>0 as a signed atomic measure, with constant -sqrt(pi) omitted. Weighting by exp(-t) gives a finite signed measure by the absolute convergence proof. If E_0 were identically zero then all its Laplace transform moments at negative integer B would vanish. Push the weighted finite measure to [0,1] by x=exp(-t); all polynomial moments including constant would be zero. Polynomial approximation to continuous functions and uniqueness of finite signed measures force that measure to be zero, so every coefficient after grouping equal t must vanish.

If xi is irrational, each (k,a) has distinct t; pick any a!=0 and suitable k giving t>0. Its coefficient is nonzero. Contradiction.

If xi=A0/C0 is rational in lowest terms, C0>=1 (including 0,1), examine atoms t=N for positive integers N. Then a=C0 j and k=N-A0 j with j!=0. With d=pi C0/h>0 and chi=zeta^C0 eta^(-A0), the coefficient after dividing out its nonzero factor eta^N N^(-3/2) is

    H_N = sum_{j!=0} chi^j exp(-(d j-alpha N)^2/N).

For chi=+1 this is strictly positive. For chi=-1, add j=0 then subtract its exp(-alpha^2 N) term. The ordinary shifted Gaussian Poisson identity gives

    G_N = sum_{j in Z} (-1)^j exp(-(d j-alpha N)^2/N)
        = (sqrt(pi N)/d) sum_{k in Z} exp(-pi^2 N(k+1/2)^2/d^2)
                exp(2pi i(k+1/2)alpha N/d),
    H_N = G_N-exp(-alpha^2 N).

Writing c=pi^2/(4d^2)>0, this yields

    G_N = (2sqrt(pi N)/d) exp(-cN)
               [cos(pi alpha N/d)+O(exp(-8cN))].

If alpha^2<c, the subtracted term dominates G_N by the exponential-rate difference, so H_N is nonzero for large N. If alpha^2>=c, take a diverging integer subsequence N with cos(pi alpha N/d)->1 (ordinary circle recurrence, including rational phase). Then G_N/exp(-alpha^2 N)->+infinity since sqrt(N) exp((alpha^2-c)N)->infinity. Again H_N!=0 for large subsequence N. Thus some integer t coefficient is nonzero for every rational xi and both signs. Contradiction to identically vanishing transform. This establishes the claim without any sign assumption.

At any fixed real B<0, if all E_ell=0, analyticity in connected half-plane would force E_0 identically zero. Therefore some finite ell has nonzero error at each parameter tuple. On the compact parameter domain from the theorem every point has a relative neighborhood with one fixed derivative error bounded away from zero, by continuity. A finite subcover gives L finite, delta>0 such that max_{0<=ell<=L}|E_ell|>=2delta. Applying the finitely many uniform o(1) estimates proves the uniform all-order failure asserted.

For the particular eta=zeta=+1, every nonzero alias has one sign, so E_0<0 at every parameter tuple; no derivatives are needed to witness endpoint failure in that sector. For other signs an isolated function E_ell may vanish at arithmetic cancellation parameters: the explicit series (1) characterizes exactly when.

## Scope

This is a complete endpoint cluster/error description for compact B<0, bounded alpha and q~n^(1/3), plus proof that no sequence in that window satisfies the source's simultaneous all-fixed-order approximation. It does not settle B>=0, detuning growing without bound, arbitrary q/A regimes, or near-singular approaches B->0. Relative to the earlier negative-binomial theorem assuming A<=Amax<1, this treats a different previously excluded regime A=exp(B/q)->1 and supplies additive errors plus an exact limit parameter on the unimodular arithmetic lattice. No claim of global priority or principal Lean verification. Keep broad K181 partial.
