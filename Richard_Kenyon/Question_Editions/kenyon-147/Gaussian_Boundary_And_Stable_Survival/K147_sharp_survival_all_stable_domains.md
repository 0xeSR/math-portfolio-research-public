# K147: sharp killed survival for every critical tandem increment law in a stable or Gaussian domain of attraction

**Independently reviewed new written scoped theorem.** This handles one major statistic in all centered stable domains (index 1<alpha<2, as well as Gaussian alpha=2), including irregular per-split laws in those domains. It does not itself establish a non-Gaussian two-fixed-end excursion or classify noncritical weights. The exact combinatorial input is credited to Bousquet-Melou–Fusy–Raschel (BFR), arXiv:1905.04256, Theorem 3.4, equations (15)-(16), checked on their PDF. The new consequence is a direct sharp asymptotic in terms of the existing explicit K147 harmonic function and the one-dimensional stable LLT; no cone renewal/SRT hypothesis or pointwise regular variation of q_r is necessary.

## Statement

Let e=(1,-1) with probability p, and (-i,j), i+j=r, have probability q_r. Assume p+sum_r(r+1)q_r=1, p=sum_r r(r+1)q_r/2>0. Let Y be the vertical coordinate of a step:
    P(Y=-1)=p,
    P(Y=j)=d_j=sum_(r>=j) q_r, j>=0.
Then EY=0, support contains -1 and 0, hence span one. Suppose Y lies in the domain of attraction of a nondegenerate centered strictly alpha-stable law (1<alpha<=2), with norming b_N (regularly varying index 1/alpha) and density f_alpha. In alpha=2 this includes the full Gaussian normal domain, finite or infinite variance; the variance used in f_alpha is determined by b_N. Write tau exit time from the nonnegative quadrant and x=(a,b) fixed.

Define c_i=sum_(r>=i)(r-i+1)q_r, i>=1, f_i=sum_(r>=i)binom(r-i+1,2)q_r, u(z)=(p-sum_(i>=1)c_i z^i)^(-1)=1/[(1-z)F(z)], F(z)=sum_i f_i z^i. Let U=u/(1-z), V=U/(1-z) and let U_a,V_a denote coefficients. The previously verified exact harmonic function is h(a,b)=(b+1)(V_a+(b/2)U_a), including survival of the harmonicity coefficient algebra when variance infinite.

Then, for every fixed x,
    P_x(tau>N) ~ h(x) f_alpha(0)/(N b_N).
This is an exact asymptotic rather than an upper bound. The same holds for adjoint using h*(a,b)=h(b,a).

## Proof by BFR generating functions and Dwass/Lagrange inversion

Let W=W(t) be the formal solution
    W=t [p+sum_(j>=0) d_j W^(j+1)].
The bracket phi(W) is a probability generating function for offspring Y+1, mean one, nondegenerate. Because phi(0)=p>0, W has nonnegative coefficients and is the total progeny PGF of this critical branching process. Its formal algebra alone suffices.

Use BFR theorem 3.4 after substituting their time variable pt and face weights z_r=q_r/p (SE step originally weight1); their Q^(a,b)(1,1) becomes sum_(N>=0)P_x(tau>N)t^N. They work with arbitrary nonnegative face-weight variables treated formally. For our infinite specialization one may first truncate widths and use nonnegative monotone coefficient limit (or note fixed start/time survival forces each horizontal i bounded but vertical j unbounded; total mass finite). Equations (15)-(16) give

    Q_x(t) = G_x(W(t))/t,
    G_x(w) = (w/p) (sum_(i=0)^a A_i(w)) (sum_(j=0)^b w^j),
    A_i(w) = [z^i] (1-D(z,w))^(-1),
    D(z,w) = (1/p) sum_(i,k>=0) z^(i+1) w^(k+1) d_(i+k+1).

Here the STRICT inequality r>i+k in BFR equation (16) matters: it becomes d_(i+k+1), not d_(i+k). Check also via BFR equation (53), derived from half-plane kernel. Coefficients A_i(w), G_x(w) nonnegative; A_i is finite polynomial in the coefficient functions of D since D has z order1, with each such function continuous and differentiable from below at w=1 by the finite center moment. We now compute G'_x(1) exactly.

At w=1,
    D(z,1)=(1/p)sum_(i>=0)z^(i+1) sum_(k>=0)d_(i+k+1)
           =(1/p)sum_(i>=1)c_i z^i.
Hence A(z,1)=(1-D)^(-1)=p u(z). Differentiating below at1,
    D_w(z,1)=(z/p)sum_(i>=0)z^i sum_(k>=0)(k+1)d_(i+k+1)
            = z F(z)/p.
The last equality is the exact finite-center order swap sum_(k=0)^(r-i-1)(k+1)=binom(r-i+1,2). Then
    A_w(z,1)=A(z,1)^2 D_w(z,1)
            =p u(z)^2 z F(z)
            =p z u(z)/(1-z).
Summing i<=a gives sum A_i(1)=p U_a and sum A_i'(1)=p V_(a-1) (V_(-1)=0). Differentiate G_x:
    G'_x(1)=(b+1)(U_a+V_(a-1)+(b/2)U_a)
            =(b+1)(V_a+(b/2)U_a)=h(a,b),
using V_a-V_(a-1)=U_a. Thus if G_x(w)=sum_(m>=1) g_m w^m, g_m>=0 and sum m g_m=h(x)<∞ (also when step variance diverges; exact c_i, f_i finite).

Lagrange inversion for W=t phi(W) yields, for integer L>=1,m>=1,
    [t^L] W^m = (m/L) [w^(L-m)] phi(w)^L
              = (m/L) P(sum_(j=1)^L Y_j=-m),
with zero if m>L. Therefore the exact **positive formula for killed survival** is
    P_x(tau>N)=(1/(N+1)) sum_(m=1)^(N+1) m g_m P(Y_1+...+Y_(N+1)=-m).

Aperiodic lattice stable LLT gives b_L P(sum Y=-m)→f_alpha(0) for each fixed integer m, and uniform bound sup_m b_L P(sum Y=-m)≤C. These are the standard LLT for centered walks in the stable attraction domain and span one; the latter span is not the index g of the bivariate step lattice, since this is only the vertical marginal and endpoints summed. The summable dominating sequence C m g_m allows dominated convergence including any unbounded weights. Multiply by (N+1)b_(N+1), use b_(N+1)~b_N and sum m g_m=h(x), and obtain the theorem.

**For alpha=2 with b_N²~N ell(b_N)** from the reviewed infinite-variance extension, vertical limiting variance 2 and f_2(0)=1/(2 sqrt(pi)). The result agrees with the Brownian entrance measure total mass computed from e_t. For finite variance b_N=sqrt N, variance 2 gamma and f_2(0)=1/(2 sqrt(pi gamma)). For alpha in (1,2), no regular variation of individual q_r is necessary; only the stated marginal stable attraction criterion. No transformed vertical moments required.

## Novelty/scope

BFR supplies the exact generating function and combinatorial reduction; Lagrange inversion / stable LLT classical. Consequence is sharp fixed-start killed survival across full stable marginal attraction domains and critical Gaussian domains. Source KMSW 1511.04068 Remark 1 asks broader characterization; this is a sharpened statistic over that domain and does not alone establish two-dimensional conditioned stable path scaling or the remaining noncritical/oscillatory cases. Prior stable bipolar maps 2202.02289 uses infinite-volume heavy-tail laws and a one-dimensional conditioned positive process; do not assert novelty beyond precise theorem until specialist review. Existing supporting Lean not principal asymptotic proof.
