# K251 worst-case counterexample on a single full-support atomic law

New result reported by probabilistic researcher. This refutes a uniform/essential-sup conditional influence estimate (including infinite-left conditioning), not the expected conditional TV estimate for arbitrary laws.

Let x=log2, a=log3, b=log4, c=log5, d=arcosh(503/128). Let f(p,q,z) denote the observed hextree boundary length, with unordered endpoints p,q and third edge z. The exact squared-cosh formula is
 cosh² f(p,q,z)=(cosh z+cosh p cosh q)^2/[(cosh²p−1)(cosh²q−1)].
On the five-point core S0={x,a,b,c,d}, cosh lengths=(5/4,5/3,17/8,13/5,503/128). Four output values have exactly these preimages, over all 75 unordered endpoint/third triples:
 R=f(x,x,x), cosh² R=25;
 B=f(x,a,c)=f(x,b,d), cosh² B=78961/3600;
 T=f(a,b,c), cosh² T=543169/90000;
 E=f(a,a,x), cosh² E=21025/4096.
Extend S0 to a countable dense S by taking a new point in every rational interval while avoiding new triples producing R,B,T,E. Each stage has finitely many forbidden points: f with new t in one slot strictly monotone, both endpoints t strictly decreasing, endpoint+third t gives cosh f(t,q,t)=coth t*coth(q/2) decreasing, all three t gives cosh t/(cosh t−1) decreasing. Thus every forbidden equality excludes at most one t for each of finitely many patterns. Assign all atoms positive and p_a=p_b,p_c=p_d.

Take j=2n+1. The positive-probability observation cylinder Y_-1=R,Y_0=B,Y_1=...=Y_{j-1}=T forces X_-1=x (reset), then X_0=a or b (branch) and propagates alternating X through X_{j-1}. Given all observations k<j the two branch probabilities equal, from p_a=p_b and p_c=p_d; observations k<-1 involve only latent variables to the left of reset, so factor out conditional X_-1=x. Hence L(X_0|B_j)=(δ_a+δ_b)/2. Appending Y_j=E is possible with positive probability and forces X_{j-1}=a, hence (j−1 even) X_0=a even with all observations. Conditional TV distance is exactly 1/2 on that cylinder for arbitrarily large j. The event likelihood itself decays exponentially, so no counterexample to mean or typical exponential forgetting is claimed.

## Explicit weights, exact checks, and failure of the alternating resampling procedure

Take each of five core masses 1/10; enumerate added points s_m (m≥1) and give mass 2^{−m−1} (total 1/2). The probability of R,B,T^{2n},E is 10^−3·100^−(2n+2), so the essential-sup lower bound holds on positive-probability events. With the reset, conditioning on an arbitrary event in σ(Y_k:k<−1) factors out identically for both branch paths, which proves conditional equality for the full infinite-left σ field, not conditioning on an individual infinite sequence. The 75 core preimages were independently enumerated by exact Python fractions. K251Atomic.lean checks all five finite statements (count and the four preimage lists) axiom-free in Lean 4.37.0, trust zero, with independent leanchecker exit zero. The dense extension and probabilistic proof are written, not end-to-end Lean.

There is a second consequence refuting the unqualified claim in Kenyon's original §3.4 that alternating even/odd conditional resampling quickly decorrelates from its initial state. This result concerns the resampling algorithm, distinct from the final conjecture about distant observations.

For fixed m≥1 take the cylinder
 Y_-1=R, Y_0=B, Y_1=...=Y_m=T, Y_{m+1}=B, Y_{m+2}=R.
The resets force X_-1=X_{m+1}=x (also X_-2=X_{m+2}=x). Conditional on this data, X_0,...,X_m must be one of exactly two alternating a,b words. They have equal probability because all core weights equal, and observations outside this finite segment cannot distinguish them: after the two resets fix their endpoints, outside observations depend only on disjoint latent inputs. Thus even given all Y, the phase bit is fair. The cylinder probability is 2·10^{−(2m+9)} > 0, from six reset inputs, m+1 interior X, and m+2 observed third-side inputs.

For every corridor site at least one T-linked neighbor of opposite parity exists, including the endpoints because m≥1. Observed T has precisely unordered {a,b} endpoints; if one is fixed, the other is forced. Thus every even and odd parity update, conditional on the opposite parity and Y, fixes all corridor variables to their current values, regardless of what happens elsewhere. Starting from a random original hextree conditioned on all Y, resampling X_0^(t) therefore equals X_0 for every number t of alternating sweeps on this positive-probability cylinder. The two-coordinate joint law there assigns mass 1/2 to (a,a),(b,b); independent conditioned copies instead assign 1/4 to each of the four pairs, a TV gap of 1/2. Even averaging over Y the gap remains strictly positive (take m=1), so the proposed algorithm need not mix at all for an admissible full-support atomic law.

This is an exact counterexample to the adjacent resampling assertion and a separate uniform-in-data negative result for observation influence. Neither disproves exponential decay in the mean of distant-observation conditional influence, since the long-word event probabilities themselves are exponential. Expected conditional forgetting for arbitrary purely singular laws remains open. No blanket claim that the distinguished continuous density fails.

Primary source: Richard Kenyon, *Right-angled hexagon tilings of the hyperbolic plane*, arXiv:1503.05510v1, §3.4 (printed p.8), https://arxiv.org/pdf/1503.05510v1#page=8. The source allows any full-support law in its hextree construction; its alternating-resampling assertion precedes the final exponential-distance expectation. Independent written review confirmed the reset argument, monotone dense extension and exact arithmetic. AI disclosure: this proof and supporting certificates are AI-assisted; no specialist peer review or end-to-end analytic Lean claim.
