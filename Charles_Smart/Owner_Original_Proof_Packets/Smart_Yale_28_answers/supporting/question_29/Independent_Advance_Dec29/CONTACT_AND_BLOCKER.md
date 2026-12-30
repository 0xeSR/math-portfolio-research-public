# Smart Q29: necessary contact condition for nonunique tight extensions

Source: Sheffield and Smart, Vector-valued optimal Lipschitz extensions, arXiv:1006.1741, Question 5.1. The original question is whether Lipschitz boundary data on an arbitrary bounded open subset of Euclidean space with values in Euclidean space have a tight extension (and uniqueness question). No general unconditional existence proof or continuum counterexample has been obtained in this round.

The recovered tight_nearly.pdf proves existence of b-minimal extensions at any finite or decreasing sequence of thresholds, and (1+ε)-nearly tight extensions. It gives an explicit failure of uniform-limit closure of b-minimality via the symmetric annulus; therefore compactness alone is insufficient to infer dense-threshold minimality. The infinite comb counterexample is unbounded, with unbounded scalar data, and cannot be counted as the original bounded Euclidean domain case (indeed scalar AMLE existence is known). The recovered annular notes exclude equivariant solutions, continuous second-order collar profiles, certain slowly drifting profiles, and regular log-periodic profiles, but not arbitrary nonsymmetric Lipschitz maps. These scope caveats remain.

## New necessary contact lemma (conditional on existence; not a full resolution)
Let u,v be two tight Lipschitz extensions of the same bounded-domain boundary data, and suppose u≠v. Write
A=sup{L_u(x):L_v(x)<L_u(x)}, B=sup{L_v(x):L_u(x)<L_v(x)}.
Tightness of both maps implies A=B=:s. In fact s>0: if s=0 the slopes agree pointwise, and the shrink-average rigidity argument below then forces u=v everywhere (where the common slope is positive). On an open region where both slopes vanish the two maps are locally constant; continuity with adjacent positive-slope points or with the boundary implies equality throughout.

Put p=(u+v)/2 and q=(u−v)/2. For small fixed δ>0, define w=p/(1+δ|q|²). This is precisely the shrink-average construction in the recovered tight_tools.pdf. On the bounded image of (p,q), the derivative of the target map has norm ≤1 and has norm ≤1−c_η for every fixed η>0 where |q|≥η. For completeness, the derivative operator of F(p,q)=p/(1+δ|q|²) satisfies
D F D Fᵀ = (1+δ|q|²)^(-2) I + 4δ²|q|²(1+δ|q|²)^(-4) p pᵀ.
If |p|≤P and δ P²≤1/4, its largest eigenvalue is at most (1+a)^(-2)+a(1+a)^(-4) for a=δ|q|². This is ≤1, strictly <1 for a>0, and uniformly below one on each compact range a≥δ η². The parallelogram identity gives L_(p,q)≤max(L_u,L_v), and pointwise local bound L_w≤max(L_u,L_v), with strict uniform contraction where |q|≥η. Independently, the triangle inequality gives
L_w≤(L_u+L_v)/[2(1+δ|q|²)] + 2δ|q||p| L_q/(1+δ|q|²)^2.
At points with q→0 this differs from (L_u+L_v)/2 by o(1), uniformly since the maps have finite slopes.

At a point where L_u>L_v, the shrink-average strictly reduces the local slope: if q≠0 use the strict contraction; if q=0 its derivative is the projection to p and L_w≤(L_u+L_v)/2 there. Thus A(u,w)≥s. Any increase from u to w can occur only where L_v>L_u, and there L_w≤L_v≤s. Tightness of u therefore forces B(u,w)=s. Choose a sequence x_j with L_w(x_j)>L_u(x_j) and L_w(x_j)→s. Then L_v(x_j)→s. The uniform contraction for |q|≥η shows q(x_j)→0. The second displayed local bound then implies L_u(x_j)→s as well. In particular:
- L_v(x_j)>L_u(x_j);
- L_u(x_j),L_v(x_j)→s;
- |u(x_j)−v(x_j)|→0.
Interchanging u,v yields the reverse type of sequence. This is a necessary condition on every genuinely distinct pair of tight maps.

If u,v extend C¹ to a neighborhood of the closure, extract a subsequence x_j→x_* and unit directions e_j maximizing |Dw(x_j)e_j| with e_j→e. The vanishing q and bounded derivatives give Dw−(Du+Dv)/2→0 along the sequence. The operator norms of Du,Dv converge to s, and the norm of their sum applied to e_j converges to 2s. The Euclidean parallelogram identity implies
u(x_*)=v(x_*),
|Du(x_*)e|=|Dv(x_*)e|=s,
Du(x_*)e=Dv(x_*)e.
Thus a distinct smooth pair of tight maps must have a shared extremal derivative direction at a coincidence point, possibly on the boundary. This is not sufficient to establish uniqueness; the two-frequency annulus naturally permits such boundary contact.

No A4 manuscript or formal verification is claimed for the original existence question. This note supplies a small necessary-condition result only.
