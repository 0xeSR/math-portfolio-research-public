# A direct affine-chart proof of planar gradient invertibility

## Exact analytical hypotheses

Let `Phi` be a twice continuously differentiable classical normalized fundamental solution on the punctured plane of the uniformly elliptic, positively homogeneous operator in R177. Its scaling exponent satisfies alpha > -1. The existing source identities give, with G=grad Phi and H=D²Phi,

- G(cx)=c^(-alpha-1) G(x) for c>0;
- G(x)·x<0 and xᵀH(x)x>0 for each nonzero x;
- det H(x)<0, because the PDE and uniform ellipticity exclude a positive semidefinite Hessian having the strictly positive radial quadratic value. In two dimensions the Hessian is then indefinite.

The argument below proves the global gradient inverse without assuming a global covering map, degree statement or monotonicity of an angular parametrization.

## Unique ray in each target direction

Fix z≠0 and let Jz be its positive quarter turn. Every x with G(x)=z satisfies x·z<0 by the radial sign. Such an x has a unique representation x=c(-z+tJz) with c>0 and t real: c=-(x·z)/|z|² and t=(x·Jz)/(c|z|²).

Define f(t)=G(-z+tJz)·Jz. This scalar function is continuous and differentiable, since its argument always has inner product -|z|² with z and thus is never zero.

At a zero f(t)=0, set x=-z+tJz and j=Jz. Along the positive radial ray through x, homogeneity gives G(cx)·j=0 for every c>0. Differentiating at c=1 yields jᵀH(x)x=0. Symmetry gives xᵀH(x)j=0. The determinant identity in the basis (x,j) is
[
(x^	op Hx)(j^	op Hj)-(x^	op Hj)^2
 =det H,det[x,j]^2.
]
Here det[x,j]=x·z=-|z|², so its square is positive; det H<0 and xᵀHx>0. Therefore f'(t)=jᵀHj<0. Every zero is a strict downward crossing.

There is at least one zero. For sufficiently small h>0, continuity and the radial sign at j show that G(j-hz)·j<0. Since -z+h^{-1}j=h^{-1}(j-hz), positive homogeneity gives f(h^{-1})<0. Similarly radial sign at -j gives G(-j)·j>0, and for sufficiently small k>0 we have G(-j-kz)·j>0 and hence f(-k^{-1})>0.

There can be at most one zero. One elementary proof, directly formalized by a least-upper-bound argument, is that a continuous scalar function all of whose zeros strictly cross downward cannot transition from a negative value to a positive value. Indeed, for such a putative interval [a,b], consider g=-f and the supremum c of points where g>0; continuity gives g(c)=0, with positive values of g arbitrarily near c from the left. But f(c)=0 and strict downward crossing gives f>0 immediately to the left, contradiction. Two distinct zeros of f would have a negative value just right of the first and a positive value just left of the second, which is impossible. Thus f has exactly one zero t.

At that zero, G(x)=a z for some scalar a. The radial sign G(x)·x<0 and x·z=-|z|² imply a>0.

## Inverting the radial scale

The function c↦c^(-alpha-1) on positive c is a positive bijection because 1+alpha>0. There is exactly one c>0 such that a c^(-alpha-1)=1, and then G(cx)=z. Conversely any two preimages of z must yield the same t by uniqueness of the transverse zero; the positive radial factor is unique. The map G is therefore a bijection of the punctured plane to itself.

As det H is nonzero at every point, the ordinary local inverse-function theorem makes this global inverse locally C¹, hence a global C¹ inverse on the punctured plane. This last native real theorem is a remaining explicit interface, not a Lean proof in this checkpoint.

## Legendre consequence

For I=G^{-1}, define V(z)=Jz·I(Jz)-Phi(I(Jz)). Local inverse differentiation and the ordinary chain rule give D²V(z)=JᵀH(I(Jz))^{-1}J. The new formal matrix module proves the actual inverse identity from the chain product H B=I and the exact rotation. In two dimensions, JᵀH^{-1}J=H/det H for symmetric H. Since det H<0, the dual PDE for V follows from positive homogeneity of the operator. The preceding checked planar Legendre source derives the normalization and exponent beta=-alpha/(1+alpha), the required near/far bounds, and the affine representation of the normalized dual fundamental solution by ASS uniqueness. In particular (1+alpha)(1+beta)=1.

The new Lean development proves the affine-chart global bijection, scalar least-upper-bound and finite matrix arguments over a generic complete ordered field with explicit ordinary directional derivative data. Real planar viscosity-to-C² regularity, real scalar exp/log/Taylor realization, native local inverse differentiation/Legendre continuity and the named ASS foundational uniqueness theorem remain external inputs. No historical-priority claim is made.
