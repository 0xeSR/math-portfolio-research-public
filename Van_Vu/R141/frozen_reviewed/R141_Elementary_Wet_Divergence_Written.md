# R141 — elementary uniform wet-ratio divergence (written proof, not Lean-replayed)

**Scope:** This independent written route proves only the uniform divergence needed for the final generic CLT theorem, not the stronger sharp logarithmic power of Bárány–Larman. It is an alternative derivation of an already established classical fact, not a novelty claim. The named real model is still uncompiled. The source of the slicing idea is Bárány's lecture notes, Theorem 11.1, Section 13, https://www.renyi.hu/~barany/cikkek/lect.pdf; the following gives a simpler determinant-frame cap/symmetry comparison and dyadic integration sufficient for divergence.

## 1. Global cap–symmetry comparison without minimal-cap first variation

Let $L\subset\mathbb R^d$ be a compact convex body, $0$ an interior point, and $S=L\cap(-L)$. Let $P=L^\circ=\{a:a\cdot y\le1\ \forall y\in L\}$ be the usual polar. It is compact and has interior. Choose $d$ vectors $a_1,\ldots,a_d\in P$ maximizing the absolute determinant of their column matrix. Such a maximum exists and is positive. If $a=\sum_i c_i a_i\in P$, replacing the $i$th column by $a$ multiplies the determinant by $c_i$. Maximality therefore gives $|c_i|\le1$.

Use coordinates $z_i=a_i\cdot y$ and let $J>0$ be the absolute Jacobian of the inverse coordinate map. All $y\in L$ satisfy $z_i\le1$. Therefore the actual closed cap
$$
 D=L\cap\{y:\sum_i z_i\ge0\}
$$
contains $0$ and lies in the coordinate box $[-(d-1),1]^d$: each coordinate is at least minus the sum of the other $d-1$ coordinates, hence at least $-(d-1)$. Consequently $|D|\le d^dJ$.

On the other hand, whenever $|z_i|\le1/d$, every $a\in P$ satisfies $|a\cdot y|\le\sum_i |c_i||z_i|\le1$. By ordinary bipolar separation, both $y$ and $-y$ lie in $L$. Thus the coordinate cube $[-1/d,1/d]^d$ lies in $S$ and has volume $(2/d)^dJ$. It follows that
$$
 v_L(0)\le |D|\le C_d |S|,\qquad C_d=(d^2/2)^d,
$$
where $v_L(0)$ is the infimum of cap volumes containing zero.

Translate this argument to every interior point $x$: $v_L(x)\le C_d w_L(x)$ with $w_L(x)=|L\cap(2x-L)|$. This proof does not require the minimal-cap centroid condition, any near-boundary threshold, or a John ellipsoid. Boundary points have a zero-volume supporting cap; in any case the body boundary is Lebesgue null.

The generic Lean ingredients already include coordinate frames, actual affine volume, linear volume scaling, and support-body compactness. An alternative formal adaptation can use the symmetric union $P\cup(-P)$ and the existing frame_exists theorem, orient each extracted basis vector into $P$, and use its dimension-only coeffBound in place of the determinant-maximal bound one. Given the body's existing half-space representation, the small dual-cube containment can be proved directly by normalizing the input half-space inequalities, avoiding a named bipolar theorem. This adaptation has not been executed.

## 2. Linear lower bound on small symmetry volume in every slice

For a positive-volume compact convex $Q\subset\mathbb R^m$ and $0<\delta\le |Q|$, choose a cap of volume exactly $\delta/2^m$, using continuous cap cuts in any nonzero direction. Every point of this cap satisfies
$$
 w_Q(x)\le2^m\,|\text{cap}|=\delta
$$
because its centered symmetry region is contained in the doubled cap and the dilation volume bound is $2^m$. Therefore
$$
 |Q\cap\{w_Q\le\delta\}|\ge \delta/2^m. \tag{1}
$$
This deliberately uses the coarser $2^m$ factor already proved in R141CutoffMoments.cap_symmetric_volume_upper. The sharper factor two is unnecessary.

## 3. Uniform dyadic slice integration

Let $K\subset\mathbb R^d$ have volume one, $d\ge2$. Choose any vertical direction of positive width $W$, translate the bottom to height zero, and write $Q(u)=K\cap H_u$, $q(u)=|Q(u)|_{d-1}$. By Fubini there is a slice at some height $u_0$ with $q(u_0)\ge1/(2W)$: otherwise integration over the width would give volume at most $1/2$. If necessary reverse the vertical direction and translate so this slice is at height $u_0\ge W/2$. It follows that $u_0q(u_0)\ge1/4$. A point of the bottom support exists, so convex interpolation of that point with $Q(u_0)$ gives
$$
 q(u)\ge (u/u_0)^{d-1}q(u_0),\qquad 0<u\le u_0. \tag{2}
$$

For an interior point $x=(u,y)$ at height $u$, the centered symmetric region $(K-x)\cap(x-K)$ lies vertically in $[-u,u]$, since the body is above height zero. Each section of a symmetric convex body has volume at most $2^{d-1}$ times its central section: take midpoints with the negative of a fixed point in the same section. The central section is exactly the centered symmetric region of $Q(u)$ at $y$. Hence
$$
 w_K(x)\le2^d u\, w_{Q(u)}(y). \tag{3}
$$
This is the localized-height version of the checked cutoff symmetry propagation (R141CutoffSliceBoundedness), and unlike the sharp central-maximum theorem needs no Brunn–Minkowski inequality.

Fix any integer $J\ge1$, and let $0<\epsilon\le2^{-dJ}$. In the band $u\in[u_j/2,u_j]$ with $u_j=u_0 2^{-j}$, $j=0,\ldots,J-1$, define $\delta_j=\epsilon/(2^d u_j)$. Equation (2) gives
$$
 2^d u_j q(u)\ge
 2^d u_0q(u_0)2^{-j-(d-1)(j+1)}
 \ge \tfrac12\,2^{-dj}\ge \epsilon.
$$
(The last inequality follows from $j\le J-1$ and $d\ge2$.) Thus $\delta_j\le q(u)$, and (1) applies in the $(d-1)$-dimensional slice:
$$
 |Q(u)\cap\{w_{Q(u)}\le\delta_j\}|_{d-1}\ge\delta_j/2^{d-1}.
$$
Every such point has $w_K\le\epsilon$ by (3), since $u\le u_j$. Integrate on the band, whose length is $u_j/2$. Its contribution to $|K\cap\{w_K\le\epsilon\}|$ is at least
$$
 (u_j/2)(\delta_j/2^{d-1})=\epsilon/2^{2d}.
$$
The $J$ bands are disjoint except for null endpoint slices. Therefore
$$
 |K\cap\{w_K\le\epsilon\}|\ge J\epsilon/2^{2d}. \tag{4}
$$

## 4. Sufficient uniform wet-ratio lower bound

Use Section 1 with $t=C_d\epsilon$. Body-boundary nullness and the cap comparison imply that the set on the left of (4) is contained in $K(t)$ up to a null set. Consequently, for every integer $J\ge1$,
$$
 0<t\le C_d2^{-dJ}\quad\Longrightarrow\quad
 |K(t)|/t\ge J/(2^{2d}C_d). \tag{5}
$$
For any target $V_0>0$, choose $J\ge 2^{2d}C_d V_0$ and then take the displayed threshold in $t$. This explicitly establishes the uniform divergence of $V=|K(t)|/t$ for fixed $d\ge2$, sufficient for R141UniformActualThreshold.uniform_actual_fixed_hull_cdf. It gives a logarithmic lower bound (not the stronger $t(\log1/t)^{d-1}$ theorem), requires no actual logarithm or integration of $1/u$, and has elementary dyadic constants.

**Verification status:** Written mathematical proof, not an executed Lean theorem. The exact general cap-to-symmetry part and Fubini lower-slice assembly (including finite additivity of the height bands) would need to be formalized before replacing the cited classical lower-wet prerequisite. Do not delay or alter the current corrected replay package on its account.

