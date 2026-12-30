# Additional exact tip-cap reductions

The underlying source is Pegden–Smart, *Stability of patterns in the Abelian sandpile*, arXiv:1708.09432, Open Problem 3. It concerns defect-free patterns at powers of three in patches larger than a uniform constant. The following results concern actual strict interiors of the limiting patches, not just retained physical-patch interiors. They use the archived written odometer assembly and our earlier hex support reduction; those inputs are not end-to-end formally checked.

## All exceptional terminal junctions, including level zero

In the F4 local junction coordinates from manuscript §4, normalized parent curvatures a,b,c′ have sum S and the actual sector coordinates u,v satisfy u≥b, v≥a, u+v≥S. Descartes' relation d=a₀+b₀+c₀+2√(a₀b₀+b₀c₀+c₀a₀) gives d≤3(a₀+b₀+c₀), hence S≥1/3. The manuscript independently proves S+a,S+b≥1/2. Consequently u+2v≥1/2 and 2u+v≥1/2.

For a nonnegative support functional, interchange coordinates as needed and normalize α=1, β=R≥1. If 1≤R≤2, then
u+Rv=(2−R)(u+v)+(R−1)(u+2v)≥1/3+(R−1)/6.
The defining support recursion gives K(1,R)=1/3+K(1,R−1)/3≤1/3+(R−1)/6 because K(1,t)≤t/2 for 0≤t≤1. If R≥2, then u+Rv≥u+2v≥1/2≥K(1,R). The reflected argument treats the other order. A functional with a zero coefficient has support minimum zero and cannot strictly separate a nonnegative sector point. Thus for k=0 the terminal junction offset is outside the strict limiting patch. For k≥1 the earlier manuscript's tail argument already excluded all such junctions. At level zero there are no interior arc vertices to handle: its one tile center is the collapsed endpoint, and its terminal junctions are exactly the base F4 configurations. Exact enumeration through n=729 found no exceptional junction in any strict continuum sector, consistent with the proof.

## Exact line-parent tip closure

For a line-parent tile, c=s² and T is the axis-aligned centered square of side s. Up to rotating axes, the three legs are (s,0), (−a,s), (a−s,−s) with 0≤a≤s, so every coordinate of every leg lies in [−s,s]. The strict tip-cap offset x−q_k v_i=u v_i+v v_j (u>0,v≥0,u+v<1/2) belongs to T since each coordinate is at most s/2 in absolute value. It also lies in the missing periodic tile shifted by v_i by the cap hypothesis. Thus the actual site belongs to the boundary of the retained endpoint tile and the periodic prediction is 2 by the archived LPS periodic boundary height. The archived gluing theorem gives actual height 2 at all web vertices except terminal junctions, which are now excluded in strict interiors at all levels by the preceding result. This handles every tip for line-parent tiles.

## Depth restriction for nonaxis residual caps

For arbitrary D and a strict cap offset u v_i+v v_j with u>0,v>0,u+v<1/2, symmetry of the support allows the smaller coefficient on the large axis coordinate q_k+u (for k≥1 this is larger than v). Normalize this coefficient to 1 and write the other R≥1. Strict inclusion requires
q_k+u+Rv<3^k K(1,R).
If R≤k, monotonicity implies K(1,R)≤K(1,k)=(1−3^(−k))/2, so the right side is at most q_k, contradiction. Thus R>k and q_k+u+Rv<3^k/2 gives u+Rv<1/2. Since both offset coordinates are positive multiples of 1/(2c), we obtain (k+1)/(2c)<1/2, or k+1<c. This proves the off-axis cap obstruction disappears for k≥c−1 without any additional tile inclusion theorem.

If v=0 and the axis leg is primitive in the ambient integer lattice (gcd of its components is 1), then 2u is integral because doubled relative offset is an integer lattice vector parallel to v_i. No such u∈(0,1/2) exists. Nonprimitive axis legs remain.

## Remaining local inclusion

A sufficient statement for all caps is that every admissible lattice vertex in the half-leg inner hexagon conv{±v_i/2 : i=1,2,3} belongs to T_D. It holds in all 13,448 strict positive triangle vertex tests over the actual generated depth-five circles; the weaker cap-specific shared-tile test also passed. The full continuous hexagon inclusion is false, even though all tested admissible lattice vertices belong: for D=U10002,c=52, the omitted unit square intersected the doubled inner hexagon with positive doubled-plane area. Simple union of the six translated parent inner hexagons also fails to cover 4,580 tested inner-region points under strict-region conventions, so naive induction does not prove the discrete inclusion. A square-by-square test using only the outer hex bounds did not certify 248 of 260 cap instances; imposing the 90-degree rotated hex bound still missed 236. The remaining arbitrary line-free case requires finer tile-incidence geometry or a valid defect example. **No implication that overall OP3 is fully resolved.**

## Formal replay

R188TipCap.lean checks six algebraic implications with Lean 4.29.0-rc4 / pinned Mathlib at trust zero. The geometric realization, source recursion, Descartes identification, and archived odometer inputs remain written analytical arguments, not formally integrated.
