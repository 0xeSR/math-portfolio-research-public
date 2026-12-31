# K063: smallest unresolved nonpath tree reduced to one exact collision moment

The source is Kenyon–Winkler, *Branched Polymers*, Amer. Math. Monthly 116 (2009), §8 Q2, https://math.dartmouth.edu/~pw/papers/polymer.pdf#page=15: “What are the volumes of BP_R(T) for each T when R = (1, 1, ..., 1)? Are they rational multiples of (2π)^{n−1}?” Shin (2020), https://math.mit.edu/research/undergraduate/urop-plus/documents/2020/Shin.pdf#page=9, proves rationality for all trees of diameter at most three and computes P5 by subtraction from total volume. Thus the first unresolved nonpath/nonstar trees occur at order six, with diameters four (the three arms of lengths (1,1,3) or (1,2,2)).

**Theorem.** Let B be the six-vertex tree with a central vertex O, three neighbors A,C,Z, and one additional leaf X attached to A and Y attached to C (arms 2,2,1). For fixed labels, its full normalized angular volume is exactly

    V_B/(2π)^5 = (737/15 + I₁)/648,
    I₁ = ∫_1^3 b F̃(b) db,
    ∫_1^3 F̃(b) db = 4/5,

where F̃ is the explicit one-dimensional quadrature below. Consequently the rationality question for B is exactly the rationality of the single scalar collision moment I₁. The geometric domain is completely evaluated down to this explicit integral; it is not an evaluated rational/transcendental closed form. No claim of irrationality is made.

## 1. Local sector coordinates and the only nonlinear constraint

Scale contact distance to one and write t=π/3. Fix the overall angle of OA as zero. Consider the cyclic order A,C,Z around O; the other order is its reflected copy. In the chosen order the successive gaps are β,δ,α (A→C→Z→A), all >t and α+β+δ=6t. The angular volume element of the two other central rays is dβ dδ. For β∈[t,4t], δ∈[t,5t−β], α=6t−β−δ; ignore measure-zero boundary equalities.

Let γ_X,γ_Y be the outgoing angles of AX,CY relative to their respective radial rays OA,OC. The two-edge constraints give |γ_X|,|γ_Y|<2t. For a central neighbor at angle θ∈[t,π] relative to A, the condition |1+e^{iγ_X}−e^{iθ}|≥1 forbids θ<γ_X<π (factor by writing e^{iθ}−1=2sin(θ/2)e^{i(θ/2+π/2)}). If θ∈[π,5t], reflection gives the forbidden interval on the negative side. Thus nearest central neighbors determine the admissible intervals, and their lengths are

    L_A=min(2t,α)+min(2t,β),
    L_C=min(2t,β)+min(2t,δ).

These are all constraints except X,Y mutual separation; every other nonedge is a path of length at most three. The polar argument of X about O is γ_X/2 and its radial distance 2cos(γ_X/2)>1, and similarly for Y. The polar sectors are bounded in each direction by half the nearest central gap (or t if smaller). Across the arc A→Z→C there is an intervening neighbor Z, so the angular separation of the sectors along that arc is at least (α+δ)/2>t. For radii r,s≥1, angular separation at least t implies squared distance≥r²+s²−rs=(r−s)²+rs≥1. Therefore any X,Y collision must occur across the direct A→C gap β, and must have β<3t, since each polar sector extends no more than t inward.

We further show that in every such collision both grandchildren point inward, γ_X>0 and γ_Y<0. If γ_X≤0 and β≥2t, direct polar separation is at least β−t≥t, impossible. Otherwise t≤β<2t, put u=−γ_X≥0. Collision requires polar separation β+γ_Y/2+u/2<t, so u<4t−2β. Consequently β/2+u∈[t/2,5t/2], its sine is at least 1/2, and sin(β/2)≥1/2. Since A=1 and C=e^{iβ},

    Re((C−A)e^{−iγ_X}) = cos(β+u)−cos u
       = −2sin(β/2)sin(β/2+u) ≤ −1/2.

The vector Y−C has length one, so Re((Y−A)e^{−iγ_X})≤1/2. Hence |Y−X|²=|Y−A|²+1−2Re((Y−A)e^{−iγ_X})≥|Y−A|²≥1 by the already enforced three-edge constraint, a contradiction. Reflection and interchange of A,C prove γ_Y<0. The same direct-gap analysis applies to P5 with just A,C; the two possible collision arcs cannot coincide, since each would require the opposite signs of both outgoing angles.

Thus the collision area F(β) for the two outgoing angles is independent of α,δ: only their inward angles matter, and the constraints from Z on that side are weaker than those from the adjacent marked neighbor. We now compute F(β) exactly for β∈[t,3t]; set F=0 for β≥3t.

## 2. Full adjacent collision quadrature

Put u=β−γ_X, v=β+γ_Y, a=(u+v)/2, z=(u−v)/2. The Jacobian is |∂(u,v)/∂(a,z)|=2. Direct complex-vector subtraction gives

    D²:=|X−Y|² =4[1−cos a cos(β−a)+(cos(β−a)−cos a)cos z]
      =4sin²(u/2)+4sin²(v/2)+8sin(u/2)sin(v/2)cos(β−a).

The direct polar gap is a, so collision requires a<t.

For t≤β≤2t, the inward local intervals give 0<u,v<β. If either u or v is at least t, then a≥t/2, so 0≤β−a≤π/2; the corresponding squared-sine term in D² is at least one and the other terms nonnegative. Thus collisions lie inside 0<u,v<t. For a≥β/2 the minimum over |z| occurs at its extreme (coefficient of cos z nonnegative), with one of u,v=t since a≥t/2. Hence no collision in that range. For a≤β/2 the squared distance increases with |z| and its minimum is

    D²(a,0)=4[sin(β/2)+sin(a−β/2)]².

The bracket is increasing and nonnegative; its threshold 1/2 occurs at

    a₀(β)=β/2+arcsin(1/2−sin(β/2)).

For a<t/2, even the maximal possible |z|=a has D²=4sin² a<1. Thus the full angular triangle contributes t²/2. For t/2<a<a₀ the allowed |z| is bounded by

    z₀(a,β)=arccos[(3/4−cos a cos(β−a))/(cos a−cos(β−a))].

The bound is no larger than t−a because at that square boundary one of u,v=t and D²≥1. Hence

    F(β)=t²/2 + 4∫_{t/2}^{a₀(β)} z₀(a,β) da,   t≤β≤2t.

For 2t≤β≤3t, set d=β−2t. The inward local intervals enforce u,v≥d, with upper endpoints β, irrelevant since a<t implies u,v<2t≤β. Thus a∈[d,t], |z|≤a−d, and a≤β/2. The same monotonicity in |z| and same threshold a₀ apply. At |z|=a−d, take v=d, so γ_Y=−2t and Y=e^{i(β−t)} has radius one about O. The three-edge neighbor calculation says X overlaps that point exactly when γ_X>β−t, or u<t, equivalently a<(t+d)/2=(β−t)/2. Thus the entire |z| interval is in the collision region up to a₁=(β−t)/2, and after that threshold z₀(a,β) is the active bound. At β≤3t, a₁≤a₀≤t: the first follows from evaluating D at |z|=a−d when a=a₁ and comparing with D(a,0); the second follows from evaluating the bracket at a=t, where sin(β/2)+sin(t−β/2)=cos((β−t)/2)≥cos t=1/2. Endpoints contribute zero measure. Integrating gives

    F(β)=(3t−β)²/2 + 4∫_{(β−t)/2}^{a₀(β)} z₀(a,β) da,   2t≤β≤3t.

In both formulas the case of a zero denominator is an irrelevant endpoint interpreted by the limiting integrand. Define F̃(b)=F(tb)/t². This completes the quadrature for the full opposing-leaf collision region, including the β>2t range not present in the prior central-degree-five example.

## 3. Rational zeroth moment and exact full B volume

For P5, with just the two central neighbors A,C, the normalized angular volume under all two/three-edge constraints is 85/324, by the elementary turn integration in the K064 four-edge-transfer note (or by integrating L_A L_C directly over the central gap). Shin's exact full fixed-labeled volume is 413/1620. Their difference 1/135 is entirely due to the endpoint collision. The two oriented collision arcs give normalized deficit 2∫_1^3 F̃(b)db/6³, so

    ∫_1^3 F̃(b) db = 216/(270)=4/5.

For B, first compute the rational local volume, over central ray order A,C,Z and with angles in units t. Write b=β/t, d=δ/t. The product of the local interval lengths becomes

    [min(2,6−b−d)+min(2,b)] [min(2,b)+min(2,d)].

Integrate d from 1 to 5−b and b from 1 to 4. Splitting at b=2,3 and at d=2,4−b inside the appropriate ranges gives the exact three contributions

    ∫_1² (2+b)(7+2b−b²) db = 107/4,
    ∫_2³ [2∫_1^{4−b} 4(d+2)dd + ∫_{4−b}² (8−b−d)(d+2)dd] db = 481/24,
    ∫_3⁴ ∫_1^{5−b} (8−b−d)(d+2)dd db = 133/24.

The total local contribution before angle normalization and global rotation is (157/3)t⁴ for this order. The collision area F(β) does not depend on δ; its available gap δ interval has length 4t−β. The forbidden normalized contribution in units t is therefore ∫_1³ (4−b) F̃(b)db=16/5−I₁. Sum over the two cyclic orders and the overall rotation 2π, and divide by (2π)^5. Thus

    V_B/(2π)^5 = (2/6⁴)[157/3−16/5+I₁]
                 = (737/15+I₁)/648,

as claimed. All geometric and integration reductions are written proofs; rational coefficient arithmetic is independently Lean-checked. The exact quadrature and rational zeroth moment were also independently checked by numerical integration; diagnostic values I₁≈1.3778814564938646 and V_B/(2π)^5≈0.0779494055398568 agree. These decimals do not imply rationality or irrationality, and no finite rational-denominator search is a valid proof of irrationality. QED.
