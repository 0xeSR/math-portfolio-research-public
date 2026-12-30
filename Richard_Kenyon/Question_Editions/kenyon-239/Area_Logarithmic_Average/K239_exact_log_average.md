# K239 exact logarithmic Cesàro area coefficient (internal written candidate)

Reported by the tail researcher. This improves the earlier bracket [3/(2π),2/π] to an exact logarithmic Cesàro coefficient; it is **not** pointwise mass or length asymptotics.

Use existing exact identity D(z)=Σ_C w(C)|S\(S−z)|=(1/(2π))log|z|+O(1), w=P/8, and per-edge mass Σ_{positioned C:e∈C,diam≥D}w(C)≤C D^(-3/4). New localized count lemma: total weighted mass of positioned cycles with diam≥D≥10r meeting B(0,r) is ≤ C r^(3/4+ε)D^(-3/4) + C r² exp(−c r^(2ε/3)). Proof: a good cycle has ≥r^(5/4−ε) edges within B(0,3r), then sum through O(r²) edges and divide. A bad cycle meeting B(r) has an edge e there; in UST path C\e, from an endpoint of e to outside B(0,3r) there is a segment of intrinsic length ≤r^(5/4−ε), reaching Euclidean displacement ≥r. Sum via deletion over distinct paths through each e. Barlow–Croydon–Kumagai, arXiv:1407.5162 Thm2.1(a), p.8: P(B_U(x,λ^-1 r^(5/4)) not⊂ B_E(x,r))≤Ce^(−cλ^(2/3)); λ=r^ε yields the bound.

Choose z=(⌊K^(1/2−δ)⌋,0), r~|z|; a polygon enclosing 0 not z meets B(r) and if A>K, diam≥c√K. Tail contribution to D(z) is ≤ C r^(3/4+ε)K^(-3/8) + superpolynomial =o(1) upon ε< [3δ/4]/(1/2−δ). Hence (1/(2π))log r+O(1)≤Σ_{A≤K}wA+o(1). Multiply8 and δ↓0 gives liminf≥2/π, matching established limsup. Conclusion:
    lim_{K→∞}(1/log K) Σ_{k≤K} k P(A=k)=2/π.
Need final source/normalization and independent review before publication. Pointwise k^-2 and conditional k^(5/8) length remain open.

## Quantitative refinement (independent written review passed)

Take the threshold for a good cycle to be L=r^(5/4)/λ with λ=(log r)^2. For the bad cycles, BCK Thm 2.1(a) gives O(r²) exp(−c(log r)^(4/3))=o(1), using a path prefix of length at most L+1 along C minus e. For fixed e such paths are disjoint UST outcomes since they are the unique tree paths between the endpoints. The good-cycle contribution is Cλ(r/D)^(3/4). Set r=floor(√K/(log K)^4), D=c√K, hence good contribution O(1/log K) and bad contribution o(1). The lower bound on Σ_{k≤K}wA comes from D(z) with |z|=r, giving (1/(4π))log K −O(log log K).

For the upper bound, use the averaged translate comparison at radius R=√K log K from the earlier K239_cesaro.md proof: for a uniformly chosen translation z in a disk of radius R, the mean overlap of any finite area-k interior S with S−z is at most k²/(cR²). For k≤K this is at most O((log K)^−2)k. Thus the average D(z)≥(1−O((log K)^−2))Σ_{k≤K}w k, while average D(z)=(1/(2π))log R+O(1). This yields the matching upper bound (1/(4π))log K+O(log log K).

Normalization: KKW arXiv:1203.4858v1 p.3 gives unicycle/tree count ratio asymptotic |V|/8 and E L→8. Thus w=P/8 for translation classes, by the standard deletion event C minus a prescribed edge. Finite dual forest all-minors gives total mass separating two fixed faces 0,z equal to R_eff(0,z); translation symmetry divides by two for orientations, and local UST convergence plus crossing a fixed dual path passes to the plane. R_eff=π^-1 log|z|+O(1). Sanity check D(unit)=1/4, E L=8, R_eff(unit)=1/2. The per-edge diameter bound uses local wired disk and radial UST path: if adjacent endpoints connect inside disk radius D/3 the diameter is less than D; Lawler–Viklund arXiv:1603.05203 Prop.6.14 supplies mean radial nonintersection upper ≤C r^-3/4 for uniform neighbor, hence factor-four bound for fixed neighbor. Wired UST local connectivity is dominated by true local connectivity by projection DPP comparison. Barlow–Croydon–Kumagai arXiv:1407.5162 Thm.2.1(a) gives the intrinsic-ball estimate used above. The independent reviewer checked these source constants and the double-counting and deletion argument.

Combining gives the exact statement:
    Σ_{k≤K} k P(A=k) = (2/π) log K + O(log log K).
By dyadic shell subtraction, Σ_{2^j K≤k<2^(j+1)K} P(A=k) ≤ C(1+log log(2^(j+1)K))/(2^j K), whose sum gives P(A≥K)=O((1+log log K)/K). Also Σ_{j≤K}P(A≥j)=Σ_{k≤K}kP(A=k)+K P(A>K)=(2/π)log K+O(log log K).

No ordinary regular variation or local mass law follows. For example positive probabilities p_k=c(1+ε sin(log k))/k² for k≥k0 with 0<ε<1/2, and remaining mass at 1, are eventually decreasing, with Σ_{k≤K} k p_k=c log K+O(1) but K Σ_{k≥K}p_k=c[1+ε(sin(log K)+cos(log K))/2]+o(1), oscillatory. To obtain the actual pointwise conjecture further local-in-log window convergence and local limit arguments are required.

Independent written review confirmed the normalization, primary citations, unique UST deletion path, double counting, logarithmic refinement and dyadic tail. These are written proofs using published deep UST/LERW theorems, not a formal Lean verification of the whole probability theorem.

AI disclosure: this supplementary proof and its independent internal review were developed with extensive AI assistance. The principal result is a written theorem, not a new end-to-end Lean-verified theorem.
