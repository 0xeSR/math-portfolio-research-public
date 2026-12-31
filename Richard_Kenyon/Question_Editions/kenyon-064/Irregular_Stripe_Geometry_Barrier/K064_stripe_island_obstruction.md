# K064: Why dropping all support regularity in the last geometric argument is false

There is a bounded positive-area set A for which the random-rotation two-root no-overlap probability is not o(r²), indeed its ratio to r² diverges along a subsequence. Thus the perimeter regularity in §3 cannot simply be omitted from the geometric lemma.

Let c_k=4^{-k}, L_k=c_k/100 and let Q_k be the square of side L_k centered at (c_k,0), for k≥1. Take p_k=L_k^8 and keep in Q_k the vertical stripes whose local horizontal coordinate u=x_1−c_k has phase u mod p_k in [0,p_k/8]. Let A be the union of all these stripes, with endpoints irrelevant. It is bounded, measurable and has positive area, since each striped square has area at least c L_k² with absolute c>0 for every k. Give A its normalized uniform area distribution.

Sample independent roots a,b∈A, an independent uniform rotation R, and x uniform in B(0,r), where r=p_k. Consider the event that both roots lie in the kth striped square, the rotation angle differs from π by at most p_k/(100 L_k), and x_1∈[p_k/2,5p_k/8], |x_2|≤p_k/4. Its probability is at least an absolute positive constant (depending on total area of A but not k) times
`
L_k^4 × (p_k/L_k) × 1 = p_k L_k³.
`
The shift rectangle is contained in B(0,p_k) so the last factor is a fixed positive constant.

We check that A−a and R(A−b)+x have disjoint interiors, equivalently A and R(A−b)+a+x. At exact rotation π, the kth reflected stripe phases in the unrooted square's local coordinate are
`
(a_1−c_k)+(b_1−c_k)+x_1−(u mod p_k)  mod p_k.
`
The two root phases lie in [0,p_k/8], the shift phase in [p_k/2,5p_k/8], and a source stripe phase in [0,p_k/8]. Consequently the reflected phase lies in [3p_k/8,7p_k/8], disjoint from [0,p_k/8] by margin at least p_k/8 on the phase circle. A perturbation of rotation around π by δ changes the horizontal coordinate of a point in the kth root-relative square by at most |δ|√2 L_k≤√2 p_k/100, less than this margin. Hence the only potentially overlapping kth squares themselves remain stripe-disjoint.

Every other original/reflected square pair has separated horizontal projections. At R=π, for a point in original Q_i and the translated/reflected Q_j, the horizontal center mismatch is
`
c_i+c_j−2c_k + O(L_k+p_k).
`
Unless i=j=k, lacunarity gives |c_i+c_j−2c_k|≥ absolute constant times max(c_i,c_j,c_k): if either i<k or j<k the sum is at least 4c_k, if both indices exceed k it is at most c_k/2, and if one equals k while the other exceeds it the sum is at most 5c_k/4. Horizontal half-width errors are at most (L_i+L_j)/2 plus O(L_k), much smaller than that separation. For angle π+δ, the center correction in x from replacing −1 by −cosδ is at most (δ²/2)|c_j−c_k|, and term from local root/point square offsets is O(|δ|(L_j+L_k)), again much smaller than the horizontal margin. Uniformly in i,j these corrections cannot close the gap, because |δ|≤p_k/(100L_k)≪1 and all L_t=c_t/100. This proves disjointness on the entire stated event for all k.

Therefore the ratio of its no-overlap probability to r² is at least c L_k³/p_k=c L_k^{-5}, diverging to infinity. A consistent weak limit of the actual polymer model has not been constructed, and this set is **not** offered as a model counterexample. It proves only that the universal zero-overlap estimate for arbitrary bounded densities would be false in the absence of regularity: near-aligned arbitrarily fine stripe islands can dominate. A successful unconditional solution must exploit additional structural information about actual polymer occupation laws, not replace that information with a false unrestricted geometric lemma.


**Independent internal review:** PASS. The lacunary centers and width-to-center ratio separate every distinct pair of original/reflected patches, and the phase margin p_k/8 exceeds the rotation error. The probability lower bound multiplies independent root masses, Haar angle interval, and fixed relative shift area; its ratio to r² diverges. This geometric counterexample does not claim the actual polymer occupation limit realizes such a set.
