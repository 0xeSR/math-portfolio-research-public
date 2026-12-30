# Independent reconstruction of the full-pair hypercontractive input

This note is a self-contained proof of the special case needed in the quantitative joint-rate note. Credit Antonio Anna Mele, *Only the last O(log n) layers matter* (Hexagon Math v2, Dec. 22), Appendix D, especially Lemma D.2 and Eq. (D5): https://hexagonmath.org/pdf/2612.03973v2. It independently reconstructs that prior ingredient, not a novelty claim.

For an even K-qubit system let tau=I/2^K, and let ||X||_p=(Tr tau |X|^p)^(1/p). Let N be a single-qubit CPTP map with Bloch affine form Bx+c; u=||B||_F^2/3, b=|c| and nu=1-u>0. Averaging |Bx+c|^2 over unit sphere gives u+b^2<=1 by positivity. Let U be independent exact two-qubit designs on a full pair matching, and L=N^{dagger tensor K} Ad_{U^dagger} be the backwards incoming-noise step. All statements are conditional on any prior randomness independent of the gates of this step.

## 1. Quadratic form domination

On one pair write G=N tensor N. The quadratic form E||G^dagger Ad_{U^dagger}X||_2^2 is the Haar conjugation twirl of GG^dagger on Hilbert-Schmidt space. Schur orthogonality splits identity and traceless sectors; the identity value is 1 since G^dagger is unital. The traceless value is
a=(16 Tr J_G^2-1)/15,
where J_G is the normalized Choi state. Indeed the squared superoperator Hilbert-Schmidt norm is 16 Tr J_G^2, by the matrix-unit expansion of J_G. Since J_G is a tensor square up to reordering, Tr J_G^2=(Tr J_N^2)^2. The Bloch matrix gives
Tr J_N^2=(1+3u+b^2)/4<=1-nu/2.
Thus 0<=a<= (1-nu/2)^2<=exp(-nu). The projector decomposition and pair independence show that a Pauli string of site weight w is weighted by a^m where m>=w/2 is its number of occupied pairs. Consequently
E||L X||_2^2 <= ||D_z^{tensor K}(X)||_2^2,   z=exp(-nu/4),
where D_z fixes I and scales each traceless one-qubit Pauli by z.

## 2. Elementary depolarizing hypercontractivity at the needed exponent

First D_{1/2}^{tensor K} is a 2->4 contraction. To see this, write X=sum_P x_P P and consider the classical Fourier function f on (Z_2^2)^K with Fourier coefficients |x_P|, matching Pauli labels by addition mod 2. Expanding Tr tau[(D_zX)^dagger(D_zX)]^2 shows its terms vanish unless the four labels sum to zero, and otherwise have phase of magnitude one. Absolute values dominate the expansion by E|T_z f|^4 for the classical product heat-bath T_z. The input L2 norms coincide by Fourier orthogonality.

For one uniform four-point space, write f=a+g with Eg=0 and v=E|g|^2. Then ||g||_infty<=2 sqrt(v). Expansion for complex a,g gives
E|a+z g|^4 <= |a|^4+6z^2|a|^2v+4z^3 |a| ||g||_infty v+z^4||g||_infty^2 v.
At z=1/2, the right hand side is <= |a|^4+(3/2)|a|^2v+|a|v^(3/2)+v^2/4 <= (|a|^2+v)^2, using 2|a|sqrt(v)<=|a|^2+v. Tensorize by applying the one-factor inequality on each fixed other coordinate, using Minkowski in the form ||h||_{L4_y L2_x}<=||h||_{L2_x L4_y}, and induction. This proves the endpoint. Duality and self-adjointness give D_{1/2}^{tensor K}: L_{4/3}->L_2 contraction.

For completeness interpolate directly. Let theta in [0,1], p=2/(1+theta/2), ||X||_p=||Y||_2=1. With polar X=V|X| define the strip analytic scalar function
F(w)=Tr tau[Y^dagger D_{2^{-w}}^{tensor K}(V |X|^{p(1/2+w/4)})].
Zero eigenvalues contribute zero for all w; finite-dimensional analytic functions are bounded on this strip. On Re w=0 the argument has normalized HS norm one and the imaginary depolarizing multipliers are HS isometries. On Re w=1 the argument has normalized 4/3 norm one, the endpoint applies, and imaginary multipliers again preserve the output HS norm. Thus |F|<=1 on both boundary lines, so Hadamard three-lines at theta and duality give ||D_{2^{-theta}}^{tensor K}X||_2<=||X||_p. Here theta=nu/(4 ln2)<=1. Let h=2/p=1+nu/(8 ln2). We have proved E||LX||_2^2<=||X||_{2/h}^2.

## 3. Iteration to operator norm, positive inputs

For positive M and real t>=1, in each eigenvector of L(M), Jensen for the positive unital L applied to the spectral projectors of M gives the scalar bound
Tr tau [L(M)]^{2t} <= Tr tau [L(M^t)]^2.
This does not assume operator convexity of x^t. Hence E||L(M)||_{2t}^{2t}<=||M||_{2t/h}^{2t}. By Jensen once more,
E||L(M)||_{2t}^2 <= ||M||_{2t/h}^2.
For successive independent full-pair steps set t_j=h^j and condition on the preceding positive random input. Iteration yields E||L_s...L_1(M)||_{2h^s}^2<=||M||_2^2. Since ||A||_infty^2<=2^{K/h^s}||A||_{2h^s}^2, choosing h^s>=K ln2 yields the required E||L_s...L_1(M)||_infty^2<=e||M||_2^2. Sufficient s=ceil(log(max(1,K ln2))/ln h)=O(nu^-1 log(2+K)). Norms normalized throughout. No gate moments beyond second order enter; pair schedules may vary independently of gates, provided each layer is a full matching.

This covers precisely the positive, prefix-independent observable and artificial periodic ring needed in QUANTITATIVE_JOINT_RATE_UHLMANN.md, and does not assert any stronger global architecture theorem than Mele.
