# Full arbitrary weak CPTP Gram-corrected critical profile for beta>3

Candidate major extension of R72_GENERAL_CPTP_GRAM_CRITICAL_GAUSSIAN_CONVERSE_DEC28.md (one-sided beta>=5/2) and root-audited buffer-free Gram critical theorem. Same general local homogeneous CPTP noise N_n, normalized Choi spectrum 1-p,p r_b, p=n^-beta with fixed beta>3, r_b positive fixed finite support size and uniformly bounded below, canonical normalized HS eigenoperators. Local d fixed, stationary period-two independent exact2design pair gates in periodic 1D full matching. No scalar noevent, unitality, random-unitary or traceless actual jump assumption. Define deterministic n-dependent canonical ideal Gram correction kappa_n via polar carrier and projected traceless modes as prior general converse. At tuning
  M[H(J_N)-p kappa_n]=ln q+z sqrt(n a)+o(sqrt(n a)),
M=nt,mu=Mp,a=ln1/p,q=d^(2n),
ALL optimal/restart/tau half diamond distances converge in circuit probability to Phi(-z/sqrt(2ln d)). This covers general nonunitary noevent (amplitude damping) under stated spectral weight condition. Beta>3 essential to present comparison; no general beta<=3 or historical claim. Candidate pending independent root audit.

New mechanism: compare ACTUAL exact onefault-Kraus-rotated light Choi to synthetic ideal-noevent light using annealed Stinespring product overlap, with total squared normalized HS error O(mu mp) and NO need to approximate nonunitary nofault gap second moment. Synthetic is not assumed TP or physical; actual CP suborder retained for operational prefix and full diamond. Details explicit.

## 1. Polar setup and critical scalar model

Use prior general converse Section1: local normalized dominant A0=V P with unitary carrier V, positive P=I+O(p), tr P²=1 by canonical HS normalization. TP implies via (1-p)P²+pF=I the bound O(p). Absorb carrier V into following ideal pair gates by deterministic right multiplication preserving exact2design, final V output unitary leaves tau/replacer distances unchanged. Other normalized jumps B_b=V†A_b orthogonal to P, hence projected/polar-orthonormalized traceless modes Bhat_b differ O(p) in op, normalized HS orthonormal traceless; weights r_b fixed per n, finite support. Ideal weighted Gram Ghat uses one Bhat insertion, column factors sqrt r_b. kappa_n=H(r)+infinite-local-time-space mean Tr Ghat lnGhat/(slots), uniform finite-size/temporal rate O(ln n/sqrt n) at polynomial L dyadic from L0~sqrt n. See general converse detailed proof.

Reserve independent actual noisy input prefix (root-audited resolver) T=O(n ln n+ln²n/(np)), entropy cost O(n²p a ln n+a ln²n)=o(w), w=sqrt(n a). Partition remaining suffix into complete even blocks L~C_L n (dyadic multiple L0), C_L sufficiently large for fresh ideal global moment gap, residual <L rows. m=nL, mp=Theta(n^(2-beta))=o1. Number N~t/L, N(mp)^2=O(mu mp)=O(n^(3-beta)/a)=n^-Omega(1). Use suffix mu,M with tuning changed o(w).

For synthetic scalar history distribution in each core, noevent lambda0=(1-p)^m, onefault modes lambda_i=w1 gamma_i, w1=p(1-p)^(m-1), gamma_i eigenvalues of IDEAL Ghat; total onefault P1=m w1 because Tr Ghat=m. For completeness of scalar probability model include raw multi histories with their scalar product weights q_h (not used in light). These weights sum1 per block and globally; counts exactly Bin(M_core,p) given all gates. Scalar assigned information equals binary raw count info minus loggamma onefault correction plus bounded raw type info in unrotated multis. Mean correction mu(kappa_n-H(r))+o(w), variance O(mu), by uniform Gram rates and ETr Ghat²=O(m) as prior. Multi raw type expected count O(mu mp)=poly-small, residual omitted entropy O(n²pa)=o(w). Conditional scalar CLT via annealed loggamma concentration/Markov and exact conditional binomial count:
  (I_core-lnq)/w⇒N(z,2ln d)
in gate probability. Retain scalar light histories with I_core>=lnq+b, b=o(w), b/lnn->infinity; at most one fault/block, occupied block indices separated >2, total count<=Cmu, gamma>=n^-1-delta fixed delta>0. Scalar lost mass O(mu mp)+tiny+count polynomial small as root-audited beta>3 proof. Thus scalar mass s_g→1-Phi(-z/sqrt(2ln d)). All fixed history weights/light depend only occupied-block gates (nofault scalar lambda0 deterministic).

## 2. Matched ACTUAL and synthetic block Kraus families

For each block, raw actual noevent normalized matrix K0 is product of actual P factors and ideal gates. Actual noevent Kraus matrix A0=lambda0^1/2 K0. Matched synthetic noevent Atilde0=lambda0^1/2 U_block, ideal unitary.

For raw onefault at slot s,type b, actual normalized matrix K_(s,b) has B_b at that slot, P at all other slots, ideal gates; ideal Khat_(s,b) replaces P by I and B_b by Bhat_b. Uniform deterministic ||K-Khat||∞<=C mp by operator telescope (m perturbations O(p), at most one bounded jump, products P norms e^{Cmp}). Ideal HS norm1. Actual raw Kraus weight sqrt(w1 r_b). Matched synthetic same weight times Khat.

Now rotate BOTH actual and synthetic onefault Kraus column families by the SAME unitary diagonalizing IDEAL weighted Gram Ghat. This is exact unitary Kraus freedom for actual channel, independent whether it diagonalizes actual Gram. Let matched rotated actual/synthetic Kraus matrices A_i,Atilde_i. Synthetic has HS norm² lambda_i=w1 gamma_i, normalized Atilde_i/sqrt(lambda_i) orthonormal traceless mode in output ideal frame (after common Ublock right); actual need not orthogonal/normalized equally. Include zero synthetic eigenvalue labels as zero synthetic matrices in matched family, actual counterpart may nonzero; light will exclude them. Omit all multi-fault Kraus on BOTH from matched families (actual retained subset still exact CP subchannel of actual block because rotation did not mix with multis). For selection later, actual full product light Kraus histories are those same labels as synthetic light; exact actual CP suborder of full physical circuit.

All matched matrices factor common first ideal row U_first as right factor. Their internal matrices and ideal Gram rotation depend only remaining block gates (raw vector inner products cancel common right factor). Choose measurable spectral basis with deterministic tie convention from internal Gram. This shared factor enables exact annealed product overlap, regardless synthetic map not TP. Blocks independent gate draws, first row exact1design across full disjoint matching.

## 3. Block scalar mass and COMPLEX overlap estimates

Define normalized traces:
  x_j=E sum_l tr(A_l†A_l),
  y_j=E sum_l tr(Atilde_l†Atilde_l),
  c_j=E sum_l tr(A_l†Atilde_l).
Sum over noevent+all onefault rotated labels, expectations gate draws. Actual x_j=1-O((mp)^2), bounded ≤1, because full physical block TP and omitted multi raw mass ≤exp(Cmp) sum_(k>=2) BinProb(m,p,k) d^k=O((mp)^2) (normalized P/B op product cap, each jump norm²≤d). Synthetic y_j=lambda0+P1=1-O((mp)^2), exact raw scalar no/multi probabilities. Need complex bound c_j=1+O((mp)^2), not only real.

Noevent overlap: U_block† K0 is ordered product of factors I+D_s, each D_s ideal-frame conjugate of local P-I (on appropriate site), ||D_s||∞<=Cp. Normalized trace of each D_s equals tr_local(P-I)=O(p²), since tr P²=1 implies 2tr(P-I)+tr[(P-I)²]=0. Factors on same layer can be ordered arbitrarily disjoint. Expanding product, zeroth term I, first sum trace O(m p²), higher terms total op norm ≤(1+Cp)^m-1-Cmp=O((mp)^2), using mp small. Hence tr(U_block† K0)=1+O((mp)^2) in complex absolute value (m p²<= (mp)^2). Conjugate gives tr K0† U same bound, noevent cross lambda0[1+O((mp)^2)].

Onefault cross sum invariant under same unitary rotation of both families:
  sum_i tr(A_i†Atilde_i)=w1 sum_(s,b) r_b tr(K_(s,b)† Khat_(s,b)).
Each overlap=1+O(mp) in complex absolute value by deterministic HS difference and normalized ideal norm1. Sum m weights gives P1[1+O(mp)] =P1+O((mp)^2).
Thus c_j=lambda0+P1+O((mp)^2)=1+O((mp)^2), uniformly before/after expectation. No approximation of actual noevent product by a physical ideal unitary over full circuit; this is local block overlap estimate.

## 4. Exact annealed Stinespring product overlap and light comparison

For a full matched core label history h=(l1,...,lN), define actual product K_h=A_(N,lN)...A_(1,l1), synthetic Ktilde_h matched product. These include all scalar Kraus amplitudes, not normalized products. Exact identities over all matched histories:
  E sum_h tr(K_h†K_h)=prod_j x_j,
  E sum_h tr(Ktilde_h†Ktilde_h)=prod_j y_j,
  E sum_h tr(K_h†Ktilde_h)=prod_j c_j.
Proof by backward recursion. The last block's averaged corresponding summed effect (actual, synthetic, or cross) is scalar identity with coefficient x,y,c: matched block matrices share U_first right, internal effect independent U_first, average independent exact1design full matching gives normalized trace times identity, even for non-Hermitian cross effect. Average last block independent earlier ones, remove scalar, iterate. No conditional actual branch probability product claim, no synthetic TP assumption. Works for complex cross exactly because linear twirl on arbitrary matrix.

Then with normalized HS,
  E D_g := E sum_h ||K_h-Ktilde_h||₂,tr²
          =prod x+prod y-2 Re prod c
          =O(N(mp)^2)=O(mu mp)=n^-Omega(1).
Last bound uses all x,y,c within O((mp)^2) complex distance of1, Σ small, |prod(1+ε_j)-1|<=e^{Σ|ε|}-1. D_g nonnegative. Actual full matched mass X_g=sum_h||K_h||₂²<=1 pointwise (CP subchannel of TP); synthetic Y_g=sum_h||Ktilde_h||₂² has E≤1 (prod y), may exceed1 pointwise, allowed.

For any gate-dependent selected subset of matched labels LIGHT (defined section1), compare normalized Choi light matrices
  J_L_actual=sum_selected |K_h)(K_h|, J_L_synthetic=sum_selected |Ktilde_h)(Ktilde_h|.
Rank-one difference trace norm ≤||K-Ktilde||₂ (||K||₂+||Ktilde||₂), so by weighted/no-weight Cauchy over selected and then summing all positive bounding terms,
  ||J_L_actual-J_L_synthetic||1 <=sqrt(D_g)(sqrt(X_g)+sqrt(Y_g)).
Taking expectation ≤2 sqrt(E D_g)=n^-Omega(1). No selection independence needed; same labels exact actual rotated Kraus basis. This is key actual CP light trace approximation, bypasses nonunitary noevent-gap covariance and all exponential normalized-product op issues. It is NOT full diamond closeness of actual and synthetic channels.

## 5. Synthetic light mixing needs only bounded onefault ensemble effects

Apply root-audited beta>3 buffer-free Gram light collision proof to synthetic normalized marked eigenoperators. Precisely these are normalized output-frame orthonormal traceless modes from IDEAL Ghat, ideal noevent U, polynomial op caps <=C d m/gamma_i. Their conditional scalar mode weights pi_i=gamma_i/m have input/output averaged effects bounded:
   sum pi A_mode†A_mode <=C_d I, sum pi A_mode A_mode†<=C_d I,
because ideal raw singlefault normalized Bhat_b have op norm bounded fixed d, and averaging over slots/conjugations preserves cap. Their normalized traces are exactly1, but effects need not equal I. This is enough for beta>3 proof:
- Scalar regular histories at most1/core, spacing>2, union clusters size<=2, fresh unoccupied core supplies actual IDEAL gate 2moment gap for synthetic product; fixed light weights depend occupied data only. Undefiled global first1design between marks gives normalized mass expectation1, diagonal transfer gives second moment1+exp-small for each individual history, using only normalized HS marginals of selected marks.
- Exact Haar transfer s,r, c overlap², r_a,r_b norms, orthogonality within same block. One-sided c=0,r_a=r_b=1 exactly. General path expansion zero-roundtrip product c, one-roundtrip baseline <=[1+2S+distinct R_iR_j]/(q-1) with dcoeff<=q/(q-1), higher round trips exponential as before.
- Scalar average two-sided R over independent marks <=C_d': r_a expectation tr(F_A F_B)<=C_d using normalized trace1 and uniform cap, r_b likewise output. Or fixed H and average F ≤C. Thus E S<=C mu mp and E distinct pair products<=C(mu mp)^2, polynomial small beta>3. No ensemble EXACT TP/unital identity required at this threshold.
- Zero-roundtrip weighted adjacent Gram affinity monomer/dimer proof uses only normalized HS raw ideal vectors weighted sqrt r, expected cross affinity O(n) from local nonzero gap, deterministic ≤m. Same block modes orthonormal, scalar weights λ_i. Works unchanged all fixed d; no actual branch probability independence assertion.
- Hence synthetic Choi light purity centered scalar mass s_g/q polynomial: q E Tr J_L_synth²<=E s_g²+n^-c, actual synthetic trace minus scalar mass second moment exponential by per-history fresh ideal mixer diagonal/first moment conditioned occupied gates, pointwise weighted Cauchy. Thus E||J_L_synth-s_g I/q||1<=n^-c/2. Synthetic not TP doesn't matter, all estimates use scalar assigned distribution and per-history norm concentration.

Combine Sections4–5 triangle: E||J_L_actual-s_g I/q||1=n^-Omega(1). Actual light subchannel of actual physical CORE channel, no synthetic map used beyond comparison.

## 6. Actual residual, prefix complete operational upgrade, lower

Final residual <L rows retains entire actual adjusted noise N' (carrier removed); local ||N'-Id||diamond=O(p) because P=I+O(p), dominant scalar factor1-p and bounded jump CP effect. Telescoping over ≤nL slots gives actual residual diamond-close its ideal circuit by O(n²p)=n^-Omega(1). Compose actual residual after actual core light; CP order preserved, trace error to s_g I/q increases at most polynomial-small (trace of positive core light ≤1, ideal preserves uniform comparator, CPTP contracts prior error). Actual full suffix includes residual. Final carrier unitary harmless.

Actual suffix light Lambda_L<=_CP full actual suffix, Choi error to s_g I/q polynomial-small in probability. Same root-audited actual noisy input prefix resolver applies to local CPTP impurity p as previous. Clip actual J_L at (s_g+eta_n)/q to C<=Lambda_L, eta_n->0. Tail effect and positive/negative deviations Lambda_L†I-s_g I have cap<=I and normalized trace polynomial-small, independent reserved prefix. Resolver gives prefix-adjoint op deviations o_p(1), so (C Pi)†I=s_g I+o. TP prefix precomposition preserves Choi cap, actual CP dominance C Pi<=(s_g+eta)R_tau gives diamond-close to s_g R_tau; actual full remainder CP with norm 1-s_g+o. Thus full actual half diamond to tau <=1-s_g+o, Gaussian upper by Section1. No direct Choi-to-diamond dimension blowup assumption, and prefix physical nonunitary noise retained.

Matching Gaussian arbitrary-comparator lower from R72_GENERAL_CPTP_GRAM_CRITICAL_GAUSSIAN_CONVERSE_DEC28.md at beta>=5/2 applied total circuit with same kappa_n. Output tau closeness there gives restart equivalence. Therefore all three complete distances converge to exact Gaussian for beta>3 general CPTP with stated spectral support lower bound, candidate pending independent audit.

Remaining gap beta in (5/2,3] upper: total block matched omission/Stinespring norm error O(mu mp) no longer tends0 by polynomial, cannot simply condition crowded actual nonunitary noevent patterns without new comparison controlling their retained trace. No assertion beyond exact scope.

