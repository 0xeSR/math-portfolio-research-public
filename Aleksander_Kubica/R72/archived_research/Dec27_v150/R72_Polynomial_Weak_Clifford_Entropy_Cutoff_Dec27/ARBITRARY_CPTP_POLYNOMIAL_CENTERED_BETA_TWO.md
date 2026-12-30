# Arbitrary CPTP polynomial entropy cutoff β>2 by exact centered transfer and count-boundary cancellation

December 27. This closes the nonunital gap between ARBITRARY_CPTP_POLYNOMIAL_CHOI_BETA_TWO and ...FULL_BETA_THREE using exact subtraction of output marginal purity. Main new mechanism: first-exit from uniform complement in the bivariate Kraus-count generating transfer contains a double factor (x−1)(y−1) from trace preservation. Summing a typical count box telescopes to exponentially small binomial boundaries, eliminating the polynomial baseline amplification. Remaining signed nonunitary defects on uniform complement have entropy-weighted cluster count. Then short prefix large-θ smoothing gives complete diamond.

## Theorem

Even n qubits on periodic nearest-neighbor ring, alternating full matchings, independent local Haar or arbitrary exact unitary two-design gates. Homogeneous arbitrary single-qubit CPTP noise N_n after each layer/site, normalized Choi impurity p=1−λmax J_N, a=ln1/p. Assume
    a=o(n),    n² p a→0.
If t p a→c∈(0,∞), c≠ln4, the minimal arbitrary-replacer half diamond, actual-restart half diamond, and half diamond to τ-replacer all converge in probability to1 for c<ln4,0 for c>ln4. Leading cutoff t*=ln4/S(J_N). This includes every fixed polynomial p=n^-β with β>2 for genuinely arbitrary nonunital CPTP, including ordinary extremal weak AD. We retain slightly stronger n² p a→0 than Choi-only n²p→0 for prefix sampling. No β<=2 claim or sharp polynomial Gaussian window.

For suffix depth ℓ with ℓ p a→c>ln4, stronger intermediate statement:
    E ||J_Λ−Λ(τ)⊗τ||_1 <= exp(−Ω(n/a)),            (A)
where Λ actual suffix CPTP, and constants in exponent depend only entropy slack. This is reference-centered Choi error, not its distance to maximally mixed (which may have polynomial output bias). It suffices for large-θ prefix. No conditional count maps assumed TP.

## 1. Exact normalized centered covariance identity

Remove dominant canonical Kraus polar carrier as prior notes. Physical local Kraus K0=√(I−Qloc), K_i i>0, Tr Qloc/2=p, ||Qloc||<=2p, normalized categories A0=K0/√(1−p), A_i=K_i/√p. Each category CP map has normalized trace1 on τ, but not TP in general. Let Mloc=nℓ total locations (write Mloc to distinguish Uhlmann observable later), D=2^n, q=D².

For any CP subchannel G with physical Kraus C_α, its normalized Choi (possibly subnormalized) satisfies
    ||J_G−G(τ)⊗τ||_2² = Tr J_G²−Tr G(τ)²/D.
The cross term is comparator purity because partial trace of J_G over reference is G(τ). For each Kraus pair α,β,
    Tr J_G² term = |Tr(C_α C_β†)/D|²,
    Tr G(τ)²/D term = ||C_β† C_α||_(2,τ)^2/q
                     = (1/q)Σ_{P input Pauli}|Tr(C_α P C_β†)/D|².
The latter equality is normalized Pauli Parseval; sum over all ordered Kraus pairs gives comparator purity. Thus in averaged forward relative-Kraus covariance transfer (proof in ARBITRARY_CPTP_POLYNOMIAL_CHOI_BETA_TWO Section2), initial label vector δ0 gives first purity and initial uniform label vector 1/q gives second. Gate full pair twirls diagonalize covariance and yield doubly stochastic label heatbath P as before, even for nonunitary relative operators. Local category factors L_uv are nonnegative 4×4 matrices of squared coefficient transfers defined there (embed in full label space by identity elsewhere).

Let u=q^-1/2 1 uniform Euclidean unit vector, v=(δ0−u/√q)/s0, s0=√(1−1/q), Π=I−|u><u|. Therefore expected centered HS² equals
    s0 <δ0,K_G v>,
where K_G is averaged ordered relative transfer summing only ordered Kraus pairs both in G. This avoids loose domination of a uniform collision baseline.

## 2. Bivariate count transfer and exact first exit

Choose integer typical count interval I=[k_-,k_+] with k_-=ceil(c_- n/a), k_+=floor(c_+ n/a), ln4<c_-<c<c_+. Let G be actual unnormalized CP subchannel keeping all Kraus paths with jump count in I, H=Λ−G CP. Physical trace expectation of H(τ)=Pr[Bin(Mloc,p) outside I]<=exp(−Ω(n/a)) by exact normalized category trace induction (full pair 1-design resets system average between noise layers), plus ordinary binomial Chernoff. G itself need not TP; no diamond bound on H inferred directly.

At one local site-time define polynomial transfer
    L(x,y)=(1−p)^2 L00+p(1−p)x L10+p(1−p)y L01+p²xy L11,
where x counts category1 in first history, y in second. Order all site-time factors physically (within each layer, any fixed site order, since unprojected local transfers commute) interspersed gate Markov factors P. Their product K(x,y) has K_G equal sum of coefficients [x^k y^l] for k,l∈I. Indeed exact paired physical Kraus weights factor at each location.

On complement of u, define K^perp as product with Π inserted after each local factor (gate P preserves both u and complement). There is exact first-exit expansion
    K(x,y) v = K^perp(x,y) v
              + Σ_{j=1}^{Mloc} K_>j(x,y) u · <u,L_j(x,y) Π K_<j^perp(x,y)v>,
(appropriate gate factors included before/after j; each gate itself cannot cause exit). This follows by inserting I=Π+|u><u| after each local multiplication, grouping all terms by first uniform projection, and leaving suffix unrestricted thereafter. Pure complement term has <δ0, .>=s0<v,.>. Exit terms can be bounded after summing typical coefficients using exact trace preservation of unconditioned local noise.

## 3. Exit terms telescope to binomial count boundaries

For one local factor's column b (local input Pauli P_b), its column sum equals by normalized HS completeness
    Tr(P_b† E_x P_b E_y)/2,
where E_x=K0†K0+x Σ_i>0 K_i†K_i=I+(x−1)Qloc, E_y likewise. Its average over uniform local Pauli b is (1+p(x−1))(1+p(y−1)) by Pauli twirl. Consequently exactly
    <u|L_j(x,y) Π = p² (x−1)(y−1) <w_j|,
with ||w_j||_infty<=C/√q (coordinate magnitude), since traceless column deviation coefficient is [Tr(P_b† Qloc P_b Qloc)/2−p²]/(p²√q), bounded by absolute C/√q using ||Qloc||<=2p. This works on full embedded label space; coordinates depend only local label. Crucially factor vanishes when either history variable set to1.

For each exit j, scalar after multiplying <δ0| is p² (x−1)(y−1) F_j(x,y), where
    F_j=<δ0,K_>j u> · <w_j,K_<j^perp v>.
We bound absolute coefficients of F_j by C/q times coefficients of a positive scalar polynomial g(x,y)^(Mloc−1).

Local norm bounds needed (in addition to previous entrywise upper): by direct expansions in prior companion, L00=I+Δ00 with every entry Δ00=O(p²); L10/01=T_rho+Δ_uv with T_rho nonzero-mark translation stochastic, every entry Δ=O(p); L11 every entry O(1). The latter signed difference bound follows from | |a+b|²−|a|² |≤2|a||b|+|b|², summing Kraus coefficients with Cauchy; a0−1=O(p²), identity jump scalar weight O(p²), B0=O(p). Local dimension4 fixed, so all induced ℓ1,ℓ2,ℓ∞ norms of Δ have same orders; L11 bounded. T_rho and I doubly stochastic, commute Π. Since ||Π||_(1→1)<=2, on complement the projected factor ℓ1 norm ≤w00=1+C p², w10=w01=1+C p, w11=C (large absolute C), using Π T_rho Π acts T_rho and perturbation norm ≤2||Δ|| acting complement. Every unprojected nonnegative factor ℓ∞ row-sum norm also bounded same weights; gates doubly stochastic norm1 in both. Initial ||v||1<=2.

For any fixed category choices prefix coefficient absolute <w_j,...v> ≤(C/√q) product of prefix weights; suffix <δ0,K_>j u>≤(1/√q) product suffix weights by positive row-sum bound (or ℓ∞ norm). Include exact physical category generating weights. Summing over choices and convolution of independent prefix/suffix coefficient index sets yields coefficientwise absolute bound
    |[x^k y^l] F_j| <= (C/q) [x^k y^l] g(x,y)^(Mloc−1),
    g=(1−p)^2(1+C p²)+p(1−p)(1+C p)(x+y)+C p²xy.
Constants uniform site j. Here g(1,1)=1+O(p²), total g(1,1)^(Mloc−1)=exp(O(Mloc p²))=1+o(1), since Mloc p²=Θ((n/a)p)→0. Normalizing g's four coefficients gives iid paired indicator law per location with each marginal Bernoulli p'=p+O(p²). Thus normalized coefficients of g^(Mloc−1) have marginal binomial counts mean ~c n/a. At either boundary k_-−1 or k_+, marginal probability ≤exp(−Ω(n/a)), exact Chernoff with fixed proportional deviations; same for l.

For ANY coefficient array f, sum over k,l∈I of coefficients of (x−1)(y−1)F equals four signed corner coefficients f_(k_-−1,l_-−1)−f_(k_+,l_-−1)−f_(k_-−1,l_+)+f_(k_+,l_+), by telescoping differences in both indices. Therefore after summing typical count box each exit's absolute scalar contribution ≤(C p²/q) exp(−Ω(n/a)). Sum all Mloc exits gives q-scaled absolute contribution
    ≤ C Mloc p² exp(−Ω(n/a)) <= exp(−Ω(n/a)).
This step uses physical count weights and exact first-exit factor, not conditioning on fixed counts; cancellation is across the typical count box. It handles arbitrary later returns from uniform to complement because suffix entirely unrestricted.

## 4. All-complement term: signed defect spectral clusters

We now bound typical coefficients of <v,K^perp v> uniformly at fixed k,l∈I, after dividing by physical independent count weights (then average weights ≤1). Given k,l, underlying category1 location sets S,T independent uniform subsets of respective sizes, overlap s, total one-sided events r=k+l−2s. Overlap probability ≤binom(k,s)(2l/Mloc)^s by conditioning S and union bound.

Expand local projected category factors on u^perp:
- 00 = I + projected Δ00 (op≤C p²).
- 10/01 = T_rho + projected Δ (op≤C p), T_rho stochastic nonzero translation.
- 11 = bounded projected defect (op≤C).
For each factor express as multiplier w0=1+C p², w1=1+C p, w2=C times probability-weighted mixture of good operation and normalized defect contraction (possibly signed, ∥∥₂<=1). E.g. (I+Δ)/w0 mixture chooses I weight1/w0, Δ/(C p²) weight C p²/w0. This is exact algebraic expansion (not CP/positive interpretation), with subsequent absolute bounds. Projected operators all act on complement, good translations commute Π; gate P contraction.

Let g_bad number of 00 defect choices, d_bad number of one-sided defect choices (replacing good translation). Common overlap always defect. Total good nonzero translation event count Gd =r−d_bad; total defect event count Bd=s+d_bad+g_bad; total events m=Gd+Bd=k+l−s+g_bad. Multiplier
    W_s=w0^(Mloc−k−l+s) w1^r w2^s.
Its expectation over overlaps <=1+O(k_max p) by same binomial union and exp(O(Mloc p²+k_max p)), k_max=k_+. Defect choices independent conditioned category sets.
Tail g_bad>=k_- has probability <=binom(Mloc,k_-)(C p²)^k_- <=(C' p)^k_-, because Mloc p/k_-=Θ(1). Every normalized factor contraction, amplitude≤1, so q-scaled weighted tail ≤exp(−Ωn) since k_- a>n ln4 slack.

On g_bad<k_-, m<=3k_max=o(n), and m n/ℓ=O(n²p)→0. Conditional on counts k,l,s,d_bad,g_bad and type counts, event set uniform m-subset by exchangeability of uniform S,T and independently chosen defects per category; deterministic local defect matrices homogeneous by type. Good nonzero translations may further sample their marks. Conditional time multiplicities and multiset of good marks/defect types per row, site assignments uniform and independent across rows by permutation symmetry (all configurations with fixed summaries equally likely); relax type counts in upper combinatorial enumeration at most constant^m overhead. For a row with NO defect, its averaged operator is translation T_j by nonzero marks on j distinct sites, obeys <v,T_j v>=−1/(q−1), ||T_j v||<=√(2/n) since j<=m<n eventually (ALL_PAULI_AND_UNITAL_POLYNOMIAL_WEAK). For a row containing any defect, projected product of local contractions has norm<=1 regardless site order, so its average norm<=1; no endpoint n^-1 factor claimed there. Independence of row site assignments after summaries permits averaging row matrices before multiplying. Local projected defects need not commute with each other; fixed site order fine, their operator norm bound uniform. Good translations on distinct sites commute with Π and all other local good translations.

Between distinct event times use P_gap on u^perp = Q_v + E_gap, Q_v=|v><v|, ||E_gap||≤κ^floor(gap/2), summable over positive gaps by root-audited constant brickwork spectral contraction. Initial/final gate stretches fix v. Expand Q/E cuts as earlier spectral-cluster bound. Each cluster:
(i) pure-good singleton time node contributes absolute 1/(q−1);
(ii) pure-good ≥2 time nodes contributes <=(2/n) product E-gap norms from both good endpoints;
(iii) any cluster containing defect row contributes <=product E-gap norms, no n penalty.
Let c1,c_g,c_d counts of three types, c=c1+c_g+c_d, c_d<=Bd, c1+2c_g<=Gd (events count≥time nodes). Count time multiplicity compositions, type summaries and Q/E splits ≤C^m. Choose increasing cluster starts ≤ℓ^c/c!, sum internal E-gap weights ≤H^m with H finite; relaxed timing constraints only overcount. Number site choices per time product binom(n,j)≤n^m (mark/type assignments handled by conditioning). Divide by binom(Mloc,m)>=Mloc^m/(2m!) since m=o(n), ℓ≫n. Thus each type contribution bounded, up to C^m, by
    (m!/c!) ℓ^(-(m−c)) (2/n)^c_g (q−1)^(-c1).        (B)

Set h=floor(Gd/2).
If c1=0, base choose c_g=h,c_d=Bd (even if impossible, upper sum over all permitted pairs), c_max=h+Bd, m−c_max=Gd−h. Base ≤(C m/Mloc)^h (m/ℓ)^(Gd−2h). Reducing c_g by j costs ratio ≤(m n/(2ℓ))^j, reducing c_d by j' costs ≤(m/ℓ)^j', using factorial ratio <=m^(j+j'). Double geometric sum bounded absolute since m n/ℓ→0. Thus all no-good-singleton terms ≤C^m(C m/Mloc)^h. For c1=1, c_g<=floor((Gd−1)/2), c_d<=Bd ⇒ m−c>=h; q-scaled contribution ≤C^m(m/ℓ)^h since m/ℓ<1 and q/(q−1)<=2. For c1>=2, q-scaled contribution ≤C^m/q since factorial/time factors <=1 and (2/n)^c_g<=1. Summing possible counts contributes at most C^m absorbed. This proves conditional absolute amplitude bound
    |E amplitude| <= C^m[(C m/Mloc)^h + (C m/ℓ)^h/q + 1/q²]
(with enlarged constants; h=0 allowed). More precisely E absolute over expansion terms after averaging row site assignments, sufficient to bound absolute overall. No positive baseline here because start/end v and all matrices projected.

Finally d_bad+h >=floor(r/2)=floor((k+l)/2)−s. Erased/defect choices probability ≤binom(r,d_bad)(C p)^d_bad by union. Overlap s paid (C p)^s binomial factors because l/Mloc=Θ(p). m/Mloc=O(p), m/ℓ=O(np). Summing weighted amplitudes over d_bad,s and ghost counts g_bad<k_- as in companion: no-singleton term ≤C^(k+l)(C p)^floor((k+l)/2), exactly1 singleton q-scaled ≤C^(k+l)(C np)^floor((k+l)/2), ≥2 singleton q-scaled ≤C^(k+l)/q. All constants per event, not O(log n) extra entropy. After q scaling and above-cutoff slack all terms exp(−Ωn), since floor((k+l)/2) a≥ c_-n−o(n), a−ln n≥a/2, k+l=o(n). Include ghost tail exp. Thus all-complement contribution q-scaled abs exp(−Ωn) uniformly k,l∈I. Average with physical pair count weights total≤1. If m=0 case impossible for positive k,l since common/single-side category events all counted as either defect/good; trivial amplitude bound if needed.

## 5. Centered suffix error conclusion

Combine Sections3–4 in exact first-exit identity and centered purity expression:
    q E ||J_G−G(τ)⊗τ||_2² <= exp(−Ω(n/a)).
Cauchy-Schwarz dimension q and Jensen imply expected trace norm same exponential scale (halve constant). Tail H positive CP has Choi trace Tr H(τ), also H(τ)⊗τ trace same, so
    ||J_Λ−Λ(τ)⊗τ||_1 <= ||J_G−G(τ)⊗τ||_1+2 Tr H(τ).
Expected tail exp(−Ω(n/a)), giving (A). **No** assumption atypical tail diamond small; it is paid only in normalized Choi trace, and next prefix upgrades actual FULL CPTP suffix. Exact restart comparator uses Λ(τ) rather than τ, removing polynomial nonunital output bias from witness.

## 6. Short nonunital prefix with large θ

Choose b=b_n→∞ slow with b a/n→0, n² p a b^11→0, n² p b^21→0, b<=n^1/100, possible under theorem conditions. Let T=ceil[b/(np)]=o(t), ℓ=t−T same entropy slack. Use the exact prefix-only rare amplification/trace-corrected active-bin surrogate of ARBITRARY_CPTP_POLYNOMIAL_FULL_BETA_THREE Sections2–3, with δ=b^-2, original count ~b³, cutoff2b³, B=ceil(b^12) bins, m=floor(T/B)~1/(np b^11), ε=b^-5. All prior approximation errors remain o(1): amplification O(bδ), bad patterns O(b^6/B+b³B/T), per-bin one-copy correction O(b³ε). One-copy concentration needs m ε²/n→∞, now guaranteed by n² p b^21→0. Previously stronger m≫n² was used only for constant-θ active operator smoothing; not needed for one-copy concentration or binning. Effective active count mean~b, zero probability→0. Active maps CPTP with I-output upper (1+2ε)I on good one-copy event. All independence as preceding note.

Align ACTUAL full suffix Λ and R_(Λ(τ)) Stinespring on Bell. Positive witness M<=4I, Trτ M<=||J_Λ−Λ(τ)⊗τ||_1 as earlier. By (A) and Markov suffix-good Trτ M<=exp(−c0 n/a) w.h.p., c0>0 fixed. In prefix selected active bin, outside adjoint maps keep M'<=4 and TrτM'≤(1+2ε)^(2b³)Trτ M≤C exp(−c0 n/a). Raw active adjoint between backward ideal suffix conjugates Tmap† normalized Choi traceless, fresh stretch L=Cn CP mean ≤μ I with μ≤C Trτ M'≤C exp(−c0 n/a), PSD sample bound8. This is exactly prior FULL_BETA_THREE Section4 including factorization by common outer ideal unitary and trace correction term≤2ε Trτ M'.

Use large Chernoff θ=c0 n/(16a), so 8θ=c0 n/(2a). Scalar secant conditional matrix mgf≤exp[g]I, g=μ(e^(8θ)−1)/8≤C exp(−c0 n/(2a)). Golden–Thompson iteration over j retained samples in L-spaced residue gives E Tr exp(θ Σ X)≤D exp(jg). Markov threshold of avg op 2g/θ + C n/(θ j), failure exp(−Ωn). Since θ~n/a→∞, threshold exp(−Ω(n/a))+O(a/j). Each residue j>=m/(2L), union all residues incurs negligible failure; restore discarded L rows cost O(L/m). Our choice b ensures a L/m=O(n² p a b^11)→0. Hence selected active bin expected adjoint op o(1) uniformly suffix-good; TP correction low norm, outside adjoints contract op. Averaging all surrogate patterns and paying bad probabilities/diamond approximation gives E_prefix ||Π† M||op→0 on suffix-good. Else bound4, failure→0. This is a full physical prefix, no extra control over gates/noise or conditioning in actual circuit.

Uhlmann pointwise complete bound
    ½||ΛΠ−R_(Λ(τ))||diamond <=||Π† M||op^(1/2)
because replacer composed with TP prefix unchanged. Jensen/Markov yields convergence0. Actual restart uses Φ(τ)=ΛΠ(τ); its trace distance from Λ(τ)≤same full diamond bound by evaluating τ, so triangle gives actual restart0. Minimum also0. Companion ARBITRARY_CPTP_POLYNOMIAL_CHOI_BETA_TWO gives E||J_Λ−I/q||_1→0 under n²p→0, hence Λ(τ)→τ by marginal, and d_τ→0 too. Carrier final unitary preserves τ. Below threshold earlier companion uniform all-replacer lower via heavy rank and subexponential output cap, so all distances→1. Leading entropy coefficient exact since S(J_N)=p(a+O(1)).

## 7. Scope and prior

This is genuine arbitrary CPTP near-unitary polynomial weak cutoff, all fixed β>2, native 1D local exact designs, with strong complete reference conclusion. Additional condition n² p a→0 explicit, no β<=2 claim. The pivotal new centered generating-transfer first-exit/telescoping step is specific to TP canonical effects and typical count box, not generic Choi-to-diamond. Prior BHH, Mele complete mixing v2, Dalzell measured white noise as previously credited. Historical priority and external verification unconfirmed. AI-assisted mathematical research.
