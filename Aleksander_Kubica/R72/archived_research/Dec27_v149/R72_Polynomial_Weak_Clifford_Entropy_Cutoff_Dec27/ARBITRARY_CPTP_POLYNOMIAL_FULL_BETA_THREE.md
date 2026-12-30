# Arbitrary CPTP polynomial weak full-diamond entropy cutoff p=o(n^-3)

Companion to ARBITRARY_CPTP_POLYNOMIAL_CHOI_BETA_TWO.md. Native periodic 1D even alternating full pair independent Haar/exact two-design gates, homogeneous arbitrary qubit CPTP N_n, normalized Choi impurity p=1−λmax, a=ln1/p=o(n), n³p→0. If t p a→c∈(0,∞), c≠ln4, minimum over all replacement half diamond, half diamond to actual restart Φ_t(τ), and half diamond to τ all tend in probability to1 below ln4,0 above. Exact leading entropy cutoff t*=ln4/S(J(N_n)), includes genuinely nonunital ordinary diminishing amplitude damping (p=γ/2). No fixed/poly β<=3 complete result for arbitrary CPTP; Choi-only p=o(n^-2) already proved. Upper proof uses independent short physical noisy prefix, rare-fault amplification ONLY in that prefix, and nonunital trace-corrected active-bin operator smoothing. This avoids applying enormous-time rare binning argument to full polynomial depth.

## 1. Suffix Choi and Uhlmann witness

Assume c>ln4, set prefix length T as below o(t), suffix Λ of ℓ=t−T so ℓ p a→c. Choi theorem companion gives E||J_Λ−I/q||_1→0 (carrier unitaries harmless; work in removed carrier frame for entire circuit). Align Λ,Rτ Stinespring isometries on normalized Bell by Uhlmann as in HAAR_POLYNOMIAL_WEAK_BETA_THREE Section3: M=(V−W)†(V−W) positive<=4I with Trτ M<=||J_Λ−I/q||_1, suffix-dependent only. Pointwise for ANY prefix CPTP Π,
    ½||(Λ−Rτ)Π||diamond<=||Π†M||op^(1/2).
This remains true nonunital; RτΠ=Rτ by TP. Need E_prefix op witness≤C Trτ M+o(1), uniform M independent prefix.

## 2. Choose short prefix and amplify canonical jumps only there

Choose b=b_n→∞ sufficiently slowly so b a/n→0, n³p b^12→0, and b<=n^(1/100), possible under assumptions (e.g. min[(n/a)^1/2,(n³p)^−1/24,n^1/100]). Set T=ceil[b/(np)], expected physical jump impurity volume nTp=b+o(1), T/t=O(b a/n)→0. After removing dominant polar carrier from N_n with full pair gate rotations, use earlier ALL_QUBIT_CPTP_ULTRAWEAK_PROFILE amplification but now δ=b^-2, A=δ/p→∞. Canonical amplified fault M_n CPTP with active weight θ=1−F_e(M_n)=δ+O(δ²) and rare approximant Ntilde=(1−p/δ)Id+(p/δ) M_n, one-site diamond difference O(δ p). Proof unchanged (A Q<=2δ, Taylor no-jump, jump trace orthogonality), constants uniform. Full prefix difference deterministically <=C nT δ p=O(b δ)=O(1/b)→0. Thus we can smooth using approximated rare-fault prefix and transfer by diamond norm (adjoint op difference on M bounded by4 times diamond).

Original stochastic fault probability r=p/δ=p b², expected original count K_orig=nT r=b³+o(1), so K_orig<=ceil(2b³) with probability→1 by variance. Partition T rows into B=ceil(b^12) equal bins m=floor(T/B) and remainder<B. Here
    m~1/(np b^11),     m/n²→∞.
Given count k<=2b³, faults uniform k-subset, probability any same-bin pair or remainder ≤2k²/B+kB/T=o(1), because b→∞, m≫n² and b<=n^1/100. Conditional distinct good bin pattern and assignment of a site to each original fault bin, their row locations independent uniform within bins. Original pattern independent gates. This only uses prefix with poly(b) expected number of original rare events, unlike full entropy-depth amplification count polynomial in n.

## 3. Replace one original fault per bin by mostly-identity CPTP mixture

Recall NONUNITAL_RARE_CPTP_FAULT_PROFILE: write Kraus K_i of fixed current amplified M_n as c_i I+L_i traceless, F=Σ|c_i|²=1−θ, normalized traceless CP Tmap=θ^-1Σ L_i·L_i†, cross C=Σ bar(c_i)L_i. Exact M_n=F Id+θ Tmap+cross(C), normalized Choi Tmap trace1 on traceless sector, Tmap(I),Tmap†(I)<=2I, ||C||<=sqrt2 uniform even θ→0. In bin of m layers, fixed fault site, fault row uniform, use ideal bin prefix V_r and V_m whole bin. One original-fault averaged map exactly Ad_(V_m)[F Id+θ bar Tmap+cross(bar C)], where bar denotes average conjugation by V_r†.

For trace-fixing and cross concentration choose ε=b^-5. Each full ideal layer exact 1-design on all sites, so conjugated bounded traceless site Hermitian H by V_r has conditional mean0 after each next fresh layer. Matrix secant/Golden–Thompson martingale proof in cited note yields failure ≤C D exp(−c m ε²) for norm average >ε, uniformly site and H among real/imag C, Tmap†I−I,Tmap(I)−I. Union all n sites and B bins, polynomial factors: tends0 because m≫n², b<=n^1/100 ⇒ m ε²/n≫n/b^10→∞. On good one-copy event for each site/bin,
    ||bar C||<=2ε, ||bar Tmap†I−I||<=ε, ||bar Tmap(I)−I||<=ε.
Set E=I−bar Tmap†I/(1+ε) positive<=2εI; define
    hat T=bar Tmap/(1+ε)+Rτ^E,  Rτ^E(X)=Tr(EX)τ.
Hat T CPTP, ||hat T−bar Tmap||diamond<=3ε, hat T(I)<=(1+2ε)I. On failure choose hat T=Rτ fallback. Thus one original-fault bin approximated by CPTP mixture Ad_(V_m)(F Id+θ hat T), diamond error≤7ε on good event. On patterns k<=2b³, telescope CPTP difference cost≤7kε=O(b^-2)→0. Bad patterns deterministic mass o(1), one-copy global bad gate event probability o(1), so expected diamond from actual approximant prefix to surrogate completed mixture is o(1) (keep original conditional channel on bad patterns). Original prefix amplification error also o(1).

Expand CPTP surrogate bin mixtures into independent active Bernoulli indicators probability θ per original event, inactive maps ideal unitary. Abstract active count =Bin(nT,r θ), mean≈b (r θ=p(1+Oδ)), so zero active probability→0. Discarded bad original pattern mass remains o(1) independently. Thus on high-weight patterns there is at least one active bin, total original bins≤2b³.

## 4. Smooth bounded witness through one active CP bin

Condition on fixed good original pattern, chosen nonempty active bin subset, chosen site per original bin, and all gate choices outside one selected active bin. Gates inside selected bin independent. Consider adjoint evolution of positive M through later/outside bins before selected bin in backward direction: adjoints of all CPTP surrogate maps preserve positivity and norm≤4. On outside one-copy good events, each physical bin map sends I<=(1+2ε)I (inactive ideal), unitary interleavings same, so input observable M' to selected bin adjoint has
    Trτ M' <=(1+2ε)^k Trτ M <=(1+o(1)) Trτ M.
This follows by trace duality applying corresponding forward maps to τ; no exact unitality assumed. Outside one-copy failure probabilities handled overall union bound; do not condition selected bin on its success for concentration.

Selected active bin's physical map Ad_(V_m) hat T. Raw bar Tmap version adjoint on M' can factor out common ideal unitary as follows. Write W_r=U_m...U_(r+1) ideal suffix, V_m=W_r V_r. Raw physical one-fault average of Tmap inserted after row r is avg_r Ad_(W_r) Tmap Ad_(V_r); its adjoint equals
    Ad_(V_m†) [ avg_r Ad_(W_r) Tmap† Ad_(W_r†)(M') ].
The outer ideal conjugation preserves op norm, important because Ad_(V_m†)(M') itself depends on selected bin gates; use independent BACKWARD suffix samples inside brackets. Tmap† CP has normalized Choi trace1 and traceless Kraus (adjoints of traceless), Tmap†(I)<=2I. In spacing L=Cn fresh stretches the same full second-moment gap/CP twirl upper gives conditional mean of PSD sample X_r=Ad_(W_r) Tmap† Ad_(W_r†)(M') bounded by
    (1+δ')R0(M')<=C Trτ M' I, δ'<=q^-1.
This uses normalized Choi traceless support and mean op error q^-2, no unitary Tmap. Sample norm≤8 since M'<=4I. Backward prefix/suffix conditional independence exactly as in HAAR_POLYNOMIAL_WEAK_BETA_THREE. Matrix secant mgf with constant θ_mgf=1/8 and Golden–Thompson yields class-average op≤2 C Trτ M'+O(n/j) except e^-Ωn probability, where j>=m/(2L). Union residues, restore discarded rows cost O(L/m). Thus expected op of raw bin adjoint <=C' Trτ M'+O(nL/m)+o(1)=C' Trτ M'+o(1), because m≫n². This bound uniform normalized Tmap and M' conditional outside.

Trace-fixing correction in physical map Ad_(V_m) hat T contributes adjoint
    (Rτ^E)† Ad_(V_m†)(M') = (Trτ M') E <=2ε (Trτ M') I
on its one-copy good event. Scaling raw by 1/(1+ε) cannot increase norm. On selected-bin one-copy failure use fallback CPTP bound≤4 and pay its tiny probability, without conditioning Chernoff on failure/success. Hence expected selected active bin adjoint op≤C'' Trτ M'+o(1). Earlier/outside adjoints (after selected in backward evolution) CPTP unital adjoints contract op, no trace condition needed. All chosen pattern, site and outside gate choices independent of selected bin's draws before conditioning outside. We may average conditional expected bounds over them. Bad original patterns, zero active, outside one-copy global failure cost≤4 times their o(1) total weight. Norm convexity for averaged surrogate prefix adjoint yields
    E_prefix ||Π_surrogate† M||op <= C''' Trτ M+o(1)
uniform M positive≤4 independent prefix. Transfer original prefix via expected diamond approximations from Sections2–3. No generic trace→op claim for nonunital channels; we used near-unital surrogate bins and one active time-randomized fault.

## 5. Complete cutoff and scope

Take expectation over suffix M, Trτ M→0 in expected by companion Choi theorem. Uhlmann pointwise half diamond and Jensen give E½||Φ_t−Rτ||diamond→0 above entropy threshold, Markov. Actual restart output from τ also tends to τ in half trace (evaluate probe τ), so actual-restart distance→0 by triangle. Below threshold companion Section4 uniform all-replacer lower→1 in probability, so dτ and actual-restart also→1. Leading S(J)=p(a+O(1)), exact t*=ln4/S(J). This is all qubit CPTP, not only unital or fixed stochastic fault model. Polynomial β>3 genuinely new scoped extension relative superpoly weak proof. Choi-only upper covers β>2; unital complete β>2 separate. No β<=3 arbitrary CPTP complete claim, no Gaussian polynomial window.

Prior BHH fixed-order gap, Uhlmann and concentration machinery as previous; Mele v2 complete weak-noise lattice coarse O(1/p), Dalzell measured white noise direct prior. New ingredients are nonunitary covariance domination (companion) and short physical prefix rare amplification/trace-corrected active operator smoothing. Historical novelty and external review remain unconfirmed. AI-assisted research.
