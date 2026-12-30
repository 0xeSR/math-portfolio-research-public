# Exact full unital entropy cutoff at and slightly beyond p≈n^-2

This sharpens the β>2 theorem for arbitrary unital qubit noise. Same periodic even full pair independent Haar/exact-design circuits (or bounded-coverage full-matching graphs by preceding extension). Let p=1−λmax normalized Choi, a=ln1/p=o(n). Assume
    R_n=n²p=o(ln n).
Then if t p a→c∈(0,∞), c≠ln4, min/full actual-restart half diamond→1 below ln4,0 above. In particular p=κ/n² for **every fixed κ>0** is covered, and p=(ln n)^γ/n² for fixed γ<1. No arbitrary nonunital conclusion here, no p n²∼ln n or larger claim.

Two simple but consequential refinements: spectral cluster geometric ratios may grow subpolynomially (cost o(n) entropy); physical prefix only needs ONE singleton-fault bin, not all faults in distinct bins, because all other actual Pauli faults are unitary when conditioned.

## 1. Relax pair-dominance ratio

For typical k~Θ(n/a), suffix ℓ~Θ(1/(p a)), cluster ratio in SPECTRAL_CLUSTER_BETA_TWO and ALL_PAULI_AND_UNITAL_POLYNOMIAL_WEAK is O(k n/ℓ)=O(R_n), which need not vanish. In no-good-singleton count geometric sum over at most r<=k terms can be bounded
    Σ_{j=0}^r C_R^j <= (r+1) max(1,C_R)^r
with C_R=O(1+R_n), replacing former absolute bound2. This incurs exp[O(k ln(2+R_n))] multiplier. Under R_n=o(ln n), a=2ln n−ln R_n (exact when R>0), hence ln(2+R_n)=o(a); k ln(2+R_n)=o(n). If R extremely small, same obvious bound. Also ℓ≫n, k/ℓ=Θ(np)→0, and a−ln n≥a/3 for large n (since a>=2ln n−ln ln n+o(1)). Singleton cluster weighted errors still exp(−Ωn) after overlap summation. Thus above entropy c>ln4, the relative-unitary covariance and spectral proof gives conditional typical-count Choi trace error ≤exp(−Ωn), exactly as HAAR_POLYNOMIAL_WEAK_BETA_TWO, with this additional o(n) entropy cost. Arbitrary Pauli marks odd differences as previous (ratio uses m<=2k), lower proper binomial rank unchanged. Unital qubit canonical rotations reduce to Pauli noise exactly, no approximation.

## 2. Prefix with at least one long singleton-fault bin

Choose b=b_n=min[(n/a)^1/2,n^1/10]→∞, T=ceil[b/(np)] so expected faults ~b and T/t=O(b a/n)=o(1). Let
    s_n=sqrt(ln b/(1+R_n)),   m=ceil(n s_n).
Then s_n→∞: if a<=3ln n, log b=Θ(ln n) and R_n=o(ln n); if a>3ln n, R_n<n^-1 and log b→∞. In either case R_n=o(log b). Also singleton bin expected fault count λ=n m p=(1+o(1))R_n s_n satisfies λ=o(log b) (since R_n s_n<=sqrt(R_n log b)), and m/n→∞. Partition prefix into B=floor(T/m) disjoint full bins (remainder ignored for selection only; its actual faults conditioned as outside). Because λ=o(log b) and b→∞, B~b/λ→∞ (for extremely small λ also true).

Each bin independent fault indicators, probability exactly one location fault
    w=(n m) p(1−p)^(nm−1) = λ exp(−λ+O(λ p+p)) = (1+o(1)) λ e^-λ.
Here λ p→0 since λ=o(log b)<=O(log n), p tiny. Expected singleton bins B w~b e^-λ→∞. Probability none≤exp(−B w)→0. No need all bins distinct occupancy or total fault count cutoff! Select first singleton bin if exists (selection depends only independent noise indicators, not gates). Conditional on chosen bin and all fault indicators/sites/marks outside it, and its unique fault SITE and mark, the row inside selected bin uniform among m: exactly-one Bernoulli homogeneous locations product law; selection event for earlier bins independent of its row. Outside faults may be arbitrary number and overlapping but are conditioned unitary Pauli insertions. Outside gates fixed, adjoint propagation of suffix witness through them preserves positivity, norm and trace exactly, independent chosen bin gates. Thus same one-fault-bin backward smoothing from HAAR_POLYNOMIAL_WEAK_BETA_TWO applies even though other bins may contain many faults.

Suffix actual Λ replaced by normalized typical-count CPTP Λ_good (discard atypical total independent probability o(1) directly diamond, valid Pauli unitary mixture), Uhlmann witness M trace exp(−Ωn) w.h.p., positive bounded4. Large θ∼n matrix Chernoff in selected bin with fresh moment gap spacing L=C n gives expected op bound exp(−Ωn)+O(L/m)=o(1), since m/n=s_n→∞. Average over outside fault patterns and gate draws by convexity, no singleton failure cost≤4. Complete prefix+suffix Uhlmann bound, actual Pauli channel unital restart τ, proves upper. Uniform any-comparator lower from heavy support rank and spectral trim unchanged. Exact leading entropy coefficient.

For arbitrary fixed local dimension d and Pauli/Weyl unitary noise (not all unital d>2 channels necessarily random unitary), same covariance/translation proof with q=d^(2n) gives threshold 2ln d, provided bounded-coverage full matchings give L=O(n), summable gap. For qubits arbitrary unital via canonical form. Nonunital outside conditional paths not unitary; a separate canonical Kraus bin splitting mechanism would be needed. AI-assisted research, no historical priority claim.
