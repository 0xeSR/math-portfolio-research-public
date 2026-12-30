# Non-Clifford local Haar: nominal supplied-entropy critical center rigorously fails

Candidate, independent audit pending. Scope: n even qubits (or any fixed even local dimension d with balanced Hermitian involution X), arbitrary deterministic full-pair matchings per layer, independent Haar two-site gates, stochastic fixed local X fault probability p=n^-beta at each site after each ideal layer, beta>0, a=ln(1/p), M=nt, mu=Mp, w=sqrt(n a), D=d^n, q=D². For qubits X is standard Pauli X. No spatial locality restriction required, since the construction uses only two adjacent layers and one selected site per fresh gate. For t tuned by supplied entropy
  M h(p)=2n ln d+ z w+o(w), z fixed,
the optimal-replacer half diamond distance, restart half diamond and tau-replacer half diamond all tend to ONE in circuit probability. More quantitatively the same holds whenever
  M h(p) <= 2n ln d + (c_d-o(1)) mu
with any fixed c_d<c_def(d), assuming mu~2n ln d/a (or more generally mu a~2n ln d), where
  c_def(d) = (1/4) E_Haar[(1+g)ln(1+g)+(1-g)ln(1-g)]
           >= 1/[4(d^4-1)],
  g = tr_normalized(A U† A U), A=X⊗I.
For qubits c_def>=1/60. This proves a nonzero O(n/ln n) critical-depth entropy correction is necessary even for genuinely continuous Haar gates, not just exact duplicate Pauli labels. It does not identify the actual sharp correction or its achievability. Earlier exact Clifford critical profile is a separate result. No historical novelty claim.

## 1. Exact local Kraus rotation

Group ordinary time into disjoint consecutive pairs of layers, dropping at most one unpaired layer from the construction but retaining that layer with its original noise. For each even row matching gate U, choose deterministically one of its two physical sites, and put A=X⊗I (or I⊗X if other site). The noise on this site immediately before U (after preceding odd row) and immediately after U is a local random-unitary composition with Kraus operators
  K0=(1-p) U,
  K2=p A U A,
  Ka=sqrt(p(1-p)) U A,
  Kb=sqrt(p(1-p)) A U.
Apply an environment unitary mixing Ka,Kb into
  K+ = sqrt(p(1-p)/2)(U A + A U),
  K- = sqrt(p(1-p)/2)(U A - A U).
This preserves the exact CP map for every fixed gate. Define normalized-trace scalar weights lambda_i=tr(K_i†K_i), where tr(I)=1. Then lambda0=(1-p)^2, lambda2=p², lambda±=p(1-p)(1±g), with B=U† A U, g=tr(A B) real, C=(AB+BA)/2 Hermitian. The effects are K±†K±=p(1-p)(I±C). All lambda nonnegative and sum1. For Haar, g=±1 has probability zero (the orbit is continuous); the zero weight/outcome convention is omit its Kraus operator.

The other site's pre/post local X noise is left as two ordinary Bernoulli unitary branches, outside this selected-site block. This is exactly possible because noise maps on different sites commute before U and commute after U: full pair step is N_other_after ∘ (N_selected_after ∘ Ad_U ∘ N_selected_before) ∘ N_other_before. In global physical order the preceding odd ideal row is retained before all grouped even-row pair steps. Disjoint spatial pairs commute, so they can be listed serially in any deterministic order. Every Haar even-row U is fresh independent of all earlier physical operations in this serial listing. The number of rotated blocks is B_count=(n/2) floor(t/2)=M/4+O(n). For beta>0 at critical depth t~2ln d/(pa)->infinity, so B_count/M->1/4. All residual faults are unitary Bernoulli branches with their physical probabilities as weights; nojump and double-jump in rotated blocks also unitary after scaling.

## 2. Exact Haar averaged conditional scalar effect

For every bounded measurable scalar f on [-1,1],
  E[C f(g)] = E[g f(g)] I.
Proof: B is Haar-uniform orbit of the balanced involution A. For any unitary V commuting with A, replacing B by V B V† preserves its law and g, sends C to V C V†. Thus E[C f(g)] commutes with full centralizer U(d²/2)×U(d²/2), so lies in span{I,A}. Next choose V with V A V†=-A (exists because A balanced). Replacing B by B'=-V B V† also preserves its orbit law, since -B is unitarily conjugate to B. This transformation preserves g: tr(A(-V B V†))=-tr(V† A V B)=tr(A B). Also C'=V C V† because V A V†=-A. Thus the expectation commutes with the sign swap V, annihilating its A coefficient. Normalized trace tr C=g fixes scalar. This holds for complex-valued bounded f by linearity.

Consequently for every real Fourier parameter u,
  E_U sum_i lambda_i^(-i u) K_i†K_i
      = E_U sum_i lambda_i^(1-i u) I.
For i=0,2 individual effects scalar; i=± use identity with bounded f(g)=lambda±^(-i u). This is exact and needs no integrability of singular real powers. At zero weights omit the term, which has zero effect. An ordinary Bernoulli unitary branch family has the identical scalar identity without Haar averaging. Ideal gates have one unitary Kraus and weight1.

## 3. Annealed actual branch self-information is an independent scalar sum

For a fixed full gate realization g, let h range over sequences selecting one Kraus from each local block (ordinary branch, rotated block, noiseless unitary). Write its matrix product K_h in physical order, Choi branch mass P_g(h)=tr_global(K_h†K_h), where tr_global=Tr/D. These masses sum1 by TP and are the actual probabilities of the chosen environment Kraus measurement on maximally entangled input. Assign scalar weight w_g(h)=prod_block lambda_selected, summing1 over h even though P_g(h) need not equal w_g(h). Let I_g(h)=-ln w_g(h). Define joint law by sample independent random gates, then sample h from P_g.

Its characteristic function equals that of independent scalar variables: for each rotated block independently draw Haar U and a scalar symbol i with probabilities lambda_i(U), and take -ln lambda_i(U); for each ordinary fault independent Bernoulli self-information, for ideal unitary zero. Indeed the Fourier transform is average of tr_global(sum_h K_h†K_h prod lambda_i^(-i u)). Working backward through the serial block list, the last block's weighted effect averaged over its independent fresh U is scalar times identity by Section2. For ordinary faults or ideal gates same scalar recursion works exactly; iterate to first block. This proves characteristic function factorization without any assumption of actual branch independence or conditional maximally mixed state. Independence of even-row gate draws is sufficient; odd gates can even be arbitrary fixed or independent. No claim of quenched factorization; annealed concentration below suffices.

## 4. Entropy deficit and concentration

For one rotated block, its scalar information mean averaged over U is
  H_rot = 2 h(p) - p(1-p) E F(g),
  F(g)=(1+g)ln(1+g)+(1-g)ln(1-g).
Direct substitution of lambda0,lambda2,lambda± proves this identity, including zero-prob terms by limit. F(g)>=g² for |g|<=1 because F(0)=F'(0)=0, F''(g)=2/(1-g²)>=2. Haar adjoint on traceless Hermitian matrices in local dimension m=d² has isotropic second moment, hence E g²=1/(m²-1)=1/(d^4-1). Explicitly, the covariance E |B)(B| on traceless HS space is I/(m²-1) because the Haar adjoint representation there is irreducible, and ||A||_2,tr=||B||_2,tr=1. Equivalently apply standard Haar two-copy twirl. Therefore total annealed information mean
  E I = M h(p) - B_count p(1-p) E F(g)
      = M h(p) - [c_def(d)+o(1)] mu.
All independent scalar contributions have variance summing O(Mp a²)=O(mu a²). To see rotated terms uniformly, nojump lambda0 near1 gives information O(p); double jump lambda2=p² gives contribution O(p² a²); lambda±=p(1-p)x with x=1±g in [0,2], so lambda±(ln lambda±)² <=C p[a²+x ln²x], uniformly because x ln² x bounded on [0,2]. Ordinary Bernoulli same O(p a²). For polynomial p, a=Theta ln n, mu~2n ln d/a and mu/w~sqrt(n)/a^1.5->infinity. Thus Var(I)/mu²=O(a²/mu)->0. Under supplied entropy condition of theorem, there exists c>0 such that joint probability I<= ln q - c mu tends one by Chebyshev. This argument also handles any fixed positive entropy excess less than c_def mu as stated.

## 5. Heavy-rank lower for every replacement despite nonunitary rotated Kraus

For each gate realization, define H_g={h:I_g(h)<=ln q-c mu}. Since assigned scalar weights sum1, |H_g|<=q exp(-c mu). Let P_g^span be orthogonal projector onto span of vectorized Kraus vectors |K_h>>/sqrt(D), h∈H_g, in normalized Choi space. Its rank <=|H_g|. Actual Choi matrix J_g=sum_h |K_h>><<K_h|/D gives Tr(P_g^span J_g)>=sum_(h∈H_g) P_g(h). The annealed joint heavy probability tends one, so by Markov this conditional Choi mass tends one in circuit probability. This is exact Kraus-span counting; no use of normalized Choi eigenvectors or scalar branch weights as physical probabilities.

Original channel is unital, so output marginal Tr_reference J_g=tau=I/D for every g. Let arbitrary replacement sigma be any output state, possibly chosen depending on all gates. Set Q its eigenspace with eigenvalues >exp(c mu/2)/D; rank Q<=D exp(-c mu/2). Put R=I-Q on output and E=(R⊗I) P_g^span (R⊗I), a valid effect. Uniformly in sigma, Tr[(Q⊗I)J_g]<=exp(-c mu/2), and gentle projection bounds ||J_g-(R⊗I)J_g(R⊗I)||_1<=2 exp(-c mu/4). Hence Tr(E J_g)>=heavy_mass-2exp(-c mu/4). Comparator Choi sigma⊗tau has compressed operator <=exp(c mu/2)/q I, so Tr[E(sigma⊗tau)]<=rank(P_g^span) exp(c mu/2)/q<=exp(-c mu/2). By the trace-distance variational bound,
  (1/2)||Phi_g-R_sigma||_diamond >= (1/2)||J_g-sigma⊗tau||_1
     >= heavy_mass -2 exp(-c mu/4)-exp(-c mu/2).
This lower is uniform all sigma including circuit-dependent, tends one in probability, and trivially no half diamond distance exceeds one. Unitality also makes restart comparator tau.

This proves a positive deterministic second-order delay for general Haar local weak-noise forgetting at the nominal supplied entropy critical center. It does NOT assert that c_def is the sharp correction: only a disjoint subset of adjacent pre/post fault overlaps is compressed. The full non-Clifford correction likely involves larger local Kraus Gram clusters and remains open. Primary standard ingredients: Kraus unitary freedom, Haar adjoint second moment, Choi rank/gentle measurement. Compare prior Mele et al fixed-noise O(log n) and our exact Clifford local duplicate profile; no historical novelty claim.

