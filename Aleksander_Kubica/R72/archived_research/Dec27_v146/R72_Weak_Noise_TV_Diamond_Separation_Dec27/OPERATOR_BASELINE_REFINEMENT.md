# Refined complete entropy-budget converse at weak nonunitality

2026-12-27. Supplement to PROOF_NOTE.md; same arbitrary gate scope. Strengthens one-log-dimension rank bound to two-log-dimension reference-complete threshold.

Let c=||N_chan(I_d)||op≥1 by trace preservation. For each physical depth layer, N_chan^⊗N(I_D)≤c^N I_D (tensor PSD order), and arbitrary preceding unitary preserves I_D. Iterating positivity gives actual Bell output marginal baseline
    σ_B=Φ(I_D/D)≤c^(Nt) I_D/D,
with D=d^N. For any α>0, Choi spectral projection Q=1_{J≥e^(−αN)} obeys e^(−αN)Q≤J, so
    Tr_R Q≤e^(αN) σ_B≤e^(αN)c^(Nt) I_B/D.
For any density comparator ω,
    Tr[Q(ω⊗I_R/D)]≤||Tr_R Q||op/D≤exp[−N(2ln d−t ln c−α)].
As in original entropy proof, Tr QJ≥1−t H_env/α. Therefore exact deterministic lower
    Δ≥1−t H_env/α−exp[−N(2ln d−t ln c−α)]
for any α>0, informative when α<2ln d−t ln c. No Choi rank condition, comparator ω arbitrary even selected after gates.

For weak AD strength γ→0, c=1+γ and H_env=h(γ). If t h(γ)=O(1), then t ln(1+γ)≤tγ=O(1/ln(1/γ))→0. Consequently for every fixed α<2ln2 eventual exponent positive and exact bound asymptotic 1−t h(γ)/α−o(1). Constant complete error ε requires asymptotic entropy budget at least 2(1−ε)ln2 per qubit under weak nonunitality in bounded-budget regime.

Strong converse using AD trajectories: suppose γ_N→0, L=N t, L γ→∞, limsup t h(γ)<2ln2. Pick fixed δ>0 such that (1+δ) limsup t h(γ)<2ln2, and q=(1+δ)γ≤1/2 for large N. By original exact conditional Kraus-jump Chernoff, subnormalized Choi operator J_H formed by paths with ≤Lq jumps has trace ≥1−exp[−c_δ Lγ] and rank ≤exp[L h(q)]. It is PSD and J_H≤J. Choose constant α strictly between limsup t h(q) and 2ln2, possible because h(q)≤(1+δ)h(γ) by concavity. Set Q=1_{J_H≥e^(−αN)}. Excluded mass from J_H ≤rank(J_H) e^(−αN)≤exp[N(t h(q)−α)]→0. Thus true Choi acceptance Tr QJ≥Tr QJ_H→1. False comparator acceptance uses e^(−αN)Q≤J_H≤J and same baseline op bound, hence ≤exp[−N(2ln2−t ln(1+γ)−α)]→0. This proves Δ→1 uniformly all deterministic gates throughout limsup t h(γ)<2ln2 under the stated growing-jump and weak-noise hypotheses. Original zero-budget proof does not require growing jump count.

The 2ln2 threshold is a **necessary** entropy budget, not sufficiency for local or global circuits under AD. All spectral tests explicit and arbitrary-comparator uniform. No novelty assertion. AI-assisted research and writing.
