# Asymptotically sharp √D relation between diamond forgetting and physical common-subchannel loss

December 28. Exact general-channel geometry. The upper bound has a particularly short proof from Watrous's standard two-density Choi expression for diamond norm; an independent single-density Schur proof is included. The matching asymptotic operational ratio uses an explicit bistochastic channel. No historical priority claim for standard norm inequalities.

## 1. Theorem

For any TP quantum channel Φ from D-dimensional input to D-dimensional output, q=D², normalized Choi J_Φ, and maximally mixed replacement Rτ, define

    δ = (1/2)||Φ−Rτ||_diamond,
    L = inf{||Φ−Ψ||_diamond : Ψ CP, Ψ≤_CP Φ, Ψ≤_CP Rτ}.

Then for D≥2,

    δ ≤ L ≤ min(1, √D δ).

The optimal universal multiplicative constant C_D=sup_{Φ:δ>0} L/δ obeys

    √(D−1) ≤ C_D ≤ √D.

Hence C_D/√D→1: asymptotically sharp scale and leading constant. The lower family is already bistochastic and exactly computable. In particular δ=o(D^-1/2) universally implies vanishing actual-instrument loss, but no dimension-free implication; a separate r-block family even has δ→0, L→1 (R72_DIAMOND_VS_PHYSICAL_SUBCHANNEL_MAXIMAL_SEPARATION_DEC28.md).

## 2. Lower general inequality and clip

For any common CP branch Ψ≤Φ,Rτ, both Φ−Ψ and Rτ−Ψ CP with same effect I−Ψ†I. Triangle gives half diamond δ≤||I−Ψ†I||∞=||Φ−Ψ||diamond. Inf L≥δ. Trivial Ψ=0 gives L≤1.

Let A=J_Φ−I/q Hermitian, partial trace over output zero because both channels TP. Spectral clip J_clip=min(J_Φ,I/q) PSD, common CP subchannel (the comparator scalar identity commutes). Its discarded Choi A_+=(A+|A|)/2. Thus its loss effect E=D(Tr_output A_+)^T. For any unit input x let P=I_output⊗|x*><x*|; because Tr P A=0,

    <x,E x> = D Tr P A_+ = (D/2) Tr P |A|.

Bound this uniformly to obtain L≤loss of clip.

## 3. Short upper proof via two-density diamond formula

Let Δ=Φ−Rτ, normalized Choi A, unnormalized Choi D A. Watrous, *Simpler semidefinite programs for completely bounded norms*, arXiv:1207.5726v2, Theorem 6, https://arxiv.org/abs/1207.5726, gives

    ||Δ||diamond = D max_{ρ,σ density} ||(I⊗√ρ) A (I⊗√σ)||_1

(up to transpose conventions, irrelevant for maximizing all densities). Choose ρ=|x*><x*| and σ=I/D, giving ||Δ||diamond≥√D ||P A||_1. Let S=sign A Hermitian contraction. Since A S=|A|,

    Tr P|A| = Tr(P A S) ≤ ||P A||_1 ≤ ||Δ||diamond/√D.

Therefore <x,E x>≤(√D/2)||Δ||diamond=√D δ, all x. This proves upper. More generally the same partial-trace-modulus estimate holds for any Hermiticity-preserving map (without TP, but conversion to clip effect uses Tr_A A=0). Standard formula credited; our operational inequality is direct consequence.

## 4. Independent single-density proof (no two-density formula needed)

For completeness, use only pure Bell-filter input diamond lower. Set S=sign A contraction, X=(P S+S P)/2 Hermitian, so Tr A X=Tr P|A| by cyclic trace and A commuting S. In block P⊕Q, Q=I−P, write A0=P S P, B=P S Q; then

    X=[[A0,B/2],[B†/2,0]],
    A0²+BB†≤I_P

because S²≤I. Choose reference density weights t=(D+1)/(2D) on rank-one reference vector underlying P and u=(1−t)/(D−1)=1/(2D) on complement, filter F=√t P+√u Q. Let Y=F^-1 X F^-1, blocks [[A0/t, B/(2√(tu))],[adj,0]].

Show ||Y||≤ℓ=√D by Schur complement on ℓI±Y. Lower-right ℓI_Q positive. Schur upper block ≥ℓ I_P ∓ A0/t − c(I_P−A0²), c=1/(4tuℓ)=D^(3/2)/(D+1). For eigenvalue y∈[-1,1] of A0, both inequalities follow from

    |y|/t+c(1−y²) ≤ c+1/(4t²c)=√D,

quadratic maximum attained |y|=1/(2tc)=1/√D≤1. Hence ±Y≤ℓI. Then

    Tr P|A|=Tr A X=Tr(F A F · Y)≤√D ||F A F||_1.

Normalized pure filtered Bell input produces output D F A F under Δ⊗id, so ||Δ||diamond≥D||F A F||_1. Multiply D/2 returns clip effect ≤√D δ. Exact finite algebra.

## 5. Matching asymptotic operational ratio (all D≥2)

No modular arithmetic required for r=2. In D×D output/reference basis, let a_i=|i,0>, b_i=|0,i> for i=1,…,D−1. Orthogonal pairs, disjoint bases. Define

    J_Φ=I/q+(1/q)Σ_i (|a_i><b_i|+|b_i><a_i|).

Each pair block rank-one all-ones/q, others diagonal1/q. PSD trace1, offdiags vanish under either partial trace, so exact bistochastic Φ.

For arbitrary pure input/reference |ψ>=Σ_j |j>|r_j>, p_j=||r_j||², Δ output is (1/D)Σ_i [|i><0|⊗|r_0><r_i|+h.c.]. By trace norm triangle,

    δ≤ (1/D)√p_0 Σ_(i≥1)√p_i ≤√(D−1)/(2D).

This is exact: take orthogonal reference vectors r_j with p_0=1/2, p_i=1/[2(D−1)]. The offdiagonal terms form a block matrix with D−1 mutually orthogonal domain and range vectors, singular values each (1/D)√p_0 p_i=1/(2D√(D−1)); conjugate blocks are orthogonal, so half trace norm equals their sum √(D−1)/(2D). Thus exact δ.

For any common Ψ≤Φ,Rτ, JΨ annihilates v_i=(a_i−b_i)/√2 from Φ kernel. Therefore diagonal on a_i ≤1/(2q), remaining |0,0>≤1/q, so acceptance on input0 ≤D[(D−1)/(2q)+1/q]=(D+1)/(2D). Gives L≥(D−1)/(2D). Spectral clip common branch achieves that worst acceptance: each pair eigenvector (a_i+b_i)/√2 kept at1/q, all other basis states unchanged; effect diagonal, input0 loses (D−1)/(2D), other inputs lose 1/(2D), so exact

    L=(D−1)/(2D),       L/δ=√(D−1).

This proves lower C_D and sharp leading asymptotic ratio. For the stronger maximal separation δ→0,L→1 use growing r-block example in companion note.

## 6. Relation to prior and random-noise application

Primary Watrous arXiv:1207.5726 two-density formula credited; Nechita–Puchała–Pawela–Życzkowski *Almost all quantum channels are equidistant*, arXiv:1612.00401, Proposition 1, https://arxiv.org/abs/1612.00401, uses standard reverse-side upper bound of diamond norm by partial trace of Choi modulus, closely related. No novelty claim for the norm machinery. Gour arXiv:2609.15004 https://arxiv.org/abs/2609.15004 Section III Eqs(34–37), Theorem2 and Section IV compares arbitrary nearby CPTP/TNI smoothing and Lorenz filtering; his TNI approximant not required ≤actual Φ, and completion-gap examples concern different constraint. Here common actual branch lies below both Φ and Rτ; exact bistochastic separation is not a completion gap. Quantum Doeblin coefficient scalar replacement minorization is a different stricter object.

The native local random-noise physical-instrument minimax spectrum theorem therefore gives stronger behavior than any universal dimension bound: even when ordinary complete distance only tends zero at slow rates, actual accepted depolarizing-cap branch asymptotically has same information-spectrum success, whereas general D-dimensional channels can differ by √D factor or maximally in values. No claim of ordinary tensor-power AEP resolution, historical priority, or fixed-noise dynamics. AI-assisted research.


Root independent written mathematical audit PASS 01:53 UTC: common CP remainder triangle gives δ≤L; scalar Choi clip loss effect D/2 TrP|A| via TP partial trace zero. Watrous two-density formula (choose pure P ref and maximally mixed other density) gives diamond≥√D||PA||1, dual sign contraction controls TrP|A|. Independent Schur block proof also checked t=(D+1)/(2D), u=1/(2D), c=D^1.5/(D+1), c+1/(4t²c)=√D. Bistochastic r=2 exact pair output reference vectors orthogonal under balanced pure input attain triangle, δ=√(D−1)/(2D); common clip exact L=(D−1)/(2D), ratio√(D−1). Thus sharp asymptotic dimension factor, no historical priority or local-model counterexample.
