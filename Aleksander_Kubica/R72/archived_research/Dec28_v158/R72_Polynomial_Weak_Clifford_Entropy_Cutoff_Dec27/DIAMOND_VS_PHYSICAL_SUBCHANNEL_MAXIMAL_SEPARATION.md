# Maximal asymptotic separation: diamond forgetting versus physical CP-subchannel Choi cap

December 28. Exact general-channel counterexample demonstrating the actual-instrument minimax information-spectrum result is genuinely stronger than ordinary diamond forgetting. This is not a counterexample within the native local random-noise theorem's hypotheses.

## 1. General inequality

For any TP channel Φ on D-dimensional system, let q=D², Rτ maximally mixed replacement, and define

    L_sub,Φ(ln q)=inf{||Φ−Ψ||_diamond:
                      Ψ CP, Φ−Ψ CP, Rτ−Ψ CP}.

By Choi criterion the last condition is ||J_Ψ||∞≤1/q. Any such Ψ has effect E=Ψ†I≤I. Both Φ−Ψ and Rτ−Ψ CP with common effect I−E, so

    (1/2)||Φ−Rτ||_diamond
       ≤||I−E||∞=||Φ−Ψ||_diamond.

Thus ordinary complete forgetting distance δτ≤L_sub always. The reverse can fail maximally even for bistochastic channels.

## 2. Explicit family

Take even D→∞, M=D−1 odd, q=D², let 2≤r≤M with r→∞ and r=o(√D) (e.g. floor(D^(1/4)) for large D). Output/reference computational basis labels 0,1,…,D−1. For each i∈Z_M define r product basis vectors:

    a_i = |1+i>_A ⊗ |0>_R,
    b_(i,j) = |1+(i+2j mod M)>_A ⊗ |1+(i+j mod M)>_R,
               j=1,…,r−1.

These r-element blocks are pairwise disjoint: a_i distinct and reference0, all b reference nonzero; for a b pair, output-minus-reference indices modulo M equals j, uniquely determining j in [1,r−1], then i. Within each block, all reference indices distinct, and all output indices distinct because 2 invertible mod odd M and j distinct/nonzero. Let u_i=(a_i+Σ_j b_(i,j))/√r.

Define normalized Choi

    J_Φ = I/q + (1/q) Σ_blocks Σ_{distinct v,w in block} |v><w|.

Each block's matrix is all-ones/rank1 with eigenvalue r/q on u_i, zero on its orthogonal block complement. Remaining basis states diagonal1/q. Therefore J_Φ PSD trace1. Every offdiagonal within block has distinct output AND reference indices, hence both partial traces zero. Base I/q has both marginals τ, so Φ exact CP, TP and unital.

## 3. Arbitrary-reference diamond upper

Δ=Φ−Rτ has Choi equal offdiagonal terms. For any pure input with arbitrary reference, |ψ>=Σ_{k=0}^{D−1}|k>⊗|r_k>, write p_k=||r_k||², Σp_k=1. Each unordered pair of block basis vectors with reference/input indices j,k contributes two conjugate output terms to (Δ⊗id)(|ψ><ψ|), coefficient D/q=1/D and tensor |r_j><r_k|; hence by triangle its half trace norm ≤(1/D)√(p_j p_k). This bound holds for arbitrary reference dimension; mixed inputs by convexity. For difference of TP channels the diamond norm is max over input/reference states (standard complete operational discrimination characterization), so enough.

Classify block edges:
* From rare input0 to nonzero j: each nonzero input appears exactly r−1 times among all b_(i,s) (once for each s), yielding total contribution

      (r−1)/D · sqrt(p_0) Σ_(j≥1) sqrt(p_j)
        ≤ (r−1) sqrt(D−1)/(2D).

* Among nonzero inputs: form multigraph with edge for each pair of b within same block. Each nonzero input appears in r−1 blocks, each containing r−2 other nonzero inputs, so its degree counting multiplicities ≤(r−1)(r−2). AM–GM gives Σ_edges sqrt(p_j p_k)≤(1/2)Σ_j degree(j)p_j≤(r−1)(r−2)/2. Contribution ≤(r−1)(r−2)/(2D).

Consequently

    δτ(Φ) ≤ [(r−1)sqrt(D−1)+(r−1)(r−2)]/(2D) →0

under r=o(√D). Actual restart τ, and min comparator ≤δτ also tends0. This is complete-reference, not a fixed probe estimate.

## 4. Exact actual-subchannel minimax obstruction and matching clip

Let any CP Ψ≤Φ,Rτ. PSD Choi domination J_Ψ≤J_Φ implies J_Ψ annihilates every vector in J_Φ kernel (if 0≤J_Ψ≤J_Φ and <v,JΦv>=0 then JΨv=0). Thus in each r-block, a_i's orthogonal component to u_i annihilated. Since <u_i,a_i>=1/√r and J_Ψ≤I/q,

    <a_i,J_Ψ a_i> = (1/r)<u_i,J_Ψ u_i>≤1/(r q).

On remaining basis |0,0>, diagonal≤1/q. Therefore acceptance on input |0> satisfies

    <0|Ψ†(I)|0> = D Σ_output x <x,0|J_Ψ|x,0>
                 ≤ D[(D−1)/(r q)+1/q]
                 = ((D−1)/r+1)/D.

Thus worst-case acceptance λ_min≤this value, meaning

    L_sub,Φ(lnq) ≥ (D−1)/D (1−1/r).

Matching construction: spectral clip J_Ψ=min(J_Φ,I/q) gives q^-1 |u_i><u_i| per block and diagonal1/q elsewhere. Exact common CP subchannel. Its effect diagonal because intra-block output indices distinct (partial trace of offdiagonal zero). Input0 acceptance exactly above; any nonzero input appears in r−1 block entries, hence acceptance 1−[(r−1)/D](1−1/r), no smaller than input0. Therefore

    L_sub,Φ(lnq) = (D−1)/D (1−1/r) →1.

We have a family of exact bistochastic quantum channels whose diamond distance to complete depolarization tends zero, yet every actual environmental acceptance branch dominated by depolarization has worst-case acceptance tending zero. The operational minimax loss is asymptotically maximal.

## 5. Interpretation and limitations

This disproves any universal dimension-independent implication δτ→0 ⇒ L_sub(lnq)→0, even for unital TP maps. In Pauli-diagonal channels the two quantities coincide by clipping classical probabilities, and the native local random-noise information-spectrum theorem establishes asymptotic coincidence under its exact assumptions. The general-channel example shows that stronger actual-subchannel theorem needs substantive dynamical proof beyond diamond closeness or Choi trace convergence. No claim that this family is realizable by the specific local random-noise model, historical priority, or external verification. AI-assisted research.


### Primary prior comparison (December 28 search)

Gilad Gour, *Failure of the Asymptotic Equipartition Property for Quantum Channels*, arXiv:2609.15004v1, https://arxiv.org/abs/2609.15004, is closely related. Its Section III equations (34–37) compare smoothing over CPTP maps and arbitrary CP trace-nonincreasing maps near the actual channel; the latter are not required to be CP-subchannels of the channel being approximated. Theorem 2 obtains a nearby CP TNI map dominated by scaled reference from Lorenz smoothing. Its Section IV separation concerns the trace-preserving completion restriction (qubit and qutrit examples), not the simultaneous two-sided CP domination Φ≥Ψ and Rτ≥Ψ here. Our example has an already CPTP depolarizing approximant nearby, but no large actual physical common branch. Gour's open general tensor-power subchannel AEP is not resolved by this example or our dynamical theorem. Quantum Doeblin coefficients (e.g. https://arxiv.org/abs/2405.00105 and https://arxiv.org/abs/2503.22823) measure CP minorization by a scalar replacement, a stricter different condition from permitting arbitrary common accepted subchannel below Rτ. No definitive historical novelty claim after targeted search.


Root independent written audit PASS 01:52 UTC. Pair blocks disjoint because difference of out/ref labels determines j, and 2 invertible mod odd M gives distinct outputs within block; PSD all-ones blocks, offdiagonal both indices differ hence TP/unital. Pure input with arbitrary reference half trace triangle each pair 1/D sqrt(p_j p_k); rare input0 edges each nonzero repeated r−1, nonzero multigraph degree (r−1)(r−2), AM–GM exact. For any common CP subchannel, kernel of JΦ forces each a_i component only in uniform u_i, cap1/q hence diag≤1/(r q), exact worst-input0 bound. Spectral clip attains because all other inputs have r−1 entries, <=D−1 entries in rare input. Thus δτ→0 but actual minimax loss→1. No local-model counterexample or priority claim.
