# Exact minimax duality for physical common subchannels and full-Schmidt-rank output overlap

December 28. Standalone general identity clarifying the physical instrument acceptance quantity in R72_ACTUAL_CP_SUBCHANNEL_MINIMAX_SPECTRUM_DEC28.md. This is an elementary finite-dimensional convex duality consequence; no historical novelty claim.

Let Φ,M CPTP from input A of dimension D to output B, γ≥0. Define common-branch minimax success

    S_γ(Φ,M)=max{ λ_min(Ψ†I_B): 0≤_CP Ψ≤_CP Φ, Ψ≤_CP γ M }.

Because Ψ≤Φ TP, Ψ is an actual Stinespring environment acceptance branch, trace-nonincreasing. This is maximal worst-case acceptance probability, allowing an arbitrary reference. Its loss 1−S_γ equals inf diamond ||Φ−Ψ|| over these common branches.

For density operators A0,B0 (or arbitrary PSD with B0 scaled) define positive common overlap

    O(A0,B0)=max{ Tr X: 0≤X≤A0, X≤B0 }.

Then exact identity

    S_γ(Φ,M)
      = inf_{ρ_A>0, Trρ=1}
          O( (Φ⊗id)(ψ_ρ), γ(M⊗id)(ψ_ρ) ),

where ψ_ρ is the normalized purification of input density ρ using a D-dimensional reference (any choice, equivalent under reference unitaries). Inf over full-rank density, equivalently full-Schmidt-rank pure probes. Do not in general replace this with min over possibly rank-deficient probes of O, because the common output PSD operator need not lift to one common channel branch at singular filters.

## Proof

Normalized Choi feasible set C={C≥0: C≤J_Φ, C≤γJ_M} compact convex. For any C corresponding to CP Ψ, effect Ψ†I=D(Tr_B C)^T, so

    λ_min(Ψ†I)=min_{ρ density} D Tr[C (I_B⊗ρ^T)].

Bilinear continuous objective on two compact convex sets; finite-dimensional minimax (Sion/von Neumann) swaps max_C and min_ρ. Let f(ρ)=max_C D Tr[C(I⊗ρ^T)]. It is continuous in ρ because C compact and linear objective uniformly continuous (e.g. |f(ρ)−f(σ)|≤D max_C||C||_1 ||ρ−σ||∞≤D||ρ−σ||∞). Full-rank density matrices dense, so min_all f=inf_full-rank f.

For full-rank ρ, use invertible positive congruence

    X = D (I_B⊗√ρ^T) C (I_B⊗√ρ^T).

It maps the two Choi upper constraints equivalently to 0≤X≤(Φ⊗id)(ψ_ρ), X≤γ(M⊗id)(ψ_ρ), by the standard purification-filter Choi identity. Conversely every such X lifts by inverse congruence. Trace X exactly D Tr[C(I⊗ρ^T)]. Thus f(ρ)=O of these outputs for full-rank ρ, proving identity.

State overlap itself has exact SDP dual

    O(A0,B0)=min{Tr(Y A0)+Tr(Z B0): Y,Z≥0, Y+Z≥I},

by Lagrangian and strict dual feasibility (Y=Z=I). This is not the ordinary trace-distance Helstrom overlap: the ≥I constraint rather than equality permits much smaller common PSD mass for noncommuting supports. For distinct pure states, for example, positive overlap can be zero despite trace distance arbitrarily small.

## Consequence for native local random-noise spectrum

With M=Rτ, γ=q e^-h, the exact physical subchannel spectrum theorem gives S_γ=Pr[I_full>h]+o_p at its stated resolution/no-threshold-atom hypotheses. Thus the same cumulative supplied local Choi information spectrum determines the worst full-Schmidt-rank probe's positive common output overlap and an actually realizable one-branch environmental acceptance probability for every input/reference.

The maximal general-channel separation in R72_DIAMOND_VS_PHYSICAL_SUBCHANNEL_MAXIMAL_SEPARATION_DEC28.md highlights why full-rank limiting probes are relevant: the singular rare input |0> itself has output τ under both channels, but the physical common acceptance on that input is near zero because Kraus support restrictions persist from arbitrarily small other-input components. No contradiction with minimax because the common output operator at a singular filter need not lift.

Primary related Gour arXiv:2609.15004 uses ordinary trace-nonincreasing nearby smoothers and Lorenz filtering, not necessarily common CP lower branches of both channels. Quantum Doeblin scalar-replacement minorization is a different stricter form. No novelty claim for this elementary duality; the substantive dynamical theorem supplies its exact value under local random-noise hypotheses. AI-assisted research.


Root independent written audit PASS 01:52 UTC. Compact convex Choi common-positive region and compact density simplex permit bilinear minimax. Full-rank filter maps feasible common Choi to exact output positive common state via invertible congruence; normalized Bell scaling D matches acceptance. Full-rank densities dense and support functional continuous, so inf equals all-density min even though singular probe's direct common overlap may differ. Prior Sion/CP order standard, no standalone priority.
