# Supporting extension: classical squashed-entanglement bound for one Haar bridge

Sai Suhas Rangineeni

Scope: the single-wire independent-component Bell comparison in bridge_covariant_Bell_discord_bound.md. Keep its exact source and sink independent local Born branch laws, with density operators rho_(R_A W) and tau_(R_B W'), independent before the Bell POVM J. Write M_A, M_B for the independent Haar rank-one interface measurements in the cut comparison. The joined-vs-cut entropy loss is the average over the two local branch records of

D = I(R_A R_B:J) - I(R_A:M_A) - I(R_B:M_B),

with quantum mutual information in bits, and J includes the full classical Haar/Bell outcome. All cq quantities below can be expressed as conditional entropy differences of finite-dimensional references, without defining differential entropy.

**Bound.** For every independent branch record pair, D is at most twice the smaller classical squashed entanglement of the two interface-reference marginals, where classical squashed entanglement is one half the infimum of the average mutual information over finite mixed-state decompositions. In particular D <= 2 min(E_F(rho), E_F(tau)). This is a deterministic pointwise bound before averaging the two independent actual Born-record laws; the averaged bound follows by integrating it. No claim of smallness for the actual long-time component ensemble is made.

Proof. Fix any finite decomposition rho = sum_x p_x rho^x and attach a classical extension X. The unconditional rho is unchanged when X is forgotten, and the sink is still independent. Since the complete Bell POVM is nonselectively trace preserving, the marginal of R_A R_B X remains its prior product across R_B:(R_A X), even after applying the POVM and forgetting J. Thus I(R_B:X|R_A)=0, and the chain rule gives

I(R_B:J|R_A) <= I(R_B:J|R_A X) = sum_x p_x I(R_B:J|R_A)_x.

For each x, R_A and R_B are independently distributed as quantum systems before the Bell measurement and after it with J discarded. Therefore

I(R_B:J|R_A)_x = I(R_B:J)_x + I(R_B:R_A|J)_x.

The first term is at most I(R_B:M_B), by the earlier exact Haar random-basis postprocessing of the marginal Bell effect with W marginal fixed at its conditional state rho^x_W. Importantly the sink state tau is independent of x, so this same upper bound holds for every x. The second is at most I(R_A:J R_B)_x, by the nonnegative chain decomposition, and then at most I(R_A:W)_x by data processing: J R_B is the output of a channel on W with independent ancilla tau, while R_A is untouched. Separately I(R_A:J)<=I(R_A:M_A) for the original, unextended state, by the same marginal Bell effect postprocessing.

Combining with I(R_A R_B:J)=I(R_A:J)+I(R_B:J|R_A) proves

D <= sum_x p_x I(R_A:W)_(rho^x).

Take the infimum over finite decompositions. Equivalently this is twice the classical squashed entanglement, by the definition via a classical conditioning system; restricting to pure decompositions gives twice the entanglement of formation since pure-state mutual information is twice the subsystem entropy. Exchange A and B for the symmetric bound.

This result concerns only a single full-Haar bridge joining distinct open components. It does not extend to simultaneous independently product-Haar bridge wires by replacing W with their joint interface. Small chronological local MI does not bound the conditional component marginals after future records are collected. Neither homogeneous p-monotonicity nor an exponential passive lifetime has been proved. Squashed entanglement and entanglement of formation are established notions; this is a scoped application, external novelty unclaimed.

Proof independently audited PASS. Written proof; no complete Lean formalization.

Disclosure: Developed with AI assistance.
