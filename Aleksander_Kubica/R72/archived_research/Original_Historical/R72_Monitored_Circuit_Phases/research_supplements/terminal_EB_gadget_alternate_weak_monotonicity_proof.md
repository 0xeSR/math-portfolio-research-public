**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Independently mathematically audited alternative proof of the all-rate terminal-gadget converse. This is not a second theorem or a passive memory result.

# An alternative weak-monotonicity proof of the terminal EB gadget rate bound

Use the exact local entanglement-breaking gadget and uniform occurrence proof in `terminal_EB_gadget_antidegradable_threshold.md`. For a fixed contiguous interval J of bL+O(1) sites, 0<b≤1, the same local active-density argument applies: mixed-input local entropy at time T−O(1) is at least h∞|J|−o(L) in probability. Indeed global entropy has this lower density and its complement has the corresponding recent-window upper. The entire pure Choi branch has spatial Schmidt rank at most d^{4T} across the two boundaries (assign original reference sites to their physical sites). Inactive pure graph components contribute at most 4T log₂d to the entropy of the physical marginal in J, so the mask-only active count in J is at least h∞|J|/(2log₂d) w.h.p. Since T=o(L), the gadget construction yields G_J≥κ|J| successful gadgets, uniformly over arbitrary input, with κ>0 independent of fixed b. The local mask upper N_act(J)≤(θ+η)|J| also holds w.h.p.

Partition all remaining active J sites (excluding six outputs of each selected gadget) into two disjoint equal-sized-up-to-one sets X,Y. The fair coin c=0 erases X and all two-output gadget A systems; c=1 erases Y and the same A systems. Keep common active output C=J^c and attacked-region output O_c, comprising the other ordinary set and the retained four-output gadget B systems. All inactive pure factors can be dropped and recreated from the record. Each erased count is at most N_act(J)/2−G_J+1. For δ>b(θ/2−κ), budget fallback to erase-none has uniformly vanishing probability, hence the legal coin mixture is diamond-close to the ideal mixture.

Conditional on any fine record y and coin c, the erased tensor can be mapped by a trace-preserving channel to the other coin's attacked output O_{1−c}: retain the ordinary erased subset and apply the exact local A-to-B antidegrader on each gadget. This reproduces the joint marginal with arbitrary logical reference R and common C, by complete positivity of the local identity at arbitrary entangled input. The actual retained C,O_c remain untouched, including the original B copies. Weak monotonicity for the joint state with the simulated second output gives S(R|C O_c)+S(R|O_{1−c})≥0. Averaging the fair coin (whose probabilities are independent of the record) gives

Ic(R→C,O,record)=−E S(R|CO) ≤ (1/2) E I(R:C|O) ≤ E S(C).

This holds for any CPTP encoder, without purity of R plus physical input. The functional of arbitrary physical input ρ given by the actual record-average entropy Eρ S(C) is concave by entropy perspective, and invariant under product first-matching pair Weyl unitaries via right Haar relabeling; C is determined only by masks and fixed J. Thus max at maximally mixed input. There, S(C)≤S(σ_{J^c}) after adding back inactive pure-component marginals, and the recent-window mean upper gives E S(C)≤h∞(1−b)L+o(L). Reliable decoding and budget fallback continuity imply log₂K≤h∞(1−b)L+o(L).

Taking b to min(1,2δ/(θ−2κ)) from below yields the same full rate converse:

C_scatter(δ) ≤ max(0,1−2δ/(θ−2κ)) h∞.

No matching scattered achievability, external priority conclusion, or passive lifetime assertion follows.

## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical review does not constitute external peer review or complete machine formalization.

