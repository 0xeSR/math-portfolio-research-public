# Earlier results checked in this pass

## Macroscopic Bell threshold

I find the supplied two-level argument sound with the following quantifiers. For a fixed finite menu of bounded single-site readings and any fixed finite number of laboratories, the upper joint-measurement estimate is asymptotic, uniform over states. The lower-bound experiment can choose the finite laboratory count after the constant c < 1 is fixed. This leaves the optimal two-laboratory constant open.

In the local vacuum and normalized one-excitation basis, normalized X and Y spin sums have effects given by the fair-sign sum law times the matrices with entries (1,s,s,s²) and (1,-is,is,s²), respectively. Gaussian perturbation adds to the scalar reading. Evaluating the positive deterministic table in Section 3 of the project draft Stabilizer_Bell_Activation gives the unbinned numerator 1+c²+2−4 = −(1−c²). For δ=1−c², inward rounding with step δ/32 and clipping at K steps, K the ceiling of sqrt(4 log(8192/δ²)) divided by the step, gives L² error at most δ/16 by the sub-Gaussian tail. Cauchy–Schwarz then preserves a negative numerator at most −3δ/4. The moment and tail estimates are uniform in spin count. The limiting Gaussian has no atoms at bin edges. Strict incompatibility survives finite binning. [Plávala, Gühne and Quintino](https://arxiv.org/abs/2403.10564v3) supply the finite multipartite implication. The upper side relies on the joint-measurement argument in the supplied v15, Section 84, and the earlier project boundary draft. The finite-spins conclusion at c<1 and an asymptotic upper bound at c=1 do not imply exact locality for every finite N at equality.

For the earlier drafts I reran verify_bell.py, crosscheck_outcomes.py, verify_codes.py and crosscheck.py. The transcripts are bell.txt and activation.txt. The latter two include code checks going beyond the qualitative activation theorem. The scripts do not verify the asymptotic upper proof. The trusted in-device CHSH observable in the new exchange work serves a different purpose from a separated-laboratory Bell experiment.

## Optical capacity witness

The earlier optical project checksums matched. All eight numerical certificates passed again at 320-bit Arb precision. See cert320.txt. The strongest tested point has standard deviation 0.649, variance 0.421201 and a positive lower endpoint about 4.52 × 10⁻¹⁴ in the coherent-information calculation. That is a small positive witness under the channel conventions and analytical error bounds in the optical draft. It does not determine the zero-capacity threshold. The Lean scalar entropy and distance inequalities check two supporting steps only.

## Thermal memory

The major inputs from Universal Compatibility and Information Loss v15 are the same-family Tanner confinement, finite-depth alignment in (M3)–(M4), Lemma 77.1 and the raw moment bound in Theorem 79.2. The new thermal note states the assumptions it uses independently. The graph compiler and the full source manuscript were not formally certified. All new claims require independent review.

