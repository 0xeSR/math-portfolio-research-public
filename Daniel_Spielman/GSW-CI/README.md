# GSW-CI — Sharp finite-sample confidence ceiling for unrestricted potential outcomes

Harshaw–Sävje–Spielman–Zhang arXiv:1911.03071v5 §6.2, PDF page 34 (https://arxiv.org/pdf/1911.03071v5#page=34), explicitly identify finite-sample-valid confidence intervals for average treatment effects as open in their potential-outcome framework. With unrestricted real finite-population schedules, the maximum uniform guaranteed coverage of a finite-ended data-only interval equals the minimum observation probability, hence exactly 1/2 under the uniform-marginal design. The attaining rule is measurable. At confidence c with extended endpoints, each endpoint is infinite with probability ≥2c−1 and the whole real line is reported with probability ≥4c−3 at every fixed potential-outcome table. The ordinary-argument-only arbitrary auxiliary seed issue has been closed by a new exact Lean measure-theoretic module.

- Manuscript: `GSW-CI.pdf` / `.tex`.
- Formal proof: `Lean_Source_and_Verification.zip`.
- Principal endpoints `GSWCI.arbitrary_exact_minimum_coverage`, `GSWCI.arbitrary_uniform_ceiling`, `GSWCI.arbitrary_extended_confidence`, `GSWCI.maxRule_coverage_measurable`.
- Seven source modules, strict replay, independent final kernel accepted, standard axioms only.

This is one source ID from the supplied `GSW-CI-sharp-source-complete--RECONSTRUCTED` archive, not a new separate count. Stronger assumptions (known bounded outcomes, constant effect, asymptotic intervals) are outside the impossibility result. Existing related prior work credited; global novelty not certified.

**Zenodo preprint:** [10.5281/zenodo.25792802](https://doi.org/10.5281/zenodo.25792802).
