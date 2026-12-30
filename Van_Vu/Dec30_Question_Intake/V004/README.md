# Isolated vertices obstruct a proposed majority-dynamics law

**Written answer status: Complete resolution (written answer).**

Sai Suhas Rangineeni

[Read the paper](V004.pdf) · [LaTeX source](V004-TeX.zip) · [Lean project](Vu004.zip)

**Published preprint:** [Zenodo DOI](https://doi.org/10.5281/zenodo.25791324) · [PDF](Published_Scoped_Edition/V004.pdf) · [LaTeX](Published_Scoped_Edition/V004.tex) · [Supplied Lean sources and verification](Published_Scoped_Edition/V004-Lean-Source-and-Verification.zip). The exact formal scope appears below; supporting checks are not represented as independent verification of the full original principal theorem.

## Question

Can the proposed stability probability and the fixed-constant conditional minority bound of Conjecture 1.13 both hold for balanced synchronous majority dynamics?

BaoLinh Tran and Van Vu, [The “Power of Few” Phenomenon: The Sparse Case](https://arxiv.org/pdf/2302.05605v2#page=8), Conjecture 1.13, page 8, version 2.

## Answer

No. At pn = log n the conditional fixed-constant assertion forces the stability probability to tend to zero. This contradicts the conjecture’s positive prediction there. This refutes the conjecture as a conjunction. The separate limiting stability function and the behavior of two-cycles are not determined.

## Scope of verification

Lean proves the exact deterministic trajectory and stability identities after adding isolated vertices, the Bernoulli product likelihood formula, the two finite second-moment inequalities and the limiting incompatibility given the moment estimates. The random graph enumeration and asymptotics are in the paper.

The main declaration is \`BalancedIsolates.incompatible\`. This distribution includes 9 axiom reports. Unpack the Lean archive for the sources, independent project and verification instructions. The paper is an unrefereed research manuscript.

## Prior work

The preprint explicitly states both assertions at c = 1. The authors discuss isolated vertices, but that fact by itself does not justify conditioning on stability. Searches for later results on the stable-period probability, minority sizes and this conjecture did not locate an earlier contradiction. The much denser and resampled models have different hypotheses.

The search record is dated 29 December 2026. An unsuccessful search for a solution cannot establish priority.

## AI disclosure

OpenAI Codex assisted with literature searches, mathematical arguments, formalization, checks and writing.
