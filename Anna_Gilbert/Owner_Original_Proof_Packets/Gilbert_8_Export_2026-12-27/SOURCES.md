# Sources of the eight questions

[Overview](README.md) · [Formal coverage](VERIFICATION.md)

The questions come from the closing sections of **three coauthored papers**. Q1–Q8 are project identifiers. They do not constitute an author-maintained or career-wide list. The linked sections identify the questions as originally posed. The proofs and proposed answers in this bundle are separate work.

## Q1–Q3 · Structural restrictions on metric repair

Asaf Etgar, Anna C. Gilbert and Jamie Tucker-Foltz, [*Structural Tractability Frontiers for Metric Repair*](https://arxiv.org/abs/2607.29649), [§8, page 35](https://arxiv.org/pdf/2607.29649#page=35).

- [Q1](questions/Q1.md) asks whether planar metric repair can encode hardness with only two input weights.
- [Q2](questions/Q2.md) seeks the onset of weak hardness between the small-treewidth and bounded-pathwidth regimes.
- [Q3](questions/Q3.md) asks for polynomial time in the binary encoding on treewidth-two or outerplanar graphs for increase-only repair.

## Q4–Q5 · Parameterization and approximation

Chenglin Fan, Anna C. Gilbert, Benjamin Raichel, Rishi Sonthalia and Gregory Van Buskirk, [*Generalized Metric Repair on Graphs*](https://arxiv.org/abs/1908.08411), [§7, page 18](https://arxiv.org/pdf/1908.08411#page=18). Numbering here follows the arXiv text.

- [Q4](questions/Q4.md) concerns the extension of fixed-parameter tractability to general graphs.
- [Q5](questions/Q5.md) concerns reducing or removing the dependence on the deficit count. Compare the [introduction on page 3](https://arxiv.org/pdf/1908.08411#page=3), [Theorem 6.7 on page 16](https://arxiv.org/pdf/1908.08411#page=16) and the [proof on page 17](https://arxiv.org/pdf/1908.08411#page=17).

## Q6–Q8 · Geometry on average

Anna C. Gilbert and Joon-Hyeok Yim, [*Hyperbolicity, slimness, and minsize, on average*](https://arxiv.org/abs/2412.05746), [§§6.1–6.3, page 24](https://arxiv.org/pdf/2412.05746#page=24).

- [Q6](questions/Q6.md) concerns geodesic triangles in sparse random graphs near the supercritical threshold.
- [Q7](questions/Q7.md) asks whether mean slimness gives better tree approximations.
- [Q8](questions/Q8.md) asks about hyperbolicity of expander families in the average sense.

## Two comparisons used in the answers

- The [Q5 reduction](questions/Q5.md) uses Julia Chuzhoy and Sanjeev Khanna, [Theorem 1.2](https://www.cis.upenn.edu/~sanjeev/papers/journal_dir_multicut.pdf#page=4), including their [conversion to edge multicut](https://www.cis.upenn.edu/~sanjeev/papers/journal_dir_multicut.pdf#page=17). This is an external hardness result.
- The [Q7 benchmark](questions/Q7.md) is Joon-Hyeok Yim and Anna C. Gilbert, [*Fitting trees to ℓ1-hyperbolic distances*, Theorem 3.5](https://arxiv.org/pdf/2409.01010#page=6), continuing on page 7. See also [§6.3](https://arxiv.org/pdf/2409.01010#page=17). Theorem 3.4 concerns ultrametric fitting.

The [manuscripts](notes/README.md) cite additional literature specific to their proofs. This is a source map for the eight questions, with no claim that the entire literature has been checked for prior results.
