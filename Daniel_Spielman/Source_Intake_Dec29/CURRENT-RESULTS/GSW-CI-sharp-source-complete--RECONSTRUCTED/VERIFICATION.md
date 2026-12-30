# Reconstruction verification

Fresh pinned Lean 4.29.0-rc4 commit 95583d74bd14ff8cc2b789347d15dfdad1259f97 and mathlib commit 294b7c26a7cac74c34b43ddace82c85ebff331b1: 6/6 source modules exit 0 in ORDER.txt order.

Printed theorem axioms are exactly subsets of propext, Classical.choice and Quot.sound, with no custom axioms or placeholders. The prior manifest hash is historical; this tree was reconstructed and independently replayed.

Manuscript newly compiled with Tectonic, A4, embedded Latin Modern text/math fonts, no substantive layout issues on rendered pages. Logs/attempts contains non-final unsuccessful font/format sessions; typeset-final.log is the final successful compilation.

Reproduce fresh checking with the same pinned dependency environment via ./replay.sh. Current SHA256SUMS authenticates this reconstructed tree, excluding itself.

## Printed endpoint dependencies

- 'GSWCI.centered_guarantee' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.upper_cover_event_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.upper_infinite_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.ate_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.actual_extended_confidence' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.exact_source_HT_confidence' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.source_95_confidence_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.abs_ate_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.maxRule_guarantee' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.exact_minimum_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.exact_uniform_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.prob_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.inclusion_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.ate_spike' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.unseen_obs_spike' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWCI.bounded_interval_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
