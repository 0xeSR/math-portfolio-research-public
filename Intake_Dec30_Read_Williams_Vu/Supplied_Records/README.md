# Research questions of Nicholas Read, Lauren Williams and Van Vu

*Historical source index. Original archive paths are shown as labels; the live manuscript catalog is linked from the parent intake page.*

Sai Suhas Rangineeni · 30 December 2026

Extract the full archive and open START-HERE.html (original archive). Each paper folder contains a PDF, arXiv-style LaTeX source, a separate Lean 4.37.0 project, its own README, a review record and checksums.

The [reading guide](SELECTED.md) highlights the principal results and the main steps to scrutinize. The fresh rebuilds recorded in register/rebuilt.csv apply only to the listed file hashes.

## Scope of the collection

There are 30 answers proposed in these manuscripts. All are unrefereed. Each addresses an original research question. This is a count by source question, including coauthored papers. Results that share a construction can have separate numbers if the source asks them separately. H006 and H007 address the general and zero-delta formulas respectively. H002 and H003 are the unrestricted and fixed-type versions of one correspondence. V001 and V002 have different hypotheses and opposite answers. V003 includes a stronger statement about another conjecture counted only once. The [index](results.csv) gives the scope of each proof.

The [source inventory](register/sources.csv) records files checked in a public preprint text search. Review pages are automated text matches, including resolved questions and references to other authors. Multiple works may have overlapping content. Neither the files nor the keyword matches are counted as solved or open problems. No complete career count is asserted.

The [literature review](prior-work.csv) records targeted searches and the nearest material found. The source papers present the questions as open or propose further research. No earlier full answer was located for the included questions. This cannot prove priority. Unidentified private work or unindexed publications may exist.

The separate [source crosswalk](register/crosswalk.csv) records the digest of each source and of the supplied portfolio ledger. [Exclusions](register/exclusions.csv) gives examples excluded for overlap, previous answers or withdrawal. The ledger is not redistributed or edited.

## Additional resources

The GLN Lean add-on (original archive) includes five application lemmas, the adapted source modules, attribution, license and verification instructions. Its 42 declaration reports are counted separately. The exploratory files (original archive) include searches and unfinished investigations. Neither supplement adds to the paper count.

## Checking the work

Run `python3 -B verify.py` in this directory or supply the path of the master ZIP. The verification reads files and checks digests, source relationships, package identities, links and saved Lean reports. For an actual source rebuild, extract the individual Lean project and follow its README. The compiler and Mathlib are external dependencies. Some results use verified supporting statements, some verify a main theorem directly, and references and prose arguments are identified separately. The compiler checks formal statements and hypotheses. Matching them to the published question requires a mathematical review.

## AI disclosure

OpenAI Codex assisted with the research, searches, mathematical arguments, Lean formalization, tests, writing and preparation of this collection.
