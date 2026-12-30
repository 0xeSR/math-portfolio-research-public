# Kenyon research questions

> **Source-to-proof audit in progress (30 December 2026).** Catalog classifications are provisional and are not independent certifications that the original research questions have been fully resolved. A checked Lean statement proves its own formal proposition under its stated hypotheses; it does not automatically prove the entire source question. Corrections will be published as revised editions, preserving the DOI history.

**Sai Suhas Rangineeni** · 28 December 2026

Open [index.html](index.html) in a browser after extracting the collection. Search by identifier, title, author, mathematical term or theorem name. The [catalog](questions.csv), [formal scope](formal-scope.csv) and [verification summary](summary.json) work independently of the browser.

[GitHub table](CATALOG.md) · [Zenodo register](ZENODO_REGISTER.csv) · [Additional scope corrections](Source_Scope_Corrections.md)

**Zenodo publication:** 258 individual records published (159 written-result/exact-method papers, 49 explicitly attributed literature notes and 44 partial research notes and 4 source-confirmation-pending manuscripts). Partial or source-confirmation-pending entries: K001, K003, K004, K020, K021, K023, K024, K038, K053, K057, K063, K064, K068, K069, K072, K081, K082, K086, K089, K090, K092, K110, K111, K113, K114, K115, K116, K120, K126, K137, K147, K148, K154, K155, K156, K159, K181, K191, K203, K214, K218, K219, K220, K221, K222, K223, K239, K251, K263, K264. [Scope correction for K063/K064](Polymer_Questions_Correction.md). See the [Zenodo register](ZENODO_REGISTER.csv).








































## Scope

The collection covers 258 entries in the project catalog. It includes questions from coauthored work, attributed proposals and collective outlooks. The number measures this catalog's scope. It does not certify an exhaustive career count or a count of original discoveries. The ten entries initially set aside are #6, #7, #25, #54, #65, #127, #160, #175, #198, #234. The folder numbers preserve the original identifiers.

| Kind of result | Entries |
| --- | ---: |
| Written result | 176 |
| Exact method | 33 |
| Literature answer | 48 |
| Restricted result | 1 |

A written result is an argument in the stated setting. An exact method is an effective calculation or characterization. Literature answers credit earlier work. For an open-ended question, the hypotheses and topology in the paper specify what was established. The original source and its precise location are in the catalog.

## Entries with outstanding scope

[#115](kenyon-115/kenyon-115.pdf)

## Manuscripts and Lean

There are 258 individual PDFs totaling 1,514 pages. Each question folder contains the PDF, main.tex, a matching single-file TeX source archive, an independent Lean project archive, review.json and SHA256SUMS. The source is suitable for local LaTeX compilation. The published Zenodo editions carry the precise source attribution and scope.

Each archived project passed its own Lake build check. The 5,708 recorded declaration checks include repeated dependencies. Deduplicating by module and declaration name yields 917 distinct source modules and 4,425 distinct reported declarations. The build used Lean 4.37.0 and Mathlib at commit 6111d4cc08ee82f5ff37ea57ea1340cbbdfad446. Only the standard dependencies propext, Classical.choice and Quot.sound occur in the audited axiom reports.

The catalog flags 39 entries with a **direct theorem**. For each of these the [scope table](formal-scope.csv) gives a specific mathematical conclusion and names the checked declarations that establish it under the displayed hypotheses. Its other results and source interpretation may use written arguments. The remaining entries are listed as **supporting statements** until a corresponding direct theorem has been identified. Neither label certifies every sentence of a manuscript.

Expand an entry in [the reader](index.html) to see its exact Lean statement types. For an entry with a direct theorem the primary statements are shown separately. The [declaration index](declarations.csv) includes the full types as multiline cells and links each name to its projects.

A build proves the formal statements under their listed hypotheses. A manuscript can also use unformalized proofs and literature inputs. Read the [scope table](formal-scope.csv) and the file statement-types.txt inside the relevant project before describing the extent of formal verification. The [declaration index](declarations.csv) maps shared statements to their projects.

## Verification

From the extracted folder run the following command with Python 3.10 or newer.

    python3 verify_collection.py

This reads every folder and nested archive, checks checksums, matches the source and PDF identities to their build records, and verifies the recorded module and axiom lists. It does not run Lean. To recompile a project, extract its Lean ZIP, open the project directory, and follow the included README.md and verify.py. Supplementary numerical programs are separate from the Lean proofs. Run them from the extracted project directory with the packages listed in their imports.

## AI disclosure

I relied heavily on AI tools to write and revise these manuscripts, explore proof strategies, check arguments, and prepare verification materials. I directed the research and take responsibility for the claims in these manuscripts.
