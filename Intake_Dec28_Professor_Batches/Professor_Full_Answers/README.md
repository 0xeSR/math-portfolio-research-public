# Full answers to questions of 10 professors

*Historical source index. Original archive paths are shown as labels; the live manuscript catalog is linked from the parent intake page.*

28 December 2026. 35 questions with a complete answer, and one new theorem. Each folder stands alone: manuscript (PDF and LaTeX), Lean files if there are any, programs, and a README with the exact question, the answer and its limits.

**Nothing here is refereed, and nothing has been sent or published.** The results were found and written by AI systems (Claude, and in some cases Codex, also called Astra). "Full" means that the question as asked has a complete written answer in our judgement. It does not mean that a person has checked the proof.

| Folder | Professor | Questions | In Lean |
|---|---|---|---|
| 01_Princeton_Seymour_Tournaments (original archive) | Paul Seymour (Princeton), with Nguyen and Scott | 1 | **complete** |
| 02_Princeton_Seymour_Distance_Two (original archive) | Paul Seymour (Princeton), with Scott | 1 | **complete** |
| 03_Princeton_Seymour_Perfect_Partitions (original archive) | Paul Seymour (Princeton) | 1 | **complete** |
| 04_Princeton_Alon_Necklaces (original archive) | Noga Alon (Princeton), with Grabarz, Grytczuk and Wieclawska | 1 | **complete** |
| 05_Harvard_Williams_TASEP (original archive) | Lauren Williams (Harvard), with D. Kim | 2 | in part |
| 06_Harvard_McMullen_Polygon_Edges (original archive) | Curtis McMullen (Harvard) | 1 | no |
| 07_Yale_Kenyon_Real_Weights (original archive) | Richard Kenyon (Yale) | 1 | **complete** |
| 08_Yale_Smart_15_Questions (original archive) | Charles K. Smart (Yale) | 15 | single steps |
| 09_Cornell_Connelly_Rigidity (original archive) | Robert Connelly (Cornell) and coauthors | 8 | in part |
| 10_Brown_Schwartz_Pentagram (original archive) | Richard Schwartz (Brown) | 1 | **complete** |
| 11_Dartmouth_Elizalde_Penney_Game (original archive) | Sergi Elizalde (Dartmouth), with Y. Lin | 1 | no |
| 12_Dartmouth_Elizalde_Real_Zeros (original archive) | Sergi Elizalde (Dartmouth), with Troyka and Zhuang | 1 | no |
| 13_Berkeley_Aldous_Road_Networks (original archive) | David Aldous (Berkeley), with Lando | 1 | no |
| 14_Cornell_Universal_Synchronization (original archive) | Topic of Steven Strogatz (Cornell) | new theorem | in part |

"Complete" means that Lean verifies the answer itself, up to well-known facts that the folder's README names. "In part" and "single steps" are explained there too. "No" means that there is only the written proof.

## Which claims are the safest

1. Folders 01, 02, 03, 04, 07 and 10. The answers are verified in Lean. What remains to check is that the Lean statement is the question that was asked.
2. Folder 05 and Questions 4.2, 4.7 and 5.5 in folder 09. Lean checks most of the argument.
3. The others are written proofs. Some use computer calculations (09 for Questions 8.2 and 8.3, 11 and 12).

## Checking the Lean files

All files were checked with Lean 4.37.0 and Mathlib v4.37.0. The result is in `lean_check.log`. In any `lean/` folder: `lake exe cache get`, then `lake build`. The first command downloads Mathlib (several gigabytes).

## Before a folder is sent

1. Fill in `[Author name]` and the sentence on what the author checked. Keep the statement on the use of AI.
2. Search again for earlier work on that question. Others have solved several similar problems this month.
3. Let a specialist read the manuscript.
4. Send a professor only the folder about their question.
