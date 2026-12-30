# Crossing number of composite knots: shadows, overpasses and face chords

Research note, 24 December 2026. Written with Claude (AI). Everything below is labelled as
**proved**, **exact computation**, **conjecture** or **evidence**. No historic result is claimed.
**Results, in brief.** Additivity of crossing number in general remains open; nothing here settles it.
* **§11 + §14 (proved, from cited theorems):** let τ be the span of the homological grading gr₋ on reduced
  HOMFLY-PT homology. Then τ ≤ c, τ is additive, so c is additive on 𝒮 = {K : τ(K) = c(K)}. 𝒮 contains:
  - every adequate knot (§11, Lemma 3);
  - every closure of a positive braid containing a full twist (§14, Theorem D), including all torus
    knots and e.g. 12n_242 and 12n_725.
  
  Theorem D uses the Gorsky–Hogancamp–Mellit q↔t symmetry and GHMN Serre duality. Its grading
  conventions are machine-checked, and its normalisation shift is pinned by a hand-proved case. The
  older torus-knot route in §11 (Prop. 4(a)–(c) exact; (d) via Catalan conventions) is kept as an
  independent check.
  
  Example: c(K # T(p,q)) = c(K) + c(T(p,q)) for every adequate K.
* **§15 (proved, from cited theorems):** Theorem E weakens the full twist to one half twist plus a subword
  condition, on any number of strands. Consequently 𝒮 contains every positive 3-braid knot.
* **§16 (proved, from cited theorems):** Theorem F contains both: 𝒮 contains every positive braid knot for which the
  Morton–Franks–Williams inequality is sharp. The proof is more elementary. New prime examples: 13n_300,
  13n_604, 13n_1176.
* **§17 (proved, from cited theorems):** Theorem G extends this to arbitrary braid words, with a finite test and a
  combinatorial sufficient condition for τ = c = word length. It gives an infinite family K_e with c(K_e) = 26 + e. For the four members
  tested, the strongest joint classical bound I could assemble is one too small.
* **What was already known:** the crossing numbers of the knots in §§14–16, and additivity among them (Gruber,
  Diao, González-Meneses–Manchón, Alekseev). What appears to be new is additivity with adequate knots outside that family.
* **§13 (exact computation from published data):** τ = c for 627 of the 801 prime knots with ≤ 11
  crossings, using Nakagane–Sano's computations. Among them are 13 knots outside every additive class I found in
  the literature: 10_128, 10_134, 10_142 and ten 11n knots.
* **§12 (proved):** the main theorem of the only claimed general proof of additivity (Kawauchi, arXiv
  2608.13789, Theorem 1.2) is false: an explicit two-disk counterexample for the unknot, and one with c(D) + 2
  disks for every other link diagram D.
* **Limits (exact):** τ < c for 174 of the 801 knots (e.g. 8_20). A polynomial version of τ, and the
  classical bounds coupled through one diagram, do not reach them either (§13).
* **§2 (consequence of published work):** additivity holds whenever c₁ + c₂ ≤ 20 (Burton's census).

## 1. The question and its status

For knots K1, K2 with crossing numbers c(K1), c(K2):

* c(K1 # K2) <= c(K1) + c(K2) is trivial. Equality ("additivity") is a very old open question.
* Best general lower bound: c(K1 # K2) > (c(K1) + c(K2))/16 (Qiu–Wang, arXiv 2407.10467, v2 July 2026),
  improving Lackenby's 1/152 (arXiv 0805.4706). Qiu–Wang state that even c(K1 # K2) >= c(K1) is unknown.
* Known additive cases (as listed by Kalfagianni–McConkey, Bull. LMS 2024, arXiv 2309.03814): both
  summands adequate (Kauffman, Murasugi, Thistlethwaite, Lickorish–Thistlethwaite), both of zero
  deficiency, e.g. torus knots (Diao), adequate # untwisted Whitehead doubles of zero-writhe adequate
  knots (Kalfagianni–Lee), adequate # certain 2-cables of adequate knots (Kalfagianni–McConkey).
  Also: Gruber (arXiv math/0303273, 2003) proves c >= 2g + b - 1 and additivity for the family F of
  knots with equality (torus knots, alternating fibered knots, homogeneous braids of minimal braid
  index), so in particular for torus # alternating fibered. Alekseev (arXiv 2012.04330, Cor. 1.4) proves additivity
  among "locally twisted homogeneous" links. (Added late: earlier versions of this note missed this paper.)
* Lackenby's difficulty statement: from a minimal diagram of K1 # K2 there is no obvious way to form
  diagrams of K1 and K2.
* **A claimed full proof exists.** Kawauchi, "The crossing numbers of knots and links via 4D topology"
  (arXiv 2608.13789, v1, 13 Aug 2026) claims c(link) = chord index of its spun ribbon torus-link and
  deduces additivity in general. **§12 shows that its main theorem (Theorem 1.2) is false for every
  link, with an explicit two-disk counterexample, so the claimed proof fails and additivity is still
  open.** The only earlier public assessment I found was an automated (Pith) review recommending
  rejection: it objected that the step c(k) <= I(T(k)) relies on a homotopy under which the chord
  index is not shown to be invariant. That is not the real gap (see §12). Everything else in this note
  is independent of that paper.

The sister question for unknotting number was answered negatively in 2025 (Brittenham–Hermiller,
arXiv 2506.24088), by computer search. That is why a counterexample search was the first route.

## 2. Census horizon (consequence of published work)

Burton's certified census of prime knots with <= 19 crossings (SoCG 2020) enumerates every reduced
prime-looking diagram and certifies every surviving non-hyperbolic knot as a torus knot or a prime
satellite. A minimal diagram of K1 # K2 that is composite-looking has >= c(K1) + c(K2) crossings
(split it along the 2-point circle; each part is a diagram of one summand, by unique factorization).
Hence a counterexample to additivity needs a prime-looking minimal diagram of a composite knot, which
the census excludes up to 19 crossings. (Justification from the paper's §§3–5: a candidate n-crossing
diagram is discarded only if it simplifies below n crossings or is joined by Reidemeister moves to
another n-crossing candidate; every remaining non-hyperbolic candidate was certified to be a torus
knot or one of 380 explicitly constructed prime satellites. A composite knot with a prime-looking
n-crossing minimal diagram would therefore have survived and been flagged. This reading relies on the
correctness of the census.) **So additivity holds whenever c(K1) + c(K2) <= 20**, and a
counterexample needs c(K1) + c(K2) >= 21.

**Corollary (same argument).** c(K1 # K2) > c(K1) for every knot K1 with c(K1) <= 19 and every
nontrivial K2: if c(K1 # K2) <= 19 the census forces additivity, and otherwise c(K1 # K2) >= 20 > c(K1).
So the inequality recorded as unknown by Qiu–Wang can only fail when c(K1) >= 20. (This is a direct
consequence of the census; I have not seen it stated, but it may well be folklore.)

**Several summands (same argument, by induction on crossing number).** Every knot K with c(K) <= 19
has c(K) = sum of the crossing numbers of its prime factors, and any prime knots P1, ..., Pk with
c(P1) + ... + c(Pk) <= 20 have c(P1 # ... # Pk) = c(P1) + ... + c(Pk). (A composite-looking minimal
diagram splits into two nontrivial parts with fewer crossings; apply induction and unique
factorization to each part.) This is exactly the assumption that Rawdon–Scharein ("Using the
HOMFLY-PT polynomial to compute knot types", arXiv 2311.00817) state is unproved and adopt "for the
sake of this paper" in order to list composite knot types through 19 crossings.

## 3. Additive lower bounds (exact computation on KnotInfo; the inequalities are known)

* Jones–Turaev–Khovanov: c(D) >= span V + g_T(D) >= span V + w_red - 1, where w_red is the number of
  delta-gradings of reduced rational Khovanov homology. Both span V and w_red - 1 add under #.
* Morton + Morton–Franks–Williams: c(D) >= maxdeg_z P + (v-span P)/2; additive since P is multiplicative.

On all 12,965 knots of KnotInfo (<= 13 crossings): the first bound equals c on all 6,729 alternating
knots and all 615 non-alternating adequate knots, the second on all 8 torus knots (controls). Of the
5,621 non-adequate knots, none meets the first bound (as the theorem span V = c(D) - g_T(D) iff D is
adequate predicts) and 425 meet the second (zero-deficiency type); additivity holds for pairs that are
sharp for the same bound (immediate, and covered by the known cases). The others leave "room" 1–5;
e.g. 12n_25 and 12n_200 have room 5. **A gap these bounds expose:** for an adequate knot K and a torus
knot T(p,q) with p >= 3, the first bound is sharp only for K and the second only for T(p,q), so neither
proves c(K # T(p,q)) = c(K) + c(T(p,q)). Gruber's theorem covers K in his family F (c = 2g + b - 1,
e.g. alternating fibered K), and the census covers c(K) + c(T(p,q)) <= 20. Kalfagianni–Lee's
Jones-diameter method needs the non-adequate summand to have Jones diameter 2(c - 1); T(p,q) with
p, q >= 3 has Jones diameter pq, which is much smaller. 5,145 of the 7,344 adequate knots in KnotInfo are not
Morton-sharp. Among the 1,947 adequate knots for which KnotInfo lists both genus and braid index,
the 659 in F are exactly the Morton-sharp ones, and 1,288 are in neither (e.g. 5_2, where
2g + b - 1 = 4 < 5, 6_1, 7_2). For these, with torus summands large enough that c(K) + c(T(p,q)) > 20,
the case appeared to be open; **§11 closes it** (for all adequate K and the torus knots of Prop. 4).
Data: `data/bounds.json`, code `code/bounds.py`.

## 4. Definitions

A **shadow** is a diagram with crossing information forgotten; a knot K is **realized** on a shadow if
some choice of crossings gives K. Taniyama's order (as in Stoimenow, AGT 6, 2006, §5.2): K ≽ K' if every
shadow of K' is a shadow of K. **Fact (Stoimenow, Remark 5.7):** K ≽ K' implies c(K) <= c(K').

For a diagram D of K and two generic points p, q on D, let a, a' be the two arcs of K between them.
* **Overpass closure** O(a): a together with an arc that runs vertically up from p, above everything,
  and down to q. **Underpass closure** U(a): the same below.
* **Face-chord cut**: p and q lie on the boundary of a common face F; D_a is the diagram a ∪ γ with γ a
  chord of F from p to q.

## 5. Proved statements

**P1.** O(a) and U(a) are realized on the shadow of D. *Proof:* make every crossing of a' with a have a'
over (resp. under), and make a' descending (resp. ascending) in itself from p; then a' can be lifted
monotonically above (below) the slab containing a, so it is isotopic rel ∂ to the overpass. ∎

**P2.** For a face-chord cut, O(a) = U(a) = D_a, a diagram with exactly the self-crossings of a.
*Proof:* γ lies in a face, so its vertical sweep up or down meets no strand. ∎

**P3 (locality).** O(a) depends only on the space curve a. A Reidemeister move supported in a disk
Δ with p, q not in Δ leaves O(a) unchanged (the isotopy fixes the vertical rays over p and q).
Sliding the endpoint p along K past a crossing changes O(a) exactly when p's strand is the under
strand there and the over strand belongs to the kept arc (then O changes by one crossing change). ∎

**P4.** If a diagram D of K1 # K2 (K2 nontrivial) has a face-chord cut with D_a = K1, then
c(K1) <= c(D) - 1. *Proof:* c(K1) <= #self-crossings of a <= c(D). If equality held, a' would have no
crossings; then a' ∪ γ bounds a disk free of the diagram, a' is isotopic to γ, and K = K1, so K2 is
trivial. ∎

**Theorem A.** Let Σ be a decomposing sphere of K1 # K2 in Menasco standard position for D
(Menasco, Topology 23, 1984), with Σ ∩ K = {p, q}. If p and q lie on one curve c of Σ ∩ S²₊, then
O(a1) = K1 and O(a2) = K2 for the arcs a1, a2 cut by p, q (with S²₋, the same for U).
*Proof:* an arc c' of c from p to q lies on Σ, so a_i ∪ c' is the i-th summand. On S²₊, c' crosses the
projection of K only at bubble passages, where it lies above the under-strand, and it has no
self-crossings (S²₊ is a graph over S²). So c' sweeps vertically up without meeting a_i and is isotopic
rel ∂ to the overpass. ∎

## 6. Exact computation: decomposing overpasses need not exist

Two diagrams of 7_4 # 5_2 with 14 and 17 crossings (`data/no_decomposing_overpass_7_4_5_2.jsonl`;
both are reduced and prime-looking, obtained from the composite diagram by Reidemeister moves; HOMFLY
equals the product, SnapPy finds no hyperbolic structure, they simplify to 12 crossings). For every
one of the 1,512 (resp. 2,244) cut-and-rule pairs (p, q, O/U), the Alexander polynomial of one of the
two closures differs from that of the corresponding summand (exact evaluation mod 2^61 - 1 at t = 2, 3,
5, 7, -1 up to ±t^k). Script: `code/verify_nodecomp.py`.
**Consequence of Theorem A:** in these diagrams no decomposing sphere in standard position has p and q
on a common curve of Σ ∩ S²₊ or of Σ ∩ S²₋. Yet each summand alone is an overpass or underpass
closure of 88–267 different cuts. So the mechanism below is not "lift the other summand off Σ".

**A second mechanism, and its own failures (exact).** Call the "descending rule" at a cut: keep every
crossing that involves the kept arc and make the other arc descend through itself. In the two
diagrams above, the descending rule *does* decompose: 21 (resp. 12) cuts give K1 and K2 at once
(`code/desc_both.py`). Conversely, 19 scrambled diagrams (e.g. 8_20#8_21 with 20 crossings, 7_5#7_6,
10_132#5_2, 8_17#6_3, 5_1#3_1 with 16 crossings; `data/no_desc_decomposition_*.jsonl`) have no cut that
decomposes under the descending rule, every cut being excluded exactly, yet each has 2–10 cuts that
decompose under the overpass or underpass rule (`code/verify_both.py`). So each mechanism fails
somewhere, and so far the other one always covers it. The descending rule survives all R1 and R2
moves and every R3 move except one: a strand of the kept arc lying between two strands of the
descended arc, in the order opposite to the descent (the descended version then has a cyclic triangle).
**Union Decomposition Conjecture (UDC):** every diagram of K1 # K2 has a cut that decomposes under one
of the three rules. UDC implies OL. It held on 600 scrambled diagrams, but it is **false**:

**Exact counterexample (granny knot, 10 crossings).** The closure of the 5-braid
`3 -3 1 2 -1 2 -2 2 -1 -4 2 2 -2 1 2 1 -1 1 -1 -3 1 2` (σ_i written i, σ_i^{-1} written -i), obtained
from σ1³σ2³ by conjugations, braid relations, cancelling pairs and Markov stabilizations only, and
reduced by R1/R2 moves, is the reduced prime-looking 10-crossing diagram with PD code
`X[14,2,15,1] X[15,9,16,8] X[9,2,10,3] X[3,17,4,16] X[17,10,18,11] X[11,5,12,4] X[18,6,19,5]
X[19,13,0,12] X[6,14,7,13] X[7,1,8,0]` of 3_1 # 3_1 (HOMFLY = P(3_1)^2; it simplifies to 6 crossings).
For all 3 x 380 = 1,140 cut-and-rule pairs, one of the two closures has an Alexander polynomial different
from that of the trefoil, so no cut decomposes under any rule (`data/granny_10_crossing_no_decomposition.jsonl`,
checked by two scripts). Yet the trefoil itself is realized by 22 face-chord cuts, 108 overpass or
underpass cuts and 41 descending cuts. So the summand is produced, but not by any decomposition of
the diagram. By Theorem A, no decomposing sphere of this diagram in standard position has its two
points on one curve of Σ ∩ S²₊ or of Σ ∩ S²₋.

## 7. Conjectures (open) and implications (proved)

* **FCC (Face-Chord Conjecture).** Every diagram of K1 # K2 has a face-chord cut with D_a = K1.
* **OL (Overpass Lemma).** Every diagram of K1 # K2 has a cut with O(a) = K1 or U(a) = K1.
* **SD (shadow domination).** K1 ≽ K1 # K2 for all knots K1, K2.

FCC ⇒ OL (by P2) ⇒ SD (by P1) ⇒ c(K1 # K2) >= max(c(K1), c(K2)) (Stoimenow's remark), and
FCC ⇒ c(K1 # K2) >= max(c(K1), c(K2)) + 1 for nontrivial summands (P4).
The last two would answer the question that Qiu–Wang (2026) record as unknown.
No proof is known to me. **Inductive strategy and its obstacle.** The standard composite diagram has
a face-chord witness (the decomposing circle). By P3, a witness (p, q, F) survives every Reidemeister
move whose disk misses p and q, as long as p and q still share a face afterwards. When the move disk
contains p, one may use that O(a) = U(a) for a face cut: if p is on the over strand, close upwards and
move the under strand; if p is on the under strand, close downwards and move the over strand. This
handles R1 deletion and R2 deletion with one endpoint inside (checked by hand). The obstacle is
**face splitting**: an R2 creation can push a finger of one boundary strand of F across F to another
boundary strand, putting p and q in different faces without touching them. O(a) is unchanged, but it
is no longer a face chord, and a new witness must be found. Every tested diagram still has many
witnesses (>= 14), so the case analysis may close, but this is not done.

## 8. Evidence (computation, not proof)

Realizations are certified: Alexander match mod p, HOMFLY match up to mirror (Regina), and either
simplification to c(K1) crossings (the target's HOMFLY is unique among knots with <= c(K1) crossings,
checked) or an isometry of complements found by SnapPy (Gordon–Luecke). Non-realizations are exact.
Warning that shaped the method: 5_1 and 10_132 have the same HOMFLY polynomial.

* SD, first pass: 700 random prime-looking diagrams of 5_1#3_1 and 5_1#5_1 (9–15 crossings); every
  one has a crossing choice with the Alexander polynomial of 5_1 (positive hits NOT certified here).
* SD, certified: 720 near-minimal prime-looking diagrams (1–4 extra crossings) for 12 summand pairs
  (5_1, 5_2, 4_1, 6_2, 7_1, 7_4, 8_19, 8_20 with small second summands); every one certified.
* OL on heavily scrambled prime-looking diagrams: 320 diagrams for 8 pairs (all three rules work);
  180 diagrams for 6 larger pairs (all work; one apparent failure was a simplifier false negative,
  resolved by an isometry check); 320 diagrams for 8 larger pairs (summands up to 10 crossings,
  diagrams up to 24 crossings) with full counting: every diagram has at least 109 working cuts.
* FCC: 365 scrambled diagrams (6 pairs x 40, from 5_1#3_1 to 9_42#6_2, and 5 pairs x 25 with
  8–10-crossing summands, e.g. 10_132#8_19, 8_21#10_140); every diagram has a face-chord cut for each summand; where counted, at
  least 14 such cuts. In 117 of the 240 diagrams of the first batch a single face-chord cut gives
  both summands. Summaries: `data/test_summaries.txt`.
* FCC near the minimal regime: 150 diagrams only 1–2 crossings above c(K1) + c(K2) with summands of
  8–12 crossings (6 pairs x 25: 10_132#12n_200, 11n_34#10_132, 12n_25#9_46, 11n_12#11n_38,
  10_140#11n_99, 12n_475#8_20): no failure, at least 12 face-chord witnesses per summand.
* FCC on a structurally different family: 240 closed-braid diagrams (3-, 4- and 5-strand braids of
  5_1#3_1, 7_1#3_1, 5_1#5_1, 3_1#3_1, 8_19#3_1, 4_1#3_1, 5_1#mirror 3_1, 4_1#4_1, scrambled by braid
  relations, conjugation, cancelling pairs and stabilization; identity checked by HOMFLY = product):
  no failure, at least 8 witnesses per summand (`code/braidtest.py`). A denser second run on the
  smallest composites, where the granny counterexample to UDC lives: 150 granny and 150 square-knot
  closed-braid diagrams (<= 14 crossings), 120 of 4_1#3_1 and 120 of 5_1#3_1 (<= 15): FCC held in all
  540, with at least 7 witnesses per summand (`code/fcc_braid.py`).
* UDC, exact per diagram: 600 scrambled diagrams (12 pairs x 50, 2–9 extra crossings, summands up to
  10 crossings, incl. 10_132#5_2, 8_20#8_21, 8_19#7_7): every one has a decomposing cut; the
  descending rule works in 561, and the overpass/underpass rule covers all 39 others (`code/udc.py`).

All test diagrams come from random Reidemeister moves applied to composite diagrams. They are not
minimal, because minimal diagrams of composite knots with <= 19 crossings are composite-looking (§2).
**This is the main weakness of the evidence.**

## 9. Direct search for a counterexample to additivity (negative)

Randomized "backtrack then simplify" walks (SnapPy) on 60 summand pairs with c(K1) + c(K2) = 22–23,
ranked by lower-bound room (top pair 10_132 # 12n_200, room 10), mirror choices randomized: 126,926
walks (two 3-hour runs, 964–1,140 walks per pair per run, 1–6 rounds of 5–60 random moves followed by
global simplification); for every one of the 60 pairs the fewest crossings ever reached was exactly
c(K1) + c(K2), so no diagram below it was found (`code/walk.py`, `data/walk_101.log`, `data/walk_102.log`). Exhaustive height-1 Reidemeister search (Regina) is provably
too shallow (sliding a b-bridge summand past one crossing needs 2b - 2 extra crossings); height 2 was
too slow on the shared machines.

## 10. Strongest objection, and answer

*Objection:* the conjectures are tested only on random non-minimal diagrams, where the composite
structure is still "close to the surface"; a counterexample to additivity, if it exists, lives in
prime-looking minimal diagrams with >= 21 crossings, which no random test reaches.
*Answer:* agreed. Section 6 gives exact structural facts showing the tests are not trivial: already
for the granny knot at 10 crossings no cut decomposes the diagram under any of the three rules, so the
decomposing sphere is entangled with the projection, while FCC, OL and SD still held. The conjectures
are offered as precise targets, not as results.

## 11. New theorem: additivity for connected sums of adequate knots and torus knots

This section closes the gap of §3 (adequate # torus) using HOMFLY-PT (Khovanov–Rozansky triply graded)
homology. Everything is over Q. References: [R] Rasmussen, "Some differentials on Khovanov–Rozansky
homology", Geom. Topol. 19 (2015), arXiv math/0607544; [HM] Hogancamp–Mellit, "Torus link homology",
arXiv 1909.00418; [GHMN] Gorsky–Hogancamp–Mellit–Nakagane, "Serre duality for Khovanov–Rozansky
homology", Selecta Math. 25 (2019), arXiv 1902.08281; [Hu] Hughes, JKTR 2014, arXiv 1302.0331;
[L] Lobb, Proc. AMS 142 (2014), arXiv 1105.3985; [DGR] Dunfield–Gukov–Rasmussen, arXiv math/0505662.

**Definition.** Let H(K) be the reduced HOMFLY-PT homology of a knot K with Rasmussen's triple grading
(i, j, k) [R, §2]. Put gr₋ = (k − j)/2 and let **τ(K)** be the difference between the largest and the
smallest value of gr₋ on the support of H(K).

**Lemma 1 (proved, from [R]).** τ(K) ≤ c(K). *Proof.* For N large, the reduced sl(N) homology H_N(K)
is H(K) regraded, with homological grading gr₋ [R, Thm 1], so τ(K) is the homological span of H_N(K).
H_N(K) can be computed from any diagram D [R, §2.9, Prop. 3.12]. Its complex is a tensor product over
the crossings of two-term complexes in the vertical grading gr_v ({−1, 0} at a positive and {0, 1} at
a negative crossing, [R, §2.5]), and its homological grading is gr_v with no shift. So its support lies
in [−c₊(D), c₋(D)], an interval of length c(D). ∎

**Lemma 2 (proved, from [R]).** τ(K₁ # K₂) = τ(K₁) + τ(K₂). *Proof.* H(K₁ # K₂) ≅ H(K₁) ⊗ H(K₂) as
triply graded spaces [R, Lemma 7.8]. The normalising shifts add, because writhe and (strands − 1) add
under the braid connected sum. The support of a tensor product of graded vector spaces is the sum of
the supports. ∎

**Lemma 3 (proved, from cited theorems).** τ(K) = c(K) for every adequate knot K. *Proof.* Let D be an
adequate diagram with c₊ positive and c₋ negative crossings.
1. Khovanov homology of D is nonzero in homological degrees −c₋ and c₊ (Khovanov's adequacy theorem;
   the extreme groups are Z).
2. Unreduced sl(2) KR homology is isomorphic to Khovanov homology, with the homological grading
   preserved [Hu, Thm 1].
3. At every vertex of the KR cube the homology is a free Q[x]/(x^N)-module, and the reduced complex is
   obtained by tensoring with Q [L]; this reduced theory is Rasmussen's [R, Prop. 3.12]. Filtering by powers of x, each piece is a copy of the reduced
   complex shifted only in the q-grading. So every homological degree that supports unreduced sl(2)
   homology also supports reduced sl(2) homology.
4. Rasmussen's spectral sequence from H(K) to reduced sl(2) homology has differentials of degree +1 in
   gr₋, and gr₋ becomes the homological grading on the limit [R, Thm 5.1, Lemma 5.4, Prop. 5.14]. So
   the homological support of reduced sl(2) homology lies in the gr₋-support of H(K).

Steps 1–4 give τ(K) ≥ c₊ + c₋ = c(K), and Lemma 1 gives equality. ∎
*(Shorter route for two-bridge knots, without [Hu] and [L]: they are KR-thin [R, Cor. 1], so H(K) is
read off the HOMFLY-PT polynomial; the Jones polynomial is its sl(2) specialisation, and span V = c
gives τ ≥ c.)*

**Proposition 4 (torus knots).** For coprime 2 ≤ m < n, τ(T(m,n)) = c(T(m,n)) = (m − 1)n:
* (a) **for m = 2** (two-bridge, Lemma 3);
* (b) **for n = m + 1, every m** (proof below);
* (c) **for all 167 torus knots with m ≤ 9, n ≤ 40**, by exact computation;
* (d) **for all torus knots**: now proved by Theorem D (§14), which avoids the clock lemma and the
  Catalan conventions. The older argument below is kept as an independent check. It uses [GHMN, Thm 1.9] and the q,t-symmetry of
  the bottom a-row. I checked the normalisation conventions numerically but did not derive them from
  the sources, so (d) should be read as "proved modulo conventions" until someone checks them.

*Set-up.* [HM, Thm 1.2/1.6]: the triply graded homology of T(m,n) is free with graded rank
p(0^m, 0^n), given by an explicit recursion whose operations all have nonnegative coefficients. The
variables are q = Q², a = AQ⁻², t = T²Q⁻², with A the Hochschild degree and T the homological degree.
For a monomial q^x a^y t^z put φ = y − 2z = A − T. This is ±gr₋ up to an additive constant.
* *Consistency checks of this dictionary.* Under (a, q, t)_DGR = (2y, 2x − 2z, y − 2z) plus a shift,
  the Hogancamp–Mellit homology of T(3,m) equals DGR's formula (92)–(94) term by term for all twelve
  m ≤ 20 (`code/kr/check_dgr3.py`). DGR's t is the stable sl(N) homological grading, and [R, §7.5]
  confirms that H(8_19) agrees with DGR.
* *Reduced homology.* It has graded rank r = p(10^{m−1}, 10^{n−1})/(1 + a), since unreduced = reduced
  ⊗ H(unknot) [R, §2.8].
* *No cancellation.* Because the coefficients are nonnegative, the extreme values of φ satisfy the
  max-plus and min-plus versions of the recursion (`code/kr/extreme.py`).

*Minimum φ ≤ 0, for all m < n.* One branch of the recursion takes the 00-rule "1v, 1w" m − 1 times
(factors t^(−1), …, t^(−(m−1))). It then deletes the n − m surplus zeros of w and finally applies the
11-rule m times, choosing t^l (factors t^(m−1), …, t⁰). This produces the constant monomial 1, so
φ = 0 occurs.

*Proof of (b).* Taking the same branch but choosing a at the 11-rule gives a^m t^(−m(m−1)/2) in p,
hence a^(m−1) t^(−m(m−1)/2) in r. Its φ is (m − 1) + m(m − 1) = m² − 1 = c(T(m, m+1)). So τ ≥ c, and
Lemma 1 gives equality. ∎

*Argument for (d).*
* **F1.** [GHMN, Thm 1.9] with β = (σ₁⋯σ_{m−1})^(n−m) and β·FT_m = (σ₁⋯σ_{m−1})^n: the top a-row of
  T(m,n) is a monomial multiple of the bottom a-row of T(m, n − m). The monomial depends only on m,
  because the normalisations differ by the m(m − 1) crossings of FT_m. Case (b) fixes it as
  t^(−m(m−1)/2). Checked directly in 56 cases (`code/kr/f1f2.py`).
* **F2.** The bottom a-row of T(m, n′) contains a monomial with t-exponent −g, where g = (m − 1)(n′ − 1)/2.
  Main route: the bottom row is the rational q,t-Catalan number C_{m,n′} (Gorsky–Negut conjecture, proved by
  Mellit). C_{m,n′} contains both q^δ (the top path: area δ, dinv 0) and t^δ (the zero-area path, dinv δ),
  where δ = g. Under the change of variables (x, z) = (dinv, area − δ), checked on T(3,4) and consistent in
  all 56 cases, these are the constant term and the monomial at t-exponent −g. No symmetry is needed.
  Two further routes:
  - It is the image of the monomial 1 under the bottom-row symmetry (x, z) ↦ (z + g, x − g). This is the
    q↔t symmetry of rational q,t-Catalan numbers, which are the bottom row by Mellit's theorem. The
    symmetry was checked directly in 56 cases.
  - Independently, the "always rotate" branch of the recursion reaches exactly −g provided the following
    elementary **Lemma C** holds.
* **Lemma C (clock lemma; verified, not proved).** Two counters start at m − 1 and n − 1 on cycles of
  lengths A = m and B = n, and tick down together.
  - A tick on which neither counter is 0 is *free*.
  - When the first counter is at 0, B decreases by 1 and the first counter restarts at A − 1. The other
    case is symmetric; if both are at 0, both rules apply. The process stops when a length reaches 0.
  - Claim: for coprime m, n there are exactly (m − 1)(n − 1)/2 free ticks.
  - Verified for all 24,064 coprime pairs ≤ 200 (`code/kr/clock_big.py`). The hits occur in the order of
    the cutting sequence of the diagonal of an n × m grid, and given that order the count follows from
    Σ_{k<n} ⌊km/n⌋ = (m − 1)(n − 1)/2. I have not proved the interleaving in general.
  - *Reduction (proved).* Write the v-hit and w-hit times both as recursions and equate them at the final
    double hit h_n = g_m. Then #{(k,j) : g_j < h_k} = #{(k,j) : h_k < g_j}, over k < n and j < m, and
    each equals (m − 1)(n − 1)/2. So Lemma C follows from two facts: (E1) both lengths reach 0 at the same
    tick, and (E2) there is no earlier double hit. Both hold in every computed case; neither is proved.
* **Conclusion.** F1 and F2 give a monomial in the top row with φ = (m − 1) + m(m − 1) + 2g(T(m, n − m))
  = (m − 1)n. ∎

**Theorem B (new as far as I can tell).** Let 𝒮 = {K : τ(K) = c(K)}. By Lemmas 1–2, 𝒮 is closed
under connected sum and c is additive on 𝒮: for K₁, …, K_r in 𝒮,
c(K₁ # ⋯ # K_r) ≥ τ(#K_i) = Σ τ(K_i) = Σ c(K_i) ≥ c(#K_i). By Lemma 3 and Proposition 4, 𝒮 contains
every adequate knot and the torus knots of Prop. 4. In particular, **c(K # T(p,q)) = c(K) + c(T(p,q))
for every adequate knot K** and every torus knot in (a)–(c), and all torus knots given (d).

Examples outside every additive class I found in the literature and beyond the census range of §2:
* c(5_2 # T(3,8)) = 21;
* c(5_2 # T(4,7)) = 26;
* c(6_1 # T(5,6)) = 30;
* c(7_2 # T(3,4) # T(3,5)) = 25.

5_2, 6_1 and 7_2 are not in Gruber's family (2g + b − 1 < c), so Gruber's theorem does not cover these
sums, and as far as I can tell neither does Diao's zero-deficiency class or any case in the Kalfagianni–McConkey list.
More generally, the theorem applies to any of the 1,288 adequate KnotInfo knots of §3 joined with any
torus knot.

**Corollary.** If K ∈ 𝒮 and K′ is nontrivial, then c(K # K′) ≥ c(K) + τ(K′) ≥ c(K) + 1.
* τ(K′) is at least the homological span of reduced Khovanov homology (steps 2–4 above).
* That span is ≥ 1, because a knot whose reduced Khovanov homology lies in one homological degree has
  rank |V(1)| = 1, and is therefore the unknot (Kronheimer–Mrowka).
* So for torus knots T, c(T # K′) > c(T) for every nontrivial K′. For general T this is the inequality that
  Qiu–Wang record as unknown. For torus knots c(T # K′) ≥ c(T) is **not new**: Diao (2004, Thm 3.8), as quoted by
  Alekseev (arXiv 2012.04330). A search excerpt also attributes the stronger c(T) + 3 to Diao; I have not seen that text,
  so treat the strict inequality as known too. (Corrected: an earlier version did not credit this.)

**Comparison and honest scope.**
* *What is old.* The inequality τ ≤ c is the HOMFLY-PT analogue of the folklore bound "Khovanov
  homological width ≤ crossing number".
* *What is new.* The bound is sharp on torus knots, where the Khovanov width is not (T(3,4): 5 < 8),
  while staying sharp on adequate knots. This lets the two classical families be mixed.
* *τ ≠ c in general (exact).* Rasmussen proved that every knot with ≤ 9 crossings except 8_19, 9_42, 9_43
  and 9_47 is KR-thin [R, Prop. 7.10]. For a KR-thin knot, H(K) is read off the HOMFLY-PT polynomial, and τ
  is half the spread of (q-exponent + 2·a-exponent) over its monomials. This formula gives τ = c on all 196
  alternating KnotInfo knots up to 10 crossings, as a control. But it gives τ(8_20) = τ(8_21) = 6 < 8,
  τ(9_44) = τ(9_45) = τ(9_48) = τ(9_49) = 7 < 9 and τ(9_46) = 6 < 9 (`code/kr/thin_tau.py`).
  So these knots are not in 𝒮, and **τ alone cannot prove additivity in general**. For example,
  8_20 # K is beyond this method. The Jones-span, Khovanov–Turaev, Morton and Gruber bounds also give only 6
  for 8_20; I have not checked Kalfagianni–Lee's Jones-diameter criterion for it. A proof of additivity in general would
  need that, or something like it; I do not claim it.
* *Strongest objection.* The proof rests on a tower of deep results and on grading conventions that are
  easy to get wrong.
* *Answer.* Only the single grading gr₋ is used, and only its span, which is insensitive to sign and
  shift. The dictionary to Hogancamp–Mellit was cross-checked against DGR and Webster's T(3,4). The
  torus computations in (b)–(c) are exact. The unproved pieces of (d) are named above.

## 12. The claimed general proof (Kawauchi, arXiv 2608.13789): its main theorem is false

I read the whole paper (v1, 11 pages; the only version on arXiv on 24 Dec 2026). This section shows
that its main theorem, Theorem 1.2, is false for every link, with an explicit counterexample. So the
paper does not prove additivity, and additivity stays open.

**The paper's set-up** (pp. 2–4, Figs. 3–4):

* A disk-chord diagram C(d, α) on S² has based disks d = d_1 ∪ … ∪ d_n and chords α attached to ∂d.
  It is *circular* if the chord α_i runs from d_i to d_{i+1} (indices mod n). It is *CP* if, in
  addition, the interior of every disk meets α transversely in exactly one point.
* The chord index I is the number of points of int d ∩ α, so I = n for a CP diagram. F(C) is the
  ribbon torus-link obtained from the trivial spheres O_i = ∂(d_i × [−1, 1]) and the 1-handles along α.
* From a link diagram D, Fig. 3 puts one based disk at each crossing: the over-strand runs along the
  disk's boundary and the under-strand pierces it. This gives C_D, which is CP with I = c(D).
  F(C_D) is the spun torus-link T(k).
* Two disk-chord diagrams are *homotopic* if neighbourhoods of the disk systems are isotopic and the
  remaining chord pieces are homotopic relative to their ends. The paper says "homotopic loop-chord
  diagrams are equivalent", so the homotopy must avoid the based spheres. Otherwise all CP diagrams
  with the same disks would be equivalent, and T(3_1) would be T(unknot).
* **Theorem 1.2 (paper).** Every CP disk-chord diagram of T(k) is homotopic to C_D for some diagram
  D of k. Corollary 1.3 (c(k) = I(T(k))) is deduced from it. Theorem 1.4 (additivity) is deduced
  from Corollary 1.3.
* *Reading of "CP".* The defining sentence is garbled ("every chord of α intersects the interior of
  every disk in d transversely meets α at just one point"). The reading above (each disk pierced once)
  is the only one under which C_D is CP for every diagram D, as the paper asserts on pp. 3–4. It is
  also what the proof of Theorem 1.4 uses ("every sphere … is passed through at most once"). The other
  reading (each chord pierces once) makes C_D CP only for alternating D.

**The invariant.** Go once round the circular system and write O_i at disk d_i. Along chord α_i, write
U_j^± each time it pierces d_j, with the sign of the crossing. The result is the signed Gauss word
w(C), and w(C_D) is the Gauss word of D. A homotopy keeps w(C) up to rotation and relabelling: the
disks and piercing points lie in the isotoped neighbourhood of d, and a homotopy of the remaining
chord pieces relative to their ends does not change which pieces they join. Even the weakest
possible reading keeps an invariant. That reading lets the chords move by homotopy in S⁴ minus the
spheres, with their ends free to slide around the spheres. It still keeps, for each chord α_i, the
double coset ⟨x_i⟩ w_i ⟨x_{i+1}⟩ of its piercing word w_i in the free group on the meridians x_j.

**Theorem 12.1 (proved).** Let C_VT be the CP disk-chord diagram with two based disks, in which:

* chord α_1 runs from d_1 to d_2 and meets no disk interior;
* chord α_2 runs from d_2 back to d_1, piercing first d_1 (sign +) and then d_2 (sign −).

(Its Gauss word is the virtual trefoil's, O_1 O_2 U_1^+ U_2^−.) Then F(C_VT) is the unknotted torus,
which is T(O) for the trivial knot O. But C_VT is not homotopic to C_D for any diagram D of any link.
So Theorem 1.2 of arXiv 2608.13789 is false.

*Proof.* C_VT is circular, and each disk is pierced exactly once, so it is CP.

*F(C_VT) is unknotted.* Let B_i = d_i × [−1, 1], the 3-ball bounded by O_i.

1. The 1-handle h_1 along α_1 meets no B_j except at its ends. So surgery on O_1 ∪ O_2 along h_1
   gives a trivial sphere S = ∂B, where B = B_1 ∪ h_1 ∪ B_2 is a 3-ball.
2. The core α_2 of h_2 meets B in exactly two points, p_1 ∈ d_1 and p_2 ∈ d_2, with opposite signs.
   The class of α_2 in π_1(S⁴ \ S) = Z is detected by its intersection number with B. Closed up by a
   short arc outside B, that number is 0. So α_2 is homotopic, relative to its ends and inside
   S⁴ \ S, to a short arc in a collar outside B.
3. In dimension 4 a homotopy of arcs can be made an isotopy. An orientable 1-handle is determined by
   its core (Boyle, Trans. AMS 306 (1988)). So h_2 is a trivial 1-handle.
4. Hence F(C_VT) bounds the solid torus B ∪ h_2, so it is the unknotted torus (Hosokawa–Kawauchi
   1979). T(O) = O × S¹ bounds Δ × S¹, where Δ is a disk bounded by O, so T(O) is unknotted too.

*C_VT is not homotopic to any C_D.* A homotopy keeps the number of disks, so D would need exactly 2
crossings and Gauss word O_1 O_2 U_1 U_2, up to rotation and relabelling. But in the Gauss word of a
planar closed curve, the two occurrences of each double point are separated by an even number of
letters (Gauss). Here O_1 and U_1 are separated by one letter.

The weakest reading of homotopy gives the same conclusion. Every planar 2-crossing diagram (two
kinks) has both chord classes in the trivial double coset; all 16 signed words were checked. In
C_VT, α_2 has class x_1 x_2^{−1}, which is not in ⟨x_2⟩⟨x_1⟩. ∎

**Every link.** Take any diagram D of a link k, and insert the block O_a O_b U_a^+ U_b^− into the
Gauss word of one component. The result is again CP. The same steps give F(C) ≅ F(C_D) = T(k):

1. fuse along the empty chord;
2. cancel the two opposite passages;
3. absorb the unpierced sphere into the neighbouring 1-handles.

But the new word breaks Gauss parity at crossing a. So Theorem 1.2 fails for every link k. These
counterexamples have c(D) + 2 disks, so they are not of minimal chord index. They therefore do not
refute Corollary 1.3 or Theorem 1.4 as statements. They do refute the argument, which never uses
minimality.

**Where the proof breaks.** §2.2 would apply verbatim to C_VT. The step that fails is: "deforming the
union d ∪ α in S⁴ into B by an ambient isotopy of S⁴ keeping the link k = k × {1} ⊂ T(k) fixed, the
union d ∪ α is written as the union d ∪ k". It is asserted without argument, and it carries the whole
theorem.

The underlying confusion is between two kinds of crossing:

* A chord-chord crossing in a disk-chord diagram says nothing about the surface: chords are cores of
  1-handles in S⁴, and they pass through each other freely.
* A crossing of a link diagram does say something.

In C_VT the two chords are forced to cross in S² (by Gauss parity), yet the surface is the unknotted
torus. The proof then needs Lemma 2.1 to remove such chord crossings. That lemma's proof appeals to
"the Z₂-linking numbers of (t_1, clT(t_2))", where t_1 is an arc with its ends on the spinning axis. A
linking number between an arc and a 2-sphere is not defined without a rule for closing the arc up, and
the paper gives none.

**Consequences.**

* Corollary 1.3 and Theorem 1.4 of arXiv 2608.13789 are unproved, since their only proof rests on
  Theorem 1.2. **Additivity of crossing number remains open.**
* The automated (Pith) objection in §1 is not the real gap. For CP diagrams I is the number of disks,
  and homotopy keeps that number.
* Corollary 1.3 itself (c(k) = I(T(k))) also looks open. I(T(k)) ≤ c(k) is trivial. Equality says
  that no circular CP diagram (in effect a welded Gauss diagram) with fewer than c(k) crossings
  presents T(k). That includes the question whether some welded diagram of a classical knot has fewer
  classical crossings than c(k). I found no published answer to that question either way.
* The paper says its method also underlies the author's arXiv 2103.16001; I did not examine that paper.

**Proposition 12.2 (exact computation).** Corollary 1.3 holds for small knots: I(T(k)) = c(k) for
every knot k with c(k) <= 6. That is the unknot, 3_1, 4_1, 5_1, 5_2, 6_1, 6_2, 6_3, the granny and
square knots, and their mirrors. Also I(T(k)) >= 6 for k = 8_20, 10_132 and 10_140.

*Method.* A connected circular CP diagram with n disks is a signed Gauss diagram with n arrows. The
group of F(C) is ⟨x_1, …, x_n | x_{i+1} = w_i⁻¹ x_i w_i⟩, where w_i is the piercing word of chord i.

* I enumerated every such diagram with n <= 5 and no kink: 154,120 diagrams. An arrow with adjacent
  ends can be removed by sliding the end of the 1-handle and absorbing the unpierced sphere, so kink
  diagrams add nothing new.
* For each diagram I computed the gcd of the (n−1)-minors of the Alexander matrix (up to ±t^m and
  t ↔ 1/t). Only 11 polynomials occur: 1; 1−t+t²; 1−3t+t²; 2−3t+2t²; 1−t+t²−t³+t⁴; (1−t+t²)²; and
  five non-symmetric ones. None of these is Δ for 6_1, 6_2 or 6_3. 4_1's polynomial first appears
  at n = 4, and 5_1's and 5_2's at n = 5.
* (1−t+t²)² (the granny, square, 8_20 and 10_140 polynomial) occurs for 10 diagrams with n = 5.
  5_1's polynomial (shared with 10_132) occurs for 2.
* For those 12 diagrams I counted homomorphisms to S₃, S₄ and S₅ sending the meridians into each
  conjugacy class. These counts are invariants of the pair (group, meridian class), so of the surface.
  They separate all 12 from the granny and square knots, 8_20, 10_140 and 10_132. For example, the 10
  diagrams have 9 maps to S₃ with meridians going to transpositions, while the granny has 27. The 2
  diagrams with 5_1's polynomial have exactly 5_1's counts.
* *Controls.* The Alexander routine reproduces KnotInfo's Δ for all 84 prime knots 3_1 … 9_49 from
  Regina diagrams. The classical counts were recomputed independently from SnapPy's simplified
  fundamental groups and meridians, and agree exactly for 5_1, 10_132, 8_20, 10_140 and the granny.

*Scripts* (in `code/kr/`): `chord_index_small.py 5`, `chord_index_sanity.py`,
`chord_index_candidates.py`, `chord_index_classical_sigs.py`, `chord_index_snappy_check.py`.

This is evidence for Corollary 1.3, not a proof. It only shows that a counterexample to
c(k) = I(T(k)) needs c(k) >= 7. A small-knot counterexample would have shown that Kawauchi's
identity, not just its proof, is wrong.

**Certificates.**

* `code/kr/kawauchi_check.py` checks: the Gauss word of C_VT (genus 1 ribbon surface, Gauss parity
  fails); all 16 planar signed 2-crossing words (every chord class trivial, while C_VT has a
  nontrivial one); trefoil # VT and figure-eight # VT (CP, parity fails).
* `code/kr/kawauchi_validate.py` tests the planarity routine on all 250 prime knots 3_1 … 10_165,
  using Regina's oriented Gauss codes. Every diagram comes out planar, and flipping the sign of any
  single crossing makes every one non-planar.
* The surface identification F(C_VT) ≅ T(O) is the hand proof above. It is not machine-checked.

## 13. τ on every prime knot up to 11 crossings, and 13 new additive knots

Nakagane–Sano (arXiv 2111.00388; JKTR 34 (2025)) determined the reduced HOMFLY-PT homology of all 801
prime knots with ≤ 11 crossings by computer. Their published data (github.com/taketo1024/yui-kr,
`results/*.json`, entries [i, j, k, dim]) are in Rasmussen's grading (i, j, k). τ is therefore the span
of (k − j)/2 over the support, which is exactly the t-exponent in their Poincaré series.

**Exact table (computed from their data).**

* τ = c for 627 of the 801 knots, and τ < c for the other 174. No knot has τ > c, as Lemma 1 requires.
* By crossing number, the 174 are: 2 at 8 crossings, 6 at 9, 33 at 10 and 133 at 11.
* Those with c ≤ 9: 8_20 (τ = 6), 8_21 (6), 9_42 (6), 9_44 (7), 9_45 (7), 9_46 (6), 9_48 (7), 9_49 (7).
* The 627 are the 581 adequate knots, plus 46 non-adequate knots.

**Checks of the data against this note.**

1. All 581 KnotInfo-adequate knots have τ = c, as Lemma 3 requires.
2. For all 705 KR-thin knots, τ from the data equals the HOMFLY-PT formula of §11 (`kr2/thin_tau.py`).
   There are 0 mismatches, so the convention used there is confirmed.
3. For T(3,4) = 8_19 and T(3,5) = 10_124, the whole triply graded homology equals the Hogancamp–Mellit
   series, term by term, under j = 2y, i = 2x − 2z, (k − j)/2 = 2z − y (up to shifts). This is the
   dictionary of Proposition 4, so its conventions are now confirmed against an independent direct
   computation. Only one other affine regrading also matches: the q↔t-symmetric one.
4. For all 96 KR-thick knots, τ read from the paper's printed Appendix A equals τ from the JSON data.

**The 46 non-adequate knots with τ = c.**

* 33 of them satisfy c = 2g + b − 1, which puts them in Gruber's family F. For knots this is also
  Diao's zero-deficiency class, since Diao's deficiency is d = c − 2g − b + 1 (arXiv 2007.02819, eq. 1):
  8_19, 9_43, 9_47, 10_124, 10_138, 10_139, 11n_13, 11n_23, 11n_27, 11n_36, 11n_41, 11n_44, 11n_47,
  11n_57, 11n_60, 11n_61, 11n_76, 11n_78, 11n_81, 11n_88, 11n_104, 11n_107, 11n_120, 11n_133, 11n_147,
  11n_148, 11n_149, 11n_153, 11n_158, 11n_166, 11n_173, 11n_177, 11n_182.
* **13 of them are neither adequate nor in F** (all have deficiency 1, c = 2g + b):
  10_128, 10_134, 10_142 (g = 3, b = 4) and 11n_2, 11n_16, 11n_30, 11n_64, 11n_69, 11n_90, 11n_150,
  11n_155, 11n_161, 11n_175 (g = 3, b = 5).
* All 13 are KR-thick, so their homology is printed explicitly in the paper's Appendix A.
* Positivity does not explain τ = c: 9_49 and 10_161 are positive knots with τ < c.

**Theorem C (from Theorem B and the table).** Crossing number is additive on every finite connected
sum of knots, each of which is one of the following:

* an adequate knot;
* a torus knot covered by Proposition 4;
* one of the 46 knots above, or a mirror image of one.

This holds with any number of summands.

* The 13 knots outside adequacy and F are, as far as I can tell, outside every previously known
  additive class: adequate, Gruber/Diao, Kalfagianni–Lee doubles, Kalfagianni–McConkey cables, and Alekseev's locally
  twisted homogeneous links. For the last: his diagrams are homogeneous, so Seifert's algorithm gives the genus
  (Cromwell), and have b Seifert circles (his Cor. 1.3) and c crossings (his Thm 1.1). So c = 2g + b − 1, while these
  13 have c = 2g + b.
* So even a sum of one of them with a single other knot of this list is new once c₁ + c₂ > 20, where
  the census corollary of §2 stops. For example:
  - c(10_128 # 11n_2) = 21;
  - c(10_128 # 10_134 # 10_142) = 30;
  - c(11n_150 # T(4,7)) = 32;
  - c(10_142 # K) = 10 + c(K) for every adequate knot K.
* The 33 knots in F are new in sums with adequate knots outside F. For example,
  c(9_43 # 7_2 # 6_1) = 22.
* The Corollary of §11 also applies: c(K # K′) ≥ c(K) + 1 for each of these K and every nontrivial K′.

*Status.* Theorem C depends on the correctness of the Nakagane–Sano computation for the 46 knots. That
computation is published and its data are public. I did not re-run their program, since no Rust
toolchain is installed here. Checks 1–4 are independent of that program, and all pass.
*Scripts* (in `code/kr/`): `tau_table.py`, `ns_vs_hm.py`, `ns_appendix_check.py`, given the path to the
yui-kr `results` folder.

**A polynomial shortcut does not help (evidence, negative).** Put
τ_P = ½·(span of i + 2j over the monomials of the HOMFLY-PT polynomial), where i + 2j is the sl(2)
quantum grading. It is additive, it equals τ on thin knots, and it bounds the Jones span without
cancellation.

* τ_P ≤ τ on all 801 knots above.
* τ_P ≤ c on all 12,965 KnotInfo knots with ≤ 13 crossings (`tauP_test.py`).
* But τ_P = c holds for exactly the alternating knots among all 12,965 (checked knot by knot), where
  the Jones span already gives c. So it yields no new additive knots.

**Coupling the bounds through one diagram does not close the gap (exact computation, negative).**

* *The bound.* Take a hypothetical diagram with c₊ positive crossings, c₋ negative crossings, writhe
  w = c₊ − c₋ and s Seifert circles. Its crossing number c = c₊ + c₋ must satisfy all of the
  following at once:
  - the homological support bound: c₊ ≥ −min g and c₋ ≥ max g;
  - Morton–Franks–Williams for the a-range of P, in terms of w and s;
  - Morton's bound: z-degree ≤ c − s + 1;
  - 2g₃ ≤ c − s + 1, with c − s + 1 even;
  - s ≥ b, the braid index;
  - slice-Bennequin for Rasmussen's s, both ways.
  
  Let c_LB be the least c for which this system is feasible (`combined_bound.py`). Every ingredient is
  additive under connected sum, using b(K₁ # K₂) = b₁ + b₂ − 1 (Birman–Menasco).
* *Results on the 801 knots.* c_LB never exceeds c. It improves on τ in some cases: 8_20, 8_21, 9_42
  and 9_46 go from 6 to 7, and 10_132 goes from 7 to 8. But c_LB = c holds for exactly the same 627
  knots as τ = c. The gap c − c_LB is 1 for 115 knots, 2 for 55 and 3 for 4.
* So these classical constraints, even used jointly, do not reach 8_20 and its relatives.

## 14. Theorem D: positive braids containing a full twist (an infinite family, via q↔t symmetry)

**Theorem D (proved, from cited theorems).** Let β = β′·Δ² be a positive braid on m strands, with β′
positive and β̂ a knot. Then τ(β̂) = c(β̂) = len(β). Hence crossing number is additive on every
connected sum of such knots, adequate knots and the knots of §13.

*Grading.* In Nakagane–Sano's grading, i = q, j = a and g = (k − j)/2 = gr₋.

*Inputs.*

* **(L1)** Lemma 1. For a positive diagram the support is g ∈ [−c(D), 0].
* **(GHM)** Gorsky–Hogancamp–Mellit, Duke Math. J. 173 (2024), Thm 1.2: the Dunfield–Gukov–Rasmussen
  symmetry holds for every knot. Written in these gradings it is σ: (i, j, g) ↦ (−i, j, g + i), and it
  preserves each a-row. *Check:* σ preserves the computed homology of all 801 knots of §13 exactly
  (`ghm_symmetry_check.py`).
* **(MFW)** Franks–Williams; Morton. For a positive braid γ on m strands with knot closure:
  - the HOMFLY-PT polynomial has lowest a-degree len(γ) − m + 1;
  - its z-degree is at most len(γ) − m + 1 = 2g(γ̂);
  - the term z^{2g(γ̂)} occurs, and only in that lowest a-row.
  
  *Check:* 868 random positive braids (2–5 strands, up to 14 letters, including non-minimal ones), via
  Regina's HOMFLY-PT polynomial (`posbraid_homfly_check.py`), 0 failures.
* **(SD)** Gorsky–Hogancamp–Mellit–Nakagane, Selecta 2019, Thm 1.9, verbatim: "For any braid β on n
  strands one has HHH^n(β ⊗ FT_n)(−2n) ≃ HHH^0(β)". This is unreduced homology, with only a q-shift and
  the homological degree preserved. For knots, unreduced homology is reduced homology ⊗ Q[x] as bigraded
  spaces [R, §2.8], and dividing the Poincaré series by 1/(1 − q) recovers the reduced rows. So the top
  a-row of the closure of γ·Δ² is the bottom a-row of γ̂ (the Hochschild-degree-0 part on m strands),
  shifted by a grading shift that depends only on m. The writhes differ by m(m − 1) for every γ. The g-part of the shift is −(m² − 1),
  forced by T(m, m+1), where it was proved by hand in Prop. 4(b). Checked on 56 torus cases
  (`f1f2.py`).
* **(Z)** Every knot has a class at g = 0. Lee: Kh⁰ ≠ 0. Then steps 2–4 of Lemma 3, which use Rasmussen's
  sl(2) spectral sequence, in which g is the homological degree. *Check:* true for all 801 knots.

*Proof.* Put ℓ = len(β), ℓ′ = len(β′) = ℓ − m(m − 1) and 2g′ = ℓ′ − m + 1.

1. By (MFW), the bottom a-row of β̂′ is the MFW-lower row, and it has a class x with i(x) = ±2g′.
   Lower powers of z cannot reach |q| = 2g′, so this coefficient cannot cancel.
2. By (GHM), σx lies in the same row, with g(σx) − g(x) = ±2g′.
3. By (L1), all g lie in [−ℓ′, 0], so that row has a class y with g(y) ≤ −2g′.
4. By (SD), the top a-row of β̂ has a class at g(y) − (m² − 1) ≤ −2g′ − m² + 1 = −ℓ.
5. By (Z), β̂ also has a class at g = 0.

So τ(β̂) ≥ ℓ ≥ c(β̂) ≥ τ(β̂) (Lemma 1). ∎

*Consequences.*

* **All torus knots.** T(m,n) = (σ₁⋯σ_{m−1})ⁿ = Δ²·(σ₁⋯σ_{m−1})^{n−m} with n > m, so Theorem D gives
  Prop. 4(d). This new route needs neither the clock lemma nor the Catalan change of variables, and
  its grading conventions are machine-checked as listed above.
* **Non-torus examples.** Among KnotInfo's positive braid knots with ≤ 12 crossings (it leaves
  the field blank at 13), 12n_242 and
  12n_725 have positive braid representatives containing Δ² (found by searching rotations of
  equivalent positive words; `garside_summit.py`). So, for example:
  - c(12n_242 # 7_2 # 6_1) = 25;
  - c(12n_725 # K) = 12 + c(K) for every adequate K.
  
  Other positive braid knots in the tables, such as 10_139, 10_152 and 11n_77, showed at most a half
  twist on every positive word found. 10_152 and 11n_77 are adequate, so Lemma 3 covers them; 10_139 is
  covered by Theorem E (§15). (Corrected: an earlier version said all three rested on the §13 data only.)
* **Comparison.** For these knots, c(β̂) = len(β) was already known: Franks–Williams give braid
  index m, and then Yamada/Gruber's bound c ≥ 2g + b − 1 gives it. Additivity among them is Gruber's
  theorem, since they lie in his family F. What is new is additivity with adequate knots outside F
  (and with the §13 knots). I know of no earlier source for this.
* *Strongest objection.* (SD) and (GHM) are deep, and the theorem depends on matching their grading
  conventions. *Answer.* The matching is pinned in three independent ways:
  - (GHM) holds exactly on 801 computed homologies in the form used;
  - the (SD) shift is forced by a hand-proved case and checked in 56 cases;
  - (MFW) is checked on 868 braids.
  
  GHMN's normalisation has since been read off their §3.4 (B_i in degree 0, R(1) in degree 1); it gives the
  same shift directly (§15, step 1).

*Beyond a full twist.* Theorem F (§16) contains this theorem. Theorem E (§15) replaces the full twist by a half twist plus a weak condition. Using
every generator at least twice is not enough: in a random sample (`posbraid_minimal_test.py`), 70 of 83
four-strand closures of such words were not minimal diagrams (all 133 three-strand ones were).

## 15. Theorem E: one half twist is enough; all positive 3-braid knots

Let Δ be the positive half twist on m strands, w₀ the longest element of S_m, and N = m(m − 1)/2 its length.

**Theorem E (proved, from cited theorems).** Let β = ΔW be a positive braid on m strands, where the positive
word W contains a reduced word of w₀ as a (not necessarily consecutive) subword, and let β̂ be a knot. Then
τ(β̂) = c(β̂) = len(β).

Theorem D is the case W = Δβ′. The condition on W cannot simply be dropped: σ₁σ₂σ₁·σ₁ closes to the trefoil.

**Corollary E.** τ = c for every knot that is the closure of a positive 3-braid. So crossing number is additive
on connected sums of adequate knots, positive 3-braid knots, the knots of Theorem E and those of §13.

*Extra input.* **(LW)** Libedinsky–Williamson, Proc. LMS 109 (2014), Thm 1.1: for x, y in the Coxeter group,
Hom(F_x, F_{y⁻¹}⁻¹[i]) is R if x = y and i = 0, and 0 otherwise. Write ∇_y = F_{y⁻¹}⁻¹. Here and in GHMN,
F_s = [B_s → R(1)] and F_s⁻¹ = [R(−1) → B_s] with B_s in degree 0.

*Proof of Theorem E.* Put L = len(β) and d = L − m² + 1.

1. *The top a-row.* By (SD) and centrality of Δ², the top row of β̂ is HHH⁰(Δ⁻¹W), the homology of
   Hom(F_Δ, F(W)). A class in cohomological degree j has gr₋ = j − L − (m − 1): subtract the writhe L, then the
   Hochschild index m − 1.
2. *Filtering F(W).* If ys < y then ∇_y F_s = ∇_{ys}. If ys > y then ∇_y F_s is an iterated extension of ∇_{ys},
   ∇_y(−1) and ∇_y(1)[−1], because F_s is one of F_s⁻¹, R(−1) and R(1)[−1]. So F(W) is an iterated extension of
   shifted ∇'s indexed by walks y₀ = 1, y₁, … in S_m. Reading a letter s, the walk goes *down* to ys if ys < y
   (forced); otherwise it goes *up* to ys or *stays*. A stay contributes a shift [0] or [−1].
3. *Upper bound.* By (LW) only walks ending at w₀ count, and they give degrees 0 ≤ j ≤ #stays. For such a walk
   #stays = len(W) − N − 2·#downs ≤ L − m(m − 1). So the whole top row has gr₋ ≤ −(m² − 1).
4. *Euler characteristic.* A stay contributes v⁻¹ − v = ±z and other steps contribute a unit, so there is no
   cancellation. The top a-coefficient of the HOMFLY-PT polynomial is ±Σ z^{#stays − (m − 1)} over walks from 1 to
   w₀. Its largest exponent is d, attained exactly by walks without downs. Reading W from the right, such a walk
   is forced at every letter; it starts at 1 exactly when W contains a reduced word of w₀. So the leading
   coefficient is ±1, and the top row has a class x with i(x) = −d.
5. *Symmetry.* By (GHM), σx is in the top row with gr₋(σx) = gr₋(x) − d. By step 3, gr₋(σx) ≤ −(m² − 1) − d = −L.
6. By (Z) there is a class with gr₋ = 0. So L ≤ τ(β̂) ≤ c(β̂) ≤ L. ∎

*Proof of Corollary E.* Let β be a positive 3-braid with β̂ a knot; conjugate freely.

* Some conjugate is ΔW. If W contains σ₁σ₂σ₁ or σ₂σ₁σ₂ as a subword, use Theorem E. Otherwise W has at most two
  blocks, and ΔW is conjugate to σ₁^kσ₂, which destabilises to T(2, k): adequate.
* No cyclic rotation contains σ₁σ₂σ₁ or σ₂σ₁σ₂ consecutively. With at least four cyclic blocks, all exponents are
  ≥ 2. With two blocks, an exponent 1 destabilises to T(2, k). If all exponents are ≥ 2, the diagram is adequate:
  the Seifert state always is, and in the other state each crossing has on one side a bigon circle of its
  block, which does not reach its other side. ∎

*Checks* (`theoremE_check.py`, `toprow3.py`).

* `toprow3.py` computes the top a-row of any positive 3-braid from small Rouquier complexes over F_32003. It
  reproduces the published top rows of 8_19, 10_124, 10_139 and 10_152 exactly.
* For the 12-crossing knots 12n_472 and 12n_574, outside the published range, it finds top rows filling
  gr₋ = −12, …, −8, as predicted.
* Steps 3–5 on 40 further 3-braids ΔW: 0 failures. Step 4 against Regina's polynomial on 600 random braids ΔW
  (2–5 strands, 243 with the subword condition): 0 failures.
* Adequacy on 819 three-strand words with all exponents ≥ 2: 0 failures.

*Scope.* Theorem F (§16) contains Theorem E and has a more elementary proof. These knots satisfy c = 2g + b − 1, so
their crossing numbers, and additivity among themselves, were already known (Gruber, Diao; also Alekseev, arXiv
2012.04330). Step 4 overlaps González-Meneses–Manchón (arXiv 1308.1250), who characterise the positive braids with sharp
MFW, and Nakamura (2004), who has MFW-sharp diagrams for closures of positive braids on at most 3 strands. What appears to be new is additivity with adequate knots outside that family; I have
not found it in the literature, but the search was not exhaustive. The link between this a-row and braid
varieties is known (Trinh; Galashin–Lam and others). The proof has not been refereed or formalised.

## 16. Theorem F: every positive braid knot for which Morton–Franks–Williams is sharp

This contains Theorems D and E. Its proof does not use the q↔t symmetry, Serre duality or Libedinsky–Williamson.

*Closed walks.* Let w = s₁⋯s_L be a positive word on m strands. A **closed walk** is a sequence 1 = x₀, x₁, …, x_L = 1
in S_m. If x_{k−1}s_k > x_{k−1}, then x_k = x_{k−1}s_k (forced up). If x_{k−1}s_k < x_{k−1}, then x_k is x_{k−1}s_k (down)
or x_{k−1} (stay).

**Theorem F (proved, from cited theorems).** Let w be a positive braid word of length L on m strands whose closure is a
knot K. If w has a closed walk, then τ(K) = c(K) = L.

*When the condition holds.*

* The sum of z^{#stays} over closed walks is, up to a unit and a power of z, the coefficient of the HOMFLY-PT
  polynomial at the upper Morton–Franks–Williams a-degree. (Expand T_w in the Hecke algebra and read off T₁; see Kálmán,
  arXiv 0803.0103.) So a closed walk exists exactly when MFW is sharp for w. González-Meneses–Manchón (arXiv 1308.1250)
  characterise these braids by word moves.
* The condition survives doubling any letter and inserting σᵢσᵢ anywhere. Doubling: replace up by up–stay, down by
  stay–down, and stay by stay–stay. Inserting: use up–down or stay–stay.
* ΔW with w₀ a subword of W has a closed walk: go up along Δ, then down along the subword, staying elsewhere. So F
  contains E, and hence D.

**Corollary F.** Crossing number is additive on connected sums of knots each of which is adequate, or a knot of
Theorem F, or one of the knots of §13 (or a mirror image of one of these).

*New prime examples.* 13n_300, 13n_604 and 13n_1176 are closures of the 4-strand words 1112113322333, 1112112232223 and
1112111232223. They are not adequate (KnotInfo), are hyperbolic, and have no half twist in any conjugate positive word
(all words enumerated), so neither E nor §13 covers them. For example, c(13n_604 # 7_2 # 6_1) = 26, and
c(13n_300 # K) = 13 + c(K) for every adequate K.

*Proof of Theorem F.* We may take m ≥ 2. Work over ℚ. R = ℚ[x₁, …, x_m], and R̄ is the subring generated by the
differences xᵢ − xⱼ, a polynomial ring in n = m − 1 variables with irrelevant ideal 𝔪. BS(w) = R ⊗_{R^{s₁}} R ⊗ ⋯ ⊗_{R^{s_L}} R,
and ŵ_k is w without its k-th letter.

1. *The top a-row.* It is the cohomology of the complex C with C^T = ⊕ HH₀(BS(w minus T letters)), whose differential
   multiplies two neighbouring factors together, up to sign. The reduced theory uses the same complex C̄ over R̄. A class in
   degree T has gr₋ = T − L − (m − 1) (§15, step 1; the trefoil has T = 1 and gr₋ = −3).
2. *Freeness.* HH₀(BS(u)) is a free graded R-module whose rank is the number #₁(u) of subexpressions of u with product 1.
   - Which tensor factor acts does not matter: neighbouring actions agree on R^s, over which R is finite, and freeness is
     maximal depth.
   - By B_s² ≅ B_s(1) ⊕ B_s(−1), B_sB_tB_s ⊕ B_t ≅ B_tB_sB_t ⊕ B_s, commutation and rotation, Jones's normal-form
     induction makes HH₀(BS(u)) a direct summand of a sum of modules in which the highest letter occurs at most once.
   - A highest letter s occurring once can be deleted. In the rest of the word x₁ + ⋯ + x_s is central, and together with
     R^s it generates R.
   - For the rank, invert the roots: BS(u) becomes the sum of the twisted bimodules R_y over subexpressions, and HH₀(R_y)
     dies unless y = 1.
3. *Finite length.* On C the actions of xᵢ and x_{π(i)} are homotopic, where π is the permutation of w. As K is a knot, 𝔪
   kills H(C̄), so H(C̄) is finite-dimensional.
4. *Local duality.* By step 2 each C̄^T is free over R̄, so its only local cohomology is H^n_𝔪. By step 3,
   RΓ_𝔪(C̄) = C̄. Hence H^j(C̄) = 0 for j < n, and H^n(C̄) = ker( H^n_𝔪(C̄⁰) → H^n_𝔪(C̄¹) ). The socle of H^n_𝔪(R̄) is ℚ, so
   H^n(C̄) contains a copy of **Q_w := ⋂_k ker( A_w → A_{ŵ_k} )**, where A_u := HH₀(BS(u)) ⊗_R ℚ.
5. *Geometry.* Let F_w be the projective variety of galleries of complete flags in ℂ^m, F₀, F₁, …, F_L, with F₀ = F_L the
   standard flag and F_{k−1}, F_k differing at most in the subspace of dimension s_k. Sending x_i^{(k)} to the first Chern
   class of the i-th line quotient of F_k gives a ring map A_w → H*(F_w; ℚ). **It is an isomorphism.**
   - Surjectivity, by induction on L, for galleries ending at any T-fixed flag yB. The flag F_{L−1} moves on a line ℓ ≅ ℙ¹
     through yB. Put z = min(y, ys). Over zB lies a shorter gallery variety. Over ℓ ∖ {zB} lies 𝔸¹ times a shorter one,
     trivialised by a root subgroup of B. All odd cohomology vanishes, so the long exact sequence is short exact. The
     image of the compactly supported part consists of products of the hyperplane class of ℓ with tautological classes.
   - Both sides have dimension #₁(w), by step 2 and by the same paving.
   - The map A_w → A_{ŵ_k} becomes restriction to the closed subvariety Z_k = {F_{k−1} = F_k} ≅ F_{ŵ_k}.
6. *A nonzero element of Q_w.* Let U = F_w ∖ ⋃ Z_k, the galleries in which every step moves. If F_{k−1} lies in the Schubert
   cell of x, the flags available for F_k lie in the cell of xs when xs > x. When xs < x they lie in the cells of xs and
   of x, and both occur. So U ≠ ∅ exactly when w has a closed walk. If U ≠ ∅, put d = dim U. Take a small ball in U
   around a smooth point lying on just one irreducible component V, with dim V = d. A generator of its H_c^{2d} maps to a
   class a ∈ H^{2d}(F_w) that pairs to 1 with the fundamental class of the closure of V, so a ≠ 0. It restricts to 0 on every Z_k. So a ∈ Q_w.
7. *Conclusion.* H^{m−1}(C̄) ≠ 0, so there is a class with gr₋ = (m − 1) − L − (m − 1) = −L. Every knot has a class with
   gr₋ = 0 (§14, (Z)). Hence L ≤ τ(K) ≤ c(K) ≤ L. ∎

*Checks* (all in `code/kr/`).

* `gallery_check.py`: Q_w computed by plain linear algebra for all 941 classes of words up to rotation and braid relations with
  m = 2, L ≤ 9; m = 3, L ≤ 10; m = 4, L ≤ 9; m = 5, L ≤ 8 (links included). 0 failures of each of these:
  - dim A_w = #₁(w);
  - Q_w ≠ 0 exactly when a closed walk exists;
  - the top degree of Q_w is the largest number of stays, with multiplicity the number of such walks;
  - the walk polynomial satisfies the HOMFLY skein rule for squares.
* `point_count_check.py`: step 5 by counting points. For all 254 words with m = 3, L ≤ 7 and q = 2, 3, the number of
  points of F_w over F_q, counted by brute force, equals the graded dimension of A_w at q. The same count for U matches
  the walk formula. 508 cases, 0 failures.
* `theoremF_duality_check.py`: step 4 against `toprow3.py`, which shares no code with it. For 16 three-strand knot
  classes with L ≤ 10, the lowest group of the top row has exactly the graded dimension of Q_w, including multiplicity 2 and
  the five cases where both vanish.
* `theoremF_table_check.py`: all 17 knots that KnotInfo marks as positive braid knots (it records this only up to 12
  crossings) have a closed walk, and the word length is c each time.
* `theoremF_new_examples.py`, `theoremF_prime_examples.py`, `theoremF_identify.py`: the examples above. Hyperbolicity is
  numerical (SnapPy), not certified.

*What is old and what is new.*

* Old: that c(K) = L for these knots, and additivity among them. MFW sharpness gives c = 2g + b − 1 (Gruber; Diao;
  González-Meneses–Manchón; Alekseev, arXiv 2012.04330, for a wider class of diagrams; see also arXiv 2211.16434).
  The link between Khovanov–Rozansky homology and braid varieties is also known (Trinh; Galashin–Lam; and others).
* New as far as I can tell: τ = c for them, and therefore additivity with adequate knots outside that family. I also have
  not found the non-vanishing statement of steps 4–6 elsewhere. C. Li (arXiv 2505.14182) treats the three highest
  homological degrees of positive braids; this is the lowest one. The search was not exhaustive.
* *Strongest objection.* The class is still special. It contains no knot with c > 2g + b − 1, and τ < c for many knots
  (8_20), so this does not approach additivity in general. *Answer.* Agreed; none is claimed.
* The proof has not been refereed or formalised.

## 17. Theorem G: arbitrary braid words, and crossing numbers the classical bounds miss

The proof of Theorem F uses positivity only to identify the end complexes. Dropping it gives a criterion for every braid word.

*Setting.* w is a word in σ₁^{±1}, …, σ_{m−1}^{±1} whose closure is a knot K, with c₊ positive and c₋ negative letters and
L = c₊ + c₋. Let u = w₊ be the word of its positive letters. For a negative letter σ_t^{−1} of w, let u ⊕ t be u with t
inserted at the place where that letter stood. A_u is as in §16. Define

  Q⁻(w) = { a ∈ A_u : a ↦ 0 when any letter of u is dropped, and a ↦ 0 under each insertion A_u → A_{u⊕t} },

where the insertion map multiplies by x_t ⊗ 1 − 1 ⊗ x_{t+1} at the new letter. Let Q⁺(w) = Q⁻(w̄), with w̄ the mirror word.

**Theorem G (proved, from cited theorems).**

1. Reduced HOMFLY-PT homology of K has a class at gr₋ = −c₊ if Q⁻(w) ≠ 0, and at gr₋ = +c₋ if Q⁺(w) ≠ 0. So if both are
   nonzero, τ(K) = c(K) = L. (The converse of the first sentence holds too, given freeness of all Hochschild degrees of
   Bott–Samelson bimodules in type A.)
2. For a positive word v let D(v) be the largest value of #up + #stay over closed walks of v (§16), or −∞ if there is none.
   If D(u) ≥ 0 and D(u ⊕ t) ≤ D(u) for every negative letter of w, then Q⁻(w) ≠ 0.
3. D(…ss…) = max( D(…s…), D(……) ) + 1. So if the condition in (2) holds when a block s^e has exponents e₀ and e₀ + 1,
   it holds for all e ≥ e₀.

Crossing number is additive on connected sums of such knots with each other, with adequate knots and with those of §13.

*Proof of (1).* F_s = [B_s → R(1)] and F_s^{−1} = [R(−1) → B_s], with B_s in degree 0. The lowest term of the complex has
degree −c₋: positive letters give B_s and negative letters give R, so it is HH₀(BS(u)). Leaving it means dropping a positive
letter or inserting a negative one, by the maps above. Steps 2–4 of §16 apply unchanged with lowest degree −c₋. The group in
degree −c₋ + (m − 1) of the top a-row contains Q⁻(w), and has gr₋ = −c₋ + (m − 1) − (c₊ − c₋) − (m − 1) = −c₊. The other end is the mirror image, since
mirroring dualises the homology and negates gr₋. Then Lemma 1 gives L ≤ τ ≤ c ≤ L.

*Proof of (2).* Under A_u ≅ H*(F_u), the insertion map is the Gysin map of i: F_u ↪ F_{u⊕t}. Here F_u is the zero locus of the
natural section of the line bundle Hom(F^t_{k−1}/F^{t−1}, F^{t+1}/F^t_k), whose first Chern class is, up to sign,
x_t ⊗ 1 − 1 ⊗ x_{t+1}. Let U_u be the open part; its cells have dimension #up + #stay, so dim U_u = D(u) =: d. Take a from step 6 of §16,
supported in a small ball O around a smooth point p of a d-dimensional component of U_u. Then a restricts to 0 when a letter is
dropped. Its Gysin image comes from H_c^{2d+2}(O′), where O′ is a neighbourhood of p in F_{u⊕t} with O′ ∩ F_u = O. If dim O′ > d, some component of
F_{u⊕t} through p leaves F_u. Near p all other steps still move, so U_{u⊕t} has dimension > d, contradicting
D(u ⊕ t) ≤ d. So dim O′ ≤ d, H_c^{2d+2}(O′) = 0, and a ∈ Q⁻(w).

*Proof of (3).* If xs > x, the letters ss, s and ∅ allow (value, end) (2, xs), (1, x) for ss; (1, xs) for s; (0, x) for ∅. If xs < x they
allow (2, x), (1, xs), (1, x) for ss, the last being redundant; (1, x), (0, xs) for s; (0, x) for ∅. In both cases the options for ss are those of s
and ∅ raised by 1, up to dominated ones. ∎

**Corollary G1.** Let w be a homogeneous word (each σᵢ occurs with one sign only) with knot closure. If the positive part
and the mirrored negative part both have closed walks, then τ(K) = c(K) = L. *Proof.* Each inserted letter t occurs once in u ⊕ t. A closed walk
must go up at it and can never come back down. So D(u ⊕ t) = −∞. ∎ (c = L is Alekseev's territory; τ = c is new.) KnotInfo's
words for 33 non-adequate knots up to 11 crossings satisfy this, so those no longer rest on published data.

**Corollary G2 (an infinite family).** For odd e ≥ 1 let K_e be the closure of the 6-strand word

  σ₂³ σ₃ (σ₃σ₄σ₅)⁵ σ₁⁻³ σ₂⁻³ σ₃ᵉ σ₁⁻¹.

Then c(K_e) = 26 + e, and c(K_e # K) = c(K_e) + c(K) for every adequate K. *Proof.* (2) at both ends for e = 1 and 2, by computing D in S₆; then (3).
At the negative end the block σ₃ᵉ consists of inserted letters, all at one place, so its condition does not depend on e. ∎

| e | c(K_e) | D(u), max D(u⊕t) | best classical bound I could assemble | a₊, c₊ | 2g + 5 | volume (numerical) |
|---|---|---|---|---|---|---|
| 3 | 29 | 15, 15 | 28 | 20, 22 | 27 | 26.6862 |
| 5 | 31 | 17, 17 | 30 | 22, 24 | 29 | 28.1925 |
| 7 | 33 | 19, 19 | 32 | 24, 26 | 31 | 28.6972 |
| 9 | 35 | 21, 21 | 34 | 26, 28 | 33 | 28.9148 |

These four are hyperbolic (numerically, all tetrahedra positively oriented), hence prime.

*The classical bound used* (`fair_classical.py`). It is the least c for which some (c₊, c₋, number of Seifert circles) satisfies all of
these at once:
- Thistlethwaite's bounds c₊ ≥ a₊ and c₋ ≥ a₋ from the two-variable Kauffman polynomial, both sharp only for adequate diagrams, which I
  excluded outright in the classical side's favour;
- Morton–Franks–Williams with writhe;
- Morton's z-degree bound;
- the genus from knot Floer homology;
- parity.

**Corollary G3 (Tait-type).** If Q⁻(w) ≠ 0, every diagram of K has at least c₊ positive crossings. If Q⁺(w) ≠ 0, every diagram has at least c₋
negative crossings. So under Theorem G(1) every minimal diagram of K has exactly c₊ positive and c₋ negative crossings, hence the same writhe.
*Proof.* By Lemma 1 the support for any diagram D′ lies in [−c₊(D′), c₋(D′)], and it contains −c₊, respectively c₋. ∎ The same argument shows that all minimal
diagrams of any knot with τ = c have equal writhe. For adequate knots this is known (Thistlethwaite). Every diagram of K_e has at least 19 + e positive and at least 7 negative crossings.

**Coloured Jones degree bounds: colours 1 to 9 cannot give c(K_e) for e = 3, 5, 7, 9 (proved).** The degree bounds of the n-parallel Kauffman bracket, at framing 0, are
2c₊n² + 2n(s_B + w) − 2 on one side and 2c₋n² + 2n(s_A − w) − 2 on the other. Suppose K_e had a diagram D′ with c₊ − 1 positive and c₋ negative crossings.
The second bound is sharp for K_e's braid and forces s_A(D′) = s_A − 1. The first forces at most s_B(D′) ≥ n + s_B + 1. The only general limit is
s_A + s_B ≤ c + 2, which allows s_B(D′) up to 22, 24, 26, 28 while s_B = 12, 14, 16, 18. So for n ≤ 9 these bounds cannot exclude D′ (`colored_jones_limit.py`).
Higher colours are not settled by this.

**A false start, kept for the record.** I first found five knots with 16 or 18 crossings where adequacy, Gruber's bound and
Morton + Yamada all fail, and took them to be beyond classical methods. They are not. Adding the Kauffman polynomial, the
tool Stoimenow uses ("Applications of the Jones semiadequacy tests", Lemma 5.1), recovers all five values. There a₊ = c₊ − 1. The family above
was built so that a₊ = c₊ − 2, using a non-adequate part on four strands.

*Checks* (in `code/kr/`).

* `mixed_criterion.py`: (1), including the converse, against Nakagane–Sano's homology, both ends, on every knot with ≤ 11 crossings whose word has at most 9
  letters of each sign: 702 knots, one fixed orientation convention, 0 failures. The other 99 were skipped for size.
* `mixed_walks.py`: (2) against exact linear algebra on 1,503 ends: 0 violations. The condition detects 772 of the 774 nonzero cases.
* `borderline_check.py`: the family K_e uses (2) with equality, D(u ⊕ t) = D(u), for e ≥ 2, so this case was tested separately on random words with 3–5
  strands and 4–9 positive letters. Equality: 314 words, Q⁻ ≠ 0 every time. Excess 1: 15,937 words, Q⁻ = 0 every time. No larger excess occurred. The negative end
  of K₃ was also confirmed by exact algebra; the positive end (22 letters) is too large for that and rests on the proof.
* `beyond_checks.py`: among KnotInfo's 12- and 13-crossing knots the condition holds for 1,612, and the word length equals c every time. A single longer
  word would have refuted the theorem.
* `gap_family.py`: recursion (3) on 20,000 random words, 0 failures; the table.
* `kauffman2.py`: the Kauffman polynomial code. On 179 knots it is unchanged by conjugation, Reidemeister II and stabilisation, and a₊ = c₊, a₋ = c₋ hold exactly when the
  diagram is adequate on that side. 0 failures.

**Cabling does not get around τ < c (exact computation, negative).** If the extreme group could survive in a cable of w when it
vanishes for w, coloured versions of τ might reach knots like 8_20 and would be the natural next additive invariants. In every case computed it does not.

* 8_20: Q⁻ = 0 for the word, and Q⁻ = 0 for its blackboard 2-cable with either one-letter twist (`cable_exact.py`). Controls 4_1 and 3_1:
  nonzero for the word and for the 2-cable with the negative twist.
* Sweep (`cable_sweep.py`): 185 of the 255 cyclically reduced 3-strand knot words with ≤ 8 letters and 1–3 positive letters, taken in order of size
  until the time limit. The 2-cable has Q⁻ ≠ 0 for some twist exactly when the word does: 18 yes, 167 no, no exceptions.
* This suggests, but does not prove, that Q⁻(w⁽²⁾) ≠ 0 if and only if Q⁻(w) ≠ 0. It concerns only the extreme groups. A coloured bound
  could still beat τ on 8_20 without reaching 8.
* The walk condition of Theorem G(2) is too weak to test this: it fails on 2-cables of some adequate knots, such as 6_2.

*Scope and strongest objection.*

* "Beyond the classical bounds" means the listed bounds, combined as described. Coloured Jones degree bounds are ruled out for
  colours up to 9 on the four members tabulated. I have not tested higher colours, cabled Khovanov homology or further semiadequacy tests, and one of them might also give c(K_e).
* I found no earlier crossing number bound from HOMFLY-PT homology, and no earlier form of Theorem G. The search was not exhaustive.
* τ < c for 174 of the 801 knots up to 11 crossings, so no choice of diagram can make this method prove additivity in general. That problem
  remains open.
* The proof has not been refereed or formalised.

## Reproduce

Python 3.10 venv with `snappy`, `regina` (7.4), `database_knotinfo`, `sympy`. §11: `code/kr/` (pure Python + sympy):
`hm.py` (Hogancamp–Mellit recursion), `tau_torus.py` (full polynomials, 28 knots), `extreme.py 9 40` (max/min
recursion, 167 knots), `check_dgr3.py` (DGR comparison), `f1f2.py` (F1 and bottom-row symmetry), `clock_big.py`
(Lemma C to 200). §15: `toprow3.py` (no dependencies), `theoremE_check.py` (snappy, regina; about 10 minutes). §16: run inside `code/kr`: `gallery_check.py`,
`theoremF_duality_check.py`, `point_count_check.py` (no dependencies, under a minute each), the other `theoremF_*.py` (snappy, database_knotinfo). §17: `gap_family.py`, `kauffman2.py`, `mixed_walks.py`,
`beyond_checks.py`, and `mixed_criterion.py <yui-kr results folder>`. §12: `cd code/kr && python -I kawauchi_check.py` (no dependencies) and
`python -I kawauchi_validate.py` (needs snappy and regina). Run the ones taking a path argument as `python -I script.py code/kr`; the max/min recursion
uses a lot of memory beyond m = 9 (about 20 GB at m = 13). Scripts in `code/`
(run with the code folder on `sys.path`); controls in `code/realize.py` validated against KnotInfo
Alexander polynomials (1,990 evaluations, no mismatch) and against T(2,7) (cannot realize 4_1) and
3_1#3_1 (cannot realize 5_1 or 4_1).
