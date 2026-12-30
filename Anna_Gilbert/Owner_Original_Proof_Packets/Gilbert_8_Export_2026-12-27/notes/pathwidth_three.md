# Metric repair at pathwidth three

[Overview](../README.md) · [Q2](../questions/Q2.md) · [Coverage](../VERIFICATION.md)

Research draft, 26 December 2026. The first version of Lemma 1 was false. The revised §4 allows simultaneous swaps. The additions in §§3.1–3.2, 5 and 6.1 address the remaining review questions. Unrefereed.

**Theorem (draft).** On simple undirected graphs of pathwidth at most three, both metric repair and increase-only metric repair with positive binary integer lengths and unit modification costs admit strongly polynomial algorithms. Together with [Theorem B](metric_repair_note.md) and the [treewidth-two algorithm](interval_repair.md), the resulting weak-hardness thresholds are treewidth 3 and pathwidth 4, assuming P ≠ NP.

The proof counts a particular normalized table. It does not assert a bound for arbitrary chains glued along triples. In particular, simulating parallel edges between a departing and an arriving vertex by subdivisions may destroy the width-three decomposition.

## 1. Three pairs of active vertices

Use a path decomposition of width three. For fixed width a decomposition can also be found in polynomial time by the [fixed-pathwidth algorithm of Bodlaender and Kloks](https://www.sciencedirect.com/science/article/pii/S0196677496900498). Make the bags of size four, with consecutive bags overlapping in three vertices. One construction starts with the introduce/forget sequence with at most four live vertices. Keep four places occupied by adding dummy vertices, replace a forgotten vertex by a fresh dummy and replace a dummy at each introduction. The successive four-sets differ by one replacement. Add initial and final dummy replacements as needed so each relevant bag has a preceding and a following triple. There are O(n) changes. Assign each edge to one bag containing it.

Process a bag from its incoming triple to its outgoing triple.

* For equal triples the fourth vertex appears in this bag alone. Process its incident edges as a star, and any edges internal to the triple separately.
* For different triples exactly one vertex A is replaced by X. Process edges inside the incoming triple, then the possible edge AX, then edges inside the outgoing triple. Assign any edge in both triples just once. Call the middle operation a **slide**. There is at most one AX because the graph is simple.

The three active positions persist, with X taking the position of A. Index the three unordered pairs of positions by a,b,c. At a slide two pairs move and one stays fixed. This schedule of moves is independent of which edges are changed.

At a fixed choice of modified edges, a kept edge imposes its given distance, a modified MR edge imposes nothing, and a modified increase-only edge imposes its given length as a lower bound. Charge one for each modification. As in the treewidth-two proof, use pseudometrics and floor distinct-vertex distances at one at the end. A feasible system of pairwise upper and lower bounds extends to a pseudometric iff no lower bound exceeds the shortest path in the upper bounds. Necessity is the triangle inequality. For sufficiency take those shortest distances, replacing infinity by a common sufficiently large constant. This criterion also works with some distances prescribed exactly.

Store the set of feasible terminal triangles as

    R_i ≤ t_i ≤ D_i    (i=a,b,c),    t a nonnegative triangle.

Normalize D to its shortest-path closure and R to the strongest lower bounds, including zero. Thus D is an extended triangle and R_i ≥ R_j−D_k for distinct i,j,k. Initially D_i=∞ and R_i=0. Bounds R are finite. An infinite D in a subtraction from a finite number gives minus infinity. The usual conventions for addition with infinity apply.

## 2. Exact elementary operations

**Upper bound w on c.** Reject if w < R_c. Otherwise, with simultaneous right sides,

    D_c ← min(D_c,w)
    D_b ← min(D_b,D_a+w)        R_b ← max(R_b,R_a−w)
    D_a ← min(D_a,D_b+w)        R_a ← max(R_a,R_b−w).

R_c stays fixed. **Lower bound q on c.** Reject if q > D_c. Otherwise

    R_c ← max(R_c,q)
    R_b ← max(R_b,q−D_a)        R_a ← max(R_a,q−D_b).

These formulas follow by closing a triangle. For example the strongest lower bound on b is the maximum of its own bound, zero and either other lower bound minus the remaining upper distance. This follows by fixing b to a proposed value and applying the shortest-path criterion. An indirect tightening of an upper bound never needs a second pass around the triangle, since a return through the same edge adds nonnegative length. Equivalently the new upper bound w serves as a shortcut between a and b in the formulas. The displayed updates preserve normalization.

An ordinary kept edge imposes both bounds, a modified one only the required lower bound if any. For a star enumerate the at most eight choices. A kept leg to vertex i has upper and lower length w_i, a modified leg has no upper bound, and has lower w_i in increase-only repair or zero otherwise. Missing legs have neither constraint. For each two kept legs impose upper w_i+w_j on their pair. For each lower leg bound q_i and each other kept leg impose lower q_i−w_j on their pair if positive. These are exactly the tests for adjoining the center by the shortest-path criterion. The center occurs nowhere else.

**Slide of given length w.** For each moving pair i, if the slide is kept put

    D_i ← D_i+w,       R_i ← max(0,R_i−w,w−D_i).

If modified put D_i ← ∞ and put R_i ← max(0,w−D_i) using the old D_i for increase-only repair, or zero for MR. An absent edge acts as a free MR deletion. The stationary pair does not change.

To check the slide, join the old triangle of bounds to the new prescribed triangle at the two stationary vertices and include AX with its chosen bounds. Any old lower bound involving A can be tested via the old upper distances, the new stationary distance, or a kept AX followed by new distances. The stationary distance is already between its old bounds. An AX lower bound is tested by a path through one stationary vertex, using an old upper distance and a new distance. A shortcut to a new distance can only use the old stationary distance or a kept AX and an old upper distance. Paths involving both stationary vertices give no extra tests by the two triangle inequalities. This gives exactly the stated rules. For example a path A–B–C using an old upper AB and the prescribed BC is long enough for the old AC lower bound since R_BC ≥ R_AC−D_AB. The moving bounds remain normalized by the old triangle inequalities and lower-bound closure.

For more detail, let B,C be stationary, let t=BC be prescribed and let u=XB,v=XC be prescribed. To adjoin A, its distances to B,C,X must lie in intervals [R_AB,D_AB], [R_AC,D_AC] and [l,h] respectively, where [l,h] is the slide constraint. Given a prescribed metric on B,C,X, intervals [l_i,h_i] permit this extension exactly when for each distinct i,j we have

    max(l_i−h_j,l_j−h_i) ≤ dist(i,j) ≤ h_i+h_j.

Indeed these are precisely the shortest-path tests on the three prescribed edges and the three legs to A. For B,C the tests follow from the old bounds on t. For X,B and X,C they give the slide update directly. Gluing back the old prefix along A,B,C is valid since its whole triangle is now specified. For normalization, on a kept slide the two moving upper bounds increase by the same w. The two moving lower bounds differ by at most D_BC since each of the three terms in their maxima differs by at most D_BC when finite. In the infinite cases the same inequalities follow directly from the old closure. Also each new moving lower minus the other new moving upper is at most R_BC, and R_BC minus a new moving upper is bounded by the other new moving lower. For an absent or modified slide the moving upper bounds are infinite and the only remaining cross-test is the difference of the moving lower bounds against D_BC.

At each time, cost and pending local choice, retain only incomparable profiles, preferring larger D and smaller R. Equal profiles need one representative. Every operation is monotone in this order, including feasibility. Thus a retained final profile can be obtained by a run whose prefixes are all undominated among all reachable profiles at their respective times, costs and pending choices. Indeed any discarded prefix has a dominating retained one, and continuation preserves dominance. Pad the local choices by identities to give a fixed schedule with a constant number of pending labels at each time. This permits pruning even between the individual bounds of a star. Future actions for two runs with the same label are identical if the same subsequent choices are made.

The remaining issue is table size. All statements below refer to one such run until comparisons with other runs are explicitly made.

[SlideExact](../lean/SlideExact.lean) derives both slide projections from the extension criterion. [ProfileSemantics](../lean/ProfileSemantics.lean) checks how all four nonidentity operations act on actual triangles for the capped equations. [PrefixPruning](../lean/PrefixPruning.lean) supplies a retained history for every maximal row when the finite reachable layers obey the stated predecessor and successor equations. These results still need a global graph-to-run construction and the full bound on descriptions.

## 3. Tracing a coordinate

Use the signed coordinates D_i and S_i=−R_i, so larger is always better. Ignore infinite D and zero R as final values to trace. A finite D starts at an upper cap. A negative S starts at a lower bound or comes from a D by a **mark**, the subtraction of a lower bound or slide length. Treat a direct lower-bound start as already marked. No trace has more than one mark. Between these events:

* Staying on a pair adds the fixed length of each kept slide moving that pair, and otherwise adds zero. No trace continues on a moving pair across an absent or modified slide except through a mark.
* A **switch** from a to b by an upper bound w on c adds w, for either sign. At such a switch the new D_c=w. Indeed if the old D_c<w, normalization makes the switched candidate strictly worse than staying. A mark changing pairs counts separately.

### 3.1 Consistent choices at ties

Fix a run and number its elementary operations from 1 to T. This numbering includes identity padding within each local choice, so the slide positions agree across all runs. For the proof one may replace every infinite upper distance by a single integer K greater than twice the sum of the maximum absolute local constants over all steps, plus one. All genuine finite candidates are smaller than K by the trace formulas. A moving upper distance is then clipped to K on a kept slide. A missing upper distance contributes nothing positive to a demand, and the artificial value K never starts a genuine finite trace. This convention is for the argument only.

Use two layers, D and S=−R. An ordinary arc has the same cost in both layers. It is a stay of cost zero at a bound, a stay with the appropriate motion cost at a kept slide, the unmoved stay at a missing or modified slide, or a switch of cost w across an upper cap. At each operation the numerical update takes the minimum over applicable ordinary arcs and any fresh or marked candidates. In the S layer a zero candidate is always available. A marked arc transfers a D value into the S layer by subtracting a lower bound or a slide length. Birth and mark times are therefore well defined. Give an artificial K or zero candidate a fresh origin whenever needed. Neither can be on the relevant part of a finite D or negative S trace.

At every slot and time choose the candidate of smallest signed value. Among ties prefer the latest mark in the S layer, then the latest birth, then the smallest predecessor slot for ties between ordinary arcs. Resolve any remaining ties by a fixed local order. Store this choice once for the analysis. A newly born D wins a tie at its own cap. The same rule is used at every earlier vertex of a chosen trace. Ordinary arcs preserve both timestamps. A marked arc from D assigns the current mark time and preserves the birth time, so replacing its D prefix by a later-born tied D improves the marked candidate. These facts imply by induction that the timestamps chosen locally are optimal among all expanded candidates, even if a tied argument was discarded earlier. In particular, if the chosen D starts before a cut, no minimizing expansion of it can start at or after that cut. The corresponding statement holds for the mark time of a chosen negative S.

**Common-route lemma.** Two portions without new marks, occupying the same slot at the beginning and at the end of an interval, use identical slots throughout that interval.

*Proof.* For a numerical value v use the integer label

    ((v B + m) B + b),     B = T+2.

Here m and b are reverse time indices for mark and birth, with one fixed mark digit on the D layer. Both digits lie in [0,B−1]. The label orders candidates by the three priorities preceding the final slot choice. Integer inputs ensure that no lower-priority digit can reverse a comparison. Ordinary arcs of length w add wB² in either layer. In particular, ordinary continuations from a zero or clipped value are still competitors even if a fresh candidate wins.

Let f and g be the labels in the two layers of interest, possibly the same layer twice. For every ordinary arc i→j of encoded cost u, both labels at j are at most their values at i plus u. Along the first chosen route the inequality for f is equality, so g−f cannot increase. Along the second route it cannot decrease. Their endpoints agree in slot and time, so both gaps are constant. Every arc on either route is consequently tight for both labels. Starting at the common end, each route chose the smallest tight ordinary predecessor slot there. Each choice is an available tight alternative to the other. The two predecessor slots coincide. Backward induction proves the lemma. This proof allows competing fresh births or marks at intermediate layers. Only the two selected segments must be ordinary. ∎

[CommonRoute.lean](../lean/CommonRoute.lean) proves the integer priority encoding, common increments, gap comparison and backward induction under these label inequalities and predecessor choices. The labels are a proof device. The optimizer need only retain its original six numerical bounds.

### 3.2 From the updates to the trace transitions

At an upper cap the formula for each D is a minimum including the old D and each R is a maximum including the old R. The capped D is at most w. An ordinary distance stay on the capped slot implies old D strictly below w by the birth rule. These are exactly the inequalities and selected predecessors used by [TraceCaps](../lean/TraceCaps.lean).

At a lower bound, a continuing unmarked trace stays at the same value. All upper bounds are unchanged and all demands can only increase. A kept slide adds the slot motion to an ordinary signed trace, and the remaining upper bounds increase by at most their motion while demands fall by at most that much. A removed slide leaves only one ordinary stay, making a disjoint pair of continuing traces impossible. An identity changes nothing. [TraceLink](../lean/TraceLink.lean) derives all three sign cases in §4 from the normalized update equations, including kept slides, missing and modified slides, both kinds of bound and identities. The hypotheses include normalized states and the chosen ordinary predecessor equalities. This is a statement about mathematical recurrences, without any reliance on an enumeration of small triples.

Call an offset **simple** when it uses a bounded absolute constant number of switches, marks, input constants and uninterrupted stays. At any fixed input there are polynomially many such numbers for each fixed bound. A stay on one pair between two specified times has a predetermined sum because all slides moving that pair during the stay must be kept. Starts and local constants come from a polynomial list. Differences and sums of a fixed number of simple offsets still have polynomially many possibilities. No fixed bound depends on the input length.

## 4. Disjoint traces can switch at only one time

**Lemma 1, corrected.** During a common time interval without marks on which two continuing traces always occupy distinct pairs, **at most one time step contains a switch**. Both traces may switch at that step. In particular each trace switches at most once.

[DisjointTraces](../lean/DisjointTraces.lean), theorem `corrected`, derives the one-time bound directly for any finite sequence of the normalized updates and any of the four distance/demand combinations. It assumes distinct occupied slots, valid normalized states, positive continuing demands and the ordinary predecessor equalities of §3.2. The graph-to-profile correspondence and subsequent counting argument still require separate proofs.

The old claim of one individual switch in total is false. For example an upper bound of 5 on pair 2 takes D=(10,16,10), R=(2,12,2) to D=(10,15,5), R=(7,12,2). Distance 0 moves to 1 as demand 1 moves to 0. Both improvements are strict. The [review below](#review-history) records the counterexample. We count switching times to include this case.

**Proof.** Call the occupied pairs X,Y and the free pair Z. After a switch rename the three pairs so the same two traces still occupy X,Y respectively. A cap w>0 permits switching between exactly the two uncapped slots. A single switch must move into Z via a cap on the other occupied slot. A simultaneous switch must exchange X,Y via a cap on Z. Two traces of equal sign cannot exchange, since their signed values a,b would have to satisfy a+w≤b and b+w≤a.

At a single switch the trace staying on the capped pair cannot be a distance. The switch makes the cap attaining by §3, and the latest-birth convention then starts a fresh distance there. This already excludes all switching for two distances.

For a step without switching write x,y,z for the length added by kept motion to the three respective pairs, zero on unmoved pairs. Every slide moves two of the three pairs, so a deleted or absent slide would interrupt at least one trace. Thus z≤x+y. At bounds all increments are zero. Traced distances gain their increment exactly and traced positive demands lose it exactly. Other distances gain at most their increment and other demands lose at most their increment. These statements follow directly from §2.

**Two demands.** After a single switch X→Z via Y, in the new names

    R_Z ≥ R_X + R_Y.

Indeed the old X demand remains available on the new free pair, the trace lost w, and the Y demand is at most w. The same holds interchanging X,Y. The inequality persists on nonswitching steps since z≤x+y. Neither positive demand can now switch into Z, whose demand already exceeds both. This proves the claim for equal signs.

**One distance and one demand.** Put the distance on X and the positive demand on Y. The two inequalities to preserve after the first switching time are

    (I)   D_X ≥ D_Z + R_Y,
    (II)  D_X + R_X ≥ D_Y + R_Y.

To check persistence, on a nonswitching step D_X increases by x and R_Y decreases by y. The right side of (I) increases by at most z−y≤x. The left side of (II) cannot decrease and the right side cannot increase.

There are two possibilities for the first switching time. In both cases write A for the old distance on X and use the new names on the right.

* **Single switch X→Z via Y.** Only the distance can switch alone. Now D_X=A+w, D_Z≤A and R_Y≤D_Y≤w, proving (I). Normalization gives R_Y≤R_X+D_Z. Thus D_Y+R_Y≤w+R_X+A=D_X+R_X. This proves (II) even if the switch tied another candidate.
* **Exchange via Z.** Let B be the old demand on Y. Now D_X=A+w, R_Y=B−w, D_Z≤w, D_Y≤A and R_X≥B. Since R_Y≤D_Y≤A, (I) follows. Also D_X+R_X≥A+w+B>A+B−w≥D_Y+R_Y. Thus (II) holds.

Once the two inequalities hold, a single switch would require D_X+v≤D_Z for its cap v>0, contradicting (I). An exchange would require both D_X+v≤D_Y and R_Y−v≥R_X, contradicting (II) after addition. These cases exhaust the possibilities. ∎

**Direct check of the proposed second switch.** Keep the old names a,b,c through a swap at cap w on c. Distance A moves a→b and demand B moves b→a. The new demand on a is B−w, at most the new distance on a, which is at most A. Until the next switch, write L_a,L_b,L_c for the sums of motion on the three slots. The demand trace on a must remain strictly positive, so

    L_a < B−w ≤ A,       L_c ≤ L_a+L_b < A+L_b.

The second inequality uses only the fact that each slide moves two pairs. Hence D_c≤w+L_c<A+w+L_b=D_b. A move b→c at any new cap v would need D_b+v≤D_c, which cannot even tie. This is how the demand on a limits motion of the unoccupied c even though there is no trace on c. The [direct Lean calculation](../lean/AfterSwap.lean) also excludes a reverse exchange.

For a finite run, unbounded distances in this argument may be represented by a common finite K larger than all finite bounds, traced distances and their one-step finite candidates. This preserves the triangle inequalities and the continuation inequalities used here. A stationary infinity is coded by K and its increase is zero, which is within the allowed upper bound. No finite distance trace starts at such a sentinel. A larger K can always be taken to keep a subtracted sentinel from producing a positive demand.

**Consequence for the count.** On a mark-free overlap, §3 gives a single common segment, possibly empty or a point. On the disjoint parts, the corrected lemma gives at most one switch **per trace**. Entering or leaving the common segment adds at most one more per trace on the respective side. Therefore §5 can still use two switches per tail and §6 can still use 3·(2+1+2)=15 for a single trace. Neither calculation adds the switches of different traces.

**Checks.** [SwapBound.lean](../lean/SwapBound.lean) proves the invariant and the disjoint-run bounds for the indicated abstract transitions. [TraceCaps.lean](../lean/TraceCaps.lean) addresses the passage from the cap inequalities and chosen predecessors to those transitions. The [regression test](../code/check_disjoint_traces.py) applies the actual update function on small normalized triples, including infinite entries and ties. It reproduced the counterexample and tested 135,402 feasible updates from 2,929 input profiles with 1,350 mixed swap continuations. See [log](../code/history/log_disjoint_traces.txt). The test does not establish the general bound.

## 5. Counting the difference during joint travel

Consider a common segment of D and positive R with at least two common switches and no mark. At the first such switch, from a to b using w on c, the post-step values are exactly

    (D_a,D_b,D_c) = (A,A+w,w),     (R_a,R_b,R_c) = (B,B−w,H),
    A ≥ B > w,    0 ≤ H ≤ w.                                      (1)

The source values on a persist at this step because a switched minimum going to b cannot simultaneously improve its source by going back. The difference to count is A+B.

**Lemma 2 (eliminating H).** Fix the time, cost, label, direction and w in (1). There is a threshold h from a polynomial list such that H≤h, and the following holds. Among all reachable profiles of form (1) at this time with H≤h and the same B, A is maximal. With A fixed instead, B is minimal. This assertion is for a run with undominated prefixes and the specified attaining traces through the second common switch.

*Proof.* Track the two traces on b until the next common switch. Stop keeping track of the old H as soon as a slide removes its continuation on c or L_c≥w, where L_i counts kept movement since (1). Until this expiry all slides are kept since a deleted slide meeting b would interrupt the joint traces. Write L_i for those sums just before a candidate next switch. As long as expiry has not occurred,

    D_b=A+w+L_b,      R_b=B−w−L_b>0,      D_c≤w+L_c,
    D_a≥D_b−D_c≥A+L_b−L_c>w−L_c.

The joint switch cannot yet occur. Returning to a is impossible since D_a≤A+L_a<D_b. Switching to c is impossible since D_c≤w+L_c<2w<D_b. Thus expiry occurs before the second joint switch.

While H can persist, its residual contribution is at most w−L_c. It cannot propagate into either other pair, since the upper bounds on a and b both exceed that quantity. More explicitly, at an upper cap on a or b the cap is at least the corresponding post-step D, so a switched lower candidate from H is nonpositive. The same inequalities hold after each intervening bound since b continues to carry the two traces. The only extra feasibility test involving H is an upper cap v on c requiring H≤v+L_c. Take h to be the minimum of w and all these thresholds before expiry. Every such sum is simple, and a minimum chooses one of the candidates.

Replace (1) by any reachable profile of the same form, at the same time, cost and label, with A no smaller, B no larger, and third demand at most h. Replay the very same local choices. Here is a precise induction for the replacement. Use the allowance u=h initially. Subtract the motion of c at each kept slide, flooring at zero. Set u=0 permanently at a removed slide moving c. Thus u≤max(0,w−L_c) before expiry and u=0 afterwards. At any upper cap v the inequality u≤v holds. At c this follows from the definition of h, at either other slot before expiry from the lower bounds on the post-step D above, and after expiry from u=0.

Write hats for the replacement profile. Maintain

    D̂_i ≥ D_i for all i,    R̂_i ≤ R_i for i≠c,    R̂_c ≤ max(R_c,u).

This holds at (1) by the choice of replacement. The original feasible lower tests remain feasible because upper distances have only improved. An upper test on the exceptional slot also passes because u≤v. Any excess term sent out of c by an upper cap is at most u−v≤0 and has no effect. A new lower candidate made from an upper distance can only decrease. A kept slide reduces the exceptional term by exactly the specified motion before flooring. Removal moving c has no incoming demand term on c. All other comparisons follow from the min and max rules. This proves the induction, including weak dominance in every coordinate from expiry onwards. [Replacement](../lean/Replacement.lean) checks the elementary comparisons. [Suffix](../lean/Suffix.lean) proves replay for the full sequence under the allowance and update hypotheses.

It is important to check strictness separately. Expand the finite signed minima at the second common switch back to (1). This uses the fixed suffix and may include tied alternatives. Each term is a constant or one starting signed coordinate plus a constant, since each marked candidate uses only one D. The two runs use the same expressions. Terms from the exceptional old H can worsen, but a demand contribution from that slot can only stay, switch with a subtraction, or be discarded. If it ever leaves c it becomes nonpositive. If it stays until expiry it also becomes nonpositive or is discarded. Thus in either run such a term cannot attain a positive terminal demand and cannot affect any terminal D.

* If A increases strictly, every old minimizing term for the carried D must come from a or b at (1). A fresh birth later, including the birth D_c=w at (1), would defeat the selected earlier birth by §3.1. Both initial distances on a and b increase strictly. All other distance terms improve weakly.
* If B decreases strictly, every old minimizing term for the carried negative S must come from a or b at (1). A new mark after (1) would defeat the selected earlier mark. No term from H can attain. Both relevant starting S values increase strictly. Other terms improve weakly, except that any term from H remains nonnegative and hence strictly above the old negative minimum.

Taking the finite minimum therefore gives a strict improvement in the respective coordinate. In particular this argument does not require every old competitor to improve weakly before expiry. At the second switch we obtain strict dominance at the same time, cost and pending choice, contradicting the retained-prefix property. The two extremal conclusions follow. ∎

**Formal scope of Lemma 2.** [JointLemma.switches](../lean/JointLemma.lean) works just after the first cap through just before the second. [JointOrigins](../lean/JointOrigins.lean) derives (1) and translates the latest birth and mark tests to conditions on every attaining predecessor. [JointThreshold](../lean/JointThreshold.lean) takes the minimum over **all** caps before the first removal, adding the scheduled motion on c. Before removal every slide is kept. At the other two slots the triangle bounds imply the same test, so the original H is still feasible. A removal must move c since b survives. If there is no removal, the second switch forces the motion on c to be at least w.

[JointStrict](../lean/JointStrict.lean) gives a direct induction for strictness. On an old demand branch the replacement demand is strictly smaller, nonpositive, or at most the allowance on c. At expiry only the first two alternatives can affect a positive old demand. [JointExtremum](../lean/JointExtremum.lean) uses maximality of the terminal layer to prove the two extrema. [JointWord](../lean/JointWord.lean) constructs a shared encoding for these extrema when one of A,B has a short word. The remaining step is global. One must construct all the traces and the bounded descriptions used in Lemma 3 and §6 from the graph algorithm.

**Lemma 3.** The differences D+R on common mark-free segments of at least two joint switches have polynomially many possibilities over retained runs.

Use the whole common segment going backwards up to the first meeting after R's mark or the birth of D, whichever is later. Before the first common switch, each trace has made at most two switches during that overlap by Lemma 1. If D was born at or after the mark, A is simple. If R started directly at a lower bound at or after D's birth, B is simple. In either case apply Lemma 2. For fixed time, cost, label, direction, cap, threshold and one fixed simple value the extremum of the other value is a single number. Its computation by a separate oracle is unnecessary.

In the remaining case R arose by marking a D while the other D already existed. If these two D traces had never met before the mark, the later-born D is simple just before the mark by Lemma 1. After the mark and the short tails discussed above, one of A,B is therefore simple and Lemma 2 applies. If the two D traces had met, subtract their values at the last meeting. From there to the mark they have only the exit step and a disjoint segment, hence their difference is simple. The mark subtracts one constant in signed coordinates, and the two subsequent short tails up to joint travel add only simple offsets. Therefore A+B is simple in this case. Along the joint segment D and S receive the same increments, so the difference stays fixed. ∎

## 6. Counting a full table

At a fixed time classify a traced coordinate as short if it makes at most 20 upper-cap switches over its entire history. Its value is simple since it has at most one mark. All other traced coordinates are long.

Consider any two long traces from the later of their births to the current time. This overlap includes the whole later-born trace. Removing at most two marking steps splits the overlap into at most three mark-free intervals. If none has two common switches, §4 bounds the number of upper switches of the later-born trace by 3·(2+1+2)=15, impossible. Choose the last interval having at least two common switches. At the end of its common portion the signed coordinates coincide for equal signs, or have difference from the polynomial list in Lemma 3 for opposite signs. From there each has only a bounded number of switches (at most two on exiting that portion and at most five per subsequent interval) and at most two marking steps in total. A mark subtracts a constant, with no change of coefficient on the carried signed value. Thus the difference of any two long signed coordinates at the current time belongs to a polynomial-size list.

Group a table at a fixed time, cost and pending label by the choice of short, long and constant coordinates, all short values, and all long signed differences from one chosen long coordinate. There are only six entries, so polynomially many groups. In each group all long coordinates vary by a common additive shift. Larger is better in every signed coordinate. At most one profile survives per group. This proves the polynomial bound. The algorithm itself only generates elementary successors and compares the six entries for dominance.

### 6.1 Explicit finite descriptions

**Formal scope of the switch counts.** [TraceGap.pair](../lean/TraceGap.lean) covers two continuing traces, a monotone three-phase partition, normalized steps, ordinary predecessor rules, positive tracked demands and the within-phase common-route condition. If the first trace makes more than 15 within-phase switches then it locates a repeated joint switch after which each trace has at most 12 such switches. [TraceBudget](../lean/TraceBudget.lean) and [TraceTail](../lean/TraceTail.lean) supply the count. This includes simultaneous exchanges. The choice of 20 below is a convenient short-trace cutoff. Constructing these histories and finite descriptions for every retained graph profile remains a hand argument.

Here is a uniform account of the sizes hidden in the preceding argument. Use a dictionary A containing zero, the common infinity sentinel K, both signs of every local constant, both signs of K, and both signs of the sum of motion on each fixed slot over every time interval in the schedule. Compute those last sums as if all available slide edges were kept. A stay cannot cross an absent or modified slide moving its slot. Thus every actual uninterrupted stay contributes the scheduled sum. With constant many choices per step, |A|=O((T+1)²).

Let W consist of sums of 50 dictionary entries, padding with zeros. Put s=|A|^50, so |W|≤s. The following bounds use individual switches of one trace, including its side of an exchange.

1. A short value uses at most one birth, 20 switches, one mark and 22 stays, hence at most 44 entries. Constant entries, including K, also belong to W.
2. In Lemma 3 a short tail up to the first common switch has at most two switches and three stays. If one trace was born on the overlap this uses at most six entries including the birth. In the case of a preceding D segment, the portion from its later birth or last meeting to the mark has at most two switches and three stays per trace. Thus a simple A or B, or the simple difference after cancellation, needs at most 2·(5+5)+1+1=22 entries, allowing for a mark and a birth. The threshold h in Lemma 2 is a single cap or a cap plus one motion sum.
3. After the last common portion with two switches, the tail of either trace has at most 2+2·5=12 switches, at most two marking operations in the two-trace partition, and at most 15 stays. Its signed contribution uses at most 29 entries. A marking operation of the other trace can only leave the current trace stationary or move it by an ordinary slide, since only upper caps can switch slots without marking.

In the extremal case let L index time, budget, pending label, switch direction, cap and which of A,B is fixed. There are polynomially many such labels, since the caps come from the finite local choices and the budget has m+1 possibilities. For each label, threshold in W and fixed value in W, take the extremum over the reachable profiles specified by Lemma 2, using zero if that set is empty. The value is well defined even when many runs give the extremum. Only existence and uniqueness of the number are needed.

The possible signed differences at the end of a common portion therefore have at most

    s + 2 |L| s²

descriptions. The first term includes zero and simple differences. The second uses the sign, label, threshold and fixed value to recover the extremal sum. Add the two signed tails by taking their difference. This gives at most (s + 2 |L| s²)s² descriptions of a long-coordinate difference. Choose any long coordinate as reference, using a zero difference for itself. If no long coordinate exists every slot is short. By the grouping argument at most

    (s + (s + 2 |L| s²)s²)⁶

profiles survive at a fixed time, budget and label. This is polynomial with an absolute exponent. [OffsetCount](../lean/OffsetCount.lean) verifies uniqueness of the extremum and this last count given the descriptions. The derivation of the descriptions from the traces is the argument above. The algorithm never enumerates this dictionary or the possible descriptions.

All finite numbers have polynomial bit length by the trace formulas. There are O(n+m) steps and at most m+1 costs, and pairwise pruning is polynomial. The operation count is independent of the input lengths' magnitudes. The bound is a worst-case existence proof with a large exponent. Back pointers give a minimum support. Shortest paths on the kept edges, capping disconnected distances at a sufficiently large value, give actual repaired lengths. ∎

## Scope

The proof uses positive lengths, a single possible edge per slide, and unit modification costs. It concerns the normalized profiles in §2. A separate implementation and small-instance checks accompany this note. The counting proof is a hand argument, not a full Lean formalization.

## Reproduction and review

The [solver](../code/path_three.py) accepts a sequence of bags. It assigns edges when their later endpoint enters, so only incoming stars or slides followed by outgoing edge constraints are needed. Pending local choices are pruned separately. Run `python3 check_path_three.py` from `../code/` with NetworkX and OR-Tools. The [log](../code/history/log_path_three.txt) records the four-vertex projection comparisons, the long joint-switch example and checks against a separate broken-cycle separation oracle. [PathThree](../lean/PathThree.lean) verifies the numerical implications in the disjointness and expiry arguments. [Boundary](../lean/Boundary.lean) checks the finite one-point extension, strict-minimum and final grouping lemmas. The grouping bound assumes that the indicated finite sets of fixed values and offsets exist. The proof supplying those sets is still a hand argument. See the [portable build instructions](../lean/README.md).

For independent review, the main points are the consistency of the tie choices in §3, the use of the third residual until expiry in Lemma 2, and strict improvement at the second common switch under prefix pruning. As a stress test, the direct update routine carries a common D and R through 1,000 switches with constant D+R. The 40-bag instance has 43 vertices and 105 edges and passes both optimum comparisons. Neither test proves the asymptotic bound. The threshold in Lemma 2 is used only for counting. The program does not need to know future switches.

## Review history

The following records internal AI checks on earlier versions of the proof on 26 December. For the current scope see [Q2](../questions/Q2.md).

These comments concern the versions before §§3.1–3.2, the expanded replacement proof and §6.1. The separate reviewer used independently written code except for the solver under test. The earlier counterexample is preserved here for reproducibility.

<a id="review-history"></a>

**Exactness.** The solver was compared with exact CP-SAT on random graphs built from random width-3 bag
sequences: 80 graphs × 2 modes, all agreeing. On K₄ chains it was compared three ways, with CP-SAT
and with an independent six-number interface DP (`../code/chain3.py`): 40 chains × 2 modes, all agreeing.
Scripts: `../code/pw3review_review_pw3.py`. Logs: `../code/history/log_pw3review_crosscheck.txt` and the earlier
`../code/history/log_chain3_check.txt`.

**Table size.** An adversarial search over bag structure and weights (`../code/pw3review_stress_pw3_table.py`)
finds much larger normalized tables than the samples above:
- MR: 331 profiles at one cost with m = 109 (`../code/history/log_pw3review_stress_MR.txt`);
- IOMR: 146 profiles at one cost with m = 121 (`../code/history/log_pw3review_stress_IOMR.txt`);
- 280 profiles at one cost with only 8 bags and m = 28 (`../code/pw3review_gadget_MR_8bags.json`).

Across caps of 8–48 bags the best size found varies irregularly between 201 and 692
(`../code/history/log_pw3review_scaling.txt`). The search weakens on long instances.

Repeating the 8-bag gadget does not compound. Up to 8 copies (m = 196) the largest table falls from 280
to a stable 184 (`../code/pw3review_repeat_gadget.py`, `../code/history/log_pw3review_repeat.txt`). This is consistent
with a polynomial bound and is no evidence against it. It is not a proof.

**Hand review so far.**
- Checked: the §6 grouping deduction is valid given its two inputs, namely polynomially many short
  values and polynomially many long-coordinate differences. The joint-travel invariance of D + R in §§4–5
  holds: staying and switching give D and −R the same increments. The strict-improvement step at the
  end of Lemma 2 holds.
- **Gap found in the original Lemma 1.** The proof assumes that at the first switch a → b via a cap w on c, the
  second trace stays on c. A single cap updates both moving pairs: D_b ← min(D_b, D_a + w) and
  R_a ← max(R_a, R_b − w). So a D trace on a and an S trace on b can switch simultaneously in opposite
  directions. They then occupy distinct pairs before and after, with two switches in one step.
  - For two traces of the same sign this is impossible, since it would need 2w ≤ 0. For mixed signs it
    happens.
  - A normalized example: D = (10, 16, 10), R = (2, 12, 2), cap 5 on the third pair gives
    D = (10, 15, 5), R = (7, 12, 2).
  - It also happens in tables the solver retains: 1,553 strict simultaneous mixed swaps among
    241,875 cap updates on 150 random width-3 instances (`../code/pw3review_lemma1_swap.py`,
    `../code/history/log_pw3review_lemma1_swap.txt`).

  This invalidated the original proof. The counts in §6 concern individual traces. The revised §4 supplies the required per-trace bound including simultaneous swaps.
- **Status at the first review.** The correction and the full trace argument still needed an independent reading. In particular check the consistency of the tie choices in §3, the application of the transition lemmas to the graph DP, and the replacement through expiry in Lemma 2. The new claim is a proposed result pending review.

**Second-round review (same reviewer, after the correction).**
- **Corrected Lemma 1: checked by hand.** In the mixed case the two invariants are set up correctly at
  both kinds of first switching time:
  (I) D_X ≥ D_Z + R_Y and (II) D_X + R_X ≥ D_Y + R_Y.
  At an exchange, D_Y ≤ A and R_X ≥ B because the source values persist.
  - Both persist on slides. The traced D_X gains exactly x and the traced R_Y loses exactly y, while
    D_Z gains at most z ≤ x + y.
  - Both persist on bound steps. Distances only decrease, demands only increase, and continuing traced
    coordinates stay fixed.
  - Together the invariants exclude every further disjoint switch.
  - This also rules out a scenario I had suspected, where the distance moves on to the free pair after a
    swap. Invariant (I) blocks it.
- **Lean and regression.** `SwapBound.lean` and `TraceCaps.lean` compile with the standard axioms.
  `check_disjoint_traces.py` passes (135,402 updates, 1,350 swaps).
- **Lemma 2, replacement through expiry: checked by hand.**
  - The residual H − L_c cannot propagate. A cap w′ on a satisfies w′ ≥ D_a ≥ D_b − D_c ≥ A + L_b − L_c
    > w − L_c by normalization, since the traced D_b is fixed at bound steps. A cap on b satisfies
    w′ ≥ D_b, else the traced D_b would be reborn.
  - The only test involving H is a cap v on c (H ≤ v + L_c), which the threshold h handles.
  - After expiry the replacement dominates weakly, and strictly at the second joint switch.
- **Lemma 3 and the §6 counts: consistent with the per-trace form of Lemma 1** (≤ 5 switches per
  mark-free interval, 15 < 20).
- **Not independently re-derived:** the full consistency of the §3 tie-breaking (the common-route property
  under the latest-mark / latest-birth / lexicographic rules); I found no problem in reading it. Also the
  check that every DP operation matches one of the abstract transitions used in Lean, which the regression
  test covers only on small triples.
- **Verdict.** On a careful reading, the revised proof has no remaining gap that I can identify. It is a
  long hand argument, and its Lean coverage is partial. It should still be treated as unrefereed.


**Subsequent changes to the hand proof.** Sections 3.1–3.2 now give a separate common-route proof and a transition-by-transition derivation. [CommonRoute](../lean/CommonRoute.lean) and [TraceLink](../lean/TraceLink.lean) check these arguments under their stated hypotheses. Sections 5 and 6.1 now specify the replay invariant and the finite descriptions used in the final count. See the [coverage report](../VERIFICATION.md) for the remaining hand arguments.
