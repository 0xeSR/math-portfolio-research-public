# Five questions on metric repair

[Overview](../README.md) · [Q1](../questions/Q1.md) · [Q2](../questions/Q2.md) · [Q3](../questions/Q3.md) · [Q4](../questions/Q4.md) · [Q5](../questions/Q5.md) · [Coverage](../VERIFICATION.md)

Unrefereed manuscript of 26 December 2026, with scope and notation updates for this export. The [interval solver](interval_repair.md) is verified in its stated operation model. The [pathwidth-three argument](pathwidth_three.md) remains a hand proof with checked lemmas. The Q4 and Q5 complexity conclusions depend on the hypotheses specified in their sections.

[Lean coverage by question](../VERIFICATION.md) records the verified theorems and remaining hand arguments. Theorems C and C′ have checked reductions in explicit scan and oracle models. The cited complexity classifications remain external.

## Sources
- **[EGT26]** A. Etgar, A. C. Gilbert, J. Tucker-Foltz, *Structural Tractability Frontiers for Metric
  Repair*, arXiv:2607.29649, [§8](https://arxiv.org/pdf/2607.29649#page=35).
- **[FGRSV20]** C. Fan, A. C. Gilbert, B. Raichel, R. Sonthalia, G. Van Buskirk, *Generalized Metric
  Repair on Graphs*, SWAT 2020, arXiv:1908.08411, [§7](https://arxiv.org/pdf/1908.08411#page=18).

Cited results used as black boxes:
- **[Fan et al.]** broken-cycle characterization ([FGRSV20] Thm 6, Prop 7; restated as
  Theorem 2.1 in [EGT26]): a metric repair (resp. increase-only repair) supported on S exists
  iff S meets every broken cycle (resp. meets every broken cycle in a non-heaviest edge).
- **[GJS76]** Garey, Johnson, Stockmeyer: Vertex Cover is NP-complete on planar graphs of maximum
  degree 3.
- **[GT11]** Golovach, Thilikos, *Paths of bounded length and their cuts*, Discrete Optim. 8 (2011),
  Theorem 4: BEUC(k) is W[1]-hard. *Checked (Dec 2026):* the IWPEC 2009 version states this theorem but omits its
  proof. The journal version was not accessible. Theorem C therefore no longer depends on it: see §C.1.
- **[FHRV09]** Fellows, Hermelin, Rosamond, Vialette: Multicolored Clique is W[1]-hard (standard).
- Partition is NP-complete (weakly).

Conventions. G = (V, E, w), w > 0. A cycle is *broken* if its heaviest edge is heavier than the sum of
the others. MR = minimum size of a set of edges meeting every broken cycle; IOMR = minimum size of a set
of edges that meets every broken cycle in an edge other than its heaviest one. By [Fan et al.] these
are exactly the optima of Metric Repair and Increase-Only Metric Repair. Both problems are in NP: a
set S is feasible for MR iff for every edge e = xy not in S the distance from x to y in G − S − e is
at least w(e); for IOMR the same test is applied to every edge e.

---

## A. Bi-valued metric repair on planar graphs (question of [EGT26])

[EGT26] prove strong NP-hardness on planar graphs with the three weights 1, 4, 13 and ask whether two
weights suffice ("Resolving the complexity of bi-valued MR on planar graphs ...").

Let the weights be a < b and r = b/a. A cycle with no heavy edge or with two or more heavy edges is
never broken. A cycle with exactly one heavy edge and k light edges is broken iff k < r. So with
**L = ⌈r⌉ − 1**: *broken ⟺ exactly one heavy edge and at most L light edges.* If r ≤ 2 then L ≤ 1 and
no cycle is broken (MR = IOMR = 0).

**Theorem A.** Fix weights a < b with b > 4a (that is, L ≥ 4). MR and IOMR restricted to planar graphs
of maximum degree 6 with all weights in {a, b} are NP-complete (in the strong sense, as the weights
are constants).

[SupportWalk](../lean/SupportWalk.lean) proves the surviving-walk criterion on finite graphs with a positive floor. [LightPaths](../lean/LightPaths.lean) proves the equivalent short-light-path test and the zero-change result at ratio at most two. [StripAssembly](../lean/StripAssembly.lean) verifies the cost of the three-triangle strip and its contribution to the vertex-cover identity under the stated local incidence hypotheses.

For the original two-weight question, the [direct proof at weights 1 and 6](six_reduction.md) uses the same L=5 gadget with unused ports deleted. Lean verifies the graph reduction for both variants, including arbitrary real repairs and the target vertex count. [PlaneMatrix](../lean/PlaneMatrix.lean) also supplies a simple cycle-space basis from source face data and a polynomial scan bound. [PlaneEuler](../lean/PlaneEuler.lean) derives the parity condition on that data using Euler’s identity and the specified rotation and connectivity conditions. The geometric interpretation and source hardness remain external.

### A.1 Gadgets

A *degree-d gadget for L* is a planar graph U with a heavy/light labelling, a light edge e_U and d
light *port* edges that all lie on the boundary of one face of U, such that, calling a cycle of U
broken when it has one heavy edge and at most L light edges,

- **(R1)** every broken cycle of U contains e_U and at least one port;
- **(R2)** for every port p there is a broken cycle of U that contains e_U and p and no other port.

Gadgets used (h = heavy, all other edges light):

| d | L | vertices | edges | h | e_U | ports |
|---|---|---|---|---|---|---|
| 1 | any L ≥ 2 | a, b, y | ab, by, ya | ya | ab | by |
| 2 | any L ≥ 2 | a, b, y1, y2 | ab, b y1, y1 a, a y2, y2 b | y1 a, a y2 | ab | b y1, y2 b |
| 3 | 4 | 0..6 | 01, 02, 04, 05, 12, 23, 26, 34, 45, 46 | 46 | 26 | 34, 02, 04 |
| 3 | 5 | 0..6 | 01, 02, 05, 06, 12, 14, 15, 23, 26, 34 | 15 | 05 | 01, 02, 12 |
| 3 | L ≥ 6 | U_L below | | | ab | bc, cd, x1 a |

U_L: outer cycle a b c d x1 (edges ab, bc, cd, d x1, x1 a; d x1 heavy) and three internal paths:
b ~ c with 2 edges, c ~ d with L − 4 edges, d ~ a with 3 edges whose middle edge is heavy; every
other edge light.

*Verification of (R1), (R2).*
- d = 1: the only cycle is the triangle; it is broken (2 light edges) and contains e_U and the port.
- d = 2: the triangles {ab, b y1, y1 a} and {ab, a y2, y2 b} are broken and contain one port each;
  the remaining cycle b y1 a y2 has two heavy edges. Both ports lie on the face b y1 a y2.
- d = 3, L = 4: vertex 6 has degree 2, so every cycle through the only heavy edge 46 also contains
  e_U = 26; every broken cycle is 26, 46 plus a light 2–4 path avoiding 6 with at most 3 edges. These
  paths are 2-3-4 (port 34), 2-0-4 (ports 02, 04), 2-0-5-4 (port 02), 2-1-0-4 (port 04). The only
  other light 2–4 path, 2-1-0-5-4, has 4 edges, so its cycle has 5 light edges and is not broken.
  This gives (R1) and (R2). The ports lie on the face 0-2-3-4.
- d = 3, L = 5: vertex 5 has degree 2 (edges 05 = e_U and 15 = heavy). The light 0–1 paths
  avoiding 5 are 0-1 (port 01), 0-2-1 (ports 02, 12), 0-6-2-1 (port 12, 4 light edges in the cycle),
  0-2-3-4-1 (port 02, 5 light edges), and 0-6-2-3-4-1 (no port, 6 light edges: not broken). The
  ports are the sides of the face 0-1-2.
- d = 3, L ≥ 6: U_L is a subdivided outerplanar graph whose inner faces are F_U = (ab, b~c, c~d,
  d~a) and three faces F_1 = (bc, b~c), F_2 = (cd, c~d), F_3 = (d~a, d x1, x1 a); its cycles are
  the boundaries of F_U ∪ (any set of the F_i) and the single F_i. Counting:
  - C_1 = ab, bc, c~d, d~a: one heavy, L light (broken; ports: bc only).
  - C_2 = ab, b~c, cd, d~a: one heavy, 6 ≤ L light (broken; ports: cd only).
  - C_3 = ab, b~c, c~d, d x1, x1 a: one heavy, L light (broken; ports: x1 a only).
  - F_U: one heavy, L + 1 light (not broken). F_1, F_2: no heavy edge. F_3: two heavy edges.
  - Every remaining cycle contains F_U, hence e_U and at least two ports.
  So (R1) and (R2) hold. (L ≥ 6 is used so that the path c~d has at least 2 edges.)

### A.2 Construction

Input: a planar graph H of maximum degree 3, with a plane embedding. For L = 4 first replace every
edge of H by a path of length 3; then VC(new) = VC(H) + |E(H)| and the girth is at least 9. (For
L ≥ 5 no subdivision is needed.)

1. For every vertex u of degree d ≥ 1 place a copy U_u of a degree-d gadget, drawn so that its port
   face is the outer face, and match its ports, in their cyclic order along the outer face, to the
   edges of H at u in their rotation order (mirror the gadget if necessary).
2. For every edge uv of H let p_{u→v} = (t_u, h_u) and p_{v→u} = (t_v, h_v) be the two ports, oriented
   along their port faces. Add a light path of L − 2 edges from h_u to t_v and a heavy edge h_v t_u.
   These two *connectors* together with the two ports form the cycle D_uv, which has one heavy edge
   and exactly L light edges, so it is broken.

The connectors of uv run inside a thin strip along the curve of uv, and the endpoints that face each
other are joined, so the result G is planar. The maximum degree is 6. (Both facts are also checked by
computer for every test instance.)

### A.3 The broken cycles of G

**Lemma A2.** Every broken cycle of G is either a broken cycle of one gadget, or one of the D_uv.

*Proof.* Let C be broken. If C uses no connector it lies inside one gadget (gadgets are pairwise
vertex-disjoint). Otherwise, the internal vertices of a light connector have degree 2, so C uses
whole connectors. In the multigraph M obtained from H by doubling each edge (one copy per connector),
the connectors used by C have even degree at every vertex (each passage of C through a gadget pairs
two connector ends). Let F_1 be the set of edges of H of which C uses exactly one connector. F_1 is
an even subgraph of H, so if it is non-empty it contains a cycle of H, of length at least the girth g.
C has only one heavy edge, so at least g − 1 of these edges contribute a light connector of L − 2
light edges: C has at least (g − 1)(L − 2) > L light edges (this holds for g ≥ 3 when L ≥ 5, and for
g ≥ 4 when L = 4). This is impossible, so F_1 = ∅. Each H-edge whose two connectors are both used
contributes a heavy edge, so C uses the two connectors of exactly one edge uv. Then C consists of the
connectors and of a path Q_u in U_u from h_u to t_u and a path Q_v in U_v from t_v to h_v. C has no
other heavy edge, and at most L − (L − 2) = 2 light edges remain, so |Q_u| = |Q_v| = 1. In a simple
graph Q_u is then the port p_{u→v} itself, likewise for v, and C = D_uv. ∎

[ConnectorCount](../lean/ConnectorCount.lean) checks the counting step of Lemma A2 for L ≥ 4. It takes as input the even projected graph of singly used connectors, the heavy and light budgets, the fact of crossing, and triangle exclusion at L = 4. Projecting a cycle of the assembled graph and identifying its internal paths with ports remain prose arguments.

### A.4 The optimum

**Lemma A3.** MR(G) = IOMR(G) = |E(H)| + VC(H).

*Proof.* Let S be feasible (for IOMR, S meets every broken cycle in a light edge). Normalize S:
- A connector edge lies in no broken cycle except D_uv (Lemma A2); replace it by the port p_{u→v}.
- An edge of U_u other than e_u and the ports lies only in broken cycles of U_u (Lemma A2), each of
  which contains e_u (R1); replace it by e_u.

This does not increase |S| and keeps S feasible. e_u and the ports are light, so the IOMR condition
is kept too. Now S ⊆ {e_u} ∪ {ports}. Let X = {u : e_u ∈ S}. For u ∉ X, the cycle given by (R2)
for a port p of u has no element of {e_u} ∪ {ports} other than e_u and p, so p ∈ S: all deg(u) ports
of u are in S. For every edge uv with both u, v ∈ X, D_uv needs one of its two ports. Conversely, the
choice "e_u for u ∈ X, all ports of every u ∉ X, one port for every edge inside X" meets every
gadget cycle (by (R1), each contains e_u or, for u ∉ X, a port) and every D_uv. Hence

  MR(G) = IOMR(G) = min over X of [ |X| + Σ_{u∉X} deg(u) + e(H[X]) ] = |E(H)| + min over X of [ |X| + e(H[V∖X]) ].

For every Y ⊆ V, |Y| − e(H[Y]) ≤ (number of components of H[Y]) ≤ α(H[Y]) ≤ α(H), with equality for Y
independent. So min_X [ |X| + e(H[V∖X]) ] = |V| − α(H) = VC(H). ∎

Theorem A follows from [GJS76]. ∎

### A.4′ Ratio in (3, 4] (L = 3): gadgets with a weaker cost condition

The vertex-cover argument of A.4 uses (R1) and (R2) only through the cost function of a gadget. For a
set P of ports (already paid for), let g(P) be the least number of non-port edges that meet every
broken cycle of the gadget that misses P (IOMR: meet it in a light edge). The proof of Lemma A3 then
gives, after normalizing connectors to ports,

  optimum = min over port sets P [ |P| + Σ_u g_u(P ∩ ports(u)) ],  every D_uv containing a port of P.

If g_u(P) = c0_u + [P ≠ all ports of u] for every u, the same computation as in A.4 gives
optimum = Σ_u c0_u + |E(H)| + VC(H). The triangle and theta gadgets satisfy this with c0 = 0.

**Theorem A′.** Fix a < b with 3a < b ≤ 4a. MR and IOMR on planar graphs (max degree 7 for MR, 8 for
IOMR) with weights in {a, b} are NP-complete. Together with Theorem A: NP-complete for every ratio > 3.

Degree-3 gadgets (found by `../code/gadget_g.py`; h = heavy, other edges light):
- MR (c0 = 0): edges 01, 02, 03, 04, 06, 14, 23, 24, 25, 45, 46; heavy 01, 02, 14; ports 24, 04, 23.
- IOMR (c0 = 2): edges 01, 02, 03, 04, 05, 07, 12, 14, 15, 17, 27, 45, 46, 47, 67; heavy 04, 05, 14, 45;
  ports 12, 02, 01.

*Proof.*
- **Cost condition.** For each gadget, g(P) = c0 + [P ≠ all] holds for all 8 port sets P. This is a
  finite exhaustive check: every cycle with ≤ 4 edges is listed, and exact minimum hitting sets are
  computed by enumeration (`gadget_g.check`, run in MR and IOMR mode). In each gadget the three ports
  lie on a common face (checked with the subdivide-and-apex test).
- **Lemma A2 for L = 3.** Connectors are 1 light edge plus 1 heavy edge, and H is subdivided twice, so
  its girth is ≥ 9 and (g − 1)(L − 2) = g − 1 > 3. The proof of Lemma A2 then shows that every broken
  cycle lies in one gadget or is a D-cycle. The bypass case: a cycle through both connectors of uv has
  at most L − 1 = 2 further light edges, so both gadget paths are single edges, hence the ports.
- **Normalization.** Connector edges lie only in D-cycles, so they can be replaced by ports. Internal
  edges lie only in their own gadget's cycles, so each gadget costs exactly g_u(P_u).
- Then optimum = Σ c0_u + |E(H)| + VC(H), as computed above. ∎

*Computer check (evidence).* `../code/bivalued_v3_check.py` assembles both versions on 9 twice-subdivided
planar graphs (K4, prism, cube, dodecahedron, star, 4 random). All are planar, every broken cycle is a
gadget cycle or a D-cycle, and the exact optimum equals the formula in all 18 cases
(`../code/history/log_bivalued_L3_planar.txt`).

### A.4″ Ratio in (2, 3] (L = 2) for MR: the dichotomy

**Theorem A″.** Fix a < b with 2a < b ≤ 3a. MR on planar graphs (max degree 9) with weights in {a, b} is
NP-complete. Hence **bi-valued MR on planar graphs is trivial when b ≤ 2a and NP-complete when b > 2a.**

Here a cycle is broken iff it is a triangle with exactly one heavy edge.
- **Vertex gadget (degree 3, MR, c0 = 2).** Edges 05, 06, 12, 13, 14, 15, 16, 24, 25, 35, 36, 46, 56;
  heavy 06, 12, 13, 16, 36; ports 25, 24, 05 (on one face). g(P) = 2 + [P ≠ all] holds for all 8 port
  sets (exhaustive check). Degrees 1 and 2: the triangle and theta gadgets, c0 = 0.
- **Edge gadget: a strip of three triangles.** Write the facing ports as (t_u, h_u) and (t_v, h_v). The
  triangles are (t_u, h_u, c), (h_u, c, t_v) and (c, t_v, h_v). The light edges are the two ports and
  h_u c, c t_v; the heavy edges are t_u c, h_u t_v, c h_v. Each triangle has one heavy edge. The two
  inner light edges are shared by consecutive triangles, and each heavy edge lies in one triangle only.
  So the minimum number of strip edges needed is 1 if a port of uv is chosen and 2 otherwise
  (checked by hand, and by computer).
- **No other broken cycles.** Take H subdivided twice (girth ≥ 9). The only edges joining different
  gadgets are strip edges, and the vertex c is adjacent only to t_u, h_u, t_v, h_v. So every triangle
  with one heavy edge lies in one gadget or is one of the three strip triangles.
- **Cost.** Exactly as in A.4′, optimum = min over P [ |P| + Σ_u (c0_u + [P_u ≠ all])
  + Σ_uv (1 + [no port of uv in P]) ]. As in A.4 this equals Σ_u c0_u + 2|E(H)| + VC(H).
  (An edge whose two ends are both in X costs 1 either way, through a port or through the penalty.) ∎

*Computer check (evidence).* `../code/bivalued_L2.py` assembles the construction on 11 planar graphs
(K4, prism, cube, dodecahedron, star, C7, 5 random), each with and without subdivision. All 22 are
planar, and the exact MR optimum equals Σ c0 + 2|E(H)| + VC(H) in every case
(`../code/history/log_bivalued_L2_MR.txt`).

Open residual: **IOMR** with 2a < b ≤ 3a. In that case IOMR is vertex cover in the "conflict graph"
whose vertices are the light edges and whose edges join the two light edges of each broken triangle.
No suitable gadget has been found yet.

### A.5 Residual case for IOMR when 2a < b ≤ 3a

- **(2a, 3a] (L = 2).** Broken cycles are triangles with one heavy and two light edges. *The approach of
  A.1 cannot work here:* (R2) forces three broken triangles e_U ∪ {p, h} with three different third
  vertices. Then e_U together with the three 2-paths are four internally disjoint paths between the
  ends of e_U. In any plane embedding these split the plane into four regions, each bounded by two of
  the paths, and every face of U lies in one region. The three ports lie on three different 2-paths, so
  no face contains all of them. The exhaustive search over all graphs with at most 7 vertices plus 4249
  random planar graphs found nothing (`../code/gadget_search.py 2`), as this argument predicts.
- **(3a, 4a] (L = 3).** *The approach of A.1 cannot work here either.* Any degree-3 gadget contains the
  skeleton Q = e_U ∪ P_1 ∪ P_2 ∪ P_3, where C_y = e_U + P_y are the cycles of (R2), so |P_y| ≤ L. The
  cycles of Q are cycles of the gadget, and each is broken or not according to its labels. So the
  labelled Q must itself satisfy (R1) and (R2), with the three ports on one face. An exhaustive
  enumeration of all such skeletons and all labellings (`../code/skeleton_enum2.py`; up to relabelling,
  internal vertices from a pool of 3(L−1)) finds none for L = 2 and none for L = 3. It finds
  skeletons for L = 4 and L = 5, consistent with the gadgets of A.1.
  So any hardness proof for ratio ≤ 4 needs vertex gadgets whose selection is not a single edge.
  **Resolved by A.4′:** such gadgets exist for L = 3, so ratio (3, 4] is NP-complete.
- **Remark (why hardness needs crowded edges).** If every edge of G lies in at most two broken cycles,
  then there are at most 2|E|/3 broken cycles, and they can be listed in polynomial time (for each
  edge e = xy, list x–y paths in G − e in order of weight until the weight reaches w(e), e.g. with
  Yen's k-shortest-paths algorithm; stop if more than 2|E|/3 cycles appear). MR is then a minimum
  edge cover problem in the multigraph whose vertices are the broken cycles and whose edges are the
  graph edges joining the cycles that contain them, so it is solvable by matching. IOMR is the same
  with only light edges. Any hardness proof for the cases left open must therefore put some edge
  into at least three broken cycles, which is exactly what the face obstruction above forbids for a
  single selection edge when L = 2.

**Scope of the manuscript.** Theorems A, A′ and A″ claim the MR dichotomy at ratio 2. For IOMR they give hardness for ratios above 3. The IOMR case (2, 3] remains open here. See [Q1](../questions/Q1.md) for the exact Lean coverage at weights 1 and 6.

---

## B. Weak hardness already at treewidth 3 (question of [EGT26])

[EGT26] prove weak NP-hardness on graphs of pathwidth at most 6, give a pseudo-polynomial algorithm
for bounded treewidth, and write that they "do not know where between treewidth 2 and pathwidth 6
the weak hardness truly begins".

*Observation.* The graph of their pathwidth-6 construction has treewidth 5 (exact computation for
n = 2 and n = 3 by dynamic programming over vertex subsets, `../code/width.py`: n = 2 gives treewidth 5
and pathwidth 5, n = 3 gives treewidth 5 and pathwidth 6). These small examples describe the earlier gadget only. They do not determine the general hardness threshold.

An [alternative direct reduction](rail_reduction.md) proves the Partition equivalence in Lean and supplies width certificates. The reduction below uses a different graph.

**Theorem B.** MR and IOMR are NP-complete on planar graphs of treewidth at most 3 and pathwidth at
most 4, with integer weights written in binary.

(Pathwidth: the vertex order s, t, (s_j, t_j)_j, then for each block i: p^A_i, p^B_i, the q_ij, m^A_i,
p'^A_i, m^B_i, p'^B_i, the rung midpoints, has vertex separation number 4. Vertex separation number
equals pathwidth (Kinnersley 1992), so this gives the upper bound 4, checked by computer on the test
instances. For n ≥ 2 the graph has the n = 2 one-copy skeleton as a minor, and the exact pathwidth of
that skeleton is 4 (`../code/width.py`), so the construction has pathwidth exactly 4. The
[EGT26] construction has pathwidth 6.)

Together with the [strongly polynomial algorithm at treewidth two](interval_repair.md), this determines the treewidth threshold. The proposed pathwidth threshold of four depends on the [draft pathwidth-three algorithm](pathwidth_three.md). Its full counting proof is outside Lean.

### B.1 Construction

Input: positive integers x_1, ..., x_n with sum 2T (T ≥ 2). Two *rails* A and B, each a path from s to t:

  s –Λ– p_1 –σ_1– p'_1 –4– p_2 –σ_2– p'_2 –4– ... – p_n –σ_n– p'_n –Λ– t

with Λ = T + 3 and σ_i of weight 2. Next to every σ_i put a parallel path p_i – m_i – p'_i of two
edges of weight x_i + 1 each (the *λ-path*). Write p^A_i, p^B_i, etc. for the copies on the two rails.

For every item i and every j = 1, ..., n + 1:
- a *rung*: path p'^A_i – r_ij – p'^B_i with two edges of weight T each;
- a *forcing path*: p^B_i – q_ij (heavy, weight 2T + 7) and q_ij – p^A_i (weight 2).

For every j = 1, ..., n + 1 a *global path* s – s_j – t_j – t with weights 1, W + 2, 1, where
base = 2Λ + 2n + 4(n − 1) and W = base + 2T.

*Planarity and treewidth.* The two rails form a cycle through s and t. Rungs and forcing paths are
subdivided chords joining equal positions, so they do not cross. The λ-paths are subdivided edges
parallel to the σ_i. This part is a subdivision of an outerplanar multigraph and has treewidth ≤ 2.
Adding the edge st raises the treewidth to at most 3. The global paths are subdivided copies of st
drawn in the outer face, so they keep the graph planar with treewidth ≤ 3. Deleting st itself leaves
treewidth ≤ 3. (Also checked by computer: planar, and the min-fill heuristic gives width 3 on all test
instances; the exact treewidth of a small one-copy skeleton is 3.)

### B.2 Broken cycles

**Path bound.** Every light s–t path P (no heavy edge) that uses at least one rung, or passes through
s or t in the middle, has weight ≥ base + 2T. *Proof:* P uses one Λ-edge at s and one at t. It crosses
each of the n − 1 inner gaps on some rail (weight 4 each), and it crosses every item block i from
left to right by σ_i or a λ-path on some rail (weight ≥ 2 each), because rungs and forcing paths
only join the two right-hand or the two left-hand ends of a block. That is ≥ base, plus 2T for each
rung. (Passing through s in the middle is impossible for an s–t path.)

Now classify a broken cycle C by its heaviest edge e.

- *e = s_j t_j.* C = e + s s_j + t_j t + an s–t path P avoiding the other global paths (they contain an
  edge of weight W + 2). If P contains a forcing heavy edge, then P switches rails through it. By the
  path bound with the forcing path counted as a switch (weight 2T + 9 > 2T), w(P) ≥ W and C is not
  broken. If P uses a rung, w(P) ≥ W likewise. So P stays on one rail, w(P) = base + Σ 2x_i over the
  blocks where P takes the λ-path, and C is broken iff that sum is < 2T. (**Type G** cycles.)
- *e = p^B_i q_ij.* C = e + q_ij p^A_i + a path P from p^A_i to p^B_i with no other heavy edge, and C is
  broken iff w(P) ≤ 2T + 4. P must change rails. Through s or t it costs ≥ 2Λ = 2T + 6. Through three
  or more rungs it costs ≥ 6T > 2T + 4. Through one rung at block j:
  - if j = i, the cost is 2T plus the two block-i traversals, which is 2T + 4 exactly when both
    are σ's (a λ-path adds 2x_i ≥ 2);
  - if j ≠ i, the cost is ≥ 2T + 8 (each rail crosses a gap).

  So the broken cycles with heaviest edge p^B_i q_ij are exactly
  F_{i,j,j'} = {p^B_i q_ij, q_ij p^A_i, σ^A_i, rung r_{ij'}, σ^B_i}. (**Type F** cycles.)
- *All other edges* (Λ, rung edge, λ-edge, spacer, σ, small edges). A rung edge or λ-edge has a
  degree-2 midpoint, so C also contains the twin edge of equal weight: not broken. A Λ-edge at s is
  followed in C either by the other Λ-edge (equal weight) or by s s_j and then a heavier edge. The
  remaining edges (weights ≤ 4) lie, after removing all heavier edges and the dead-end vertices
  q_ij, s_j, t_j, in two disjoint paths with parallel λ-paths, whose only cycles are the triangles
  σ_i ∪ λ_i, and these have weights 2, x_i + 1, x_i + 1: not broken.

### B.3 Correctness

**Claim.** MR ≤ n ⟺ IOMR ≤ n ⟺ the Partition instance is a yes-instance.

- (⇐) Given a partition I ∪ J with Σ_I x = Σ_J x = T, take S = {σ^A_i : i ∈ I} ∪ {σ^B_i : i ∈ J}
  (light edges). Every Type F cycle contains σ^A_i and σ^B_i. A Type G cycle on rail A avoiding S takes
  the λ-path at every i ∈ I, so its λ-sum is ≥ 2T, and it is not broken; the same holds for rail B.
- (⇒) Let |S| ≤ n be feasible for MR (the IOMR case is a special case). If S misses both σ^A_i and
  σ^B_i, then the n + 1 cycles F_{i,j,j} (j = 1..n+1) are pairwise disjoint outside {σ^A_i, σ^B_i}, so
  |S| ≥ n + 1. Hence S contains exactly one of σ^A_i, σ^B_i for every i, and nothing else. Let I be the
  set of i with σ^A_i ∈ S. The rail-A path that uses λ exactly on I avoids S; together with any global
  copy it gives a broken cycle unless Σ_I 2x_i ≥ 2T. Applying the same to rail B gives Σ_{[n]∖I} x_i ≥ T,
  so both sums equal T. ∎

[RailCycles](../lean/RailCycles.lean) proves this equivalence given the two specified cycle families. The hypotheses require private sets of diagonal forcing cycles to be disjoint and the global sets to have exactly the stated incidence with short edges. The proof allows arbitrary additional support edges. The classification in §B.2 and the width bounds remain outside Lean.

Theorem B follows (Partition is NP-complete; the weights have O(log Σx) bits). ∎

*Computer check.* `../code/tw3_partition.py` computes the exact MR and IOMR optima on 24 instances
(8 chosen by hand, 16 random; n = 3..6, 7 of them no-instances). It uses CP-SAT on a growing family
of broken cycles, with the exact feasibility test of the conventions section as separation oracle.
In every case optimum = n iff Partition is a yes-instance, and optimum > n otherwise. Log:
`../code/history/log_tw3_partition.txt`.

The proposed matching algorithm for pathwidth at most three appears in [Theorem E](#e-pathwidth-three).

---

## C. No FPT algorithm in the solution size on general graphs (question of [FGRSV20])

[FGRSV20] give an FPT algorithm parameterized by the solution size for ς-chordal graphs (ς fixed) and
write: "The natural next question is whether it can be extended to general graphs."

**Theorem C.** MR and IOMR on general graphs, parameterized by the solution size k, are W[1]-hard,
even when only two edge weights occur. Hence neither has an FPT algorithm on general graphs unless
FPT = W[1].

*Proof.* Combine §C.1 and §C.2. The chain of logical equivalences is checked in Lean
(`../lean/CliqueCut.lean`, `clique_iff_metric_repair`), starting from the definition of metric repair (change weights on S)
and not from the broken-cycle theorem. [Network.lean](../lean/Network.lean) checks the parameter bound and shows that for finite input only finitely many vertices are incident to edges. The Lean encoding permits unused natural-number indices. [FiniteReduction](../lean/FiniteReduction.lean) transports cuts to and from a finite graph before adding the repair gadgets. [PositiveReduction](../lean/PositiveReduction.lean) proves both finite equivalences with strictly positive repairs. [ReductionSize](../lean/ReductionSize.lean) gives a polynomial vertex bound by embedding the active addresses in finite products and sums. The cited W[1]-hardness of Multicolored Clique is external. ∎

[OrdinaryClique](../lean/OrdinaryClique.lean) also checks how an ordinary CLIQUE matrix gives the listed instance. For k ≥ 2 one can reject an edgeless input directly. Otherwise, for each colour pair enumerate n² ordered pairs and replace nonedges by the same fixed input edge. [CliqueTransfer](../lean/CliqueTransfer.lean) proves the oracle answer and parameterized time-bound calculation given a polynomial construction charge.

[SlotDecode](../lean/SlotDecode.lean) and [CliqueDriver](../lean/CliqueDriver.lean) provide a second transfer with an explicit inspection count. Enumerate all pairs in a padded address space, decode each candidate and omit invalid addresses. The resulting matrix contains the exact entry for each pair of target vertices. The driver handles all k and n, charges k²+n²+n+1 preprocessing steps, one inspection per ordered address pair on the query branch and the oracle charge. The proof derives a g(k)(n+1)^e bound. Realizing that charge in an effective algorithm uses the standard word operations on the addresses and an actual bounded-time solver.

### C.1 Multicolored Clique → length-bounded edge cut
Input: a graph with colour classes X_1, …, X_k (k ≥ 2) and, for each pair i < j, a list of m ≥ 1 edges between X_i and X_j
(repeat edges to equalize the lengths). Put K = 2(k+1)·C(k,2) + k, A = (m+1)² and ℓ = m + A + 4.
Edges are *soft* (one unit edge) or *hard* (K + 1 disjoint paths of the stated length, so K cuts cannot destroy one).
For each pair {i,j} take k + 1 copies of the following gadget:
- a soft chain c_0 c_1 … c_{2m+1}; hard edges s–c_0 and c_{2m+1}–t of length 2;
- *bypasses* c_{r−1}–c_r of length r + 1 (1 ≤ r ≤ m); *jumps* c_{j−1}–c_{m+j} of length A (1 ≤ j ≤ m + 1);
- *selectors*: for the r-th edge uv of the list, hard edges c_{m+r}–u and c_{m+r}–v of length A + 1 − 2r.
Finally add a soft edge u–t for every vertex u of the input graph.

**Claim.** There is a clique with one vertex per colour iff at most K edges can be removed so that every s–t path has
more than ℓ edges.
- (⇐) No jump at j = m + 1 may be short, so each gadget has a cut among its first m chain edges. The bypasses then
  force a cut among the last m + 1. So each gadget uses at least 2 cuts, and at most k cuts remain. Hence for every
  pair some copy has exactly two cuts, say chain edges r ≤ m and q > m. The jump at j = r forces q > m + r.
  The path through bypass r and selector r has exactly ℓ edges, unless both ends of the r-th edge are cut from t.
  So each pair of colours has an edge whose ends are both cut from t. At most k vertices are cut from t, so there
  is exactly one per colour, and they form a clique.
- (⇒) For a clique, cut in each gadget the chain edges r and m + r + 1, where r is the index of its clique edge, and
  cut u–t for the clique vertices. An explicit potential φ with φ(s) = 0, φ(t) = ℓ + 1 that changes by at most the
  length along every remaining edge shows that all s–t paths have more than ℓ edges. ∎
Test (evidence): `../code/clique_to_cut.py` runs an earlier variant of this gadget on 40 random instances with an exact
solver. The answers agree in all of them (30 with a clique, 10 without).

### C.2 Length-bounded edge cut → metric repair
Given an undirected graph G, distinct s, t, and integers k, ℓ, is there F ⊆ E with |F| ≤ k such that G − F has no s–t path
with at most ℓ edges? Give every
edge of G weight 2. For j = 1..k+1 add new vertices s_j, t_j, light edges s s_j, t t_j (weight 2) and
a heavy edge s_j t_j of weight 2ℓ + 5.

A cycle with two heavy edges is not broken, and an all-light cycle is not broken. Vertex s_j has only
one light neighbour, so a cycle through s_j t_j and no other heavy edge is s_j s P t t_j with P an
s–t path of G. It is broken iff 2(|P| + 2) < 2ℓ + 5, i.e. iff |P| ≤ ℓ.

If G − F has no short s–t path, F meets every broken cycle in a light edge. Conversely, a set of size
≤ k meeting all broken cycles must meet G (otherwise each of the k + 1 copies needs its own element),
and S ∩ E(G) is then an ℓ-bounded cut. The parameter is unchanged and the reduction is polynomial. ∎
(Lean: `BoundedCut.lean`, `reduction`.)

Remarks.
- If every broken cycle has at most c edges (for instance when w_max / w_min is bounded), the obvious
  branching gives an O(c^k · poly) algorithm. Theorem C shows the dependence on cycle length cannot be
  dropped.
- Planar version with two non-constant weights: Fluschnik, Hermelin, Nichterlein, Niedermeier
  (ICALP 2016 / SIDMA 2018, Thm 3) show ℓ-bounded edge cut is NP-hard on planar graphs with s, t on
  the outer face. The same reduction, drawing the k + 1 copies in the outer face, gives planar
  hardness with weights 2 and 2ℓ + 5. Theorem A is stronger (constant weights).

### C.3 One positive deficit already encodes directed multicut (Q5)

Throughout Theorem C′ and Proposition C″, κ counts **positive** deficits only. We write κ₊ for this count in the question guide. The all-cycle interpretation is treated separately in Proposition C‴. The complexity lower bound in this section uses [Chuzhoy and Khanna, Theorem 1.2](https://www.cis.upenn.edu/~sanjeev/papers/journal_dir_multicut.pdf#page=4). Their [discussion of the edge version](https://www.cis.upenn.edu/~sanjeev/papers/journal_dir_multicut.pdf#page=17) explains the source problem used here.

**Theorem C′.** Minimum edge multicut on directed acyclic graphs reduces to both MR and IOMR
on simple undirected graphs with positive integer weights and **at most one distinct positive deficit**, equal to 1 whenever a broken cycle exists.
The optimum is unchanged and solutions map back without increasing cost. Consequently, unless
NP ⊆ ZPP, neither variant has a polynomial-time approximation with ratio
f(κ) · polylog(N) for any finite f(1), where N counts vertices and κ counts distinct positive deficits.

*Construction.* Take a DAG with n vertices and m arcs. Discard unreachable demands, duplicates and
trivial instances. As usual each demand has distinct endpoints. Give the vertices distinct integer
ranks 0,…,n−1 in topological order. Replace every arc by an undirected edge of weight equal to the
rank increase. For each demand (s,t) write Δ = rank(t) − rank(s). Add m+1 fresh, internally disjoint
two-edge paths s–a–t, each with weights Z = n+1 and Z−Δ−1 respectively. The latter is at least 1.
All private vertices are distinct across demands too. This uses the simple DAG version. Parallel
arcs, if present, can first be subdivided individually and a cut projected to the original arcs.

*Cycle classification.* A cycle confined to the base graph satisfies all cycle inequalities by the
triangle inequality on the rank line. A cycle that visits a private vertex traverses both incident
edges. With at least two such vertices the largest weight Z is repeated. With exactly one, the
rest is a simple base path P from s to t. Its signed rank increments sum to Δ and its weight is
the sum of their absolute values. Thus the excess of Z is

    Z − (Z − Δ − 1) − w(P) = 1 − 2 · (total backward rank drop on P).

This is positive precisely when P is directed, and is then 1. Conversely every directed demand
path gives such a cycle for every one of the m+1 copies.

*Projection.* A directed multicut hits all these cycles on light edges. Given any regular repair
support of size at most m, for each demand some private copy is untouched. Hence its base part
hits every directed path for that demand. For a larger support simply return all m arcs. This
last case is needed for approximation preservation. The two maps prove the optimum identity.

*Consequence.* [Chuzhoy and Khanna, Theorem 1.2](https://www.cis.upenn.edu/~sanjeev/papers/journal_dir_multicut.pdf)
give hardness within 2^Ω((log n)^(1−ε)) for directed multicut even on DAGs, for fixed 0 < ε < 1,
unless NP ⊆ ZPP. After preprocessing to a simple DAG, the output has N = n + (m+1) · (#demands) = poly(n), so a polylogarithmic
ratio would contradict this theorem. This answers the question in the logarithmic approximation
regime of [FGRSV20, §7](https://arxiv.org/pdf/1908.08411). The obstruction already holds at κ=1.
It does not rule out weaker guarantees with polynomial dependence on N.

**Matching the two weight conventions.** The constant Z above is the convention in the original test. The [Lean construction](../lean/DemandGraph.lean) assigns each private vertex rank n. For demand (s,t) it uses Zₛ = n + 1 − rank(s) on s–a and n − rank(t) on a–t. These weights are positive and their difference is Δ + 1. The one-private-vertex calculation is unchanged.

For several private vertices the heavy weights can now differ. Every edge costs its absolute rank gap, with an additional 1 precisely on each s–a edge. No rank-gap edge can be strictly longer than an alternative path, by the triangle inequality on ranks. An alternative path around a cycle containing another private vertex pays at least one additional unit as well as the rank gap, so it cannot shorten the first s–a edge either. This gives the same cycle classification. The [ranked test](../code/check_ranked_dag.py) rechecks it on four-vertex DAGs.

**Direct formal proof for C′.** [DemandGraph](../lean/DemandGraph.lean) assigns every private vertex rank n and projects it to the target of its demand. The score of an ordered pair is the absolute rank gap, plus one if the projections fail the required directed reachability test in the surviving base graph. At equal ranks both directions are required. [RankMetric](../lean/RankMetric.lean) proves the triangle inequality by transitivity in the tight case and integer slack otherwise. Each private heavy edge keeps its extra unit because the demand is cut. All other unchanged edges are tight. [DemandProjection](../lean/DemandProjection.lean) proves the converse using a private copy missed by the support. For larger supports the complete base edge set suffices. [MulticutTransfer](../lean/MulticutTransfer.lean) verifies N ≤ n⁵ for distinct demands and transfers a polylogarithmic bound. [DemandCost](../lean/DemandCost.lean) scans the base arcs to recover the cut. [DemandDriver](../lean/DemandDriver.lean) and [DemandThreshold](../lean/DemandThreshold.lean) transfer correctness and give an explicit polynomial bound in the matrix scan model. Under the stated oracle guarantee, the resulting approximation ratio is at most exp(a√(log n)) for every fixed a > 0 and all sufficiently large n. The machine interpretation and external inapproximability theorem are separate.

**Why this conflicts with the stated approximation.** The proof of Theorem 6.7 in the arXiv
version of [FGRSV20] invokes greedy hitting set on the cycles at one deficit. Its logarithm
depends on how many sets an element can hit. The number of cycles can be exponential in N.
Counting the cycles efficiently does not reduce that logarithm. There is a direct counterexample
to the proposed greedy guarantee, independent of any complexity assumption.

**Proposition C″.** At κ=1 the worst-case ratio of the maximum-coverage greedy step
of Algorithm 4 is Θ(N), even with exact counts. The lower bound has a unique choice at
every step, for both regular and light-only counting.

For k ≥ 2 take one demand (s,t). Use two internally disjoint directed two-edge paths from s to u.
Create vertices v₀=t,v₁,…,v_{k−1} and entrance arcs u→vᵢ for all i. For each i ≥ 1 join vᵢ
to v_{i−1} by three internally disjoint directed two-edge paths with fresh midpoints. There are
3^i routes after entrance i. Apply the reduction above. The base has 4k+1 vertices and 7k−2
arcs, so with M = 7k−1 private copies there are N = 11k vertices. The optimum is 2 by the two
outgoing arcs of s and two arc-disjoint demand paths using entrances 0 and 1.

Suppose the remaining entrances are 0,…,j. Put S = Σ_{i=0}^j 3^i. Each incoming arm edge
hits MS cycles. Entrance i hits 2M·3^i cycles. Each edge of a three-way stage hits at most
2MS/3, since only a subset of routes traverse that stage and they split equally.
Each private edge hits 2S. Since 2·3^j > S and M ≥ 2, entrance j uniquely maximizes coverage.
Deleting it leaves exactly the preceding entrances, forcing k steps by induction. The achieved
ratio is N/22. Every selected edge is necessary within that support, since restoring any one
leaves a directed route. Thus pruning redundant selections cannot rescue this example.

For the upper bound at κ=1, each broken cycle consists of its heavy edge and a shortest
path between its ends. A shorter path would give a larger positive deficit. Strictly positive
weights order a shortest path's vertices by increasing distance from its start, so each heavy
edge has at most 2^(N−2) such paths in a simple graph. With C broken cycles, each greedy step
covers at least a 1/OPT fraction of the remaining cycles by averaging over an optimum cover.
This gives at most (1+ln C)·OPT selections when C ≥ 1, and ln C = O(N). ∎

**Checks.** `../lean/Deficit.lean` verifies the signed-increment calculation and the abstract
untouched-copy projection. The direct graph construction is checked above. The external hardness theorem and the realization of the greedy example by a graph remain separate. `../code/deficit_dag.py` enumerates the undirected cycles in 192 tiny
instances and compares both optimum values to directed multicut. It also counts greedy loads
by DAG path counts through k=256. See `../code/history/log_deficit_dag.txt`.

**Two readings of κ.** The [introduction](https://arxiv.org/pdf/1908.08411#page=3) counts distinct *positive* cycle deficits. The displayed set in [Theorem 6.7](https://arxiv.org/pdf/1908.08411#page=16) ranges over **all** cycles. Taking the signed excess of a maximum-weight edge on each cycle gives the latter interpretation. Theorem C′ gives no uniform bound for this larger count. The next example addresses the greedy guarantee under that convention, independently of any complexity assumption.

**Proposition C‴ (literal Theorem 6.7 fails).** For every k ≥ 2 there is a simple graph G_k with
N = (5k² − 5k + 18)/2 vertices. Its cycles take at most **4 distinct deficit values in total**, of which
exactly one (namely 1) is positive. Algorithm 4 selects exactly k edges, while the optimum is 2. So the
ratio k/2 = Θ(√N) exceeds O(κ log N) = O(log N). This holds for both the regular count N_h + N_l and
the light-only count N_l of Remark 6.9.

*Construction.* All weights are 1 unless stated otherwise. Put B = 2k − 1.
- **Blocks.** For i = 1, …, k, block i joins s to a vertex m by an entrance path of 1 + 2(k − i) edges
  followed by i − 1 diamonds in series. A diamond consists of two internally disjoint two-edge
  paths. Block i therefore has 2^(i−1) s–m paths, all of length B. Blocks share only s and m.
- **Stage two.** m–x_A–t and m–x_B–t. Put e_A = m x_A and e_B = m x_B.
- **Pendants.** Two copies j = 1, 2 of a_j–s and t–b_j (weight 1) and a_j–b_j (weight B + 5).

This is a separate layered graph with two pendant copies. Its classification follows directly from the path lengths below.

The broken cycles are exactly a_j s P t b_j a_j for the 2^(k+1) − 2
monotone s–t paths P.

*All cycle deficits.* A cycle through a pendant vertex uses the 3-path s a_j b_j t.
- If the rest is a light s–t path, that path is monotone and the deficit is 1: a simple s–t path
  crosses each block's diamonds forward and cannot revisit s or m.
- If the rest is the other copy, the deficit is (B+5) − (B+9) = −4.

The light cycles are diamonds and the stage-two square, each with deficit 1 − 3 = −2. The only other
light cycles combine two s–m paths from different blocks, with deficit 1 − (2B − 1) = 2 − 2B. Hence
the deficit set is {1, −2, −4, 2 − 2B}.

*The greedy run.* Every broken cycle has deficit δ(G) = 1. The count of an edge is:
- 2 × (number of monotone paths through it) for a light path edge;
- the number of monotone paths for a pendant or heavy edge.

While blocks 1..j survive:

| Edge | Count |
|---|---|
| Entrance edge of block j | 2·2^j |
| e_A, e_B and the stage-two edges | 2·(2^j − 1) |
| Diamond edges of block i ≤ j | 2·2^(i−1) |
| Pendant and heavy edges | 2^(j+1) − 2 |

An entrance edge of block j is therefore the unique maximum up to the equivalent edges of the same
entrance path. Deleting it leaves blocks 1..j−1. For j > 1 the deficit stays at 1. At j = 1 the final deletion removes every broken cycle, giving exactly k selections.
The optimum is 2: {e_A, e_B} meets every monotone path, and no single edge does. ∎

[GreedyFamily](../lean/GreedyFamily.lean) checks the greedy argument for the stated incidence family, indexing a cycle by its block, binary choices at the diamonds, stage branch and pendant copy. Identical edge incidences share one label. The proof derives the greedy length for every run, gives a two-label optimum for k ≥ 2 and proves separation from every constant multiple of 4 log N at arbitrarily large k. Establishing that the graph realizes exactly this family and the claimed four deficits is a hand argument.

*Check.* `../code/greedy_literal_kappa.py` builds G_k and runs Algorithm 4 with exact integer counts,
for k = 2..12. For k ≤ 6 it also enumerates every simple cycle. That enumeration confirms the deficit
set, the round-one counts and, by CP-SAT, the optimum 2. Log: `../code/history/log_greedy_literal_kappa.txt`.
`../code/dag_reduction_check.py` is an independent re-implementation of Theorem C′ with subdivided
unit arcs instead of rank weights. On 60 random DAG instances, every broken cycle has deficit 1 and
multicut OPT = MR OPT = IOMR OPT (`../code/history/log_dag_reduction_check.txt`).

*Residual.* A complexity lower bound for instances with a bounded number of distinct deficits over
**all** cycles is not known here. Theorem C′ bounds only the positive ones.

---

## D. Exact metric repair at treewidth 2 (Q3 and the lower side of Q2)

**Theorem D.** Both MR and IOMR with unit modification costs admit strongly polynomial algorithms on simple graphs of treewidth at most two with positive integer input weights, in the operation model of §8 of the interval proof. See [the proof and reconstruction
algorithm](interval_repair.md). The new method stores unions of attainable terminal distances
at each budget. The sum of their component counts over budgets is subadditive under both series
and parallel composition.

Together with Theorem B, this puts the treewidth threshold at three assuming P ≠ NP.
For pathwidth see Theorem E. Sections D.1–D.5 preserve the **earlier**
support-profile analysis for comparison. Its quasipolynomial upper bound and quadratic
counterexamples concern a different table. No bound on the old frontiers is needed for Theorem D.

**Remark (unit costs are essential).** The objective in [EGT26] is the number of modified edges. If each
edge instead carries a binary-encoded modification cost, then MR and IOMR are weakly NP-hard already on
outerplanar graphs. The reduction is from Partition a₁, …, a_k with Σa = 2B, after [Baier et al., TALG
2010, Lemma 3.12](https://kam.mff.cuni.cz/~kolman/papers/acmlcuts.pdf). Put K = 4k + 4 and let M > 2B be a
prohibitive cost. Take a chain s = v₀, …, v_k = t. For each item i add:
- an upper edge v_{i−1}v_i of weight 1 and cost a_i;
- a lower path v_{i−1}–x_i–v_i, each edge of weight K·a_i + 1 and cost M.

Close the chain with s–t of weight W = k + 2KB and cost M. The graph is outerplanar: every vertex lies
on the cycle formed by s, the lower paths, t and the edge ts.

The only broken cycles are the edge ts plus an s–t path whose set J of lower routes has Σ_J a < B: such a
path has length k + |J| + 2KΣ_J a < W, and every other cycle has a repeated top weight. Deleting the upper
edges of a set A leaves exactly the paths with J ⊇ A. So the optimum is B exactly when the instance is
a yes-instance, and it exceeds B otherwise.

So Theorem D's polynomial bounds rely on unit costs; the DP indexes profiles by a cost that is at most m.
`../code/weighted_outerplanar.py` checks the equivalence exactly with CP-SAT over all broken cycles, on 160
random Partition instances, in both modes (`../code/history/log_weighted_outerplanar.txt`).

### D.1 Profiles

Work blockwise because each simple cycle belongs to one block. Ignore bridges. Use the standard
two-terminal series-parallel decomposition of a 2-connected partial 2-tree, rooted at an edge.
Equivalently one can reduce parallel edges and suppress nonterminal degree-two vertices, recording
the inverse operations. For a two-terminal component with terminals u,v and modified edges S,
first require that all broken cycles internal to it are covered in the appropriate sense.
Store c = |S| and the following values.

- d is the shortest u–v path length avoiding S, or +∞ if none exists.
- r is the maximum, over simple u–v paths with one marked edge e, of w(e) minus the total
  weight of the other edges. All other edges must avoid S. The marked edge must avoid S for MR
  and may belong to S for IOMR. An empty maximum is −∞.

This signed-path definition is convenient even when a demand is negative. A cycle crossing
two parallel children uses one terminal path in each. If the marked edge lies in one child,
the other child must supply a path at least as long as the first child's demand. Thus the exact
rules, adding child costs at every merge, are

- Leaf of weight w. Keep (0,w,w), or modify (1,+∞,−∞) for MR and (1,+∞,w) for IOMR.
- Series. Return (d₁+d₂, max(r₁−d₂,r₂−d₁)). Every terminal path traverses both children,
  and every internal cycle belongs to one child.
- Parallel. Require d₂ ≥ r₁ and d₁ ≥ r₂. Return (min(d₁,d₂), max(r₁,r₂)).
  Every terminal path stays in one child.

At the root take the least cost. Store back pointers to recover a support. At every node discard
a state if another has no higher cost, no smaller d and no larger r, merging duplicates.
All tests and recurrences are monotone in this order. Hence replacing a discarded state
preserves feasibility at every ancestor. Induction gives r ≤ d, and finite d implies finite r
because a surviving terminal path can be marked. All finite values are signed sums of input
weights along paths and have polynomial bit length.

For a node X write V(X) for the set of **R = d+r** over all retained profiles with finite d,
across all costs. At one cost there is at most one retained profile for each R, since larger d
then gives smaller r. At most one more has infinite d. At a series node with finite output,

    R = max(d₁+r₁, d₂+r₂).

Thus series takes values only from the union of the children's V sets. This observation avoids
having to count the possible distances obtained by adding two child distances.

### D.2 Outerplanar graphs

In a 2-connected outerplanar embedding the outer boundary is a cycle. Root at a boundary edge
and view the other boundary edges in linear order. Chords cut out nested or disjoint intervals
(up to common endpoints). Recurse on maximal proper subintervals cut out by chords, joining
those pieces and the remaining boundary edges in series. Each parallel node is a single edge
of weight w in parallel with the part K inside its interval, including the root edge at the last
step. This uses one leaf per edge. An embedding can also be found by adding a universal vertex,
using a planar embedding algorithm and removing that vertex.

If the single edge is kept, compatibility forces the result (d,r) = (w,w).
If it is modified in MR the child profile is unchanged. Hence every finite R in MR equals twice
some input edge weight. The bound per cost is the number of distinct weights plus one.
The abstract decomposition-tree result is checked in `../lean/Outerplanar.lean`.

For IOMR a modified edge requires d_K ≥ w and yields (d_K, max(w,r_K)).
If r_K ≥ w this inherits R. Otherwise the resulting demand is exactly w, so among these
outputs at each cost only the largest distance can survive. With m_X edges at the node there
are at most m_X such costs, since modifying the edge costs one. Consequently

    |V(X)| ≤ |V(K)| + 1 + m_X.

Together with the series rule this is O(m²) across all costs at any node. More precisely
|V(X)| ≤ m_X(m_X+1)/2: for a parallel node the added 2w and the fresh terms together contribute
at most m_X, since modifying every edge gives infinite distance. A leaf gives one value.
Both variants therefore have polynomially many states, even counting costs. Pairwise merging
and dominance filtering take polynomially many comparisons and additions independent of the
magnitudes of the weights. This proves the outerplanar claim. ∎

Check with `python outer.py 42 4000 100` from `../code/`. The test checks the value-set bounds
on 4,000 graphs and compares 100 graphs in both modes with an independent exact solver.
See `../code/history/log_outer.txt`. The IOMR argument above is by hand.

### D.3 A quasipolynomial bound for arbitrary treewidth two

At a binary parallel node X write A for the larger child by edge count and B for the smaller.
Define U(X) = 1 + |V(X)|. If both finite output coordinates come from A the value R is inherited
from A. Otherwise at least one of d and r comes from B, including ties. For each fixed output
cost, any one given distance can occur only once in the frontier, and the same holds for each
demand. Thus each retained B profile can account for at most two such outputs **per output cost**.
B has at most (m_B+1)U(B) profiles, including its infinite-distance profiles. It follows that

    U(X) ≤ U(A) + 2(m_X+1)(m_B+1) U(B).

For a series node use U(X) ≤ U(A)+U(B). Expand the inequalities down to the leaves, each of
value 2. Along a root-to-leaf path a factor greater than one is paid only on entering a smaller
child, which at least halves the edge count. Hence

    U(root) ≤ 2m · [2(m+1)²]^⌊log₂ m⌋.

The same bound holds at all nodes. `../lean/ProfileCount.lean` verifies the series identity,
the injection into sums and the per-cost counting inequality for finite outputs. The expansion
and graph arguments are by hand. Even exhaustive merging and pairwise dominance checks
remain within m^O(log m) operations. More generally the bound is polynomial for any fixed
maximum number of smaller-child turns **at parallel nodes** on a root-to-leaf path. ∎

**What would make this polynomial, and evidence.** Balanced nestings can have order log m smaller-child turns and give a superpolynomial bound here. If the parallel step could be improved to U(X) ≤ U(A) + C·U(B) + poly(m) for a constant C,
the same expansion would give poly(m)·m^{log₂(C+1)}. That would give an alternative proof of Theorem D. In tests the frontiers do not compound:
- **Balanced nestings, random weights.** At depth up to 8 (m ≈ 390), at most 5 profiles per cost.
- **Balanced nestings, after weight annealing.** At most 43 profiles per cost, about 0.1·m at the
  largest size.
- **Balanced nestings of the quadratic gadgets of §D.5, at random scales.** At most 20 profiles per
  cost at m ≈ 330, with frontier/m falling from 0.56 to 0.06 as the depth grows.

A naive proof of the improved step fails, however: one child value can create new R values at 8
different output costs. So a constant-factor charge per child value is not enough, and a proof would
need a global argument. Scripts and logs: `../code/tw2_balanced_growth.py`, `tw2_nested_rich_growth.py`,
`tw2_value_multiplicity.py` (shared helpers in `profile_tools.py`), each with a `log_*.txt`. This is
evidence, not a proof.

### D.4 Polynomial time at treewidth two with bounded pathwidth

**Corollary D.1.** For graphs of treewidth at most two and pathwidth at most p, both variants
take m^O(p+1) arithmetic operations. No path decomposition is required by the algorithm.
In particular the subcase of Q2 with pathwidth at most three and treewidth at most two is
polynomial. This says nothing about graphs of treewidth exactly three and pathwidth three.

*Proof.* At each binary parallel node designate one child as preferred and count one turn for
taking the other child. Series nodes are free. Let h(X) be the smallest possible maximum turn
count along any path from X to a leaf. A leaf has h=0. Series takes the maximum of child values.
Parallel takes the maximum of the larger value and one plus the smaller value, by preferring
a child with larger h. The counting inequality of §D.3 never required a size comparison.
With this choice its expansion gives U(X) ≤ 2m · [2(m+1)²]^h(X).

First flatten adjacent parallel nodes into one multiway parallel node wherever possible.
Combine its children in any order by a **left fold**, successively adding one child to the
accumulated prefix. Leave series nodes binary.

Consider a component with **interior** pathwidth q, meaning the pathwidth after deleting the
two terminals. For a nonempty interior, pick a vertex in the first and one in the last
nonempty bag of an optimal interior path decomposition. Every vertex lies on a simple
terminal-to-terminal path, by the series and parallel rules. Mark two such paths, one through
each chosen vertex. Apply this argument first to a component whose top operation is series.
Its interior is connected, and **every** terminal path contains the series junction.
Thus the union of the marked path interiors meets every bag, by the interval property.
Any subgraph of the interior disjoint from this union has pathwidth at most q−1, by removing
the union from the bags. Use −1 for the empty graph.

A marked terminal path traverses both children in series and exactly one in parallel.
In the part of the decomposition visited by marks, at a binary parallel node prefer a
child with more marks. On a descent through still-marked children, at most once can a
nonpreferred turn occur, since it reduces two marks to one. A further nonpreferred turn
can enter an unmarked child. Its interior contains neither parent terminal and is disjoint
from both marked paths: a descendant meets the rest only at its own terminals. We may
restart there with interior pathwidth at most q−1. This gives at most two paid turns before
the decrease in q.

For clarity about the starting operation, let H(q) bound h for arbitrary components with
interior pathwidth at most q. With empty interior, in a simple graph there is at most one
edge, so H(−1)=0. For q ≥ 0 a series root has h ≤ 2+H(q−1) by the marked-path argument.
A flattened parallel root has children that are leaves or series roots, each with interior
pathwidth at most q. Combining them in a left fold costs at most one extra turn on any
descent by preferring the accumulated prefix at each merge. Thus H(q) ≤ 3+H(q−1).
The same argument applies to intermediate prefix nodes, which are themselves left folds.
This proves h ≤ 3(q+1). Since q ≤ p by restriction of bags, the claimed running time follows. ∎

### D.5 Counterexamples to both linear conjectures

**Proposition D′.** For both MR and IOMR there are simple series-parallel networks on 6n edges
with n(n+1)/2 distinct finite distances on one retained frontier of cost n−1. This disproves
both the former Conjecture D (per cost) and the proposed bound on distances across all costs.

For even d > r ≥ 0 with r even, write P(r,d) for a two-edge path of weights (d+r)/2 and
(d−r)/2. Its unmodified profile is (d,r). Modifying its smaller edge disconnects it and
leaves demand −∞ in MR, −r in IOMR. This is at least as good as modifying the larger edge.
Set T=2n, H=2(n+1), L=nH. Put A and B in series. Inside each, put its paths in parallel,
using distinct internal vertices throughout. For h=1,…,n use

- in A, one P(Lh,10Ln) and one P(0,Ln+Hh),
- in B, one P(0,Th).

At budget at most n−1 each of the three groups has an intact path. Every combination of
intact paths is compatible, since even the largest A demand is below the least A distance
and all B demands are zero. Disabled paths can be made to have nonpositive demand at one
unit of cost, so they cannot improve upon simply disabling the largest i demands in the
first group and the shortest j and k paths in the second and third groups respectively.
More explicitly, any support disabling i,j,k paths in these groups costs at least i+j+k
and is weakly dominated by this prefix/suffix choice. Its canonical result is

    d = Ln + H(j+1) + T(k+1),       r = L(n−i) − T(k+1).

Indeed the other term in the series maximum is −(Ln+H(j+1)), which is smaller. Since
nH = (n+1)T = L, the quantity nd−r is a constant plus L(i+j+k). A strictly cheaper support
cannot dominate a canonical point. At equal cost distinct canonical pairs are incomparable.
The distances distinguish all triples at cost n−1, since equality gives
(n+1)(j−j′) = −n(k−k′) and |j−j′| < n. This proves the claimed size. If a 2-connected
block is desired, put a further two-edge path in parallel around the network, retaining
the same decomposition node.

There are 3n−2 binary parallel nodes before adding that optional path. Already n=6 gives
21 points against the proposed limit 17. `../code/sp_quadratic.py` compares the formula with the
DP and separately enumerates disabled branches for n=6 in MR. See `../code/history/log_sp_quadratic.txt`.
The earlier random searches in `sp_lemma.py` and `sp_lemma_attack.py` missed these examples.
A quadratic lower bound is consistent with a polynomial algorithm.

### D.6 Pathwidth three with frequent separators of size two

**Proposition D″.** Suppose an edge partition into an ordered chain of pieces is supplied.
Each piece has at most b edges and meets the processed prefix in exactly the preceding
interface pair. All future contact with that prefix must pass through its interface.
Then both problems take 2^O(b) · poly(m) arithmetic operations. In particular, a supplied
width-three path decomposition with intersections of size at most two at least once
every O(log m) bags gives a polynomial algorithm, including graphs containing K₄.

*Proof.* Keep the signed-path profile of §D.1 at the current interface. For each subset
of a new piece's edges chosen for modification, reject uncovered cycles inside the piece.
Let (u,v) be its profile on the incoming pair. All cycles crossing the interface consist
of one path on each side, so the incoming profile (d,r) must satisfy d ≥ v and r ≤ u.
If this is the last piece we need only the resulting cost.

For the outgoing pair, let (a,c) be the new piece's ordinary profile. Add a virtual edge
between the incoming terminals, keeping it distinct from any actual edge. Consider simple
outgoing-terminal paths using this virtual edge. Remove it from each such path. Let b₀ be
the minimum total length of the remaining edges avoiding all modifications. Let z be the
maximum signed excess on those remaining edges with one edge marked as in §D.1. Use the
usual empty extrema, with length zero for an empty remainder. A simple path that uses
prefix edges must cross the prefix just once between the incoming terminals. Conversely
every eligible prefix path can replace the virtual edge. Thus the outgoing profile is

    d′ = min(a, d+b₀),       r′ = max(c, r−b₀, z−d).

The formulas are monotone in the dominance order. For finite d′, if either chosen coordinate
is the constant a or c, at most one profile per such fixed coordinate survives at each
output cost. Otherwise d′+r′ equals either d+r or b₀+z. Hence each choice of the modified
subset creates at most 2(m+1)+1 fresh finite sums across costs. There are at most 2^b
choices, and increases in the number of sums add along the chain. The first piece has at
most 2^b profiles. Simple paths and cycles can be enumerated in 2^O(b) time by testing
edge subsets. This proves the bound.

For the path decomposition, cut at the indicated small intersections, assigning every
edge to a single bag covering it. A four-vertex bag contributes at most six edges.
Intersections of size zero or one separate independent cycle problems. Chains of K₄ bags
sharing successive edges illustrate the case of treewidth exactly three. Long runs of bags
with three-vertex intersections are outside this argument. ∎

`../code/pair_chain.py` implements this transfer. It agrees with the independent exact solver
on 60 seeded graphs in both modes (120 comparisons, `../code/history/log_pair_chain.txt`).

**Long runs of three-vertex interfaces: exact profile and evidence (not a proof).** Across an interface
I of at most three vertices, a simple cycle meets the far side in at most one segment: two segments would
need four distinct interface visits. So a prefix acts on the rest of the graph only through six numbers:
- for each pair p, q of I, the prefix distance d(p,q);
- for each pair p, q of I, the demand λ(p,q) = max over prefix edges e = ab of
  w(e) − d_{H′−e}(a,p) − d_{H′−e}(q,b), over both orientations.

Here H′ is the kept prefix. When a piece is added, two rules keep this exact:
- Old demands are checked against piece-only paths between old interface vertices.
- Old demands are projected to the new interface through piece-only paths, because a simple cycle
  cannot re-enter the old prefix.

`../code/chain3.py` implements this dynamic program for chains of K₄ pieces glued along triangles, with
random edge deletions and optional subdivisions. The unsubdivided chains have pathwidth at most 3. Subdividing edges preserves the treewidth upper bound but requires a separate pathwidth check. It agrees with the exact solver
on 60 seeded chains in both modes (120 comparisons, `../code/history/log_chain3_check.txt`). Theorem E uses a different normalization.

The frontier sizes below are the largest retained frontier per cost.
- **Fixed K₄ chains, weights tuned only.** On chains of up to 40 pieces (m ≈ 126) the largest
  frontier was 20 with random weights and 38 after weight annealing (`../code/chain3_growth.py`,
  `../code/history/log_chain3_growth.txt`). At the longest chains the annealing makes few steps.
- **Structural search.** A search that also mutates the pieces themselves (new vertices, edges, next
  interface), capped at 30 pieces, found much larger frontiers: 51 at m = 30, 70 at m = 44 and 93 at
  m = 82 (`../code/chain3_struct.py`, `../code/history/log_chain3_struct.txt`). A second run capped at 60 pieces
  reached 99 at m = 149 (`../code/history/log_chain3_struct_long.txt`). There each evaluation is slower, so the
  search tried fewer mutations.

A frontier larger than m refutes the specific bound m. These finite tests do not establish an asymptotic growth rate. The structural search sometimes introduces two vertices at once, and the resulting bag can have five vertices.

## E. Pathwidth three

**Theorem E (draft).** On simple graphs of pathwidth at most three, MR and IOMR with unit modification costs are strongly polynomial. See the [full counting argument](pathwidth_three.md). A normalized triangle of upper and lower bounds suffices. The key is to trace which of the three boundary pairs carries each bound. During an interval with no new mark, disjoint traces can switch in at most one time step. Two traces can exchange places at that step, as the counterexample to the previous formulation shows. Joint traces can switch arbitrarily often, but their signed difference has only polynomially many possibilities on undominated runs. This uses the single possible edge between the departing and arriving vertices.

The [implementation](../code/path_three.py) uses a supplied path decomposition. [Regression checks](../code/history/log_path_three.txt) include 181 decompositions in both modes. The numerical inequalities in the trace lemmas are checked in [PathThree](../lean/PathThree.lean). The corrected disjoint-run bound is checked in [SwapBound](../lean/SwapBound.lean) under local transition hypotheses. [TraceCaps](../lean/TraceCaps.lean) handles cap choices and [AfterSwap](../lean/AfterSwap.lean) excludes the proposed second move. [Boundary](../lean/Boundary.lean) covers finite metric extension and the final counting step under a representation hypothesis. Proving that hypothesis for the normalized algorithm remains a hand argument. [CommonRoute](../lean/CommonRoute.lean) covers ties under the shared-arc hypotheses. [TraceLink](../lean/TraceLink.lean) relates the normalized equations to each transition case. [Replacement](../lean/Replacement.lean) and [Suffix](../lean/Suffix.lean) prove the replacement comparisons and replay under a safe allowance. [OffsetCount](../lean/OffsetCount.lean) gives an explicit bound assuming the descriptions constructed in §6.1 of the proof. With Theorems B and D, the first hardness bounds in this draft are treewidth 3 and pathwidth 4, assuming P ≠ NP.

---

## Minor remark on [EGT26]

The proof of their pathwidth theorem says "the pathwidth of this graph is 6 for n ≥ 2". Exact
computation gives pathwidth 5 for n = 2 and 6 for n = 3. This is harmless for their theorem
("at most 6").
