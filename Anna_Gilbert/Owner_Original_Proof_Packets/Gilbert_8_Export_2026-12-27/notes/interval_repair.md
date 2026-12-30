# Polynomial metric repair on graphs of treewidth two

[Overview](../README.md) · [Q3](../questions/Q3.md) · [Q2](../questions/Q2.md) · [Coverage](../VERIFICATION.md)

Unrefereed manuscript of 26 December 2026. The executable theorem and formal charge model appear in §§7–8. The treewidth threshold in Q2 additionally uses Theorem B of [the metric repair note](metric_repair_note.md) and P ≠ NP. The original questions are in [Etgar, Gilbert and Tucker-Foltz, §8](https://arxiv.org/pdf/2607.29649#page=35).

**Theorem.** For an undirected simple graph with positive binary integer edge lengths and treewidth at most two, minimum-cardinality metric repair and increase-only metric repair both admit strongly polynomial algorithms. They return the support and repaired edge lengths. The result concerns unit modification costs. It does not extend the claim to arbitrary binary costs.

## 1. Use the actual terminal distance

A repair assigns lengths that are consistent, meaning that no edge has a shorter alternative path. Equivalently, the lengths are the restrictions of a metric on the vertices, by taking shortest paths. We allow a pseudometric during optimization. Afterward take the maximum of this pseudometric and the discrete metric with off-diagonal distance one. The maximum of two pseudometrics satisfies the triangle inequality. Since the original lengths are at least one, this preserves all equalities with the input and preserves the increase-only constraints. This also works for positive rational input with the minimum original length instead of one.

Treat each biconnected block separately. Metrics on pieces meeting at one vertex glue there by adding distances through the shared point, and disconnected components pose no constraint. Isolated bridges can be left unchanged. For each nonsingleton block use a binary two-terminal series-parallel expression. To see why this is available, a graph of treewidth at most two has a vertex of degree at most two (take a vertex private to a leaf bag of a reduced tree decomposition). In a 2-connected block the degree is at least two. Suppress a degree-two vertex, merging a resulting parallel pair immediately. This is a minor, since one incident edge can be contracted. It remains 2-connected until only a single edge remains: paths avoiding a deleted remaining vertex can be shortened past the suppressed vertex, or can ignore its resulting dead end. Record the operations and reverse them.

Let m be the number of edges and M = m+1. For a two-terminal network X define f_X(t) for finite t ≥ 0 as the minimum number of edge changes in a pseudometric with terminal distance t. Use M if infeasible. Truncate costs at M throughout. A finite feasible assignment costs at most m. At a leaf of length w the cost is zero at w and one elsewhere, except that the increase-only cost is M below w.

Two pseudometrics with the same restriction to their nonempty common vertex set glue isometrically: take shortest paths in the union of their complete weighted graphs. Any excursion can be replaced by the distance between its endpoints in the common set. Thus

- **Parallel:** h(t) = min(M, f(t)+g(t)). The intersection of the pieces is the two terminals.
- **Series:** h(t) = min(M, min { f(x)+g(y) : |x−y| ≤ t ≤ x+y, x,y ≥ 0 }). Glue each child to the three-point pseudometric on the two outer terminals and the series junction. Conversely any feasible assignment restricts to such a triangle and to its children.

At the root minimize over t. The crucial distinction from the support-profile method is that if two feasible terminal intervals overlap at the same budget we can take their union. A parent asks for one particular terminal distance. No single support has to realize the whole union.

## 2. Closed interval tables

At budgets c=0,…,M−1 store the connected components of F_c = {t ≥ 0 : f(t) ≤ c}. These are finite unions of closed intervals, possibly singletons and unbounded rays. The symbol ∞ below denotes an unbounded endpoint, never a required distance.

For each split i+j=c take an interval I=[a,b] in F_i and J=[u,v] in G_j. In parallel use their intersection. In series use

    I ⋆ J = [max(0, a−v, u−b), b+v].

Indeed t is possible exactly when there is an x in I with max(u, |x−t|) ≤ min(v, x+t). One can take x=max(a,t−v,u−t), then y=max(u,|x−t|). This proves the endpoint formula and gives backtracking witnesses even with unbounded rays. Take the union over all splits and pairs, merging touching intervals. This proves the table form by induction and makes endpoints integral. Budgets above the child edge count simply repeat the last child layer, since all possible changes have already been allowed.

## 3. A subadditive count

Write B(f) for the **sum**, over the M budgets, of the numbers of connected components of F_c. An empty layer contributes zero and a full layer contributes one. We prove

    B(h) ≤ B(f) + B(g)

for both operations. Each leaf contributes exactly M. Hence a node on s edges stores at most sM components across all budgets. This is not a bound on the number of undominated supports in the earlier algorithm.

**Parallel proof.** List in order the point cells and intervening open intervals of a common refinement of both step functions on [0,∞), including the point 0 and the final ray. Write f_i for the value on cell i, beginning at 0. Counting runs of cells below each threshold gives

    B(f) = M − f_0 + Σ_{i>0} max(0, f_{i−1}−f_i).

Each run either starts at 0 or begins when the cost drops past the threshold. The formula counts isolated feasible points as well. The initial term for the capped sum is bounded by the sum of the initial terms. Each downward jump of the capped sum is at most the sum of the two downward jumps, as truncation is monotone and 1-Lipschitz. Summing proves the bound.

**Series proof.** Label each output component by its budget, even when the same interval occurs at multiple budgets. Take such a pair (c,C). Among all x,y whose triangle interval [|x−y|,x+y] meets C, choose a pair minimizing f(x)+g(y). The cost is at most c, is integer and is attained. The whole triangle interval belongs to C by connectedness. Suppose x ≥ y, interchanging the children if needed, and break ties consistently.

Charge this pair (c,C) to the first child, budget a=c−g(y), and the component I of F_a containing x. Two properties are decisive.

1. The whole interval I ⋆ {y} lies in C. It is connected, feasible at budget c and contains the original triangle interval. Consequently f(x)=min over I of f, since any improvement in I would contradict the choice of x,y. Moreover C contains **every t in I with t ≥ x**, since |t−y| ≤ t ≤ t+y for such t.
2. Suppose (c,C) and (c′,C′) charge the same child, budget and component I. Their witnesses are x,y and x′,y′ in the same child order. Then max(x,x′) belongs to both C and C′ by property 1. Suppose c ≤ c′. Since the layers are nested, C ⊆ C′. The first pair is therefore an available witness for C′. Minimality implies f(x′)+g(y′) ≤ f(x)+g(y). Both first-child costs equal the minimum on I. Hence g(y′) ≤ g(y), which gives c′ ≤ c because the two residual budgets agree. Thus c=c′, and overlapping components in one layer coincide.

This is an injection into the disjoint union of the child budget-component pairs. The proof includes y=0, ties, rays and full layers. No dependence on integer spacing of terminal distances occurs. ∎

## 4. Complexity and reconstruction

With M=m+1, use the same cap for all nodes. A naive implementation at a binary merge of subtrees of sizes s,t considers at most stM² pairs across all budgets, since the two child budgets uniquely determine the output budget. Discard sums ≥ M. Sorting and merging at a node adds at most an O(log(m+1)) factor. Summed across the expression, Σ st ≤ m(m−1)/2 since a pair of leaves is split at only its lowest common ancestor. This gives O(m⁴ log(m+1)) arithmetic operations, plus polynomial graph preprocessing. Storing the tables of all nodes uses O(m³) interval records. Products of counts here are for analysis only. Finite endpoints have magnitude bounded by the sum of lengths in the subtree, by the formulas in §2. During reconstruction, moving down one level increases the bit length by at most a constant plus the bit length of that sum. Thus all arithmetic has polynomial bit length.

Take any point in the first nonempty root layer, for example its finite left endpoint. At each node scan the same combinations to locate a pair generating that point. In parallel pass the point to both children. In series use the witnesses of §2. The leaf lengths define the required pseudometric restriction by the gluing argument, and flooring at one yields valid repaired lengths. This also proves that binary integer inputs admit an integer optimum.

**Consequence.** With Theorem B, the first treewidth bound allowing NP-hardness is 3 assuming P ≠ NP. The previous quasipolynomial bound and ETH assumption are unnecessary. The width-three path decomposition question needs a separate argument, since a separator of three vertices carries a triangle of distances.

## 5. Verification and scope

- [Solver](../code/interval_tw2.py) uses NetworkX and returns a support and repaired edge lengths. The input is a simple undirected graph with positive integer edge attribute `weight`. The code stops storing layers after the first full one, or when the two child tables have both saturated.
- [Regression checks](../code/check_interval_tw2.py) compare both variants to a CP-SAT separation oracle, check all repaired edge distances, compare the complete layers against the earlier DP on random expressions, and enumerate pairs of small abstract cost functions. Run `python3 check_interval_tw2.py` in `../code/` with NetworkX and OR-Tools. [Output](../code/history/log_interval_tw2.txt).
- [IntervalCharge](../lean/IntervalCharge.lean) checks the collision argument. [IntervalCount](../lean/IntervalCount.lean) proves both cardinality inequalities for tables indexed by budget and component left endpoint. For parallel composition the formal proof charges each left endpoint to one child using the least budget allowing continuation to its left. This is an alternative to the variation proof above. It also verifies the endpoint formula for bounded intervals. [Network](../lean/Network.lean) proves the sM bound by induction on an expression whose tables satisfy the specified semantics and leaf condition. [IntervalExistence](../lean/IntervalExistence.lean) proves closure under finite unions, intersections and series composition, including unbounded rays, and extracts the canonical component starts. [SPComplete](../lean/SPComplete.lean) derives the table hypotheses from the feasibility recurrences on a supplied decomposition. See [build instructions](../lean/README.md).

- [IntervalTables](../lean/IntervalTables.lean) checks the jump-counting argument for a finite sequence of cells and gives a second proof of the bounded-interval series formula.
- [Glue](../lean/Glue.lean) proves the pseudometric gluing lemma of §1: metrics agreeing on a nonempty overlap extend to one pseudometric on the union. [SPExact](../lean/SPExact.lean) proves the leaf, parallel and series recurrences of §1 exactly at budget level, for both variants, on networks given by vertex sets and edge lists (build `Glue.olean` first). [MRPseudo](../lean/MRPseudo.lean) proves the reduction of §1 from metric repair to the nearest pseudometric, including the floor at one, on connected graphs. The bag-based proof below bypasses decomposition into blocks.

- [MetricBridge](../lean/MetricBridge.lean) relates walk consistency to the gluing pseudometric for finite graphs, including disconnected graphs via a finite cutoff, and verifies the floor at one. [TableWork](../lean/TableWork.lean) proves the total record bound n²M and pair bound n(n−1)M²/2 over a binary expression with n leaves given the table hypotheses. [GraphDecision](../lean/GraphDecision.lean) checks the edge-list conversion and combines these results for a finite connected simple graph with weights at least one, a list containing every edge exactly once with the correct weight, and a valid series-parallel expression. For each variant and every c ≤ m, there is a row at c precisely when a positive walk-consistent repair can change at most c edges. Lean checks bounds of m(m+1) root rows, m²(m+1) total records and m(m−1)(m+1)²/2 attempted pairs. This existence proof uses classical choice. The later bag-based proof handles arbitrary components.

## 6. Direct formal construction from bags

The formal proof takes bags of size at most three in parent-before-child order. [BagOrder](../lean/BagOrder.lean) checks that they give an elimination order. Its inductive definition allows a bag to introduce multiple vertices, to repeat earlier vertices or to meet the earlier graph in no vertices. The input covers all graph vertices and edges. [WidthTwo](../lean/WidthTwo.lean) reverses elimination, attaching each new vertex to a pair in a completed network. A two-neighbour step uses the fill pair, a single neighbour uses any incident pair, and an isolated vertex can use any pair. The construction inserts a two-edge series path in parallel with that pair. It has 2|V|−3 leaves when |V| ≥ 2. [FreeLeaf](../lean/FreeLeaf.lean) interprets a completion pair absent from the original graph as the entire nonnegative ray at zero cost. This works across components without charging for any artificial link.

[IntervalProgram](../lean/IntervalProgram.lean) evaluates every budget by finite pair combinations, removing empty results and merging overlapping bands. [MergeIntervals](../lean/MergeIntervals.lean) proves a valid merge order exists, each step decreases cardinality, and every finished order preserves the union and has the exact canonical row count. [WidthProgram](../lean/WidthProgram.lean) proves that one plan works for both variants and every budget. Its theorem `evaluator` uses budget-layer nonemptiness and bounds the number of records in each subplan.

[IntervalWork](../lean/IntervalWork.lean) analyzes an alternative to sorting. With at most p candidates for a layer, scanning all ordered pairs costs at most p² comparisons per pass. At most p successful passes and one final scan give p³+p² comparisons. The proof aggregates this bound over a table-count derivation. [EndpointSize](../lean/EndpointSize.lean) proves integer and magnitude preservation for the local endpoint operations. These statements do not certify a complete machine implementation or the sharper sorting runtime in §4.

## 7. Executable proof and resource bounds

[RepairOutput.repair](../lean/RepairOutput.lean) takes a finite set of ordered vertex names, an edge set, positive integer weights and the mode. The algorithm uses a greedy low-degree elimination with fill, builds a binary expression in reverse order, and evaluates integer bands. It then backtracks to integer lengths. Its theorem `correct` gives the exact optimal cost among real repairs and checks the output edge by edge, including disconnected and degenerate inputs. The separate Python code above is not used by Lean.

[ExecutableBounds.solve](../lean/ExecutableBounds.lean) uses n = 2|V|−3 leaves for |V| ≥ 2, M = |E|+1 budgets and R = nM. Write p = MR² and C = M(p+p²). The counted forward and reconstruction work is bounded by n(M+C) + n²(M+C+Mp+1). It includes the calls to recompute child tables. For a maximum input weight B, [table endpoints](../lean/TableBounds.lean) have magnitude at most nB and output lengths at most 1+nB+n²B. The counted work includes candidate pairs and overlap tests. The next section extends this count to the surrounding scans.

[Reproduction instructions](../lean/README.md) include the 312 independent comparisons.

## 8. Operation model

[Metered.complete](../lean/Metered.lean) joins the optimal integral output to a single bound for all input sizes, with a separate branch for graphs on fewer than two vertices. The function `bill` is a mathematical account of work. It is separate from the solver that is run on examples. All quantities in `polynomial` depend only on the vertex and edge counts.

- [GreedyCost](../lean/GreedyCost.lean) runs the elimination and records charges on the actual branch selected. Finite sets may be stored as lists. The model charges full searches for membership, scans for the degree and endpoint choices, construction of fill pairs with quadratic duplicate removal in the pair-list length, and tree traversals. The proof checks that the result is the same plan as the uninstrumented compiler.
- [ListWork](../lean/ListWork.lean) counts indexing by a full scan up to the requested budget. In row c, split i costs i+2 for the first lookup and c−i+2 per left row entry for the second. Empty rows still incur a lookup. Reconstruction is charged for the complete range of potential splits, both recomputed child tables and the key checks needed to read the result on every original edge.
- Each produced interval pair, overlap test, visited row or list item, and fixed-size operation on labels or interval endpoints uses a constant number of abstract operations. The wrapper charges for the vertex set, an exhaustive budget search using list indexing and writing the outputs. The functions `charge`, `stage`, `phase` and `polynomial` make the resulting bounds explicit.

The theorem concerns these charges. Relating a scan or interval operation to elementary instructions in a concrete implementation still uses the standard hand analysis. A bit-operation implementation also pays for arithmetic at the bounded operand sizes. No calibration against wall-clock time or implementation of the Lean runtime is assumed.
