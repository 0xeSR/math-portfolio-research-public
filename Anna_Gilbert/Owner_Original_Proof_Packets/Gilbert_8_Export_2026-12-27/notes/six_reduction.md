# Q1 · A direct reduction with weights 1 and 6

[Overview](../README.md) · [Q1](../questions/Q1.md) · [Coverage](../VERIFICATION.md)

[Port assignment](../lean/SixLayout.lean) · [Euler certificate](../lean/PlaneEuler.lean) · [Graph](../lean/SixGraph.lean) · [Combined proof](../lean/SixReduction.lean)

Let H be a finite simple graph of maximum degree at most three. For each integer k ≥ 0 the target admits a repair changing at most |E(H)|+k edges exactly when H has a vertex cover of size at most k. The same target works for unrestricted and increase-only repair. It uses at most 13|V(H)| vertices, including unused isolated connector vertices. Lean proves this claim, including the existence of the port assignment, for every H in the stated class.

## Graph

At each vertex v draw a seven-vertex chain 0–1–2–3–4–5–6 of unit edges, with a heavy edge 06. Assign distinct ports to the darts leaving v, chosen from 1→3, 3→6, 6→1. Insert just the assigned ports as unit edges. At degree three this is the L=5 gadget in the [metric repair note](metric_repair_note.md), with the vertices renumbered along the chain.

Orient each host edge by increasing vertex name. If its two ports are A→B and A′→B′ in that order, join B to A′ by a fresh three-edge unit path and join A to B′ by a heavy edge. All heavy edges have weight 6.

## Lower bound

[SixTags](../lean/SixTags.lean) charges each modification to exactly one port, local gadget or host edge. Write P for the ports charged. An uncharged gadget would retain its entire chain and heavy edge. Since the chain length equals the heavy weight, all shortcuts along the chain must be at least their chain length. Every uncharged port contradicts this. Thus every vertex with an uncharged port requires a local charge.

If both ports of a host edge are uncharged, its strip must receive a charge. Otherwise the heavy edge has a five-edge alternative of unit edges. [SixLower](../lean/SixLower.lean) proves both implications for arbitrary positive real repairs. [Bivalued.cover_of_ports](../lean/Bivalued.lean) converts these charges to a vertex cover.

## Upper bound

A vertex cover of size k allows paying for exactly one port per host edge with at most k vertices having an unpaid port. Pay for the central edge 01 at each such vertex. To show this support suffices, assign values between 0 and 6 separately for each heavy edge. The endpoints of that edge receive 0 and 6, and the values differ by at most 1 on every surviving unit edge.

- For a local heavy edge use the chain indices when every port is paid. If 01 is paid, give vertex 0 value zero and all other vertices in its gadget value 6. All other gadgets have value 3.
- For a strip heavy edge give A value 0, B value 2 if its port is paid and 1 otherwise, and the other vertices of that gadget value 1. Give B′ value 6, A′ value 4 if its port is paid and 5 otherwise, and the other vertices of that gadget value 5. The remaining gadgets have value 3. The two ends of the three-edge path differ by at most 3 because at least one port is paid. Every other strip has an endpoint in a neutral gadget, by simplicity of H.
- Interpolate along each three-edge path, rounding the two internal values down. The adjacent differences remain at most 1.

Every surviving light walk between the chosen endpoints has length at least 6. [SixLocal](../lean/SixLocal.lean), [SixSide](../lean/SixSide.lean), [SixStrip](../lean/SixStrip.lean) and [SixPotential](../lean/SixPotential.lean) verify these statements. [LightPaths](../lean/LightPaths.lean) then gives actual repairs.

## Planarity and complexity

The geometric drawing argument is as follows. Draw the three port positions as the sides of the outer triangle on 1, 3, 6. Draw paths 1–2–3, 3–4–5–6 and 6–0–1 just inside their respective sides. Delete unassigned port edges. In a planar drawing of H, match the assigned positions to the incident strips. At degree at most three the ordering can be matched by a rotation or reflection. Choose port assignments in cyclic order with consistent orientation around the vertex discs, so the two connector curves in each strip run without crossing. The logical reduction holds for **every** injective port assignment, permitting this choice. Unused isolated vertices can be drawn off the strips.

A prescribed plane embedding gives these local orders directly. One constant-sized gadget per vertex and a constant number of edges per strip suffice. The algebraic proof below supplies a separate way to verify the target using the source embedding data.

## A formal cycle-space certificate

[PlaneMatrix.transfer](../lean/PlaneMatrix.lean) verifies an algebraic planarity certificate together with the target matrix, its entries, the two weights, the scan bound and the two repair equivalences. The remaining topological interpretation uses [Mac Lane’s planarity criterion](https://www.math.uni-hamburg.de/home/diestel/papers/others/MLBS.pdf#page=1). For a finite graph, having a binary cycle-space basis with each edge used in at most two basis elements characterizes planarity.

**Source data.** The [Frame](../lean/PlaneParity.lean) assumption is on H. Each vertex has three cyclically ordered positions. Opposite darts have paired positions. Unoccupied positions are fixed. At a face turn the label of the paired position is the label of the preceding position. For dart labels in the field with two elements, opposite labels must agree and empty positions must have label zero. The source hypothesis says that vanishing sums around all labelled faces characterize gradients on H. In a plane drawing these are the usual facial cycle equations. For example, summing the faces inside a simple cycle cancels the interior edges in pairs. Thus vanishing facial sums imply zero sum around every cycle. Path sums from one root per component give vertex potentials. The reverse direction follows by cancellation around each boundary. This geometric argument for supplying a frame from an embedding remains outside Lean.

**Deriving the parity condition.** [PlaneEuler.exactness](../lean/PlaneEuler.lean) derives the face check for compatible subcubic rotation data with vertex and dual connectivity, edge representatives, two chosen roots and the Euler identity |V| + |F| = |E| + 2. A paired edge toggles the parities of its incident faces over the two-element field. Dual paths from the root thereby realize any prescribed checks away from that root. Gradients have zero checks. Encoding the gradient and this parity assignment by edge bits and two root bits is injective by the two connectivity hypotheses. Euler’s identity gives equal domain and target cardinality, hence surjectivity. Apply this at zero face parity. [PlaneEuler.reduction](../lean/PlaneEuler.lean) combines the result with the target certificate. The earlier Frame theorem above explains where this derived property is used.

**Target equations.** [PlaneChecks](../lean/PlaneChecks.lean) introduces the following equations on binary edge labels.

1. For each gadget require zero sum around the seven-edge rim.
2. For each occupied position require the port to agree with its rim arc.
3. For each strip require the two connector sums and the two ports to sum to zero.
4. For each source face add up the corresponding connector strands, taking the exposed rim arc at empty positions.

The first two checks give vertex potentials inside each gadget. Add the two endpoint potentials to each strand sum. The corrected sum is zero on unused positions, agrees on opposite darts by the strip equation, and has unchanged face sums because the potential terms cancel around each face. The frame therefore gives correcting potentials on the source vertices. Add these constants to the local gadget potentials and fill in the intermediate vertices on each path. [PlaneKernel.kernel](../lean/PlaneKernel.lean) proves the common kernel of the target equations is exactly the gradients, including the converse.

**Sparsity.** A rim edge belongs to its central check and one ear or exposed arc. A port belongs to an ear and a strip. A connector belongs to a strip and one lifted face. [PlaneColumns](../lean/PlaneColumns.lean) and [PlaneSparse](../lean/PlaneSparse.lean) check the at-most-two property even when a face label repeats. [PlaneBasis](../lean/PlaneBasis.lean) defines the cycle space as the annihilator of the gradients on all unordered pair labels, proves the nonedge coefficients vanish and extracts an independent spanning subfamily. Passing to a subfamily preserves sparsity.

**Cost model.** At n source vertices the target has at most 13n vertices. The matrix construction charges at most n² + (13n)²(7n + 15n + 1) scans. This is a combinatorial work count for generation from supplied data. It does not certify the cost of computing a plane embedding, translating the data to machine words, or implementing every primitive operation. The external source hardness is also separate.
