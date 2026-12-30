# Uniform high-rate finite-depth p-monotonicity by exact Haar open-component expansion

Sai Suhas Rangineeni

## Scope and theorem

Ordinary monitored 1D nearest-neighbor alternating Haar brickwork, even ring L (parallel wires/multiedges allowed), t≥1 layers, local dimension d≥2, π input, independent Bernoulli(p) site projective masks at each output of each layer, all gate controls and Born outcomes retained. Define h_{L,t}(p)=L^{-1} E S(ρ_R) in bits for initial EPR purification, equivalently physical posterior entropy.

**Theorem.** For every finite L,t, h_{L,t}(p) is nonincreasing in p on the uniform interval [2/3,1]. The result uses full iid Haar (local input right invariance suffices), not fixed-mask monotonicity, and is independent of depth and dimension. Passing fixed-t thermodynamic limit gives same property for h_t in that interval. This interval is already in the known zero-density/high measurement phase of standard Haar, so no new stationary transition, positive-phase monotonicity, or passive-lifetime result. The component expansion also holds at every p∈[0,1].

## Exact outcome-independent component weights

Fix the mask pattern. A measured internal wire from a gate to the next gate has Kraus P_a=|a><a|. In the circuit tensor network, split this rank-one operator into source bra <a| and sink ket |a>. On each gate right multiply by the product of single-site basis shifts on its measured incoming legs, mapping |0> to the corresponding earlier |a>; leave unmeasured incoming legs unchanged. For Haar U on each pair, U'=U (⊗ shifts) has exactly the original Haar measure for each fixed choice of earlier outcomes. Equivalently this gate relabel is triangular in chronological history, preserving independently drawn gate measures conditionally on all earlier outcomes. Replacing each incoming measured ket by |0> and U by U' gives exactly the same unnormalized branch vector for every original gate/outcome record. For fixed full outcome sequence the change of integration variables on each gate is deterministic right multiplication and has unit Haar Jacobian. Thus summing outcomes and integrating all controls with actual Born weights is unchanged. This is not forgetting measurement records or assuming outcomes independent before relabel; it is a measure-preserving relabel of the exact fine-record law.

After this transformation a measured wire carries no shared quantum bond: its source outcome label appears in the source bra and nowhere downstream, because the sink pure state is fixed and the new gate labels are the integration variables. Build a multigraph whose vertices are all pair gates, with an internal edge for each physical wire between consecutive layers (parallel edges possible L=2). Internal edge open iff corresponding measurement absent. Connected components are on these open internal gate edges. Bottom input wires attach separate EPR reference halves and are always present. Top unmeasured outputs are terminal dangling quantum legs; top measured wires terminate in source bras. Incoming and outgoing measured half-wires may belong to the same gate component via other paths; they nevertheless are decoupled as described above.

For any fixed relabeled fine record, the pure unnormalized global tensor network is exactly a tensor product over gate components, including their own bottom references and top open outputs. Norm squared factors; nonzero normalized reference density has tensor-product factors and entropy additive. Moreover the gate labels and source outcome variables of distinct components are disjoint. Each component by itself is a valid causal quantum subcircuit: insert independent local EPRs on its first-layer physical inputs, fixed |0> kets on all measured incoming half-wires at their times, apply its gates, projectively measure each measured outgoing half-wire and keep its local recorded outcome, propagate open edges, and retain unmeasured final outputs. Fixed incoming measured kets are independent of previous source labels by the relabel. This component subcircuit is trace preserving when outcomes are summed, so its total subnormalized squared norm integrated over own outcome labels and Haar gates is 1. The complete Born ensemble therefore factors into independent component laws in the relabeled variables for this fixed mask, even if the graph of components connected by original measured edges contained temporal interleaving. For each component exact pattern C define w(C)≥0 as its average reference entropy in this isolated causal subcircuit. It depends on its gate vertices, internal open edges and which incident edges are measured/open terminal, not on any external mask or p.

If a component has no bottom gate, its reference space trivial, so w(C)=0. If a component has no open terminal output, its pure branch lives only on its reference (all physical outputs terminated by bras), so w(C)=0. Thus every positive-weight component contains at least one first-layer gate and at least one unmeasured last-layer output.

## Exact nonnegative cluster polynomial

Enumerate all potential nonempty connected gate components C with a fixed vertex set, exact statuses of internal random edges incident to that set, and statuses of all top outputs for its top-layer vertices. Internal crossing edges to outside must be closed; internal edges within may be open/closed as prescribed, and open interior edges connect the vertex set. Each random edge included in this pattern is counted once, including closed edges joining two vertices inside C. No status outside the incident edge set is constrained. Write e=e_int+e_top, number of open internal edges and open terminal outputs; f number of distinct closed random edges incident (including closed top outputs). Let q=1−p. The exact probability this component pattern occurs in iid masks is q^e(1−q)^f, since all fixed edge masks independent, regardless external component shapes. Each actual gate component appears exactly once in this enumeration, so linearity plus weight factorization yields

 h_{L,t}(p) = L^{-1} sum_C w(C) q^{e(C)}(1−q)^{f(C)}.

This is a finite nonnegative cluster expansion, not an approximation. Components with zero weight may be omitted.

## Termwise uniform monotonicity

For any positive-weight component, let v be number of gate vertices and b≥1 number of first-layer vertices. Let e_int be open internal edges, e_top≥1 open top outputs. Connectivity of the open gate graph implies e_int≥v−1. Count incidences of all random edges at these gate vertices:
- each gate has four physical input/output ports;
- the 2b first-layer incoming ports have no independent mask before the first gate and are not random edges;
- each open internal edge uses two ports; each open top output uses one; every distinct closed random edge uses at least one, and closed internal edges within the component use two.
Therefore f≤4v−2b−2e_int−e_top≤4(e_int+1)−2−2e_int−e_top=2e_int+2−e_top=2e+2−3e_top≤2e−1. Also e≥1.

For q∈(0,1/3], the term derivative
 d/dq [q^e(1−q)^f] = q^e(1−q)^f (e/q−f/(1−q))
is strictly positive for positive-weight patterns since f≤2e−1 and q≤1/3<e/(3e−1)≤or equal e/(e+f) (indeed e/(e+f)≥e/(3e−1)>1/3). By continuity at q=0, the full finite sum is nondecreasing in q on [0,1/3], equivalently h_{L,t} nonincreasing in p on [2/3,1]. This includes t=1 and L=2 multigraphs; no geometric no-wrap restriction. If there is at least one positive-weight pattern, derivative strictly positive q>0. For d≥2 the entirely unmeasured mask contains at least one such positive-weight component pattern (unitary circuit from π gives total entropy L logd, and may contain several components at t=1); the pattern occurs for q>0, so strict decrease in p on [2/3,1) follows.

This proves actual homogeneous iid-p monotonicity of the finite-volume expected entropy in a depth-uniform high-rate interval. Existing h∞ high-phase theorem is stronger as a stationary zero-density statement; this result does not address p<2/3, in particular the finite-d positive phase or global monotonicity. Known fixed-state/inhomogeneous-interface insertion nonmonotonicity is compatible because proof uses the complete π-start homogeneous mask component averages.

Priority caveat: rank-one measured-bond cutting and Haar basis relabels are familiar; no claim of historical priority for this cluster expansion/monotonicity before literature check. Disclosure: developed with AI assistance. No full Lean formalization; independent mathematical audits passed.
