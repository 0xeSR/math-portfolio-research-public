# R188 square sandpile arcs: actual lattice-point count

Existing immutable dependencies SandpileArc.lean and SandpileArea.lean copied from Recovery_Portfolio_Dec28/R188_Arc_Count_Post161, not counted as new declarations. OWNER_SCOPE.tex reproduces the current cautious manuscript.

Fresh modules:
- SandpileFloor.lean (8 named theorems): exact positive integer primitive segment floor-sum identity from determinant-one companion, via nondivisibility and reflected Euclidean division. No general Pick theorem assumed.
- SandpileLattice.lean (34 named theorems): actual finite list of physical integer lattice points under each half-open vertical segment of the specified recursive arc, explicit membership equivalence by integer straight-line inequality, no duplicates, all x columns exactly present, exact length formula for any positive primitive path, and actual polygon count equals the prior f recurrence for every finite ternary digit list. All odd side lengths attain the exact recurrence and linear error bounds; every power of three attains the closed count formula. Recursive area balance now uses actual physical count, not merely an arithmetic placeholder.
- Literal side 79 and 81 arc-point counts 474 and 475 proven by kernel decide on the actual finite enumeration after explicit digit expansion, not native_decide.

Both fresh modules compile warning-as-error with Lean4.33 trust-zero and independent leanchecker PASS. Endpoint axioms only standard propext/Classical.choice/Quot.sound, literal finite checks only propext/Quot.sound. Total 42 fresh named declarations. FLOOR_REPLAY_RECEIPT.txt and LATTICE_REPLAY_RECEIPT.txt record hashes and exact axiom lists.

Scope: the geometric polygon lattice membership is expressed by exact integer straight-line inequalities and half-open vertical columns; no generic real polygon/Pick library used. For the recursive path positive and primitive steps and endpoint dimensions are proved by the immutable prior dependency. The result formalizes the actual lattice-count theorem and its closed formulas. It does NOT verify the entire square sandpile tiling/odometer images at side 79 or 81, nor all Apollonian contact-path, local height, interface and burning certificates for every placement. The full square-sandpile open problems and original broad claimed geometry remain unresolved. No priority claim or publication.

Replay: export LEAN_PATH=$PWD; for m in SandpileArc SandpileArea SandpileFloor SandpileLattice; do lean -t0 -o "$m.olean" "$m.lean" && leanchecker "$m" || exit 1; done
