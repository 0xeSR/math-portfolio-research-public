# Remove the per-row active density hypothesis from idle-site complete cutoff

December 28. This is a strengthening of /agent_notes/R72_IDLE_SITE_DENSE_MATCHING_ENTROPY_CUTOFF_DEC28.md. Keep all its assumptions except remove every-row ≥α n active sites. Only connected graph and deterministic constant edge coverage b remain. Individual layers may contain arbitrarily few active pairs, even zero, and all idle sites still receive noise every layer. Same theorem a=Θ(ln n), n p a ln a→0, exact entropy threshold for all three complete half diamond distances. This note modifies only two arguments: endpoint-good row counting and distinguished-fault row averaging. All other grouping, heterogeneous covariance, baseline, resolvent and lower proofs unchanged.

## 1. Total active locations still linear in site-depth

Because every graph edge appears in every b layers and graph connected, each site appears in an active pair at least once per b layers (for n≥2). Thus active-location count Mloc between n floor(t/b) and nt, independent per-row density. Grouped idle noise powers still ≤b. In any comparison block of m0≫b rows, eligible common-base pair slots (apart from possible first b rows) have total Θ_b(n m0). No per-row lower bound needed.

## 2. Endpoint averaging and row multiplicity counted jointly

Take an arbitrary fixed time profile with j≥1 occupied events in a row containing n_row active sites; necessarily j≤n_row, and j≤m=O(n/a)=o(n). All conditional weighted assignment arguments in section 3 of dense-matching note hold with n_row (no division by n required there): max unordered j-site set probability ≤C^j/binom(n_row,j). An endpoint-good row's unprojected averaged endpoint norm is therefore ≤C^j/sqrt(binom(n_row,j)) by orthogonal supports. Projection telescoping errors exp(O(j))/sqrt(q) are exponentially small and can be absorbed in this bound because binom(n_row,j)≤binom(n,j) and log binom(n,j)=O(m ln(en/m))=o(n). Hence projected endpoint norms ≤C'^j/sqrt(binom(n_row,j)), not necessarily O(1/√n) by themselves. Singleton scalar ≤C'^j/q remains exactly as before, independent of n_row.

Crucial: do NOT discard the actual number of site assignments before applying endpoint norm. Under the uniform-reference event-set distribution, a row of j events has location multiplicity binom(n_row,j), with at most C^j type assignment choices. Multiply this count by the averaged endpoint factor for that row. At a pure endpoint of a nonsingleton endpoint-good spectral cluster this gives

    binom(n_row,j) * [C'^j/sqrt(binom(n_row,j))]
       = C'^j sqrt(binom(n_row,j))
       ≤ C'^j n^(j/2)
       ≤ C'^j n^(j−1/2),

since j≥1. At every other row use its total site count ≤n^j, and singleton scalar penalty separately. Each nonsingleton spectral cluster has two DISTINCT endpoint time rows; across clusters the endpoint rows are distinct as well because Q/E splitting is by whole time nodes. Thus multiplying across all rows supplies total profile-site factor C^m n^m n^(−c_g) (and q^(−c1) from singleton rows), exactly the n^-1 per good nonsingleton cluster used in all previous timing/ghost compensation. Type assignments and heterogeneous profile domination cost C^m as before. The global denominator binom(Mloc,m)≥Mloc^m/(2m!) with Mloc=Θ_b(nt); replacing n^m/Mloc^m by (C_b/t)^m only changes C^m constants. Therefore timing profile counts, deficit and exact entropy leading term are IDENTICAL to the dense proof without needing n_row=Ω(n).

This repairs the only Choi-side use of per-row density. Note that a row with all active sites occupied (j=n_row) is allowed: endpoint orthogonality bound may be trivial, but then site-assignment count is one, already paying the needed factor relative to n^j. Empty rows never appear as event nodes; their ideal heatbath is identity and the edge-coverage gap over windows is unchanged. Crowded-event pair enumeration still uses the upper bound n per row, so its exponential tail is unchanged.

## 3. Distinguished-fault row weights without lower density

Within each comparison block, give each eligible active pair-time slot the same fictitious distinguished location probability. The resulting row weight is ω_j=#eligible pairs in row divided by total eligible pair slots; it satisfies ω_j≤C_b/m0 using total lower bound from section 1 and at most n/2 per row. Some weights may be zero. For each row of positive weight choose a pair and nonidentity pair-Weyl mark independently, conditional on uniform location/mark within that row; for zero-weight rows choose any deterministic one-site nonidentity Weyl mark (embedded in full system). Such rows' fictitious marks affect only an upper bound, not physical fault realization. For any fixed selection the corresponding conjugated witness sample X_j is PSD cap Rcap; exact-design moment gap and traceless-unitary mark property apply uniformly, including the fictitious idle-row mark. Then in Loewner order

    Σ_j ω_j X_j ≤ (C_b/m0) Σ_j X_j.

The right is the same uniform time-row average as the prior distinguished-fault Chernoff proof, now with arbitrary deterministic marks potentially on idle sites. That proof requires only fresh ideal gate stretch with constant edge coverage and a traceless mark; not that the sampling row itself applies a gate at its mark support. Choose smaller spectral threshold and larger fixed block m0/n according to C_b. Average over fixed row selections. Excluded common-fault slots and zero-base-fault count remain scalar cap costs O(p+e^(-Ω(np m0))), and background residual/fixed common pair Weyls still absorb into active exact design gates. Consequently the same comparison high trace inequality Y≤Rcap I/4+H, E τ H/Rcap≤e^(−g0 u) holds. Comparison-only clipping, nonlinear resolvent actual witness upper, and complete-reference link unchanged.

## 4. Result

All substantive parts of dense idle-site proof now have no per-row active-density assumption. For fixed d,b, arbitrary deterministic connected graph and arbitrary partial matching schedule covering every edge in every b layers, all sites noisy every layer, independent pair exact 2-design gates, arbitrary homogeneous local CPTP noise with a=Θ(ln n), np a ln a→0, exact min/restart/τ complete entropy cutoff t*=2 ln d/S(J_N), in probability away from critical point. Centered+noncentered Choi upper alone under np a→0 as before. Fixed β>1 and near boundary joint subpolynomial f≫ln n lnln n included. No vanishing edge-coverage assumption, no fixed or stronger-noise claim, no historical priority. Pending independent root audit. AI-assisted research.

