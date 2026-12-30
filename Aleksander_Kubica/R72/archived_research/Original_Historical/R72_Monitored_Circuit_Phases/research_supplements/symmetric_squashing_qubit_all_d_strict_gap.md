**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Independently mathematically audited PASS for qubits and every finite physical d≥2. Exact finite integer Gram calculation replay PASS (standalone script attached in folder). This extends the strict fixed-depth symmetric squashing versus E_F hybrid upper comparison; no claim of exact capacity, late-depth strictness, complete Lean formalization or passive exponential lifetime.

# Strict qubit and all-dimensional symmetric squashing comparison

Companion to `symmetric_squashing_hybrid_converse.md`, sections 1–4.

## 5. Qubit strengthening of strict symmetric/E_F fixed-depth comparison (exact integer certificate)

The same strict comparison holds for physical d=2, not only d=8, by realizing the logical d=8 state on qubits. Let R and logical B be three qubits each, A1,A2 each three physical tag qubits, and use same |Ψ> as §3 with d=8. Encode the three logical B qubits in three independent quadruple-concatenated base [[5,1,3]] codes (625 physical qubits each; 1875 total), distance≥81. Any ≤80 B physical qubits erased is correctable exactly on all three logical qubits. There are six physical tag qubits A=A1∪A2. Ordinary small erasures may now split within each A_i, so need stronger exact MI bound.

Claim: for any disjoint subsets S,T of these six tag qubits, I(R:S)+I(R:T)<5 bits. Enlarge T to A\S using data processing. Since |Ψ>_{R B A} is pure and swaps R and B up to sign, S(RS)=S(R(A\S)). Therefore
I(R:S)+I(R:A\S)=6+S(S)+S(A\S)−2S(RS)≤12−2S(RS).
If S empty/full, the exact sum I(R:A)=6−log₂(16/7)<5 already. For every nonempty proper S we show S(RS)>3.5, hence claimed strict gap.

If S lies wholly inside A1 or A2 (or its complement does), the isotropic marginal ρ_RA_i of §3 is (3/7)Φ_8+(4/7)π_8⊗π_8. Trace out the unselected tag bits: product Bell factorization gives spectra of ρ_RS:
- |S|=1: eigen 16/112 multiplicity4, 4/112 mult12. Entropy log₂7+6/7>8/3+6/7>3.5 (7³>2⁸).
- |S|=2: eigen 26/112 mult2, 2/112 mult30. Entropy log₂56−(13/28)log₂13 >5.5−(13/28)*4>3.5 (56²>2¹¹, 13<16).
- |S|=3: eigen 49/112 once, 1/112 mult63. Entropy exceeds 4 by §3.
Complement has same RS entropy by R/B symmetry. This covers all masks S wholly one side or with complement one side.

For every remaining S, exact integer Gram purity bound Trρ_RS²≤1024/112² implies S(RS)≥−log₂ Trρ_RS²>3.5, as 1024²·128=134217728<112⁴=157351936. Here is self-contained finite integer enumeration of that bound, no floating computation or entropy eigenvalues. Computational amplitude ψ has 112 nonzero coefficients ±1/sqrt112: for i≠j in 0..7, bit order R,B,A1,A2, coefficients + on (i,j,i,j) and − on (i,j,j,i). Group by traced bits and sum outer products of integer columns to form unnormalized reduced Gram. Enumerates all 36 remaining masks exactly.

```python
from collections import defaultdict, Counter
amp=[]
for i in range(8):
    for j in range(8):
        if i==j: continue
        amp.append(((i<<9)|(j<<6)|(i<<3)|j, 1))
        amp.append(((i<<9)|(j<<6)|(j<<3)|i, -1))
def take(x,positions):
    y=0
    for p in positions: y=(y<<1)|((x>>(11-p))&1)
    return y
def purity(mask):
    keep=[0,1,2]+[6+k for k in range(6) if mask>>k&1]
    drop=[k for k in range(12) if k not in keep]
    col=defaultdict(list)
    for x,v in amp: col[take(x,drop)].append((take(x,keep),v))
    gram=defaultdict(int)
    for rows in col.values():
        for a,v in rows:
            for b,w in rows: gram[a,b]+=v*w
    assert sum(v for (a,b),v in gram.items() if a==b)==112
    return sum(v*v for v in gram.values())
one=lambda x: (x&7)==0 or (x&56)==0
hist=Counter(purity(m) for m in range(1,63)
             if not one(m) and not one(63^m))
assert hist=={848:6,896:12,928:12,1024:6}
assert max(hist)**2*128 < 112**4
print("EXACT PASS",dict(hist))
```
Fresh replay PASS on December 24: histogram exactly {848:6,896:12,928:12,1024:6}. This is an exact integer certificate, not Lean formalization. The entropy lower via purity follows Jensen/Shannon–Rényi monotonicity.

Now if ordinary pair total physical erased count k≤80, each erased B subset is correctable/constant even with R,A extension, so each I(R:erased) equals I(R:included tag subset). Disjoint tag subsets satisfy strict half-sum <2.5. Any old special erasure counted total k≤80 retains enough B to recover three logical qubits, discard remaining tag physical systems and obtain antisymmetric ρ_RB; E_F≥1, old payoff≤2. Thus H_X^F(k)≤2.5 for k≤80; for k≥81 ≤Sσ=3. New special erase all six tag bits, total cost k=12; payoff≥3−log₂(5/4). At u0=1/128 bits per counted site,
max_k(H_X^sq(k)−u0 k)≥3−log₂(5/4)−12/128 > 247/96 > 2.5
(using log₂(5/4)<1/3),
whereas old dual maximum≤2.5 for k≤80, and ≤3−81/128<2.5 otherwise. Hence strict gap >7/96 at witness.

Reachability: length 1884 even renewal segment, two persistent outer monitored endpoints, 1875 B code qubits, six tag qubits, one pure interior buffer. First-layer specified mask leaves three interior logical carrier qubits unmonitored, all others monitored zero (π invariant; effective input π_8, reference up to local isometry). Subsequent masks only outer endpoints monitored, all internal candidate pairs noncuts. Target finite gate sequence implements isometry preparing |Ψ> from three logical carriers plus pure ancillas (exists since R π_8), then three independent quadruple-concatenated encoders, with nearest-neighbor SWAP routing and alternating matching idle padding. Arbitrary finite isometry approximable by two-qubit gates to any fixed precision inside segment; target boundary identity, zero reset outcomes. Fixed sufficiently large depth t, any p∈(0,1), corresponding positive mask probability and positive Haar/Born neighborhood probability. Same continuity argument and explicit finite squashing channel as §4 transfers local dual gap to positive-prob event. Global measurable maximizing k* for H^sq−u0 k gives b=Ek*/Es∈(0,1): on witness near state positive local max and k*<s=1884 because payoff≈3 and penalty s/128>14. Strict expected dual gap proves H_t^sq(b)>H_t^F(b), thus symmetric upper strictly stronger for actual physical qubit Haar at some fixed-depth δ=b/2 and an interior interval by continuity. No quantitative size claimed (very rare witness), no late-depth inf strictness or exact capacity equality. Independent mathematical audit passed.


## 6. All physical dimensions d≥2 by qubit-level embedding

Section 5 witness can be realized with physical local dimension d≥2, preserving the same strict local dual gap (measured in bits). Choose three interior logical carriers, initially unmonitored at first layer so physical π_d on each, with distinct nearby pure ancillary carriers among sites later used for code preparation. For each pair prepare computational subspace filter by a two-qudit target unitary extending the isometric rule on ancilla |0>:
|j,0> → |j,0> for j=0,1; |j,0> → |j,1> for j≥2.
Images are orthonormal, so exact extension to unitary exists. Record rank-one monitor of ancilla outcome zero. Conditional branch projects logical carrier onto span{|0>,|1>}, probability 2/d under π_d, normalized π_2, ancilla reset pure |0>. Apply to three carriers, total ideal filter probability (2/d)^3>0. Route with internal adjacent gates and matching idles; all other sites initially pure, and subsequently internal monitors absent except these three specified filter outcomes. Since sufficiently many later interior layers are entirely unmonitored internally, all internal candidate persistent bonds remain noncuts. Outer endpoints monitored throughout as before.

Then embed every target qubit gate of §5 into a d-level unitary that acts identically on the tensor-product qubit subspaces (arbitrary unitary completion outside), and prepare the same antisymmetric tag/code state, supported on two levels of every interior physical site. The three logical filter ancillas may be reused among later pure code-preparation carriers; segment length 1884 suffices, or pad with an even number of pure buffer sites. Exact target finite transcript positive, open Haar neighborhoods positive normalized-state closeness by continuity. Reference effective rank 8 at ideal; near states have finite larger dimension but continuity of entropy/E_F and explicit fixed finite squashing map still give strict local dual gap.

Erasure cost counts physical d-sites, each witness site exactly a qubit subspace. Thus all mutual information/decomposition/erasure-correctability bounds of §5 are unchanged at target. Global dual argument gives some δ∈(0,1/2) where symmetric-squashing upper is strictly stronger than E_F hybrid for every finite d≥2, every fixed p∈(0,1), and sufficiently large finite t (depending on d and target synthesis). This is still fixed-depth strict comparison only, with potentially extremely small gap. No strict late-depth inf comparison, matching lower, or passive lifetime assertion. Independent mathematical audit passed together with the qubit case.

Audit PASS (§§5–6): exact integer histogram and bit ordering replayed; entropy spectra, R/B symmetry, correctability distance and strict dual bound, reachability and all-d filter verified. For the d>2 continuity statement, take the witness's finite symmetric squashing isometry on the qubit tag subspace, pad both J copies to sufficiently large identical dimension, and extend on the orthogonal d-level tag complement to orthonormal vectors in the unused symmetric subspace. This gives a fixed full-input symmetric isometry, agreeing with the witness on its qubit subspace, so finite-dimensional conditional entropy continuity is valid for all nearby d-level states. External review and formalization still pending.

## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical review does not constitute external peer review or complete machine formalization.

