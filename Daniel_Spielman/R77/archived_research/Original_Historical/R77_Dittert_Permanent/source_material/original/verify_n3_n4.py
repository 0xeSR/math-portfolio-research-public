#!/usr/bin/env python3
"""
100% standalone, zero-dependency, exact rational (Q) verifier for Dittert's Conjecture
in dimensions n = 3 and n = 4.

Uses ONLY Python 3 standard library (json, math, fractions, itertools, collections).
Zero floating-point arithmetic is used in any proof check.

Proves:
  - For n = 3 and every A in R_{>=0}^{3x3} with s = sum A:
      s * ((16/9)*(s/3)^3 - prod r_i - prod c_j + per(A)) >= (1/100) * s^2 * ||A - (s/9) J_3||_F^2.
  - For n = 4 and every A in R_{>=0}^{4x4} with s = sum A:
      (61/32)*(s/4)^4 - prod r_i - prod c_j + per(A) >= (1/128) * (s/4)^2 * ||A - (s/16) J_4||_F^2.

In particular, on K_n = {A >= 0 : s = n}, Phi(A) <= 2 - n!/n^n with equality iff A = (1/n) J_n.
"""
import json, math, time
from fractions import Fraction
from itertools import permutations
from collections import Counter, defaultdict

def verify_cert(cert_path: str):
    t0 = time.time()
    with open(cert_path) as f:
        cert = json.load(f)
    n = cert["n"]
    eps = Fraction(cert["eps_num"], cert["eps_den"])
    N = n * n
    entries = [(i, j) for i in range(n) for j in range(n)]
    syms = []
    for pr in permutations(range(n)):
        for pc in permutations(range(n)):
            syms.append([pr[i]*n + pc[j] for i, j in entries])
            syms.append([pc[j]*n + pr[i] for i, j in entries])

    deg2 = [(a, b) for a in range(N) for b in range(a, N)]
    deg2_idx = {m: i for i, m in enumerate(deg2)}
    N2 = len(deg2)

    # Reconstruct generators & orbits (exact deterministic order matching generator)
    gens = []
    for s in range(n - 1):
        pr = list(range(n)); pr[s], pr[s+1] = pr[s+1], pr[s]
        gens.append([pr[i]*n + j for i, j in entries])
        gens.append([i*n + pr[j] for i, j in entries])
    gens.append([j*n + i for i, j in entries])
    gen_deg2 = [[deg2_idx[tuple(sorted((g[a], g[b])))] for a, b in deg2] for g in gens]

    # Block 0 orbits
    visited = set()
    pair_orbs = []
    for i in range(N2):
        for j in range(i, N2):
            if (i, j) in visited: continue
            orb = []
            q = [(i, j)]
            visited.add((i, j))
            while q:
                u, v = q.pop()
                orb.append((u, v))
                for gd in gen_deg2:
                    u2, v2 = gd[u], gd[v]
                    if u2 > v2: u2, v2 = v2, u2
                    if (u2, v2) not in visited:
                        visited.add((u2, v2))
                        q.append((u2, v2))
            pair_orbs.append(sorted(orb))

    # Blocks 1, 2, 3 orbits
    reps = [(0, 0), (0, 1), (0, n + 1)]
    q_orbs_list = []
    uv_orbs_list = []
    for (u, v) in reps:
        stab = [p for p in syms if sorted((p[u], p[v])) == [u, v]]
        # Distinct unordered pairs in the orbit of {u, v}, with one symmetry mapping (u,v) -> pair
        uv_map = {}
        for p in syms:
            pair = tuple(sorted((p[u], p[v])))
            if pair not in uv_map:
                uv_map[pair] = p
        uv_orbs_list.append(uv_map)
        vis = set()
        q_orbs = []
        for i in range(N):
            for j in range(i, N):
                if (i, j) in vis: continue
                orb = set()
                for p in stab:
                    i1, j1 = p[i], p[j]
                    if i1 > j1: i1, j1 = j1, i1
                    orb.add((i1, j1))
                vis.update(orb)
                q_orbs.append(sorted(orb))
        q_orbs_list.append(q_orbs)

    all_orbs = [pair_orbs] + q_orbs_list
    assert len(cert["blocks"]) == 4

    # Step 1: Build each block matrix M over exact Q, verify M = M^T, M @ 1 = 0,
    #         and verify M[:-1, :-1] = L L^T + E with E strictly diagonally dominant over exact Z!
    block_mats = []
    for b_idx, blk in enumerate(cert["blocks"]):
        sz = blk["size"]
        orbs = all_orbs[b_idx]
        g_vals = [Fraction(num, den) for num, den in zip(blk["g_num"], blk["g_den"])]
        assert len(g_vals) == len(orbs)

        M = [[Fraction(0)] * sz for _ in range(sz)]
        for idx, orb in enumerate(orbs):
            val = g_vals[idx]
            for i, j in orb:
                M[i][j] = val
                M[j][i] = val

        # Verify exact symmetry and exact zero row sums (M @ 1 = 0)
        for i in range(sz):
            assert sum(M[i]) == 0, f"Block {blk['name']} row {i} sum != 0"
            for j in range(i + 1, sz):
                assert M[i][j] == M[j][i]

        # Exact integer-scaled Gershgorin diagonal dominance check on E = M[:-1, :-1] - L L^T
        m = sz - 1
        L_scale = blk["L_scale"]
        L_int = blk["L_int"]
        assert len(L_int) == m
        # Common denominator of M entries:
        D_M = 1
        for v in g_vals:
            D_M = math.lcm(D_M, v.denominator)
        # Scale equation by S = D_M * L_scale^2 so everything is exact Python int!
        S_L2 = L_scale * L_scale
        min_dd_rat = None
        for i in range(m):
            # Compute row i of E * (D_M * L_scale^2)
            row_E = []
            Li = L_int[i]
            for j in range(m):
                # (L L^T)_{ij} * L_scale^2 = sum_{k=0}^{min(i,j)} L_int[i][k] * L_int[j][k]
                kmax = i if i < j else j
                Lj = L_int[j]
                dot = 0
                for k in range(kmax + 1):
                    dot += Li[k] * Lj[k]
                m_scaled = (M[i][j].numerator * (D_M // M[i][j].denominator)) * S_L2
                row_E.append(m_scaled - dot * D_M)
            diag = row_E[i]
            off_abs = sum(abs(row_E[j]) for j in range(m) if j != i)
            assert diag > off_abs, f"Block {blk['name']} row {i} failed strict diagonal dominance!"
            margin = Fraction(diag - off_abs, D_M * S_L2)
            if min_dd_rat is None or margin < min_dd_rat:
                min_dd_rat = margin
        print(f"  [n={n}] Block {blk['name']:6s} ({sz:3d}x{sz:3d}): M*1=0 & M[:-1,:-1]=LL^T+E (E strictly DD, min margin = {float(min_dd_rat):.3e}) PASS")
        block_mats.append(M)

    # Step 2: Expand EVERY SINGLE degree-4 monomial of the SOS expression over exact Q
    #         and verify exact equality with the target polynomial!
    sos_poly = defaultdict(Fraction)

    # Contribution of Block 0: v^T G v
    G = block_mats[0]
    for i in range(N2):
        for j in range(N2):
            val = G[i][j]
            if val != 0:
                m4 = tuple(sorted(deg2[i] + deg2[j]))
                sos_poly[m4] += val

    # Contribution of Blocks 1, 2, 3: sum_{pair in orb(u,v)} a_{pair[0]} a_{pair[1]} * (a^T Q_{pair} a)
    for b_idx in range(3):
        Q = block_mats[b_idx + 1]
        uv_map = uv_orbs_list[b_idx]
        for (u2, v2), p in uv_map.items():
            # Symmetrized Q_pair has entry (p[i], p[j]) equal to Q[i][j]
            for i in range(N):
                pi = p[i]
                for j in range(N):
                    val = Q[i][j]
                    if val != 0:
                        m4 = tuple(sorted((u2, v2, pi, p[j])))
                        sos_poly[m4] += val

    # Independently build target polynomial over EVERY degree-4 monomial!
    target_poly = defaultdict(Fraction)
    if n == 3:
        for a in range(9):
            for b in range(9):
                for c in range(9):
                    for d in range(9):
                        m4 = tuple(sorted((a, b, c, d)))
                        target_poly[m4] += Fraction(16, 243) + eps * Fraction(1, 9)
                        rb, rc, rd = b // 3, c // 3, d // 3
                        cb, cc, cd = b % 3, c % 3, d % 3
                        if rb == 0 and rc == 1 and rd == 2: target_poly[m4] -= 1
                        if cb == 0 and cc == 1 and cd == 2: target_poly[m4] -= 1
                        if rb == 0 and rc == 1 and rd == 2 and sorted([cb, cc, cd]) == [0, 1, 2]: target_poly[m4] += 1
        for a in range(9):
            for b in range(9):
                for e in range(9):
                    target_poly[tuple(sorted((a, b, e, e)))] -= eps
    else:
        for a in range(16):
            for b in range(a, 16):
                for c in range(b, 16):
                    for d in range(c, 16):
                        m4 = (a, b, c, d)
                        cnt = Counter(m4)
                        mult = 24
                        for v in cnt.values():
                            mult //= (1 if v == 1 else 2 if v == 2 else 6 if v == 3 else 24)
                        val = Fraction(61 * mult, 8192)
                        rows = sorted(x // 4 for x in m4)
                        cols = sorted(x % 4 for x in m4)
                        if rows == [0, 1, 2, 3]: val -= 1
                        if cols == [0, 1, 2, 3]: val -= 1
                        if rows == [0, 1, 2, 3] and cols == [0, 1, 2, 3]: val += 1
                        # subtract eps * (s/4)^2 * sum (a_e - s/16)^2
                        qval = Fraction(-mult, 256)
                        for e, v in cnt.items():
                            if v >= 2:
                                rem = list(m4); rem.remove(e); rem.remove(e)
                                qval += Fraction(1 if rem[0] == rem[1] else 2, 16)
                        target_poly[m4] = val - eps * qval

    all_mons = set(sos_poly.keys()) | set(target_poly.keys())
    for m4 in all_mons:
        assert sos_poly[m4] == target_poly[m4], f"Monomial {m4} mismatch: {sos_poly[m4]} vs {target_poly[m4]}"
    print(f"n = {n}: CERTIFIED 100% EXACTLY OVER Q! ({len(all_mons)} monomials matched with ZERO residual, eps = {eps}, {time.time()-t0:.2f}s)\n")

if __name__ == "__main__":
    verify_cert("cert_n3.json")
    verify_cert("cert_n4.json")
    print("DIMENSIONS n = 3 AND n = 4 CERTIFIED 100% EXACTLY OVER Q!")
