#!/usr/bin/env python3
"""
Generate exact rational (Q) constrained SOS certificates for Dittert's Conjecture
in dimensions n = 3 and n = 4, and save them to cert_n3.json and cert_n4.json.
"""
import json, time
import numpy as np
from fractions import Fraction
from itertools import permutations
from collections import Counter

def exact_solve_correction(A_rat, r_rat):
    """
    Find an exact rational vector dx such that A_rat @ dx = r_rat (underdetermined m x k, m <= k)
    using exact Gaussian elimination over Fraction to pick m pivot columns, setting non-pivots to 0.
    Actually, to keep ||dx|| tiny, we can first compute floating-point minimum-norm dx_f = A^+ r,
    round the non-pivot entries to 0? Even better: just solve on the m well-conditioned pivot columns!
    """
    m = len(A_rat)
    k = len(A_rat[0])
    # Copy augmented matrix
    M = [row[:] + [r_rat[i]] for i, row in enumerate(A_rat)]
    piv_cols = []
    row_idx = 0
    for col in range(k):
        if row_idx == m:
            break
        # Find row with largest abs value in this column (partial pivoting for clean pivots)
        best_r = None
        best_v = Fraction(0)
        for r in range(row_idx, m):
            av = abs(M[r][col])
            if av > best_v:
                best_v = av
                best_r = r
        if best_r is None:
            continue
        M[row_idx], M[best_r] = M[best_r], M[row_idx]
        piv = M[row_idx][col]
        M[row_idx] = [v / piv for v in M[row_idx]]
        for r in range(m):
            if r != row_idx and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[row_idx][c] for c in range(k + 1)]
        piv_cols.append(col)
        row_idx += 1
    # Check remaining rows have 0 rhs
    for r in range(row_idx, m):
        assert M[r][k] == 0, f"Inconsistent exact system at row {r}: {M[r][k]}"
    dx = [Fraction(0)] * k
    for idx, col in enumerate(piv_cols):
        dx[col] = M[idx][k]
    return dx

def build_and_certify(n: int, eps_num: int, eps_den: int, margin: float = 2e-4):
    t0 = time.time()
    print(f"\n=== Generating exact Q SOS certificate for n = {n} (eps = {eps_num}/{eps_den}) ===")
    entries = [(i, j) for i in range(n) for j in range(n)]
    N = n * n
    syms = []
    for pr in permutations(range(n)):
        for pc in permutations(range(n)):
            syms.append([pr[i]*n + pc[j] for i, j in entries])
            syms.append([pc[j]*n + pr[i] for i, j in entries])

    deg2 = [(a, b) for a in range(N) for b in range(a, N)]
    deg2_idx = {m: i for i, m in enumerate(deg2)}
    N2 = len(deg2)

    canon4_cache = {}
    def canon4(m):
        m = tuple(sorted(m))
        if m in canon4_cache: return canon4_cache[m]
        rows_used = sorted(set(x // n for x in m))
        cols_used = sorted(set(x % n for x in m))
        nr, nc = len(rows_used), len(cols_used)
        rmap_list = list(permutations(range(nr)))
        cmap_list = list(permutations(range(nc)))
        rc = [(rows_used.index(x // n), cols_used.index(x % n)) for x in m]
        best = None
        for pr in rmap_list:
            for pc in cmap_list:
                t1 = tuple(sorted(pr[r]*n + pc[c] for r, c in rc))
                if best is None or t1 < best: best = t1
                t2 = tuple(sorted(pc[c]*n + pr[r] for r, c in rc))
                if t2 < best: best = t2
        canon4_cache[m] = best
        return best

    orb4 = {}
    for a in range(N):
        for b in range(a, N):
            for c in range(b, N):
                for d in range(c, N):
                    m = (a, b, c, d)
                    orb4.setdefault(canon4(m), []).append(m)
    orb4_keys = sorted(orb4.keys())
    orb4_idx = {k: i for i, k in enumerate(orb4_keys)}
    M4 = len(orb4_keys)

    # Exact rational target_sum and quad_sum!
    target_rat = [Fraction(0)] * M4
    quad_rat = [Fraction(0)] * M4
    if n == 3:
        # s * F_3(A) = (16/243)*s^4 - s*(r0*r1*r2 + c0*c1*c2 - per(A))
        for a in range(9):
            for b in range(9):
                for c in range(9):
                    for d in range(9):
                        oi = orb4_idx[canon4((a, b, c, d))]
                        target_rat[oi] += Fraction(16, 243)
                        rb, rc, rd = b // 3, c // 3, d // 3
                        cb, cc, cd = b % 3, c % 3, d % 3
                        if rb == 0 and rc == 1 and rd == 2: target_rat[oi] -= 1
                        if cb == 0 and cc == 1 and cd == 2: target_rat[oi] -= 1
                        if rb == 0 and rc == 1 and rd == 2 and sorted([cb, cc, cd]) == [0, 1, 2]: target_rat[oi] += 1
        # quad: s^2 * sum (a_e - s/9)^2 = s^2 * sum a_e^2 - (1/9)*s^4
        for a in range(9):
            for b in range(9):
                for e in range(9):
                    quad_rat[orb4_idx[canon4((a, b, e, e))]] += 1
                for c in range(9):
                    for d in range(9):
                        quad_rat[orb4_idx[canon4((a, b, c, d))]] -= Fraction(1, 9)
    else:
        # n == 4: F_4(A) = (61/8192)*s^4 - prod r_i - prod c_j + per(A)
        for oi, k in enumerate(orb4_keys):
            cnt = Counter(k)
            mult = 24
            for v in cnt.values():
                mult //= (1 if v == 1 else 2 if v == 2 else 6 if v == 3 else 24)
            val = Fraction(61 * mult, 8192)
            rows = sorted(x // 4 for x in k)
            cols = sorted(x % 4 for x in k)
            if rows == [0, 1, 2, 3]: val -= 1
            if cols == [0, 1, 2, 3]: val -= 1
            if rows == [0, 1, 2, 3] and cols == [0, 1, 2, 3]: val += 1
            target_rat[oi] = val * len(orb4[k])

            qval = Fraction(-mult, 256)
            for e, v in cnt.items():
                if v >= 2:
                    rem = list(k); rem.remove(e); rem.remove(e)
                    qval += Fraction(1 if rem[0] == rem[1] else 2, 16)
            quad_rat[oi] = qval * len(orb4[k])

    eps_rat = Fraction(eps_num, eps_den)
    b_rat = [target_rat[i] - eps_rat * quad_rat[i] for i in range(M4)]

    # Build generators of S_n x S_n x Z_2
    gens = []
    for s in range(n - 1):
        pr = list(range(n)); pr[s], pr[s+1] = pr[s+1], pr[s]
        gens.append([pr[i]*n + j for i, j in entries])
        gens.append([i*n + pr[j] for i, j in entries])
    gens.append([j*n + i for i, j in entries])
    gen_deg2 = [[deg2_idx[tuple(sorted((g[a], g[b])))] for a, b in deg2] for g in gens]

    # Block 0: G (N2 x N2)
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

    blocks_info = [] # (name, sz, orbs_list, A_int (M4 x k), row_sum_eqs)
    A_G_int = [[0] * len(pair_orbs) for _ in range(M4)]
    for idx, orb in enumerate(pair_orbs):
        for i, j in orb:
            mult = 1 if i == j else 2
            A_G_int[orb4_idx[canon4(deg2[i] + deg2[j])]][idx] += mult
    blocks_info.append(("G", N2, pair_orbs, A_G_int))

    # Blocks 1, 2, 3: a_00^2, a_00*a_01, a_00*a_11
    reps = [(0, 0), (0, 1), (0, n + 1)]
    for (u, v) in reps:
        stab = [p for p in syms if sorted((p[u], p[v])) == [u, v]]
        uv_orb_size = len(set(tuple(sorted((p[u], p[v]))) for p in syms))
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
        A_Q_int = [[0] * len(q_orbs) for _ in range(M4)]
        for idx, orb in enumerate(q_orbs):
            for i, j in orb:
                mult = (1 if i == j else 2) * uv_orb_size
                A_Q_int[orb4_idx[canon4((u, v, i, j))]][idx] += mult
        blocks_info.append((f"Q_{u}_{v}", N, q_orbs, A_Q_int))

    # Build numpy arrays for DR
    blocks_np = []
    for name, sz, orbs, A_int in blocks_info:
        k = len(orbs)
        Bf = np.zeros((k, sz * sz))
        for idx, orb in enumerate(orbs):
            for i, j in orb:
                Bf[idx, i * sz + j] = 1.0
                Bf[idx, j * sz + i] = 1.0
        blocks_np.append((name, sz, Bf, np.sum(Bf * Bf, axis=1), np.array(A_int, dtype=float)))

    A_all = np.hstack([b[4] for b in blocks_np])
    weights = np.concatenate([b[3] for b in blocks_np])
    inv_w = 1.0 / weights
    AWAT = (A_all * inv_w) @ A_all.T
    AWAT_pinv = np.linalg.pinv(AWAT, rcond=1e-12)
    b_np = np.array([float(v) for v in b_rat])

    def proj_affine(x):
        r = A_all @ x - b_np
        return x - inv_w * (A_all.T @ (AWAT_pinv @ r))

    def proj_cone_interior(x, mrg):
        out = []
        off = 0
        for name, sz, Bf, n2, _ in blocks_np:
            k = Bf.shape[0]
            g = x[off:off+k]; off += k
            G = (g @ Bf).reshape(sz, sz)
            G = G - G.mean(axis=1, keepdims=True) - G.mean(axis=0, keepdims=True) + G.mean()
            vals, vecs = np.linalg.eigh(G)
            ones = np.ones(sz) / np.sqrt(sz)
            idx1 = np.argmax(np.abs(vecs.T @ ones))
            vals = np.maximum(vals, mrg)
            vals[idx1] = 0.0
            G_psd = (vecs * vals) @ vecs.T
            out.append((Bf @ G_psd.ravel()) / n2)
        return np.concatenate(out)

    x = np.zeros(A_all.shape[1])
    y = None
    for it in range(5000):
        y = proj_cone_interior(x, margin)
        z = proj_affine(2 * y - x)
        x = x + z - y
        if it % 200 == 0 or it == 4999:
            y = proj_cone_interior(x, margin)
            err = np.linalg.norm(A_all @ y - b_np)
            if err < 1e-12:
                print(f"  DR converged at iter {it}, residual = {err:.3e} ({time.time()-t0:.2f}s)")
                break
    assert err < 1e-11, f"DR did not converge: {err}"

    # Build exact rational constraint matrix: M4 polynomial identity eqs + zero-row-sum eqs for every block!
    total_vars = A_all.shape[1]
    C_rows = []
    C_rhs = []
    # Polynomial identity rows
    for oi in range(M4):
        row = []
        for _, _, _, A_int in blocks_info:
            row.extend(Fraction(v) for v in A_int[oi])
        C_rows.append(row)
        C_rhs.append(b_rat[oi])

    # Zero-row-sum rows for each block (pick one row per distinct row-sum pattern)
    off = 0
    for name, sz, orbs, _ in blocks_info:
        k = len(orbs)
        seen_pat = set()
        for r in range(sz):
            pat = [0] * k
            for idx, orb in enumerate(orbs):
                for i, j in orb:
                    if i == r: pat[idx] += 1
                    if j == r and i != j: pat[idx] += 1
            tpat = tuple(pat)
            if tpat not in seen_pat:
                seen_pat.add(tpat)
                full_row = [Fraction(0)] * total_vars
                for idx in range(k):
                    full_row[off + idx] = Fraction(pat[idx])
                C_rows.append(full_row)
                C_rhs.append(Fraction(0))
        off += k

    # Round y to exact rationals with denominator D = 10^8, then solve exact correction!
    D_round = 10**8
    x_rat = [Fraction(int(round(v * D_round)), D_round) for v in y]
    r_rat = [C_rhs[i] - sum(C_rows[i][j] * x_rat[j] for j in range(total_vars)) for i in range(len(C_rows))]
    dx_rat = exact_solve_correction(C_rows, r_rat)
    x_exact = [x_rat[j] + dx_rat[j] for j in range(total_vars)]
    max_corr = max(abs(float(v)) for v in dx_rat)
    print(f"  Exact Q rationalized! max correction = {max_corr:.3e} (constraints: {len(C_rows)})")

    # Verify exact constraints = 0!
    for i in range(len(C_rows)):
        assert sum(C_rows[i][j] * x_exact[j] for j in range(total_vars)) == C_rhs[i]

    # Now compute integer-scaled Cholesky factor L for each block's (sz-1)x(sz-1) leading submatrix
    # such that E = M[:-1, :-1] - L @ L^T is STRICTLY DIAGONALLY DOMINANT over Q!
    cert_blocks = []
    off = 0
    for name, sz, orbs, _ in blocks_info:
        k = len(orbs)
        g_exact = x_exact[off:off+k]; off += k
        # Build float matrix M[:-1, :-1]
        M_f = np.zeros((sz, sz))
        for idx, orb in enumerate(orbs):
            fv = float(g_exact[idx])
            for i, j in orb:
                M_f[i, j] = M_f[j, i] = fv
        # Check M_f @ 1 == 0
        assert np.max(np.abs(M_f.sum(axis=1))) < 1e-13
        M_sub = M_f[:-1, :-1]
        eigs = np.linalg.eigvalsh(M_sub)
        lmin = eigs[0]
        print(f"  Block {name} ({sz}x{sz}): min eig of M[:-1,:-1] = {lmin:.3e}")
        assert lmin > 1e-7
        # Cholesky of M_sub - (lmin/2) * I, rounded to denominator D_L = 10^6!
        L_f = np.linalg.cholesky(M_sub - (0.5 * lmin) * np.eye(sz - 1))
        D_L = 10**8
        L_int = [[int(round(L_f[i, j] * D_L)) if j <= i else 0 for j in range(sz - 1)] for i in range(sz - 1)]
        # Verify strict diagonal dominance in float first (exact Q check will be in standalone verifier!)
        L_q = np.array(L_int, dtype=float) / D_L
        E_f = M_sub - L_q @ L_q.T
        dd_margin = min(E_f[i, i] - (np.sum(np.abs(E_f[i, :])) - abs(E_f[i, i])) for i in range(sz - 1))
        print(f"    Gershgorin DD margin of E = M_sub - L L^T: {dd_margin:.3e}")
        assert dd_margin > 0
        cert_blocks.append({
            "name": name,
            "size": sz,
            "g_num": [v.numerator for v in g_exact],
            "g_den": [v.denominator for v in g_exact],
            "L_scale": D_L,
            "L_int": L_int,
        })

    cert = {
        "n": n,
        "eps_num": eps_num,
        "eps_den": eps_den,
        "blocks": cert_blocks,
    }
    out_path = f"/workspace/dittert-conjecture-1983-complete/cert_n{n}.json"
    with open(out_path, "w") as f:
        json.dump(cert, f)
    print(f"  Saved {out_path} ({time.time()-t0:.2f}s)")

if __name__ == "__main__":
    build_and_certify(3, 1, 100, margin=5e-4)
    build_and_certify(4, 1, 128, margin=2e-4)
