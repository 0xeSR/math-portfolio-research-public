"""Checks for 'Counterexamples to the Pentagram Rigidity Conjecture'. Needs numpy. Runs in under a minute."""
import random
from fractions import Fraction as Fr
from math import gcd, pi, sin, cos, tan
import numpy as np
np.seterr(all='ignore')  # numpy on macOS Accelerate raises spurious matmul warnings; finiteness is asserted below

def tau(n, k, m):
    f, c = k*pi/n, pi/n; t = tan(f)/tan(c)
    return 2*cos(m*f)*cos(m*c) + (t + 1/t)*sin(m*f)*sin(m*c)
def S(n, k, m):
    f, c = k*pi/n, pi/n
    return 2/tan(c)/tan(f)*(sin(m*(f-c))/sin(f-c) - sin(m*(f+c))/sin(f+c))**2
def T(H, k):                                   # homogeneous coordinates
    L = np.cross(H, np.roll(H, -k, 0)); return np.cross(L, np.roll(L, -1, 0))
def reg(n):
    a = 2*pi*np.arange(n)/n; return np.column_stack([np.cos(a), np.sin(a), np.ones(n)])
def logF(H, k):
    r = lambda j: np.roll(H, -j, 0); d = lambda a, b: np.einsum('ij,ij->i', H, np.cross(a, b))
    return np.log(np.abs(d(r(-1), r(-k))*d(r(1), r(k))/(d(r(-1), r(k))*d(r(1), r(-k))))).sum()
def convex(P):
    e = np.roll(P, -1, 0) - P; f = np.roll(e, -1, 0); z = e[:, 0]*f[:, 1] - e[:, 1]*f[:, 0]
    return bool((np.all(z > 0) or np.all(z < 0)) and abs(abs(np.arctan2(z, (e*f).sum(1)).sum()) - 2*pi) < 1e-6)
def conic_defect(P):                           # zero iff the vertices lie on a conic
    x, y = P.T; s = np.linalg.svd(np.column_stack([x*x, x*y, y*y, x, y, np.ones_like(x)]), compute_uv=False)
    return s[-1]/s[0]

def check_invariant():
    cr = lambda a, b: (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    dt = lambda a, b, c: sum(x*y for x, y in zip(a, cr(b, c)))
    def F(P, k):
        n = len(P); v = Fr(1)
        for i in range(n):
            p, a, b, c, e = P[i], P[i-1], P[(i+1) % n], P[(i+k) % n], P[i-k]
            v *= dt(p, a, e)*dt(p, b, c)/(dt(p, a, c)*dt(p, b, e))
        return abs(v)
    def Tq(P, k):
        n = len(P); L = [cr(P[i], P[(i+k) % n]) for i in range(n)]; return [cr(L[i], L[(i+1) % n]) for i in range(n)]
    random.seed(1); ok = skip = 0
    for n, k in [(7, 3), (8, 3), (9, 4), (10, 3), (11, 5), (13, 4), (16, 3), (16, 5), (17, 6)]:
        for _ in range(4):
            P = [(Fr(random.randint(-99, 99)), Fr(random.randint(-99, 99)), Fr(1)) for _ in range(n)]
            try: assert F(P, k) == F(Tq(P, k), k); ok += 1
            except ZeroDivisionError: skip += 1
    print(f'[1] F(T_k P) = F(P), exact rationals: {ok} polygons pass, {skip} degenerate skipped')

def check_linear_and_hessian():
    e1 = e2 = 0
    for n, k in [(7, 3), (8, 3), (10, 3), (11, 3), (13, 4), (16, 3), (17, 5)]:
        w = np.exp(2j*pi*np.arange(n)/n)
        def raw(e):
            z = w*(1+e); Q = T(np.column_stack([z.real, z.imag, np.ones(n)]), k); return (Q[:, 0]+1j*Q[:, 1])/Q[:, 2]
        z0 = raw(0*w)
        for m in range(3, (n+1)//2):
            A = np.zeros((4, 4)); E = np.exp(2j*pi*m*np.arange(n)/n)
            for j, e in enumerate([E, 1j*E, 1/E, 1j/E]):
                r = (raw(1e-6*e)-raw(-1e-6*e))/2e-6/z0; q = np.fft.fft(r)/n; A[:, j] = [q[m].real, q[m].imag, q[-m].real, q[-m].imag]
            a = np.sort(np.abs(np.linalg.eigvals(A))); b = np.sort(np.abs(np.roots([1, -tau(n, k, m), 1])))
            e1 = max(e1, abs(a[0]-b[0]), abs(a[-1]-b[-1]))
        for m in range(2, (n+1)//2):
            f = lambda W: logF(reg(n)*np.column_stack([1/(1+W*np.cos(2*pi*m*np.arange(n)/n))]*2+[np.ones(n)]), k)
            num = (f(1e-3)+f(-1e-3)-2*f(0))/1e-6; e2 = max(e2, abs(num+n/2*S(n, k, m))/(1+n/2*S(n, k, m)))
    print(f'[2] spectrum of dT_k vs Lemma 5: max error {e1:.1e};  second variation vs Lemma 7: max relative error {e2:.1e}')

def check_census(N=300):
    tot = ref = big = bigref = 0
    for n in range(7, N+1):
        for k in range(3, (n+1)//2):
            if gcd(n, k) > 1: continue
            t = {m: abs(tau(n, k, m)) for m in range(3, n//2+1)}
            ok = any(any(t[m] < 2-1e-9 for m in t if m % d == 0) and not any(abs(t[m]-2) <= 1e-9 for m in t if m % d == 0)
                     for d in range(1, n//2+1) if n % d == 0)
            tot += 1; ref += ok
            if n > 3*k: big += 1; bigref += ok; assert t[3] < 2
    print(f'[3] coprime pairs with n <= {N}: {tot}, covered by Theorem 1: {ref};  with n > 3k: {big}, covered: {bigref}')

def check_family(d, steps=6000):
    """n = 4d, k = 3, d-fold dihedral symmetry. The symmetry is enforced exactly at each step: symmetry-breaking
    rounding errors grow by a factor of about 3.4 per step, so the raw map in double precision fails after ~30 steps."""
    n = 4*d; A = 2*pi/d; r = np.array([1.02, 1, .98, 1]); a = np.array([0, A/4, A/2, 3*A/4]); ok = True; dfc = []
    build = lambda r, a: np.column_stack([np.concatenate([r*np.cos(a+q*A) for q in range(d)]), np.concatenate([r*np.sin(a+q*A) for q in range(d)]), np.ones(n)])
    def defect(P):
        X = P - P.mean(0); w, v = np.linalg.eigh(X.T@X/n); return conic_defect(X@v/np.sqrt(2*w))
    H = build(r, a); F0 = logF(H, 3)
    for _ in range(steps+1):
        ok &= convex(H[:, :2]); dfc.append(defect(H[:, :2])); Q = np.roll(T(H, 3), 2, 0); z = (Q[:, 0]+1j*Q[:, 1])/Q[:, 2]; z = z[:4]/z[0]
        r = abs(z); th = np.angle(z) % (2*pi); r = np.array([r[0], (r[1]+r[3])/2, r[2], (r[1]+r[3])/2]); th1 = (th[1]+A-th[3])/2
        a = np.array([0, th1, A/2, A-th1]); r = r/np.prod(r)**.25; H = build(r, a)
    print(f'[4] ({n},3), {d}-fold dihedral: {steps+1} iterates all convex: {ok}; conic defect at start {dfc[0]:.1e}, max over middle third {max(dfc[steps//3:2*steps//3]):.1e}; drift of log F {abs(logF(H, 3)-F0):.1e}')

def check_two_sided(n=10, k=3, J=15, eps=.01):
    R = reg(n); idx = [0, round(n/4), round(n/2), round(3*n/4)]; free = [i for i in range(n) if i not in idx]; N = 2*len(free)
    def B(X): return X[:3].T*np.linalg.solve(X[:3].T, X[3])
    def full(x): P = R[:, :2].copy(); P[free] += x.reshape(-1, 2); return P
    def Phi(x):
        H = T(np.column_stack([full(x), np.ones(n)]), k); K = H@(B(R[idx])@np.linalg.inv(B(H[idx]))).T
        return (K[:, :2]/K[:, 2:]-R[:, :2])[free].ravel()
    jac = lambda x: np.column_stack([(Phi(x+1e-6*e)-Phi(x-1e-6*e))/2e-6 for e in np.eye(N)])
    D = jac(np.zeros(N)); w, V = np.linalg.eig(D); Vi = np.linalg.inv(V); a = abs(w); pr = lambda s: np.real(V[:, s]@Vi[s])
    u, s, c = a > 1+1e-4, a < 1-1e-4, abs(a-1) <= 1e-4; ell = c & (abs(w-1) > 1e-3)
    x0 = pr(ell)@np.random.default_rng(0).normal(size=N); x0 *= eps/abs(x0).max()
    Q = lambda s: np.linalg.svd(pr(s))[2][:s.sum()]@pr(s); Bs, Bu, Bc = Q(s), Q(u), Q(c); M = 2*J+1; X = np.zeros((M, N)); X[J] = x0; Di = np.linalg.inv(D)
    for j in range(J, M-1): X[j+1] = pr(c)@D@X[j]
    for j in range(J, 0, -1): X[j-1] = pr(c)@Di@X[j]
    for _ in range(12):
        res = np.concatenate([X[j+1]-Phi(X[j]) for j in range(M-1)]+[Bs@X[0], Bu@X[-1], Bc@(X[J]-x0)])
        if abs(res).max() < 1e-12: break
        A = np.zeros((M*N, M*N)); o = (M-1)*N
        for j in range(M-1): A[j*N:(j+1)*N, j*N:(j+1)*N] = -jac(X[j]); A[j*N:(j+1)*N, (j+1)*N:(j+2)*N] = np.eye(N)
        for b, j in ((Bs, 0), (Bu, M-1), (Bc, J)): A[o:o+len(b), j*N:(j+1)*N] = b; o += len(b)
        X -= np.linalg.solve(A, res).reshape(M, N)
    assert np.isfinite(X).all() and np.isfinite(D).all()
    print(f'[5] ({n},{k}) two-sided orbit, |j| <= {J}: residual {abs(res).max():.1e}, all convex: {all(convex(full(x)) for x in X)}, smallest conic defect {min(conic_defect(full(x)) for x in X):.1e} (regular: {conic_defect(R[:, :2]):.0e})')

check_invariant(); check_linear_and_hessian(); check_census(); check_family(4); check_family(5); check_family(2, 150);  # octagon: short run, its affine shape drifts
check_two_sided(); check_two_sided(7, 3, 15)
