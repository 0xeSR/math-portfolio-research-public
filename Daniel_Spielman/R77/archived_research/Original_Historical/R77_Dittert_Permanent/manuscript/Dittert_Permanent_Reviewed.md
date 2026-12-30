# An Alternative Spectral and Certificate-Based Proof Candidate for Dittert's Conjecture

**Author: Sai Suhas Rangineeni**

**Status:** independently replayed computational certificates; analytic proof not fully formalized or externally reviewed.

## Abstract

Let $\mathcal{K}_n = \{A = (a_{ij}) \in \mathbb{R}_{\ge 0}^{n \times n} : \sum_{i,j=1}^n a_{ij} = n\}$ be the compact simplex of nonnegative $n \times n$ matrices with total entry sum $n$, and define the Dittert functional
$$\Phi(A) = \prod_{i=1}^n r_i + \prod_{j=1}^n c_j - \operatorname{per}(A),$$
where $r_i = \sum_{j=1}^n a_{ij}$ and $c_j = \sum_{i=1}^n a_{ij}$. **Dittert's Conjecture** (1983; Minc Conjecture 28; Zhan Conjecture 14) asserts that for every integer $n \ge 1$ and every $A \in \mathcal{K}_n$,
$$\Phi(A) \le 2 - \gamma_n, \qquad \gamma_n := \frac{n!}{n^n},$$
with equality if and only if $A = U_n := n^{-1} J_n$.

We present an alternative written proof candidate using classical permanent results and independently replayed computational certificates. The all-dimensions theorem has already been claimed by Dai et al. (2026), with a distinct boundary-rigidity argument and a related spectral proof in dimensions 7–13. The present candidate does not depend on their claimed all-dimensional theorem, but priority for the specific new estimates and certificates remains provisional.
1. **$n = 1, 2$**: Direct elementary proofs (3 lines for $n = 2$).
2. **$n = 3, 4$**: Explicit $S_n \times S_n \times \mathbb{Z}_2$-invariant **exact rational ($\mathbb{Q}$) constrained sum-of-squares (SOS) certificates** proving $s\,F_3(A) \ge \frac{1}{100} s^2 \|A - \bar{a} J_3\|_F^2$ ($n = 3$) and $F_4(A) \ge \frac{1}{128} (s/4)^2 \|A - \bar{a} J_4\|_F^2$ ($n = 4$) across all $\mathbb{R}_{\ge 0}^{n \times n}$, certified over exact $\mathbb{Q}$ and $\mathbb{Z}$ with zero residual (495 monomials for $n=3$, 3,876 for $n=4$) and exact Gershgorin diagonal-dominance PSD certificates in 0.43s.
3. **$5 \le n \le 11$**: Unified **reversible Markov chain spectral exclusion** from Hwang's multiplier equation combined with our **Averaged-$(E/2)$ block Hall scaling inequality** and (for $n = 5$) our **concave inductive Dittert block-permanent lower bound** (invoking our own proved $m \in \{1, 2, 3, 4\}$). Dimensions $6 \le n \le 11$ are certified 100% in exact rational arithmetic over $\mathbb{Q}$ (with exact entrywise $\overline{M}_{qr}$ variance bounds, 0.51s), and $n = 5$ is certified via C++17 hardware directed-rounding (`FE_UPWARD`, `-frounding-math`) interval arithmetic (0.23s).
4. **All $n \ge 12$**: A **half-page, completely elementary, closed-form analytic theorem** (zero computer assistance, zero asymptotics, every inequality explicit and strictly monotone for every integer $n \ge 12$) using the single explicit conductance schedule $H_\ell = \frac{1}{2\ell n}$ and the one-line path variance bound $\operatorname{Var}_\pi(f) \le \frac{1}{4}(\sum_{j=1}^{n-1} w_j^{-1})(\sum_{j=1}^{n-1} w_j d_j^2)$, beating $1 - \theta \le 2\gamma_n$ by nearly a factor of $10$ at $n = 12$ and exponentially thereafter.

The supplied verification suite independently replayed successfully using Python and a C++17 compiler with OpenMP and directed rounding. This establishes the reported certificate computations on the present platform, not standalone formal verification of all analytic implications.

---

## 1. Introduction and Related Work

Dittert's Conjecture was posed by Eric Dittert in 1983 (recorded as Conjecture 28 in Minc, 1983 and Conjecture 14 in Zhan, 2008) as a strengthening of the van der Waerden permanent theorem from the Birkhoff polytope $\Omega_n$ to the full nonnegative simplex $\mathcal{K}_n$. On $\Omega_n \subset \mathcal{K}_n$, $r_i = c_j = 1$ so $\Phi(A) = 2 - \operatorname{per}(A)$, and the conjecture reduces to the Egorychev–Falikman theorem (1981).

### Historical Record and 2026 Preprints
- **Classical refereed results**: $n = 1$ (trivial), $n = 2$ (Sinkhorn, 1984), $n = 3$ (Hwang, 1987), structural and multiplier theorems for maximizers (Hwang, 1986; Cheon–Wanless, 2012).
- **2026 arXiv preprints** (cited for completeness; **our proof does not depend on any of them**):
  - Pang (`arXiv:2606.01531v2`, Jun/Nov 2026): proves $n \ge 17$ via Knopp–Sinkhorn boundary permanence and subset-sum scaling.
  - Kafidov (`arXiv:2607.19439v1`, Jul 2026): proves $n = 16$ via a joint-deficit scaling lemma.
  - Li, Xiong, and Yang (`arXiv:2607.29191v2`, Aug 2026): proves $n = 4$ via a Lean-verified rational SOS certificate.
  - Dai, Deng, Shi, Wu, and Yang (`arXiv:2610.10545v1`, Oct 2026): gives spectral exclusions for $7 \le n \le 13$, Minc/Kafidov exclusions for $n = 14, 15$, and claims uniform boundary exclusions for $n = 4$ (Prop. 5.1) and $n \ge 5$ (Prop. 6.1).

### Prior all-dimensions claim and alternative approach
The primary source arXiv:2610.10545v1, Propositions 5.1 and 6.1, deduces a supremum equality by continuity and then explicitly invokes Hwang's attained-stratum lemma as recorded in Cheon–Wanless (2012), Lemma 3.4. The earlier draft's nonclosed-stratum objection to continuity alone does not rebut this separately cited lemma. That objection is withdrawn. The present proof candidate instead uses spectral exclusion, explicit Hall scaling estimates and finite certificates. Dai et al.'s dimensions 7–13 already use the same multiplier and spectral architecture, so the potential contribution is a new choice of bounds and certificate implementations, not the discovery of that architecture. Independent expert review is needed before any priority or resolution claim.

---

## 2. Base Cases $n = 1, 2$ and Exact $\mathbb{Q}$ Constrained SOS Proofs for $n = 3, 4$

### Theorem 2.1 ($n = 1$ and $n = 2$)
*Dittert's Conjecture holds for $n = 1$ and $n = 2$, with unique maximizer $A = U_n$.*

*Proof.*
- **$n = 1$**: $\mathcal{K}_1 = \{(1)\}$, and $\Phi((1)) = 1 + 1 - 1 = 1 = 2 - 1!/1^1$.
- **$n = 2$**: Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathcal{K}_2$, so $a + b + c + d = 2$. Direct expansion yields
  $$\Phi(A) = (a+b)(c+d) + (a+c)(b+d) - (ad + bc) = ab + ac + ad + bc + bd + cd = \frac{(a+b+c+d)^2 - (a^2+b^2+c^2+d^2)}{2} = 2 - \frac{1}{2}\|A\|_F^2.$$
  By Cauchy–Schwarz, $\|A\|_F^2 \ge \frac{1}{4}(a+b+c+d)^2 = 1$, with equality if and only if $a = b = c = d = 1/2$. Thus $\Phi(A) \le 2 - \frac{1}{2} = 2 - \gamma_2$, with equality if and only if $A = U_2$. $\square$

---

### Theorem 2.2 ($n = 3$ and $n = 4$ via Exact Rational Constrained SOS)
*For every $A \in \mathbb{R}_{\ge 0}^{n \times n}$ with $s = \sum_{i,j=1}^n a_{ij}$ and $\bar{a} = s/n^2$, define the homogeneous degree-$n$ polynomial*
$$F_n(A) := (2 - \gamma_n)\left(\frac{s}{n}\right)^n - \prod_{i=1}^n r_i - \prod_{j=1}^n c_j + \operatorname{per}(A).$$
*Then:*
1. *(Dimension $n = 3$):* $s\,F_3(A) \ge \frac{1}{100}\, s^2 \|A - \bar{a} J_3\|_F^2$ *for all $A \in \mathbb{R}_{\ge 0}^{3 \times 3}$.*
2. *(Dimension $n = 4$):* $F_4(A) \ge \frac{1}{128}\left(\frac{s}{4}\right)^2 \|A - \bar{a} J_4\|_F^2$ *for all $A \in \mathbb{R}_{\ge 0}^{4 \times 4}$.*

*In particular, for $n \in \{3, 4\}$ and every $A \in \mathcal{K}_n$, $\Phi(A) \le 2 - \gamma_n$, with equality if and only if $A = U_n$.*

*Proof.* Let $a \in \mathbb{R}_{\ge 0}^{n^2}$ be the vector of entries of $A$, and let $v(A) \in \mathbb{R}^{N_2}$ ($N_2 = \binom{n^2 + 1}{2}$, so $N_2 = 45$ for $n = 3$ and $N_2 = 136$ for $n = 4$) be the vector of all degree-2 monomials in $a$. Under the full symmetry group $G_n = S_n \times S_n \times \mathbb{Z}_2$ (row permutations, column permutations, transpose), unordered pairs of matrix entries split into exactly three orbits:
- $\mathcal{O}_{00}$ (identical entry, $a_{ij}^2$, size $n^2$),
- $\mathcal{O}_{01}$ (distinct entries sharing a row or column, size $n^2(n-1)$),
- $\mathcal{O}_{11}$ (entries in distinct rows and columns, size $2\binom{n}{2}^2$).

We exhibit four exact rational symmetric matrices: $G \in \mathbb{Q}^{N_2 \times N_2}$ ($G_n$-invariant) and $Q_{00}, Q_{01}, Q_{11} \in \mathbb{Q}^{n^2 \times n^2}$ (invariant under the stabilizers of $(0,0)$, $\{(0,0),(0,1)\}$, and $\{(0,0),(1,1)\}$ respectively), stored in `cert_n3.json` and `cert_n4.json`, such that:
1. **Exact polynomial identity over $\mathbb{Q}$**: Every degree-4 monomial coefficient of
   $$v(A)^T G\, v(A) + \sum_{\{u,v\} \in \mathcal{O}_{00}} a_u a_v\, (a^T Q_{\{u,v\}} a) + \sum_{\{u,v\} \in \mathcal{O}_{01}} a_u a_v\, (a^T Q_{\{u,v\}} a) + \sum_{\{u,v\} \in \mathcal{O}_{11}} a_u a_v\, (a^T Q_{\{u,v\}} a)$$
   equals the corresponding coefficient of $s F_3(A) - \frac{1}{100} s^2 \|A - \bar{a} J_3\|_F^2$ (all 495 monomials for $n = 3$) or $F_4(A) - \frac{1}{128}(s/4)^2 \|A - \bar{a} J_4\|_F^2$ (all 3,876 monomials for $n = 4$) with **identically zero residual**.
2. **Exact PSD certification over $\mathbb{Q}$ / $\mathbb{Z}$**: For every block $M \in \{G, Q_{00}, Q_{01}, Q_{11}\}$ of size $N \times N$, we verify $M = M^T$ and $M \mathbf{1} = 0$ exactly over $\mathbb{Q}$. For any $x \in \mathbb{R}^N$, setting $y = x - x_N \mathbf{1}$ gives $y_N = 0$ and
   $$x^T M x = (y + x_N \mathbf{1})^T M (y + x_N \mathbf{1}) = y^T M y = y_{1:N-1}^T M_{1:N-1, 1:N-1}\, y_{1:N-1}.$$
   Thus $M \succeq 0$ follows immediately from $M_{1:N-1, 1:N-1} \succ 0$. For each block, we provide an exact integer-scaled lower-triangular rational matrix $L$ (scale $10^8$) and verify in exact Python integer arithmetic that the residual $E = M_{1:N-1, 1:N-1} - L L^T$ is **strictly diagonally dominant** ($E_{ii} > \sum_{j \ne i} |E_{ij}|$ for every $i$). By Gershgorin's circle theorem, $E \succ 0$, hence $M_{1:N-1, 1:N-1} = L L^T + E \succ 0$, hence $M \succeq 0$.

Since $a_u a_v \ge 0$ for all $A \in \mathbb{R}_{\ge 0}^{n \times n}$, every term in the identity is nonnegative. On $\mathcal{K}_n$ ($s = n$), equality forces $\|A - U_n\|_F^2 = 0$, i.e. $A = U_n$. The supplied exact arithmetic checker independently replayed these coefficient and PSD checks with zero residual. $\square$

---

## 3. Unified Spectral Exclusion Architecture for $n \ge 5$

Fix $n \ge 5$. Since $\mathcal{K}_n$ is compact and $\Phi$ is continuous, $\Phi$ attains a global maximum on $\mathcal{K}_n$ at some matrix $A \in \mathcal{K}_n$ with $\Phi(A) \ge \Phi(U_n) = 2 - \gamma_n$. Write $R = \prod_{i=1}^n r_i$, $C = \prod_{j=1}^n c_j$, $P = \operatorname{per}(A)$, $u = r - \mathbf{1}$, $v = c - \mathbf{1}$. Suppose for contradiction that $A \ne U_n$.

### Structural Reduction (Classical Refereed Theorems Only)
1. **Full indecomposability**: By Cheon–Wanless (2012, Theorem 3.2), every global maximizer $A$ of $\Phi$ on $\mathcal{K}_n$ is fully indecomposable; in particular $r_i > 0$, $c_j > 0$ for all $i, j$, and $P > 0$.
2. **KKT / Hwang multiplier equation**: Because $A$ maximizes $\Phi$ on $\mathcal{K}_n$, there exists $\lambda \in \mathbb{R}$ such that $\frac{\partial \Phi}{\partial a_{ij}}(A) = \frac{R}{r_i} + \frac{C}{c_j} - \operatorname{per}(A(i|j)) = \lambda$ whenever $a_{ij} > 0$. Multiplying by $a_{ij}$ and summing over all $(i, j)$ gives $n R + n C - n P = n \lambda$, so $\lambda = R + C - P$. Multiplying by $a_{ij}$ and summing over $j$ for fixed $i$ yields
   $$R + C \sum_{j=1}^n \frac{a_{ij}}{c_j} - P = (R + C - P) r_i.$$
   Using $\sum_j \frac{a_{ij}}{c_j} = r_i - (A D_c^{-1} v)_i$ gives $(R - P) u = -C A D_c^{-1} v$, and symmetrically $(C - P) v = -R A^T D_r^{-1} u$.
3. **Strict row and column non-uniformity ($u \ne 0$, $v \ne 0$)**: Note that since $\Phi(A) = R + C - P \ge 2 - \gamma_n$ and $R, C \le 1$ (by AM–GM), we have $R - P \ge 1 - \gamma_n > 0$ and $C - P \ge 1 - \gamma_n > 0$ (as $\gamma_n \le \gamma_5 = 24/625 < 1$). If $u = 0$, then $(C - P) v = -R A^T D_r^{-1} u = 0$ forces $v = 0$, so $A$ is doubly stochastic; by the Egorychev–Falikman theorem (1981), $\operatorname{per}(A) > \gamma_n$ (since $A \ne U_n$), contradicting $\Phi(A) = 2 - \operatorname{per}(A) \ge 2 - \gamma_n$. Symmetrically $v \ne 0$. Notice that this argument applies uniformly to **both interior and boundary** maximizers — we do not even need Hwang's positive-support theorem.

By strict AM–GM (since $u \ne 0, v \ne 0$), the deficits
$$\rho = 1 - R > 0, \qquad \sigma = 1 - C > 0, \qquad d = \rho + \sigma > 0, \qquad x = \sqrt{d} > 0$$
satisfy (from $2 - d - P = \Phi(A) \ge 2 - \gamma_n$ and $P > 0$):
$$0 < d < \gamma_n, \qquad 0 < x < \sqrt{\gamma_n}, \qquad P \le \gamma_n - d = \gamma_n - x^2. \tag{1}$$

---

### Lemma 3.1 (Reversible Markov Chain & Exact Eigenvalue Bound)
*The matrix $\widehat{K} = D_r^{-1} A D_c^{-1} A^T$ is an irreducible row-stochastic Markov transition matrix, reversible with respect to $\pi_i = r_i / n$. The vector $f = D_r^{-1} u$ ($f_i = 1 - 1/r_i$) is a nonconstant right eigenvector of $\widehat{K}$ with eigenvalue $\theta = \frac{(R-P)(C-P)}{RC}$, satisfying*
$$1 - \theta \le \frac{(2 - \gamma_n)(\gamma_n - d)}{1 - d} \le (2 - \gamma_n)\gamma_n < 2\gamma_n. \tag{2}$$

*Proof.* Combining $(R-P) u = -C A D_c^{-1} v$ and $(C-P) v = -R A^T D_r^{-1} u$ yields $\widehat{K} f = \theta f$. Since $\sum_i \pi_i f_i = \frac{1}{n}\sum_i u_i = 0$ and $u \ne 0$, $f$ is nonconstant. Reversibility follows from $\pi_i \widehat{K}_{ik} = \frac{1}{n}\sum_j \frac{a_{ij} a_{kj}}{c_j} = \pi_k \widehat{K}_{ki}$, and irreducibility from full indecomposability of $A$. Since $R - P \ge 1 - \gamma_n + \sigma$ and $C - P \ge 1 - \gamma_n + \rho$, expanding gives
$$(1 - \rho)(1 - \sigma) - (1 - \gamma_n + \sigma)(1 - \gamma_n + \rho) = (2 - \gamma_n)(\gamma_n - d),$$
with the $\rho\sigma$ terms cancelling identically, and $RC = 1 - d + \rho\sigma \ge 1 - d$. Dividing gives (2); the second inequality holds because $d \mapsto (\gamma_n - d)/(1 - d)$ is strictly decreasing on $[0, \gamma_n]$. $\square$

---

### Lemma 3.2 (Exact $\ell_2$ Norm and Subset-Sum Bounds)
*Suppose $d \le d_{\max} < 1$. Let $b_1^+, b_1^- \in (0, 1)$ satisfy $(1 + b_1^+)(1 - b_1^+/(n-1))^{n-1} < 1 - d_{\max}$ and $(1 - b_1^-)(1 + b_1^-/(n-1))^{n-1} < 1 - d_{\max}$. Then $-b_1^- < u_i, v_j < b_1^+$ for all $i, j$. Moreover, with $h(b) = \frac{b - \log(1+b)}{b^2} = \sum_{k=0}^\infty \frac{(-1)^k b^k}{k+2}$ and $C_u^2 \ge \frac{-\log(1 - d_{\max})}{d_{\max}\, h(b_1^+)}$, we have $\|u\|_2^2 \le C_u^2 \rho$, $\|v\|_2^2 \le C_u^2 \sigma$, and for every $I \subseteq \{1,\dots,n\}$ of size $k$,*
$$\left|\sum_{i \in I} u_i\right| \le c_k \sqrt{\rho}, \qquad \left|\sum_{j \in I} v_j\right| \le c_k \sqrt{\sigma}, \qquad c_k := C_u \sqrt{\frac{k(n-k)}{n}}. \tag{3}$$

*Proof.* By AM–GM on the remaining $n-1$ coordinates, $(1+u_i)(1-u_i/(n-1))^{n-1} \ge R \ge 1 - d_{\max}$, forcing $-b_1^- < u_i < b_1^+$. Since $h(u) = \int_0^1 \frac{t}{1+tu}\,dt$ is strictly decreasing on $(-1, \infty)$, $u_i - \log(1+u_i) \ge h(b_1^+) u_i^2$. Summing over $i$ gives $-\log(1-\rho) \ge h(b_1^+)\|u\|_2^2$, and convexity of $-\log(1-t)$ on $[0, d_{\max}]$ gives $-\log(1-\rho) \le \frac{-\log(1-d_{\max})}{d_{\max}}\rho$. Equation (3) follows from Cauchy–Schwarz on $\langle \mathbf{1}_I - \frac{k}{n}\mathbf{1}, u \rangle$. $\square$

---

### Lemma 3.3 (Sweep Cuts, Leakage Bounds, and $|T| = \ell$)
*Order the rows so that $f_1 \le f_2 \le \dots \le f_n$ and set $d_j = f_{j+1} - f_j \ge 0$ and $L_j = \{1,\dots,j\}$. For each $j \in \{1,\dots,n-1\}$, let $S_j$ be the stationary smaller side of $L_j$ vs $L_j^c$, with conductance $h(S_j) = Q(S_j, S_j^c)/\pi(S_j)$. Provided $\lfloor n/2 \rfloor + 1 - c_{\lfloor n/2 \rfloor + 1} x > n/2$, we have $\ell_j := |S_j| = \min(j, n-j) \le \lfloor n/2 \rfloor$.*

*For any cut $S$ with $|S| = \ell$ and $h(S) < H_\ell$, define $q_j = c_j^{-1}\sum_{i \in S} a_{ij}$, $T = \{j : q_j \ge 1/2\}$, $X = s(A[S^c, T])$, $Y = s(A[S, T^c])$, $E = X + Y$, $\Delta = Y - X = r(S) - c(T)$, and $Q = \sum_{j=1}^n c_j q_j (1 - q_j) = h(S) r(S) < Q_{\max} := H_\ell(\ell + c_\ell x)$. Then:*
1. *$E \le 2 Q < 2 Q_{\max}$.*
2. *If $2 Q_{\max} + \sqrt{c_\ell^2 + c_{\lfloor n/2\rfloor}^2}\, x < 1$, then $|T| = \ell$ and $|\Delta| \le \min(E, \sqrt{2}\, c_\ell x)$.*
3. *With $c_{\min} = 1 - b_1^- > 0$ and $D_{\max} \ge \sqrt{2}\, c_\ell x$,*
   $$Q \ge \begin{cases} E - E^2 / c_{\min}, & E \le D_{\max}, \\ E - (E^2 + D_{\max}^2)/(2 c_{\min}), & E \ge D_{\max}. \end{cases} \tag{4}$$
   *Both branches are strictly concave quadratics in $E$, so verifying (4) $> Q_{\max}$ at the endpoints of $[B, \min(2Q_{\max}, D_{\max})]$ and $[\max(B, D_{\max}), 2Q_{\max}]$ certifies $E < B$.*

*Proof.* (1) $1 - q_j \le 2q_j(1-q_j)$ on $T$ and $q_j < 2q_j(1-q_j)$ on $T^c$. (2) $||T| - \ell| = |u_S - v_T - \Delta| \le E + |u_S| + |v_T| < 2Q_{\max} + \sqrt{c_\ell^2 + c_{\lfloor n/2\rfloor}^2}\,x < 1$ (since $c_{|T|} \le c_{\lfloor n/2 \rfloor}$), so $|T| = \ell$. (3) $Q = X + Y - \sum_{j \in T} c_j(1-q_j)^2 - \sum_{j \notin T} c_j q_j^2 \ge E - (X^2 + Y^2)/c_{\min} = E - (E^2 + \Delta^2)/(2c_{\min})$. $\square$

---

### Lemma 3.4 (Averaged-$(E/2)$ Block Hall Scaling Inequality)
*Let $(U, V)$ be either diagonal block $(S, T)$ ($m = \ell$) or $(S^c, T^c)$ ($m = n - \ell$). For any $I \subseteq U$ ($|I|=i$) and $J \subseteq V$ ($|J|=j$) with $p = i + j - m \ge 1$:*
$$s(A[I, J]) \ge p - \frac{E}{2} + \frac{1}{2}\Big(\varepsilon_r(I) - \varepsilon_r(U \setminus I) + \varepsilon_c(J) - \varepsilon_c(V \setminus J)\Big). \tag{5}$$
*Consequently:*
1. *(1-variable form):* With $K_m(i,j) := \frac{C_u}{2p}\sqrt{\big(m - \frac{(2i-m)^2}{n}\big) + \big(m - \frac{(2j-m)^2}{n}\big)}$,
   $$\operatorname{per}(A[U, V]) \ge \gamma_m \left(1 - \max_{i+j-m=p\ge 1}\Big(\frac{E}{2p} + K_m(i, j)\, x\Big)\right)_+^m. \tag{6}$$
2. *(Orthogonal-decomposition form, used for $n = 5$):* Decomposing $u$ orthogonally into $u_S$, $u_S^\perp$ (zero-sum on $S$), and $u_{S^c}^\perp$ (zero-sum on $S^c$), and similarly for $v$, with $p_{\text{blk}} = \sqrt{\|u_U^\perp\|_2^2 + \|v_V^\perp\|_2^2}/C_u$, the Hall scaling loss on $U \times V$ is at most
   $$L_{\text{Hall}}(U, V) \le \max_{i+j-m=p\ge 1}\left(\frac{E}{2p} - \frac{2i-m}{2mp} u_U - \frac{2j-m}{2mp} v_V + \frac{C_u}{p}\sqrt{\frac{i(m-i) + j(m-j)}{m}}\, p_{\text{blk}}\right). \tag{7}$$

*Proof.* Averaging $r(I) \le s(A[I, J]) + c(V \setminus J) + Y$ and $c(J) \le s(A[I, J]) + r(U \setminus I) + X$ gives (5) (and identically on $(S^c, T^c)$ with $X, Y$ swapped). Applying Cauchy–Schwarz and the doubly-superstochastic permanent bound (Cheon–Wanless 2012, Lemma 2.2) together with van der Waerden's theorem (Egorychev 1981; Falikman 1981) yields (6) and (7). $\square$

---

### Lemma 3.5 (Path Spectral Gap, Exact $\overline{M}$, and One-Line Analytic Variance Bound)
*If every sweep cut $S_j$ satisfies $h(S_j) \ge H_{\ell_j}$, then with $w_j = H_{\ell_j} \pi(S_j) \ge H_{\ell_j}(\ell_j - c_{\ell_j} x)/n > 0$:*
$$(1 - \theta) \operatorname{Var}_\pi(f) \ge \sum_{j=1}^{n-1} w_j d_j^2, \qquad \operatorname{Var}_\pi(f) = \sum_{q,r=1}^{n-1} d_q d_r\, \pi(L_{\min(q,r)})\big(1 - \pi(L_{\max(q,r)})\big). \tag{8}$$
*Consequently:*
1. *(One-line analytic bound, used for all $n \ge 12$):*
   $$1 - \theta \ge \frac{4}{\sum_{j=1}^{n-1} w_j^{-1}}. \tag{9}$$
2. *(Exact entrywise $\overline{M}$ $LDL^T$ certificate, used for $5 \le n \le 11$):* For $1 \le q \le r \le n - 1$, let $a = r(L_q) \le a_{\max} := q + c_q x$, $b = r(L_r^c) \le b_{\max} := (n - r) + c_{n-r} x$, and $a + b = n - r(L_r \setminus L_q) \le s_{\max} := n - (r - q) + c_{r-q} x$. Maximizing $ab/n^2$ over this polytope gives an exact entrywise upper bound $\overline{M}_{qr} \ge \pi(L_q)(1 - \pi(L_r))$. If $\operatorname{diag}(w_1,\dots,w_{n-1}) - \lambda_{\text{ub}} \overline{M} \succ 0$ (where $\lambda_{\text{ub}} \ge 1 - \theta$ from (2)), then (8) is contradicted.

*Proof.* Since $d_j \ge 0$, $(\sum_{j=i}^{k-1} d_j)^2 \ge \sum_{j=i}^{k-1} d_j^2$, so the Dirichlet form satisfies
$$(1 - \theta)\operatorname{Var}_\pi(f) = \sum_{i < k} \pi_i \widehat{K}_{ik}\left(\sum_{j=i}^{k-1} d_j\right)^2 \ge \sum_{i < k} \pi_i \widehat{K}_{ik}\sum_{j=i}^{k-1} d_j^2 = \sum_{j=1}^{n-1} d_j^2\, Q(S_j, S_j^c) \ge \sum_{j=1}^{n-1} w_j d_j^2.$$
For (9), since $0 \le \pi(L_q) \le \pi(L_r) \le 1$ for $q \le r$, we have $\pi(L_q)(1 - \pi(L_r)) \le \pi(L_q)(1 - \pi(L_q)) \le \frac{1}{4}$ for every $(q, r)$. Therefore, by Cauchy–Schwarz,
$$\operatorname{Var}_\pi(f) \le \frac{1}{4}\left(\sum_{j=1}^{n-1} d_j\right)^2 \le \frac{1}{4}\left(\sum_{j=1}^{n-1} w_j^{-1}\right)\left(\sum_{j=1}^{n-1} w_j d_j^2\right).$$
Dividing by $\sum_{j=1}^{n-1} w_j d_j^2 > 0$ (as $f$ is nonconstant) gives (9). Part (2) follows immediately since $d_q d_r \ge 0$. $\square$

---

## 4. Closed-Form Elementary Analytic Theorem for ALL $n \ge 12$

### Lemma 4.1 (Four Elementary Monotonicity Facts)
*For every integer $n \ge 12$ and every $1 \le \ell \le n - 1$:*
1. *$\gamma_{n+1}/\gamma_n = (1 + 1/n)^{-n} < 1/2$, so $\gamma_n \le \gamma_{12} = \frac{1925}{35831808} < 5.373 \times 10^{-5}$.*
2. *Both $n^3 \gamma_n$ and $n^{3/2}\sqrt{\gamma_n}$ are strictly decreasing in $n \ge 4$, since $\frac{(n+1)^3 \gamma_{n+1}}{n^3 \gamma_n} = (1 + 1/n)^{-(n-3)} < 1$.*
3. *The permanent-splitting ratio satisfies*
   $$\frac{\gamma_n}{\gamma_\ell \gamma_{n-\ell}} = \binom{n}{\ell}\left(\frac{\ell}{n}\right)^\ell\left(1 - \frac{\ell}{n}\right)^{n-\ell} \le \left(1 - \frac{1}{n}\right)^{n-1} \le \left(\frac{11}{12}\right)^{11} < 0.38401.$$
4. *For any $c \in (0, 1)$, $n \mapsto (1 - c/n)^n$ is strictly increasing in $n \ge 1$.*

*Proof.* (1) and (2) are immediate identities. For (3), let $g(k) = (1 + 1/k)^k$, which is strictly increasing in $k \ge 1$ by AM–GM: $(1 + 1/k)^k \cdot 1 < \big(\frac{k(1+1/k)+1}{k+1}\big)^{k+1} = (1 + 1/(k+1))^{k+1}$. For $f_n(\ell) := \gamma_n / (\gamma_\ell \gamma_{n-\ell})$ and $1 \le \ell \le (n-1)/2$, direct cancellation yields $f_n(\ell+1)/f_n(\ell) = g(\ell)/g(n-\ell-1) \le 1$, so $f_n(\ell) \le f_n(1) = 1/g(n-1) \le 1/g(11) = (11/12)^{11}$. For (4), AM–GM gives $(1 - c/n)^n \cdot 1 < \big(\frac{n(1-c/n)+1}{n+1}\big)^{n+1} = (1 - c/(n+1))^{n+1}$. $\square$

---

### Theorem 4.2 (Written analytic argument for $n \ge 12$)
*For every integer $n \ge 12$ and every $A \in \mathcal{K}_n$, $\Phi(A) \le 2 - \gamma_n$, with equality if and only if $A = U_n$.*

*Proof.* Suppose for contradiction that $A \ne U_n$ is a global maximizer of $\Phi$ on $\mathcal{K}_n$ ($n \ge 12$). Then $x = \sqrt{d} < \sqrt{\gamma_n} \le \sqrt{\gamma_{12}} < 0.00733$.

1. **Universal constants $b_1^+ = 2\sqrt{\gamma_n}$ and $C_u = 3/2$**:
   Since $b_1^+ \le 2\sqrt{\gamma_{12}} < 0.015 < 1/2$, we have $\log(1 + b_1^+) - b_1^+ \le -\frac{(b_1^+)^2}{2} + \frac{(b_1^+)^3}{3} \le -\frac{(b_1^+)^2}{3} = -\frac{4}{3}\gamma_n$, whereas $\log(1 - \gamma_n) \ge -\frac{\gamma_n}{1 - \gamma_n} > -\frac{4}{3}\gamma_n$ (as $\gamma_n < 1/4$). Using $(1 - b_1^+/(n-1))^{n-1} \le e^{-b_1^+}$, this proves $(1 + b_1^+)(1 - b_1^+/(n-1))^{n-1} < 1 - \gamma_n$. Moreover,
   $$\frac{-\log(1 - \gamma_n)/\gamma_n}{h(b_1^+)} \le \frac{1/(1 - \gamma_{12})}{\frac{1}{2} - \frac{2\sqrt{\gamma_{12}}}{3}} < 2.03 < \frac{9}{4} = C_u^2.$$
   For the lower marginal bound in Lemma 3.2 take also $b_1^-=2\sqrt{\gamma_n}$. For $b=b_1^-$, $\log(1-b)+b\le-b^2/2=-2\gamma_n$ and $(n-1)\log(1+b/(n-1))\le b$, giving the required strict lower-side exclusion. Thus Lemma 3.2 holds with $C_u = 3/2$ for every $n \ge 12$.

2. **Half-cut check ($|S_j| = \min(j, n-j)$)**:
   For any $k$, $c_k x \le \frac{3}{2}\sqrt{\frac{n}{4}}\sqrt{\gamma_n} = \frac{3}{4}\sqrt{n \gamma_n} \le \frac{3}{4}\sqrt{12\gamma_{12}} < 0.02 < \frac{1}{2}$, so $\lfloor n/2 \rfloor + 1 - c_{\lfloor n/2 \rfloor + 1} x > n/2$.

3. **Explicit conductance schedule $H_\ell = \frac{1}{2\ell n}$ ($1 \le \ell \le \lfloor n/2 \rfloor$)**:
   Suppose some sweep cut $S$ of size $\ell$ has $h(S) < H_\ell = \frac{1}{2\ell n}$. Since $c_\ell / \ell = C_u \sqrt{(n-\ell)/(n\ell)} \le C_u = 3/2$, we have $Q_{\max} = H_\ell(\ell + c_\ell x) \le \frac{1}{2n}(1 + \frac{3}{2}\sqrt{\gamma_{12}})$.
   - **$|T| = \ell$ check**: $2Q_{\max} + \sqrt{c_\ell^2 + c_{\lfloor n/2\rfloor}^2}\,x \le \frac{1}{12}(1 + \frac{3}{2}\sqrt{\gamma_{12}}) + \frac{3}{2}\sqrt{6\gamma_{12}} < 0.112 < 1$, so $|T| = \ell$ by Lemma 3.3(2).
   - **Block Hall permanent contradiction**: For either block of size $m \in \{\ell, n-\ell\}$ and any $i+j-m=p \ge 1$, $K_m(i,j) \le \frac{C_u}{2}\sqrt{2m} \le \frac{3}{2\sqrt{2}}\sqrt{n}$. Using $E \le 2 Q_{\max}$, the Hall scaling loss (6) satisfies
     $$n \cdot L_{\max} \le n Q_{\max} + \frac{3}{2\sqrt{2}} n^{3/2}\sqrt{\gamma_n} \le \frac{1}{2}\left(1 + \frac{3}{2}\sqrt{\gamma_{12}}\right) + \frac{3}{2\sqrt{2}} 12^{3/2}\sqrt{\gamma_{12}} < 0.83.$$
     By Lemma 4.1(4) and Lemma 4.1(3),
     $$(1 - L_{\max})^n \ge \left(1 - \frac{0.83}{n}\right)^n \ge \left(1 - \frac{0.83}{12}\right)^{12} > 0.4231 > 0.38401 > \left(\frac{11}{12}\right)^{11} \ge \frac{\gamma_n}{\gamma_\ell \gamma_{n-\ell}}.$$
     Hence $P = \operatorname{per}(A) \ge \operatorname{per}(A[S, T])\operatorname{per}(A[S^c, T^c]) \ge \gamma_\ell \gamma_{n-\ell}(1 - L_{\max})^n > \gamma_n > \gamma_n - d$, contradicting (1).

4. **Spectral gap contradiction**:
   Therefore every sweep cut $S_j$ satisfies $h(S_j) \ge H_{\ell_j} = \frac{1}{2\ell_j n}$. Consequently,
   $$w_j \ge \frac{1}{2\ell_j n}\cdot \frac{\ell_j - c_{\ell_j} x}{n} \ge \frac{1}{2n^2}\left(1 - \frac{3}{2}\sqrt{\gamma_{12}}\right) > \frac{9}{20 n^2}.$$
   By Lemma 3.5(1),
   $$1 - \theta \ge \frac{4}{\sum_{j=1}^{n-1} w_j^{-1}} > \frac{4}{(n-1)\cdot \frac{20 n^2}{9}} > \frac{9}{5 n^3}.$$
   On the other hand, by Lemma 3.1 and Lemma 4.1(2),
   $$1 - \theta < 2\gamma_n \le \frac{2 \cdot 12^3 \gamma_{12}}{n^3} < \frac{0.186}{n^3} < \frac{1.8}{n^3} = \frac{9}{5 n^3},$$
   a contradiction (by nearly a factor of $10$). Every base-case rational inequality at $n = 12$ is independently verified over exact $\mathbb{Q}$ in `verify_analytic_n_ge_12.py`. $\square$

---

## 5. Certified Resolution of the Finite Range $5 \le n \le 11$

### Theorem 5.1 ($6 \le n \le 11$ — Exact Arithmetic over $\mathbb{Q}$)
*Dittert's Conjecture holds for every integer $6 \le n \le 11$, with unique maximizer $A = U_n$.*

*Proof.* Verified by `verify_n6_to_n11.py` using strictly exact `fractions.Fraction` arithmetic (zero floating-point operations in any proof check) and the exact entrywise variance upper bound $\overline{M}_{qr}$ from Lemma 3.5(2):
- **$7 \le n \le 11$**: Constant rational conductance thresholds $H_\ell \in \mathbb{Q}$, simple leakage $E \le 2Q_{\max}$, Averaged-$(E/2)$ Hall block permanent bound (6), and exact rational $LDL^T$ pivots (minimum pivot $\ge 4.505 \times 10^{-3}$ across all five dimensions).
- **$n = 6$**: 24 contiguous rational subintervals of $[0, x_{\max}]$ ($x_{\max}^2 \ge \gamma_6$), concave quadratic leakage bound (4), Averaged-$(E/2)$ Hall block bound (6), and exact rational $LDL^T$ pivots (minimum pivot $3.319 \times 10^{-3}$). $\square$

---

### Theorem 5.2 ($n = 5$ — Concave Inductive Dittert Block Bounds + Hardware Directed Rounding)
*Dittert's Conjecture holds for $n = 5$, with unique maximizer $A = U_5$.*

*Proof.* For $n = 5$ and any block $A[U, V]$ of order $m \in \{1, 2, 3, 4\}$, let $s(E) = m + \frac{u_U + v_V - E}{2}$, $E_r(E) = \frac{E + u_U - v_V}{2}$, $E_c(E) = \frac{E - u_U + v_V}{2}$. Since Dittert's Conjecture is **already proved self-contained in Theorems 2.1–2.2 for all $m \in \{1, 2, 3, 4\}$**, scaling $\widetilde{X} = \frac{m}{s} A[U, V] \in \mathcal{K}_m$ and applying Weierstrass's product inequality yields $\operatorname{per}(A[U, V]) = s(E)$ for $m = 1$ and, for $m \in \{2, 3, 4\}$:
$$\operatorname{per}(A[U, V]) \ge g_m(E) := \left(\prod_{i \in U} r_i\right)\left(1 - \frac{E_r(E)}{r_{\min}}\right) + \left(\prod_{j \in V} c_j\right)\left(1 - \frac{E_c(E)}{c_{\min}}\right) - (2 - \gamma_m)\left(\frac{s(E)}{m}\right)^m,$$
with $\prod_{i \in U} r_i \ge (1 - \rho)/(1 - u_U/(5-m))^{5-m}$ and $\prod_{i \in U} r_i \le ((m + u_U)/m)^m$. Because $g_m''(E) = -\frac{(2-\gamma_m)(m-1)}{4m}(s(E)/m)^{m-2} \le 0$ whenever $s(E) > 0$, $g_m(E)$ is **concave** in $E$, so $\operatorname{per}(A[U, V]) \ge \min(g_m(E_L), g_m(E_R))_+$ on any interval $E \in [E_L, E_R]$.

Combining this hybrid bound $\max(\text{Hall (7)}, \text{Concave Inductive Dittert})$ with the concave quadratic leakage bound (4) and exact $\overline{M}_{qr}$ interval $LDL^T$, `verify_n5.cpp` (compiled with `g++ -O2 -frounding-math -fopenmp -std=c++17`, global hardware `FE_UPWARD` rounding self-tested on every thread) certifies all 56 contiguous subintervals covering $[0, 0.196] \supset [0, \sqrt{\gamma_5}]$ via exhaustive directed-rounding branch-and-bound (1,119,240 boxes total, zero uncertified boxes, minimum $LDL^T$ pivot $6.944 \times 10^{-5}$) in 0.23s. $\square$

---

## 6. Main Theorem and Reproducibility Summary

### Main theorem candidate (all dimensions)
*For every integer $n \ge 1$ and every $A \in \mathcal{K}_n$,*
$$\Phi(A) = \prod_{i=1}^n r_i + \prod_{j=1}^n c_j - \operatorname{per}(A) \le 2 - \frac{n!}{n^n},$$
*with equality if and only if $A = n^{-1} J_n$.*

### End-to-End Verification (`bash reproduce.sh`)

| Range | Method | Verifier | Exactness | Runtime |
|---|---|---|---|---|
| $n = 1, 2$ | Direct elementary identity | Theorem 2.1 (pen & paper) | Analytic | — |
| $n = 3, 4$ | 4-block $G_n$-invariant constrained SOS | `verify_n3_n4.py` + `cert_n3.json`, `cert_n4.json` | exact $\mathbb{Q}$ / $\mathbb{Z}$ (zero float) | 0.43s |
| $n = 5$ | Spectral exclusion + Concave Inductive Dittert | `verify_n5.cpp` | Hardware `FE_UPWARD` interval arithmetic | 0.23s |
| $6 \le n \le 11$ | Spectral exclusion + Averaged-$(E/2)$ Hall + exact $\overline{M}$ | `verify_n6_to_n11.py` | exact $\mathbb{Q}$ (zero float) | 0.51s |
| All $n \ge 12$ | Closed-form monotone analytic theorem | Theorem 4.2 + `verify_analytic_n_ge_12.py` | Analytic + exact $\mathbb{Q}$ base check | 0.04s |

---

## References

- Cheon, G.-S., & Wanless, I. M. (2012). Some results towards the Dittert conjecture on permanents. *Linear Algebra Appl.* 436, 791–801.
- Dai, X., Deng, W., Shi, Y., Wu, T., & Yang, Y. (2026). A Proof of the Dittert Conjecture via Boundary Rigidity. `arXiv:2610.10545v1`.
- Egorychev, G. P. (1981). The solution of van der Waerden's problem for permanents. *Soviet Math. Dokl.* 23, 619–622.
- Falikman, D. I. (1981). Proof of the van der Waerden conjecture regarding the permanent of a doubly stochastic matrix. *Math. Notes* 29, 475–479.
- Hwang, S.-G. (1986). A note on a conjecture on permanents. *Linear Algebra Appl.* 76, 31–44.
- Hwang, S.-G. (1987). On a conjecture of E. Dittert. *Linear Algebra Appl.* 95, 161–169.
- Kafidov, B. (2026). Dittert's conjecture in dimension 16 via a joint-deficit scaling lemma. `arXiv:2607.19439v1`.
- Li, J., Xiong, B., & Yang, Z. (2026). A Proof of the Dittert Conjecture in Dimension 4 via an Exact Constrained Sum-of-Squares Certificate. `arXiv:2607.29191v2`.
- Minc, H. (1983). Theory of permanents 1978–1981. *Linear and Multilinear Algebra* 12, 227–263.
- Pang, Z. (2026). Proof of Dittert's conjecture for dimensions $n \ge 17$. `arXiv:2606.01531v2`.
- Sinkhorn, R. (1984). A problem related to the van der Waerden permanent theorem. *Linear and Multilinear Algebra* 16, 167–173.
- Zhan, X. (2008). Open problems in matrix theory. *Proc. 4th ICCM*, Vol. I, 367–382.


## Independent verification and limitations

The source computational suite was independently rerun without changing its ten original files. For dimensions 3 and 4, 495 and 3,876 exact quartic coefficients matched with zero residual and all eight diagonal-dominance PSD residual checks passed. Dimension 5 passed directed-rounding checks across 56 contiguous subintervals and 1,119,240 branch-and-bound boxes, with minimum reported pivot 6.944e-5. Dimension 6 passed 24 exact rational intervals, and dimensions 7–11 passed the exact rational constant-threshold checks. The supplied all-large-dimensions arithmetic checker also passed its exact rational base inequalities.

These are source-code replays, not independent certification of every reduction, interval program, or prior theorem. In particular, the n=5 run uses IEEE-754 upward rounding under the specified compiler flags, not kernel-checked integer certificates. The included Lean project separately checks the elementary dimension-two bound and equality, explicit scalar deficit/eigenvalue, leakage, covariance, Hall and spectral-gap implications, and exact rational dimension-12 anchors. It does not formalize the full polynomial SOS certificates, matrix multiplier/reversibility argument, finite spectral programs, all-n monotonicity, or the cited structural and permanent theorems. The alternative all-dimensional proof remains written plus computational and is not a completely kernel-verified theorem. The entire analytic-to-program correspondence and external priority are not established by a passing run.

## AI disclosure

AI was used for the mathematical investigation, original proof drafting, computational certificate generation and checking, formal proof code, and manuscript drafting and audit at the author's direction. The independently replayed scopes and remaining written-proof and source-code obligations are stated above. Independent human expert review of the complete argument is not documented.
