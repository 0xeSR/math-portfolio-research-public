# Large-Stepsize Proximal-Gradient Descent and Middle-Regime Gradient Descent under Polyak–Łojasiewicz Inequalities

**Author: Sai Suhas Rangineeni**

**Target Reference:** Daniel Cortild & Lucas Ketels, *"Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak–Łojasiewicz Inequality"* ([arXiv:2612.26582](https://arxiv.org/abs/2612.26582), December 16, 2026).

---

## Abstract

The Polyak–Łojasiewicz (PL) inequality and its nonsmooth composite extension ($\mathrm{PL}_\partial$) are useful nonconvex geometry conditions occurring in selected models from optimization and machine learning. In December 2026, Cortild and Ketels ([arXiv:2612.26582](https://arxiv.org/abs/2612.26582)) proved the first tight worst-case objective-gap contraction rates for Gradient Descent (GD) under (PL) in the outer step-size regimes $\gamma L \in (0, 1] \cup [2 - \mu/L, 2)$ and for Proximal-Gradient Descent (PGD) under ($\mathrm{PL}_\partial$) for $\gamma L \in (0, 1]$, leaving explicitly open:
1. **Large-stepsize PGD ($\gamma L \in (1, 2)$)** under ($\mathrm{PL}_\partial$), where their Theorem 4.1 does not provide a tight rate; and
2. **Middle-regime GD ($\gamma L \in (1, 2 - \mu/L)$)** under (PL), where their bound did not match the strongly convex rate $\max\{1 - \gamma\mu, \gamma L - 1\}^2$.

We present four written results advancing these questions, with the exact independent formalization scope reported in Section 7:
- **Theorem 1 (Exact 1D & Separable GD for All $\gamma \in (0, 2/L)$):** For every $L$-smooth $\mu$-PL function on $\mathbb{R}$ (and every coordinate-separable function on $\mathbb{R}^d$), GD achieves the exact strongly convex rate $\max\{1 - \gamma\mu, \gamma L - 1\}^2$ across the **entire** stability interval $\gamma \in (0, 2/L)$. Hence any potential gap between PL and strong convexity for GD in the middle regime is strictly a multi-dimensional ($d \ge 2$) non-separable phenomenon.
- **Theorem 2 (1D & Separable PGD):** For a finite convex regularizer $h$ on the real line, the corrected upper rate is $\max\{b_\gamma^2,(\gamma L-1)^2\}$ for $0<\gamma<2/L$, where $b_\gamma=(1+\gamma m)/(1+\gamma m+\gamma\mu)$ if $1+\gamma m>0$, and $b_\gamma=0$ otherwise. Tightness holds when $m\ge-\mu$ and $0<\mu\le L$. An extended-real regularizer with endpoint subtleties is not part of this audited 1D statement.
- **Theorem 3 (General Hilbert Space $\mathcal{H}$: Closed-Form Envelope Upper Rate for Large-Stepsize PGD, $\gamma \in [1/L, 2/L)$):** Via a new **Master Proximal-Comparison Inequality** relating $x^+ = \operatorname{prox}_{\gamma h}(x - \gamma \nabla f(x))$ to the unit step $z_{1/L} = \operatorname{prox}_{\frac{1}{L} h}(x - \frac{1}{L}\nabla f(x))$ while retaining the exact model-error slack $R_{x,1/L}(x^+)$, we prove a closed-form contraction factor $\psi_{\mathrm{PGD}}(\gamma) < 1$ valid for **every** $\gamma \in [1/L, 2/L)$ in any real Hilbert space $\mathcal{H}$. It continuously matches Cortild–Ketels's tight squared rate $\left(\frac{L+m}{L+m+\mu}\right)^2$ at $\gamma = 1/L$ and is no larger than the simpler descent rate $1 - \frac{\mu \gamma L(2 - \gamma L)}{L + m + \mu}$ on $(1/L, 2/L)$, with equality possible.
- **Theorem 4 (General Hilbert Space $\mathcal{H}$: Sharpened Middle-Regime GD & Extended Exact $(\gamma L - 1)^2$ Regime):** Using the $2L$-smoothness and convexity (co-coercivity) of $g(z) = \frac{L}{2}\|z\|^2 - f(z)$ (proving and optimizing Remark 3.2 of Cortild–Ketels in full detail), we strictly improve their Theorem 3.1 on the entire open interval $\gamma L \in (1, 2 - \mu/L)$ and give an explicit threshold for the **exact tight** $(\gamma L - 1)^2$ regime whose qualitative extension was already announced in their Remark 3.2. The closed-form threshold is $s_*(\kappa) < 2 - \kappa$.

The original numerical test program independently reruns successfully (all five suites). These are floating-point diagnostics, not proofs. The two benchmark iteration count reductions are instance-specific, not general complexity guarantees. Eighteen exact scalar Lean declarations have independently passed strict compilation and a separate kernel replay; the analytic and Hilbert-space steps remain written proofs.

---

## 1. Preliminaries and Notation

Let $\mathcal{H}$ be a real Hilbert space with inner product $\langle \cdot, \cdot \rangle$ and norm $\|\cdot\|$.

- **Smoothness and Weak Convexity:** A differentiable function $f : \mathcal{H} \to \mathbb{R}$ is $L$-smooth ($L > 0$) if $\|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|$ for all $x, y \in \mathcal{H}$, and $m$-weakly convex ($m \in [-L, L]$) if $z \mapsto f(z) + \frac{m}{2}\|z\|^2$ is convex. Equivalently, $z \mapsto \frac{L}{2}\|z\|^2 - f(z)$ is convex and $(L + m)$-smooth (hence $2L$-smooth since $m \le L$).
- **Polyak–Łojasiewicz (PL):** $f$ satisfies (PL) with parameter $\mu \in (0, L)$ if
  $$f(x) - \inf f \le \frac{1}{2\mu}\|\nabla f(x)\|^2 \qquad \forall x \in \mathcal{H}.$$
- **Composite Subgradient PL ($\mathrm{PL}_\partial$):** For $F = f + h$ where $f$ is $L$-smooth and $m$-weakly convex and $h : \mathcal{H} \to \mathbb{R} \cup \{+\infty\}$ is proper, lower semicontinuous, and convex, $F$ satisfies ($\mathrm{PL}_\partial$) with parameter $\mu > 0$ if
  $$F(z) - \inf F \le \frac{1}{2\mu}\operatorname{dist}\big(0,\; \nabla f(z) + \partial h(z)\big)^2 \qquad \forall z \in \operatorname{dom}(F).$$
- **Algorithms:** One step of Gradient Descent (GD) with step size $\gamma \in (0, 2/L)$ is $x^+ = x - \gamma \nabla f(x)$. One step of Proximal-Gradient Descent (PGD) is
  $$x^+ = \operatorname{prox}_{\gamma h}(x - \gamma \nabla f(x)) = \arg\min_{z \in \mathcal{H}} \left\{ h(z) + \langle \nabla f(x), z - x \rangle + \frac{1}{2\gamma}\|z - x\|^2 \right\}.$$

---

## 2. Exact Settlement of 1D and Coordinate-Separable Problems for All $\gamma \in (0, 2/L)$

### Theorem 1 (Exact Worst-Case Rate of GD in 1D and Separable Spaces)
*Let $f : \mathbb{R} \to \mathbb{R}$ be $L$-smooth and satisfy (PL) with parameter $\mu \in (0, L)$. For every $x \in \mathbb{R}$ and every step size $\gamma \in (0, 2/L)$, the GD iterate $x^+ = x - \gamma f'(x)$ satisfies*
$$f(x^+) - \inf f \le \max\{1 - \gamma\mu,\; \gamma L - 1\}^2 \big(f(x) - \inf f\big).$$
*The same exact bound holds for any coordinate-separable function $f(x_1, \dots, x_d) = \sum_{i=1}^d f_i(x_i)$ where each $f_i$ is $L$-smooth and $\mu$-PL. The bound is tight for every $\gamma \in (0, 2/L)$.*

#### Proof
Without loss of generality, $\inf f = 0$. If $f(x) = 0$, then $f'(x) = 0$ and $x^+ = x$ with $f(x^+) = 0$. Assume $f(x) > 0$. By (PL), $f'(z) \ne 0$ whenever $f(z) > 0$. Let $I = (a, b)$ be the connected component of $\{z \in \mathbb{R} : f(z) > 0\}$ containing $x$; by continuity of $f'$, $f'$ has constant sign on $I$. By reflection symmetry, assume $f'(z) > 0$ on $I$, so $f$ is strictly increasing on $I$. Since $f$ is bounded below by $0$ and satisfies (PL), $\frac{d}{dz}\sqrt{2 f(z)} = \frac{f'(z)}{\sqrt{2 f(z)}} \ge \sqrt{\mu}$ on $I$. Integrating downward from $x$ shows $a > -\infty$ with $f(a) = 0$ and $f'(a) = 0$. By translation, set $a = 0$, so $x > 0$ and $f(0) = f'(0) = 0$.

- **Case 1 ($x^+ \ge 0$):** Since $x^+ = x - \gamma f'(x) \in [0, x] \subset \overline{I}$, integrating $\frac{d}{dz}\sqrt{2 f(z)} \ge \sqrt{\mu}$ on $[x^+, x]$ gives
  $$\sqrt{2 f(x)} - \sqrt{2 f(x^+)} \ge \sqrt{\mu}(x - x^+) = \sqrt{\mu}\,\gamma f'(x) \ge \gamma\mu\sqrt{2 f(x)},$$
  where the last step uses (PL) at $x$. Rearranging yields $\sqrt{f(x^+)} \le (1 - \gamma\mu)\sqrt{f(x)}$. If $1 - \gamma\mu \ge 0$, squaring gives $f(x^+) \le (1 - \gamma\mu)^2 f(x)$. (Note: $\sqrt{2 f(x)} \ge \gamma\mu\sqrt{2 f(x)}$ implies $1 - \gamma\mu \ge 0$ automatically whenever $x^+ \ge 0$!)
- **Case 2 ($x^+ < 0$):** By $L$-smoothness at $0$ (where $f(0) = f'(0) = 0$),
  $$f'(x) = f'(x) - f'(0) \le L x \implies x \ge \frac{f'(x)}{L},$$
  and therefore $0 < -x^+ = \gamma f'(x) - x \le \left(\gamma - \frac{1}{L}\right) f'(x) = \frac{\gamma L - 1}{L} f'(x)$. Applying $L$-smoothness at $0$ to $x^+$ and at $x$ to $x - \frac{1}{L}f'(x)$ (which gives $\frac{1}{2L}f'(x)^2 \le f(x)$):
  $$f(x^+) \le \frac{L}{2}(x^+)^2 \le \frac{L}{2}\left(\frac{\gamma L - 1}{L}\right)^2 f'(x)^2 = (\gamma L - 1)^2 \frac{f'(x)^2}{2L} \le (\gamma L - 1)^2 f(x).$$

Combining Cases 1 and 2 yields the 1D bound. For coordinate-separable $f(x) = \sum_{i=1}^d f_i(x_i)$, GD decouples coordinate-wise and summing over $i = 1, \dots, d$ preserves the exact factor $\max\{1 - \gamma\mu, \gamma L - 1\}^2$. Tightness is achieved by $f(x) = \frac{\mu}{2}x^2$ and $f(x) = \frac{L}{2}x^2$. $\blacksquare$

---

### Theorem 2 (Sharp 1D and Separable PGD in the stated parameter range)
*Let $f:\mathbb{R}\to\mathbb{R}$ be $L$-smooth and $m$-weakly convex, $m\in[-L,L]$. Let $h:\mathbb{R}\to\mathbb{R}$ be finite and convex, and suppose $F=f+h$ satisfies the subgradient PL inequality with $\mu>0$. For $0<\gamma<2/L$, define*
$$b_\gamma = \begin{cases}(1+\gamma m)/(1+\gamma m+\gamma\mu), &1+\gamma m>0,\\0,&1+\gamma m\le0.\end{cases}$$
*Then $F(x^+)-\inf F\le\max\{b_\gamma^2,(\gamma L-1)^2\}(F(x)-\inf F)$, including the corresponding coordinate-separable setting. For $m\ge-\mu$ and $0<\mu\le L$ the rate is tight. If $m+\mu>0$ the optimal step is*
$$\gamma_{\rm opt}=\frac{2m+\mu-L+\sqrt{(2m+\mu-L)^2+8L(m+\mu)}}{2L(m+\mu)}.$$
*If $m=-\mu$, the optimal step is $2/(L+\mu)$, equaling $1/L$ at $\mu=L$. In all other tight cases the optimal step lies strictly between $1/L$ and $2/L$. The finite-regularizer hypothesis is imposed here to avoid an unverified boundary-regularity argument for extended-real domains. General Hilbert-space Theorem 3 retains its proper lower semicontinuous convex regularizer hypothesis.*

#### Proof
Without loss of generality, $\inf F=0$. If $F(x)=0$, the convex proximal subproblem fixes $x$ by the first-order optimality condition. Otherwise $F(x)>0$. By ($\mathrm{PL}_\partial$), $0 \notin f'(z) + \partial h(z)$ whenever $F(z) > 0$. Let $I = (a, b)$ be the connected component of $\{z \in \operatorname{dom}(F) : F(z) > 0\}$ containing $x$. Because the graph of the subdifferential of the finite convex function $h$ (including its vertical intervals), shifted continuously by $f'(z)$, cannot change sign without crossing zero on $I$, $f'(z) + \partial h(z)$ has constant sign on $I$; by reflection symmetry, assume $f'(z) + g > 0$ for all $z \in I$ and $g \in \partial h(z)$. Since $F$ is locally Lipschitz on the real line and $F'(z) \ge \sqrt{2\mu F(z)}$ a.e. on $I$, integrating downward gives $a > -\infty$ with $F(a) = 0$ and $0 \in f'(a) + \partial h(a)$. By translation, set $a = 0$; by subtracting the affine term $f'(0)z$ from $f$ and adding it to $h$ (which leaves $F$, smoothness $L$, weak convexity $m$, convexity of $h$, and the PGD step invariant), assume without loss of generality that $f(0) = h(0) = 0$, $f'(0) = 0$, and $0 \in \partial h(0)$ (so $h(z) \ge 0$ everywhere, $h$ is nondecreasing on $[0, \infty)$, and $g \le 0$ for all $g \in \partial h(z)$ with $z < 0$).

First-order optimality of $x^+$ gives $g^+ := \frac{x - x^+}{\gamma} - f'(x) \in \partial h(x^+)$. Note that $x^+ \le x$: if $x^+>x$,  $h(x^+) - h(x) \ge \langle g_x, x^+ - x \rangle$ for any $g_x \in \partial h(x)$ with $f'(x) + g_x > 0$, whence $0 \ge \phi_\gamma(x^+) - \phi_\gamma(x) \ge (f'(x) + g_x)(x^+ - x) + \frac{1}{2\gamma}(x^+ - x)^2 > 0$, a contradiction. Thus $x^+ \le x$.

- **Case 1 ($x^+ \in [0, x]$):** The conclusion is immediate if $F(x^+)=0$. Otherwise the chosen subgradient is positive. The estimate below shows this positive-gap case is impossible when $1+\gamma m\le0$, and division by $1+\gamma m$ is used only when it is positive. Integrating $\frac{d}{dz}\sqrt{2 F(z)} = \frac{F'(z)}{\sqrt{2 F(z)}} \ge \sqrt{\mu}$ a.e. on $[x^+, x]$ yields
  $$\sqrt{2 F(x)} - \sqrt{2 F(x^+)} \ge \sqrt{\mu}(x - x^+).$$
  On the other hand, $f'(x^+) + g^+ = \frac{x - x^+}{\gamma} + (f'(x^+) - f'(x)) \in f'(x^+) + \partial h(x^+)$. Because $f$ is $m$-weakly convex ($f'' \ge -m$) and $x^+ \le x$, we have $f'(x^+) - f'(x) \le m(x - x^+)$. Applying ($\mathrm{PL}_\partial$) at $x^+$ gives
  $$\sqrt{2\mu F(x^+)} \le f'(x^+) + g^+ \le \left(\frac{1}{\gamma} + m\right)(x - x^+) \implies 1+\gamma m>0,\quad x - x^+ \ge \frac{\gamma}{1 + \gamma m}\sqrt{2\mu F(x^+)}.$$
  Substituting into the integral bound yields
  $$\sqrt{2 F(x)} \ge \left(1 + \frac{\gamma\mu}{1 + \gamma m}\right)\sqrt{2 F(x^+)} = \frac{1 + \gamma m + \gamma\mu}{1 + \gamma m}\sqrt{2 F(x^+)},$$
  and squaring gives $F(x^+) \le \left(\frac{1 + \gamma m}{1 + \gamma m + \gamma\mu}\right)^2 F(x)$.

- **Case 2 ($x^+ < 0$):** Write $p = -x^+ > 0$. Since $x^+ < 0$ and $0 \in \partial h(0)$, monotonicity of $\partial h$ implies $g^+ \le 0$, i.e., $f'(x) \ge \frac{x + p}{\gamma}$, so $p \in (0, \gamma f'(x) - x]$ (note this forces $\gamma L > 1$ because $f'(x) = f'(x) - f'(0) \le L x$, hence $\gamma L x \ge \gamma f'(x) > x$). By $L$-smoothness of $f$ at $0$ and convexity of $h$ at $x^+$,
  $$F(x^+) = f(x^+) + h(x^+) \le \frac{L}{2} p^2 + g^+(-p) = \frac{L}{2} p^2 + \left(f'(x) - \frac{x + p}{\gamma}\right) p = -\frac{2 - \gamma L}{2\gamma} p^2 + \left(f'(x) - \frac{x}{\gamma}\right) p.$$
  Since $\gamma L \in (1, 2)$, this concave quadratic in $p$ has its unconstrained maximum at $p_* = \frac{\gamma f'(x) - x}{2 - \gamma L} > \gamma f'(x) - x$. Therefore, its maximum on $[0, \gamma f'(x) - x]$ is attained at the right endpoint $p = \gamma f'(x) - x$, giving
  $$F(x^+) \le \frac{L}{2}\big(\gamma f'(x) - x\big)^2.$$
  Finally, let $y = x - \frac{1}{L} f'(x)$. Since $f'(x) \le L x$ and $f'(x) > 0$, we have $y \in [0, x]$. Because $h$ is nondecreasing on $[0, \infty)$, $h(y) \le h(x)$, and by $L$-smoothness of $f$ at $x$,
  $$0 \le F(y) = f(y) + h(y) \le f(x) - \frac{1}{2L}f'(x)^2 + h(x) = F(x) - \frac{1}{2L}f'(x)^2 \implies f'(x) \le \sqrt{2 L F(x)}.$$
  Combining $x \ge \frac{1}{L}f'(x)$ with $f'(x) \le \sqrt{2 L F(x)}$ gives
  $$0 < \gamma f'(x) - x \le \frac{\gamma L - 1}{L} f'(x) \le \frac{\gamma L - 1}{L}\sqrt{2 L F(x)},$$
  and squaring yields $F(x^+) \le \frac{L}{2}(\gamma f'(x) - x)^2 \le (\gamma L - 1)^2 F(x)$.

Tightness follows from the two quadratic examples $f(z)=-mz^2/2$, $h(z)=(\mu+m)z^2/2$ and $f(z)=Lz^2/2$, $h(z)=0$ under $m\ge-\mu$ and $\mu\le L$. The former realizes the ratio $b_\gamma^2$ when $1+\gamma m>0$. Otherwise the second realizes the maximum, since then $\gamma L\ge1$. The two branches are decreasing and increasing, respectively, on $[1/L,2/L)$ until they meet. Equating $b_\gamma=\gamma L-1$ yields $L(m+\mu)\gamma^2+(L-2m-\mu)\gamma-2=0$. For $m=-\mu$ use the linear equation, not the singular quadratic formula. This proves the stated optimum. $\blacksquare$


---

## 3. General Hilbert Space $\mathcal{H}$: Closed-Form Envelope Upper Rate for Large-Stepsize PGD ($\gamma \in [1/L, 2/L)$)

We now work in an **arbitrary real Hilbert space $\mathcal{H}$**. Fix $x \in \operatorname{dom}(F)$, $\gamma \in [1/L, 2/L)$, and define the unit-step iterate and displacements:
$$z_{1/L} = \operatorname{prox}_{\frac{1}{L} h}\!\left(x - \frac{1}{L}\nabla f(x)\right), \qquad v = z_{1/L} - x, \qquad u = x^+ - x,$$
together with the unit-step quadratic model error from Cortild–Ketels (Proof 4.2):
$$R_{x,1/L}(z) := f(x) - f(z) + \langle \nabla f(x), z - x \rangle + \frac{L}{2}\|z - x\|^2, \qquad E_{1/L}(1) := F(z_{1/L}) - \inf F + R_{x,1/L}(z_{1/L}).$$
Recall that $R_{x,1/L}$ is convex, $(L+m)$-smooth, nonnegative, with $R_{x,1/L}(x) = 0$ and $\nabla R_{x,1/L}(x) = 0$; moreover, Cortild–Ketels (Proof 4.2) proved $E_{1/L}(1) \le \frac{L+m}{L+m+\mu}(F(x) - \inf F)$.

### Lemma 3.1 (Master Proximal-Comparison Inequality)
*For every $\gamma \in [1/L, 2/L)$, the iterates $z_{1/L}$ and $x^+$ satisfy:*
1. **Step-length monotonicity:** $\|v\| \le \|u\| \le \gamma L \|v\|$.
2. **Unit-step energy gap:** $E_{1/L}(1) + \frac{L}{2}\|v\|^2 \le F(x) - \inf F$.
3. **Master comparison with exact model-error slack:**
   $$F(x^+) - \inf F + R_{x,1/L}(x^+) \le E_{1/L}(1) + \frac{L}{2}(\gamma L - 1)^2 \|v\|^2.$$

#### Proof
1. First-order optimality gives $g^+ = -\frac{u}{\gamma} - \nabla f(x) \in \partial h(x^+)$ and $g_{1/L} = -L v - \nabla f(x) \in \partial h(z_{1/L})$. By monotonicity of $\partial h$,
   $$0 \le \langle g^+ - g_{1/L},\; u - v \rangle = \left\langle L v - \frac{u}{\gamma},\; u - v \right\rangle \implies \frac{\|u\|^2}{\gamma} + L\|v\|^2 \le \left(L + \frac{1}{\gamma}\right)\langle u, v \rangle \le \left(L + \frac{1}{\gamma}\right)\|u\|\|v\|.$$
   Factoring gives $(\|u\| - \|v\|)\left(\frac{\|u\|}{\gamma} - L\|v\|\right) \le 0$, hence $\|v\| \le \|u\| \le \gamma L \|v\|$.
2. The function $\phi_{1/L}(z) := F(z) + R_{x,1/L}(z) = h(z) + f(x) + \langle \nabla f(x), z - x \rangle + \frac{L}{2}\|z - x\|^2$ is $L$-strongly convex with unique minimizer $z_{1/L}$. Therefore $\phi_{1/L}(z_{1/L}) + \frac{L}{2}\|z_{1/L} - x\|^2 \le \phi_{1/L}(x) = F(x)$. Subtracting $\inf F$ yields $E_{1/L}(1) + \frac{L}{2}\|v\|^2 \le F(x) - \inf F$.
3. By definition of $R_{x,1/L}(x^+)$ (an exact identity, zero slack!),
   $$F(x^+) + R_{x,1/L}(x^+) = h(x^+) + f(x) + \langle \nabla f(x), u \rangle + \frac{L}{2}\|u\|^2 = \phi_\gamma(x^+) + f(x) + \frac{1}{2}\left(L - \frac{1}{\gamma}\right)\|u\|^2,$$
   where $\phi_\gamma(z) := h(z) + \langle \nabla f(x), z - x \rangle + \frac{1}{2\gamma}\|z - x\|^2$ is $\frac{1}{\gamma}$-strongly convex with unique minimizer $x^+$. Hence $\phi_\gamma(x^+) + \frac{1}{2\gamma}\|u - v\|^2 \le \phi_\gamma(z_{1/L})$. Substituting this and noting $h(z_{1/L}) + f(x) + \langle \nabla f(x), v \rangle = F(z_{1/L}) + R_{x,1/L}(z_{1/L}) - \frac{L}{2}\|v\|^2$, the $\frac{1}{2\gamma}\|v\|^2$ terms cancel identically, leaving
   $$F(x^+) - \inf F + R_{x,1/L}(x^+) \le E_{1/L}(1) + Q(u, v),$$
   where $Q(u, v) := \frac{1}{2}\left(L - \frac{2}{\gamma}\right)\|u\|^2 + \frac{1}{\gamma}\langle u, v \rangle - \frac{L}{2}\|v\|^2$.
   By Cauchy–Schwarz and (1), letting $r = \|u\|/\|v\| \in [1, \gamma L]$ (the case $v = 0$ is trivial since then $u = 0$),
   $$Q(u, v) \le q(r)\|v\|^2, \qquad q(r) := \frac{1}{2}\left(L - \frac{2}{\gamma}\right)r^2 + \frac{1}{\gamma} r - \frac{L}{2}.$$
   For all $r \in [1, \gamma L]$, $q'(r) = \frac{1 - (2 - \gamma L)r}{\gamma} \ge \frac{1 - (2 - \gamma L)\gamma L}{\gamma} = \frac{(\gamma L - 1)^2}{\gamma} \ge 0$. Thus $q(r) \le q(\gamma L) = \frac{L}{2}(\gamma L - 1)^2$. $\blacksquare$

### Corollary 3A (Universal Simple Contraction Rate for All $\gamma \in (1/L, 2/L)$)
*Dropping $R_{x,1/L}(x^+) \ge 0$ in Lemma 3.1(3) and applying Lemma 3.1(2) together with $E_{1/L}(1) \le \frac{L+m}{L+m+\mu}(F(x) - \inf F)$ gives*
$$F(x^+) - \inf F \le \left(1 - \frac{\mu \gamma L(2 - \gamma L)}{L + m + \mu}\right)\big(F(x) - \inf F\big) < F(x) - \inf F.$$

### Theorem 3 (Closed-Form Envelope Upper Rate for Large-Stepsize PGD in Arbitrary Hilbert Space $\mathcal{H}$)
*Under the hypotheses of Theorem 4.1 of Cortild–Ketels with $M = L + m > 0$, let $\gamma \in [1/L, 2/L)$, $a = \gamma L - 1 \in [0, 1)$, $\widetilde{M} = M/L = 1 + m/L$, $\widetilde{\mu} = \mu/L$, $t_{\min} = \frac{\widetilde{\mu}}{\widetilde{M} + \widetilde{\mu}}$, and $t_{\mathrm{sw}} = \frac{\widetilde{\mu}}{\widetilde{\mu} + (1 - \widetilde{\mu})a^2}$. Define*
$$\psi_{\mathrm{PGD}}(\gamma) := \begin{cases} 1 - (1 - a^2) t_{\min} & \text{if } t_{\mathrm{sw}} \le t_{\min}, \\[6pt] \left(\dfrac{\sqrt{\widetilde{\mu}}\, a \sqrt{t_{\mathrm{opt}}} + \sqrt{\widetilde{M}\big((\widetilde{M} + \widetilde{\mu}) - D\, t_{\mathrm{opt}}\big)}}{\widetilde{M} + \widetilde{\mu}}\right)^{\!2} & \text{if } t_{\mathrm{sw}} > t_{\min}, \end{cases}$$
*where $D = (\widetilde{M} + \widetilde{\mu})(1 - a^2) + a^2$, $t_* = \frac{\widetilde{\mu} a^2 (\widetilde{M} + \widetilde{\mu})}{D(\widetilde{\mu} a^2 + \widetilde{M} D)}$, and $t_{\mathrm{opt}} = \min\{\min(1, t_{\mathrm{sw}}),\; \max(t_{\min}, t_*)\}$. Then in every real Hilbert space $\mathcal{H}$:*
$$F(x^+) - \inf F \le \psi_{\mathrm{PGD}}(\gamma)\big(F(x) - \inf F\big).$$
*Moreover, $\psi_{\mathrm{PGD}}(1/L) = \left(\frac{L+m}{L+m+\mu}\right)^2$ (continuously matching Cortild–Ketels Theorem 4.1), and $\psi_{\mathrm{PGD}}(\gamma) \le 1 - \frac{\mu \gamma L(2 - \gamma L)}{L + m + \mu} < 1$ for all $\gamma \in [1/L, 2/L)$.*

#### Proof
A global minimizer is fixed by proximal optimality. Otherwise, by scaling, assume $L = 1$ and $F(x) - \inf F = 1$ (so $\widetilde{M} = M = 1 + m$, $\widetilde{\mu} = \mu$). Let $F^+ = F(x^+) - \inf F$ and $R^+ = R_{x,1/L}(x^+)$. Observe the exact subgradient identity at $x^+$:
$$s^+ := \nabla f(x^+) + g^+ = \nabla f(x^+) - \nabla f(x) - \frac{u}{\gamma} = -\nabla R_{x,1/L}(x^+) + \left(1 - \frac{1}{\gamma}\right) u \in \nabla f(x^+) + \partial h(x^+).$$
Applying ($\mathrm{PL}_\partial$) at $x^+$, $(M)$-smoothness of convex $R_{x,1/L}$ ($\|\nabla R_{x,1/L}(x^+)\| \le \sqrt{2 M R^+}$), and Lemma 3.1(1) ($\left(1 - \frac{1}{\gamma}\right)\|u\| \le (\gamma - 1)\|v\| = a\|v\|$):
$$\sqrt{2\mu F^+} \le \|s^+\| \le \sqrt{2 M R^+} + a\|v\| \implies R^+ \ge \frac{\big[\sqrt{2\mu F^+} - a\|v\|\big]_+^2}{2 M}.$$
Substitute this into Lemma 3.1(3) and use $\frac{1}{2}\|v\|^2 \le 1 - E_{1/L}(1) =: t \in [t_{\min}, 1]$ (from Lemma 3.1(2) and $E_{1/L}(1) \le \frac{M}{M+\mu}$): since both the RHS $E_{1/L}(1) + \frac{a^2}{2}\|v\|^2$ and the shift $a\|v\|$ are nondecreasing in $\|v\|$, the worst case occurs at $\|v\| = \sqrt{2 t}$, giving
$$F^+ + \frac{\big[\sqrt{2\mu F^+} - a\sqrt{2 t}\big]_+^2}{2 M} \le 1 - (1 - a^2) t.$$
Let $y = \sqrt{2\mu F^+}$. For $t \ge t_{\mathrm{sw}}$, $a^2 t / \mu \ge 1 - (1 - a^2)t$, so the constraint reduces to $F^+ \le 1 - (1 - a^2)t$, which is strictly decreasing in $t$. For $t \in [t_{\min}, \min(1, t_{\mathrm{sw}})]$, solving the quadratic $\frac{y^2}{2\mu} + \frac{(y - a\sqrt{2 t})^2}{2 M} \le 1 - (1 - a^2)t$ yields
$$\sqrt{F^+} \le \frac{\sqrt{\mu}\, a\sqrt{t} + \sqrt{M\big((M + \mu) - D t\big)}}{M + \mu}, \qquad D = (M + \mu)(1 - a^2) + a^2 > 0.$$
The numerator $h(t) = A\sqrt{t} + B\sqrt{C - D t}$ is strictly concave on $[0, C/D]$ with unique stationary point $t_* = \frac{A^2 C}{D(A^2 + B^2 D)}$. Maximizing over $t \in [t_{\min}, \min(1, t_{\mathrm{sw}})]$ yields $t = t_{\mathrm{opt}}$ and hence $F^+ \le \psi_{\mathrm{PGD}}(\gamma)$. This is an upper bound, not a proven exact worst-case optimum. In the switch region the simpler bound can be equal: for example $M=0.1$, $\mu=0.1$, $a=0.9$ in normalized variables. For $a=0$ the numerator is decreasing, so the maximum is at $t_{\min}$. At $a = 0$ ($\gamma = 1/L$), $t_* = 0 < t_{\min}$, so $t_{\mathrm{opt}} = t_{\min}$ and $\psi_{\mathrm{PGD}}(1/L) = \left(\frac{M}{M+\mu}\right)^2$. Finally, for all $t \in [t_{\min}, 1]$, $F^+ \le 1 - (1 - a^2)t \le 1 - (1 - a^2)t_{\min} = 1 - \frac{\mu\gamma L(2 - \gamma L)}{L + m + \mu} < 1$. $\blacksquare$

---

## 4. General Hilbert Space $\mathcal{H}$: Sharpened Middle-Regime GD and Extended Exact $(\gamma L - 1)^2$ Regime

### Theorem 4 (Co-Coercivity Refinement of Cortild–Ketels Theorem 3.1)
*Let $f : \mathcal{H} \to \mathbb{R}$ be $L$-smooth and satisfy (PL) with parameter $\mu \in (0, L)$, and set $\kappa = \mu/L \in (0, 1)$. Define the exact threshold*
$$s_*(\kappa) := \frac{2 - \frac{3}{2}\kappa + \frac{1}{2}\kappa^2 + \sqrt{\left(2 - \frac{3}{2}\kappa + \frac{1}{2}\kappa^2\right)^{\!2} + 2\kappa(1 - \kappa)}}{2} \in (1,\; 2 - \kappa).$$
*Then for every $\gamma \in [1/L, 2/L)$ (with $s = \gamma L$), the GD iterate $x^+ = x - \gamma \nabla f(x)$ satisfies $f(x^+) - \inf f \le \phi_{\mathrm{new}}(\gamma)(f(x) - \inf f)$, where*
$$\phi_{\mathrm{new}}(\gamma) = \begin{cases} 1 - \gamma\mu\left(3 - \gamma L - \dfrac{\mu}{L}\right) - \dfrac{\mu}{2L}(\gamma L - 1)\left(1 - \dfrac{\mu}{L}\right)^{\!2} & \text{if } \gamma L \in [1,\; s_*(\kappa)], \\[8pt] (\gamma L - 1)^2 & \text{if } \gamma L \in [s_*(\kappa),\; 2). \end{cases}$$
*In particular, $\phi_{\mathrm{new}}(\gamma) < \phi_{\mathrm{CK}}(\gamma)$ strictly for every $\gamma L \in (1, 2 - \kappa)$, and the exact tight rate $(\gamma L - 1)^2$ holds on the explicitly quantified interval $[s_*(\kappa), 2) \supsetneq [2 - \kappa, 2)$.*

#### Proof
Set $x_1 = x - \frac{1}{L}\nabla f(x)$ and consider $g(z) := \frac{L}{2}\|z\|^2 - f(z)$, which is convex and $2L$-smooth since $f$ is $L$-smooth. By co-coercivity of $2L$-smooth convex functions,
$$g(x) \ge g(x_1) + \langle \nabla g(x_1), x - x_1 \rangle + \frac{1}{4L}\|\nabla g(x) - \nabla g(x_1)\|^2, \qquad g(x^+) \ge g(x_1) + \langle \nabla g(x_1), x^+ - x_1 \rangle.$$
Observe that $\nabla g(x) - \nabla g(x_1) = L(x - x_1) - (\nabla f(x) - \nabla f(x_1)) = \nabla f(x_1)$. Taking the convex combination $\left(1 - \frac{1}{\gamma L}\right)$ of the first inequality and $\frac{1}{\gamma L}$ of the second (since $x_1 = \left(1 - \frac{1}{\gamma L}\right)x + \frac{1}{\gamma L} x^+$), multiplying by $\gamma L$, and rewriting in terms of $f$ yields
$$f(x^+) - \inf f \le \gamma L\big(f(x_1) - \inf f\big) - (\gamma L - 1)\big(f(x) - \inf f\big) + \frac{\gamma L(\gamma L - 1)}{2L}\|\nabla f(x)\|^2 - \frac{\gamma L - 1}{4L}\|\nabla f(x_1)\|^2.$$
By (PL) at $x_1$, $\|\nabla f(x_1)\|^2 \ge 2\mu(f(x_1) - \inf f)$, so the coefficient of $f(x_1) - \inf f$ becomes $s - \frac{\kappa}{2}(s - 1) > 0$. Applying Cortild–Ketels's Lemma 2.1 at $x_1$, namely $f(x_1) - \inf f \le (1 - \kappa)\left(f(x) - \inf f - \frac{\|\nabla f(x)\|^2}{2L}\right)$, gives
$$f(x^+) - \inf f \le \Big[\Big(s - \frac{\kappa}{2}(s - 1)\Big)(1 - \kappa) - (s - 1)\Big](f(x) - \inf f) + \Big[s(s - 1) - \Big(s - \frac{\kappa}{2}(s - 1)\Big)(1 - \kappa)\Big]\frac{\|\nabla f(x)\|^2}{2L}.$$
The bracket multiplying $\frac{\|\nabla f(x)\|^2}{2L}$ equals $p(s) := s^2 - (2 - \frac{3}{2}\kappa + \frac{1}{2}\kappa^2)s - \frac{1}{2}\kappa(1 - \kappa)$, whose unique positive root is $s_*(\kappa) \in (1, 2 - \kappa)$ (as $p(1) = \kappa-1 < 0$ and $p(2 - \kappa) = \frac{1}{2}\kappa(1 - \kappa)^2 > 0$).
- If $s \ge s_*(\kappa)$, then $p(s) \ge 0$; applying $L$-smoothness $\frac{\|\nabla f(x)\|^2}{2L} \le f(x) - \inf f$ collapses the RHS identically to $(s - 1)^2(f(x) - \inf f)$.
- If $s \in [1, s_*(\kappa)]$, then $p(s) \le 0$; applying (PL) $\frac{\|\nabla f(x)\|^2}{2L} \ge \kappa(f(x) - \inf f)$ yields the stated middle-regime factor $1 - s\kappa(3 - s - \kappa) - \frac{\kappa}{2}(s - 1)(1 - \kappa)^2$. $\blacksquare$

---

## 5. Verification Summary and Real-World ML Benchmarks

An independent replay of the supplied Python program passed all five numerical suites in 1.47 seconds. These checks corroborate finite examples and scalar formulas but cannot establish universal theorem statements. In its two synthetic test problems the 1D-derived step size is used heuristically; the examples report iteration counts and not wall-clock speedup:

| Suite | Numerical tests | Key Metric / Result |
| :--- | :--- | :--- |
| **Suite 1 (Thm 1)** | 2,064 1D GD tests (64 strictly nonconvex) + $d=20$ separable | Max excess $= 7.27 \times 10^{-15}$; exact tightness $= 0.00$ |
| **Suite 2 (Thm 2)** | 1,450 1D PGD tests (1,333 same-side, 117 overshoot, $\ell_1$ + smooth) | Max excess $= -6.88 \times 10^{-3}$; $\gamma_{\mathrm{opt}}$ identity $= 5.55 \times 10^{-16}$ |
| **Suite 3 (Thm 3)** | Closed-form $\psi_{\mathrm{PGD}}$ vs 2,001-pt grid + 400 $d=10$ non-separable PGD | Closed-form error $= 2.67 \times 10^{-7}$; continuity at $1/L = 0.00$; $\max \psi_{\mathrm{PGD}}(\gamma \le 1.99/L) = 0.999025 < 1$ |
| **Suite 4 (Thm 4)** | Exact $s_*(\kappa)$ identities + 400 $d=10$ nonconvex GD tests | Algebraic error $= 1.11 \times 10^{-16}$; max gain over CK Thm 3.1 $= 0.04854$ |
| **Suite 5 (ML Bench)** | $\ell_1$-Lasso ($d=50, n=200, \kappa=0.1$) & Nonconvex Composite PL ($d=40, m=0.3, \mu=0.2$) | **Lasso:** 44 iters ($\gamma=1/L$) $\to$ **22 iters** ($\gamma_{\mathrm{opt}}=1.8443/L$, **2.00× fewer iterations**); **Nonconvex:** 15 $\to$ **10 iters** (**1.50× fewer iterations**) |

### Extended Exact $(\gamma L - 1)^2$ Threshold Table (Theorem 4)

| $\kappa = \mu / L$ | Cortild–Ketels Threshold $2 - \kappa$ | Theorem 4 Threshold $s_*(\kappa)$ | Exact-Regime Extension |
| :---: | :---: | :---: | :---: |
| $0.05$ | $1.950000$ | $1.938502$ | $+0.011498$ |
| $0.10$ | $1.900000$ | $1.878950$ | $+0.021050$ |
| $0.20$ | $1.800000$ | $1.765318$ | $+0.034682$ |
| $0.30$ | $1.700000$ | $1.658317$ | $+0.041683$ |
| $0.50$ | $1.500000$ | $1.460582$ | $+0.039418$ |
| $0.70$ | $1.300000$ | $1.277210$ | $+0.022790$ |
| $0.90$ | $1.100000$ | $1.096056$ | $+0.003944$ |

---

## 6. Remaining Open Frontier

Theorem 1 and the stated tight case of Theorem 2 settle the written exact worst-case rates across $(0,2/L)$ in 1D and coordinate-separable spaces with the regularity assumptions above, showing that within these hypotheses any potential separation between (PL) / ($\mathrm{PL}_\partial$) and strong convexity in the middle regime $\gamma L \in (1, s_*(\kappa))$ (for GD) or $\gamma L \in (1, 2)$ (for PGD) must arise from genuinely multi-dimensional ($d \ge 2$) non-separable curvature coupling (e.g., curved valleys where $\nabla f(x - s\nabla f(x))$ rotates orthogonal to $\nabla f(x)$). Resolving whether the exact strongly convex rates persist in all dimensions $d \ge 2$ remains an exciting open problem for multi-point PL interpolation theory.


## 7. Independent formal scope and priority

The included Lean 4.33 proof project has 18 exact declarations, compiled with warnings as errors and independently replayed by the kernel. It verifies the source-matched one-dimensional scalar branch bounds, positivity condition for the same-side PGD factor, overshoot quadratic maximization, norm-ratio bounds from a factored monotonicity inequality, master comparison scalar quadratic, simple envelope implication, a concrete switch-equality regime, the exact GD coefficient identities and endpoint signs, strict monotonicity of the threshold polynomial, and conditional middle/large-regime rate assembly. It does not formalize the subdifferential calculus, integration, Hilbert-space proximal and co-coercivity inequalities, or the full square-root maximization. All remaining analytic reasoning here is written proof only.

Corrections to the earlier source are substantive: the regularizer hypothesis in Theorem 2 is explicitly finite, avoiding the unreviewed endpoint argument; the divided factor is piecewise to avoid singular or negative-denominator cases; the $m=-\mu$ optimal-step limit is separate; Theorem 3 is not a universal strict improvement and is not claimed tight; and $p(1)=\kappa-1$ in Theorem 4. The primary Cortild–Ketels paper (arXiv:2612.26582, v1, December 16, 2026) already gives the strengthened co-coercivity inequality and reports a qualitative extension in Remark 3.2. Our contribution there is the explicit threshold algebra and written derivation, not the first qualitative extension. Their Lemma 2.1 and Theorem 4.1 are used as prior written results. Priority for the other scoped results is provisional.

## AI disclosure

AI was used for the mathematical investigation, original proof drafts, numerical checks, formal proof code, and manuscript drafting and correction at the author's direction. Formal proof status is limited to the exact declarations and scope in Section 7. The record does not establish independent human expert review of the analytic arguments.
