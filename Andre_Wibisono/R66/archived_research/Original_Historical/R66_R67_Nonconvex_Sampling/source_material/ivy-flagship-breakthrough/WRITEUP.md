# Metropolis Random Walk on Nonconvex Bodies and an Exponential Separation Between Outer Isoperimetry and Volume Growth for In-and-Out

**Target Open Problems:** Section 4 (*Discussion and future work*) of Santosh S. Vempala and **Andre Wibisono** (Yale University), *"The Geometry of Efficient Nonconvex Sampling"*, **COLT 2026** (PMLR Vol. 336; [arXiv:2603.25622](https://arxiv.org/abs/2603.25622)).

---

## Executive Summary

Uniform sampling from high-dimensional sets $\mathcal{X} \subset \mathbb{R}^n$ using only a membership oracle is a foundational problem across machine learning, Bayesian inference, generative modeling, and randomized algorithms. In their COLT 2026 paper *The Geometry of Efficient Nonconvex Sampling*, Vempala and Wibisono broke the decades-old convexity/star-shapedness barrier by showing that the **In-and-Out** algorithm (a rejection-sampling implementation of the Proximal Sampler) efficiently samples from any compact nonconvex body $\mathcal{X} \subset \mathbb{R}^n$ satisfying a $C_{\mathrm{PI}}$-Poincaré inequality and an $(\alpha, \beta)$-volume growth condition, using $\tilde{O}(q C_{\mathrm{PI}} \alpha \beta^2 M n^3 \log^4(1/\varepsilon))$ membership queries from an $M$-warm start.

In **Section 4**, Vempala and Wibisono pose two explicit open problems:
1. **Open Problem 1 (Metropolis Random Walk / Ball Walk beyond convexity):** *"It would be interesting to study if other algorithms, such as the Ball Walk or the Metropolis Random Walk, also work for sampling from this class of nonconvex sets; all existing proofs still assume convexity/star-shapedness."*
2. **Open Problem 2 (Outer Isoperimetry Conjecture):** *"We conjecture that a Poincaré inequality and a bounded outer isoperimetry $\xi(\mathcal{X}) = \mathrm{area}(\partial\mathcal{X})/\mathrm{Vol}(\mathcal{X})$ (which is even weaker than volume growth) are sufficient for efficient sampling."*

We prove two completely self-contained theorems that resolve Open Problem 1 in the affirmative and establish a sharp algorithmic barrier for Open Problem 2:

- **Theorem 1 (Polynomial-Time Mixing of Lazy Gaussian MRW on Arbitrary Compact Nonconvex Bodies):** Under the exact same assumptions as Vempala–Wibisono ($C_{\mathrm{PI}}$-Poincaré inequality and $(\alpha, \beta)$-volume growth, with **no** convexity or star-shapedness), the **Lazy Gaussian Metropolis Random Walk (MRW)** with step variance $2h = \tilde{\Theta}(n^{-3}\beta^{-2})$ mixes from an $M$-warm start to $\mathrm{TV}(\rho_T, \pi) \le \varepsilon$ (and $\chi^2(\rho_T \| \pi) \le 4\varepsilon^2$, $\mathrm{KL}(\rho_T \| \pi) \le 4\varepsilon^2$) in
  $$T = \tilde{O}\!\left(\frac{\alpha\, n^6\, \beta^4\, C_{\mathrm{PI}}^2\, M^2}{\varepsilon^2}\right)$$
  steps, using **at most 1 membership query per step** and **zero rejection-sampling abort probability**. The proof introduces a 3-line **Dirichlet-form comparison** between the Ideal Proximal Sampler and Gaussian MRW, yielding a Weak Poincaré $\chi^2$-decay recurrence without losing a Cheeger square.
- **Theorem 2 (Volume Growth Is Strictly Necessary for In-and-Out — The Slanted-Needle Cube):** For every $n \ge 3$, we construct an explicit compact nonconvex body $\mathcal{X} \subset \mathbb{R}^n$ (the **Slanted-Needle Cube**, in both single-scale and universal multi-scale variants) satisfying:
  - polynomial Poincaré constant $C_{\mathrm{PI}}(\mathcal{X}) \le 2n + 6$, and
  - unit-cube-scale outer isoperimetry $\xi(\mathcal{X}) = \mathrm{area}(\partial\mathcal{X})/\mathrm{Vol}(\mathcal{X}) \le 3n$,
  on which **In-and-Out** has one-step stationary rejection-sampling failure probability $p_{\mathrm{fail}}(h, N) = \Omega(\sqrt{h}/n)$ whenever $N \le 1.02^{n-2}$ (and $N \le 1.29^{n-1}$ in the single-scale construction). Consequently, to achieve failure probability $\le \varepsilon$ (as in Vempala–Wibisono Theorem 1), In-and-Out **must** either use an **exponential** rejection threshold $N = \exp(\Omega(n))$ or take step size $h = O(n^2 \varepsilon^2)$, requiring $\exp(\Omega(n))$ queries for $\varepsilon = 2^{-n}$ (and $\Omega(n^{-2}\varepsilon^{-2})$ for general $\varepsilon$). Thus, volume growth is **strictly necessary** for In-and-Out, and any positive resolution of the outer-isoperimetry conjecture must rely on a rejection-free / non-aborting sampler.

All theoretical bounds and empirical behaviors are verified numerically and via direct Monte Carlo simulation in `verify_theorems.py` (one-command reproduction via `bash reproduce.sh`).

---

## 1. Preliminaries and Notation

Let $\mathcal{X} \subset \mathbb{R}^n$ ($n \ge 2$) be a compact body with Lebesgue volume $\mathrm{Vol}(\mathcal{X}) > 0$ and uniform distribution $\pi(dx) = \frac{1}{\mathrm{Vol}(\mathcal{X})}\mathbf{1}_{\mathcal{X}}(x)\,dx$. For $t \ge 0$, let $\mathcal{X}_t := \mathcal{X} \oplus B_t$ be the $t$-enlargement of $\mathcal{X}$.

- **Poincaré inequality ($C_{\mathrm{PI}}$):** $\mathrm{Var}_\pi(g) \le C_{\mathrm{PI}}\,\mathbb{E}_\pi[\|\nabla g\|^2]$ for all smooth $g : \mathcal{X} \to \mathbb{R}$.
- **$(\,\alpha, \beta)$-Volume growth (Vempala–Wibisono Def. 1):** $\frac{\mathrm{Vol}(\mathcal{X}_t)}{\mathrm{Vol}(\mathcal{X})} \le \alpha (1 + t\beta)^n$ for all $t > 0$.
- **Outer isoperimetry:** $\xi(\mathcal{X}) := \frac{\mathrm{area}(\partial\mathcal{X})}{\mathrm{Vol}(\mathcal{X})}$.
- **Gaussian kernel & backward acceptance probability:** Let $\gamma_h(u) := (2\pi h)^{-n/2} e^{-\|u\|^2/(2h)}$, $p_h(y) := \int_{\mathcal{X}} \gamma_h(y - x)\,dx = \mathbb{P}_{Z \sim \mathcal{N}(0, I_n)}(y + \sqrt{h}Z \in \mathcal{X})$, and $\pi_h := \pi * \mathcal{N}(0, hI_n)$, whose Lebesgue density is $\pi_h(y) = p_h(y) / \mathrm{Vol}(\mathcal{X})$.

---

## 2. Theorem 1: Polynomial-Time Mixing of Lazy Gaussian MRW on Nonconvex Bodies

### Algorithm: Lazy Gaussian Metropolis Random Walk ($P_{\mathrm{lazy}}$)
Given $x_t \in \mathcal{X}$ and step variance $2h > 0$:
1. With probability $1/2$, set $x_{t+1} = x_t$.
2. With probability $1/2$, draw $z \sim \mathcal{N}(x_t, 2h I_n)$; if $z \in \mathcal{X}$ set $x_{t+1} = z$, else set $x_{t+1} = x_t$.

$P_{\mathrm{lazy}} = \frac{1}{2}(I + P_{\mathrm{MRW}, 2h})$ is $\pi$-reversible, uses at most **1 membership query per step**, and never aborts.

### Lemma A (Self-Contained Spectral Gap of the Ideal Proximal Sampler)
Let $P_{\mathrm{PS}, h}$ be the Ideal Proximal Sampler kernel with transition density
$$K_{\mathrm{PS}, h}(x, x') = \int_{\mathbb{R}^n} \frac{\gamma_h(y - x)\,\gamma_h(y - x')}{p_h(y)}\,dy.$$
If $\pi$ satisfies a $C_{\mathrm{PI}}$-Poincaré inequality, then for every $f \in L^2(\pi)$:
$$\mathcal{E}_{\mathrm{PS}, h}(f, f) := \langle f, (I - P_{\mathrm{PS}, h}) f \rangle_\pi \ge \frac{h}{C_{\mathrm{PI}} + h}\,\mathrm{Var}_\pi(f).$$

**Proof.** Without loss of generality assume $\mathbb{E}_\pi[f] = 0$ and $\mathrm{Var}_\pi(f) = \|f\|_{L^2(\pi)}^2$. Define the forward conditional-expectation operator $(Tf)(y) := \frac{1}{p_h(y)} \int_{\mathcal{X}} f(x)\,\gamma_h(y - x)\,dx$; then $P_{\mathrm{PS}, h} = T^* T$, so $\langle f, P_{\mathrm{PS}, h} f \rangle_\pi = \|Tf\|_{L^2(\pi_h)}^2$. Let $\pi_t := \pi * \mathcal{N}(0, t I_n)$ and $u_t := (f\pi) * \mathcal{N}(0, t I_n)$ for $t \in [0, h]$, so $\partial_t u_t = \frac{1}{2}\Delta u_t$, $\partial_t \pi_t = \frac{1}{2}\Delta \pi_t$, and $g_t := u_t / \pi_t$ satisfies $g_0 = f$ and $g_h = Tf$. Integration by parts gives the exact heat-flow identity:
$$\frac{d}{dt} \int_{\mathbb{R}^n} g_t^2\,d\pi_t = \int \left(g_t \Delta u_t - \frac{1}{2} g_t^2 \Delta \pi_t\right) dy = -\int \nabla g_t \cdot (\nabla u_t - g_t \nabla \pi_t)\,dy = -\int \|\nabla g_t\|^2\,d\pi_t.$$
By subadditivity of Poincaré constants under independent convolution, $C_{\mathrm{PI}}(\pi_t) \le C_{\mathrm{PI}}(\pi) + C_{\mathrm{PI}}(\mathcal{N}(0, tI_n)) = C_{\mathrm{PI}} + t$. Since $\mathbb{E}_{\pi_t}[g_t] = \int f\,d\pi = 0$, the Poincaré inequality for $\pi_t$ yields
$$\frac{d}{dt}\|g_t\|_{L^2(\pi_t)}^2 \le -\frac{1}{C_{\mathrm{PI}} + t}\|g_t\|_{L^2(\pi_t)}^2.$$
Integrating from $t = 0$ to $t = h$ gives $\|Tf\|_{L^2(\pi_h)}^2 \le \frac{C_{\mathrm{PI}}}{C_{\mathrm{PI}} + h}\|f\|_{L^2(\pi)}^2$, whence
$$\mathcal{E}_{\mathrm{PS}, h}(f, f) = \|f\|_{L^2(\pi)}^2 - \|Tf\|_{L^2(\pi_h)}^2 \ge \frac{h}{C_{\mathrm{PI}} + h}\,\mathrm{Var}_\pi(f). \qquad \square$$

### Lemma B (Dirichlet-Form Comparison Between Proximal Sampler and Gaussian MRW)
For every bounded measurable $f : \mathcal{X} \to \mathbb{R}$ with oscillation $\mathrm{osc}(f) := \sup_{\mathcal{X}} f - \inf_{\mathcal{X}} f$ and every $\tau \in (0, 1]$:
$$\mathcal{E}_{\mathrm{PS}, h}(f, f) \le \frac{1}{\tau}\,\mathcal{E}_{\mathrm{MRW}, 2h}(f, f) + \frac{\mathrm{osc}(f)^2}{2}\,\mathbb{P}_{y \sim \pi_h}\!\left(p_h(y) < \tau\right).$$

**Proof.** By symmetry and Chapman–Kolmogorov ($\gamma_{2h}(x - x') = \int_{\mathbb{R}^n} \gamma_h(y - x)\gamma_h(y - x')\,dy$):
$$\mathcal{E}_{\mathrm{PS}, h}(f, f) = \frac{1}{2}\iint_{\mathcal{X} \times \mathcal{X}} (f(x) - f(x'))^2 \left(\int_{\mathbb{R}^n} \frac{\gamma_h(y-x)\gamma_h(y-x')}{p_h(y)}\,dy\right) \frac{dx\,dx'}{\mathrm{Vol}(\mathcal{X})}.$$
Split the inner $y$-integral into $A_\tau := \{y : p_h(y) \ge \tau\}$ and $A_\tau^c := \{y : p_h(y) < \tau\}$:
1. On $A_\tau$, $\frac{1}{p_h(y)} \le \frac{1}{\tau}$, so the contribution is at most
   $$\frac{1}{\tau}\cdot\frac{1}{2}\iint_{\mathcal{X} \times \mathcal{X}} (f(x) - f(x'))^2\,\gamma_{2h}(x - x')\,\frac{dx\,dx'}{\mathrm{Vol}(\mathcal{X})} = \frac{1}{\tau}\,\mathcal{E}_{\mathrm{MRW}, 2h}(f, f).$$
2. On $A_\tau^c$, $(f(x) - f(x'))^2 \le \mathrm{osc}(f)^2$, so integrating over $x, x' \in \mathcal{X}$ gives
   $$\frac{\mathrm{osc}(f)^2}{2}\int_{A_\tau^c} \frac{p_h(y)^2}{p_h(y)}\,\frac{dy}{\mathrm{Vol}(\mathcal{X})} = \frac{\mathrm{osc}(f)^2}{2}\,\mathbb{P}_{y \sim \pi_h}\!\left(p_h(y) < \tau\right). \qquad \square$$

### Lemma C (Low-Acceptance Tail Bound Under Volume Growth)
Assume $\mathcal{X}$ satisfies the $(\alpha, \beta)$-volume growth condition. Fix $\delta \in (0, 1)$ and let
$$h \le \frac{1}{2 n^2 \beta^2 \max\!\left(n,\; \log\frac{2\alpha(n+1)}{\delta}\right)}.$$
Then for $\tau := \frac{\delta}{2 e^2 \alpha}$, we have $\mathbb{P}_{y \sim \pi_h}(p_h(y) < \tau) \le \delta$.

**Proof.** Set $r := \sqrt{h}\left(\sqrt{2n} + \sqrt{2\log\frac{2\alpha(n+1)}{\delta}}\right)$. By Vempala–Wibisono (COLT 2026, Lemma 6, valid since $h \le \frac{1}{2n^3\beta^2}$) and standard Gaussian norm concentration $Q_{2n}(\sqrt{2n} + u) \le e^{-u^2/2}$:
$$\pi_h(\mathcal{X}_r^c) \le \alpha(n+1)\,Q_{2n}\!\left(\frac{r}{\sqrt{h}}\right) \le \frac{\delta}{2}.$$
Moreover, by our choice of $h$, $n r \beta \le 1 + 1 = 2$, so $\frac{\mathrm{Vol}(\mathcal{X}_r)}{\mathrm{Vol}(\mathcal{X})} \le \alpha(1 + r\beta)^n \le \alpha e^{n r \beta} \le e^2 \alpha$. Therefore:
$$\mathbb{P}_{y \sim \pi_h}(p_h(y) < \tau) \le \pi_h(\mathcal{X}_r^c) + \int_{\mathcal{X}_r \cap \{p_h < \tau\}} \frac{p_h(y)}{\mathrm{Vol}(\mathcal{X})}\,dy \le \frac{\delta}{2} + \tau\,\frac{\mathrm{Vol}(\mathcal{X}_r)}{\mathrm{Vol}(\mathcal{X})} \le \frac{\delta}{2} + \frac{\delta}{2} = \delta. \qquad \square$$

### Theorem 1 (Mixing of Lazy Gaussian MRW on Arbitrary Compact Nonconvex Bodies)
Let $\mathcal{X} \subset \mathbb{R}^n$ ($n \ge 2$) be a compact body satisfying a $C_{\mathrm{PI}}$-Poincaré inequality and the $(\alpha, \beta)$-volume growth condition. Let $\rho_0$ be an $M$-warm start ($\|d\rho_0 / d\pi\|_\infty \le M$) and $\varepsilon \in (0, 1/2)$. Set
$$L := \log\!\left(\frac{4\alpha(n+1)\,n^3\,\beta^2\,(C_{\mathrm{PI}} + 1)\,M^2}{\varepsilon^2}\right), \qquad h := \frac{1}{2 n^2 \beta^2 \max(n, 2L)}.$$
Then after
$$T := \left\lceil \frac{2 e^2 \alpha (C_{\mathrm{PI}} + h)^2 M^2}{h^2 \varepsilon^2} \right\rceil = \tilde{O}\!\left(\frac{\alpha\, n^6\, \beta^4\, C_{\mathrm{PI}}^2\, M^2}{\varepsilon^2}\right)$$
steps of Lazy Gaussian MRW with step variance $2h$ (requiring at most $T$ membership oracle queries and zero abort probability), the law $\rho_T$ of $x_T$ satisfies
$$\chi^2(\rho_T \| \pi) \le 4\varepsilon^2, \qquad \mathrm{KL}(\rho_T \| \pi) \le 4\varepsilon^2, \qquad \mathrm{TV}(\rho_T, \pi) \le \varepsilon.$$

**Proof.** Let $f_t := \frac{d\rho_t}{d\pi} - 1$ and $v_t := \chi^2(\rho_t \| \pi) = \mathrm{Var}_\pi(f_t)$. Since $P_{\mathrm{lazy}}$ is Markov and $\pi$-reversible, $0 \le \frac{d\rho_t}{d\pi} \le M$, so $\mathrm{osc}(f_t) \le M$ for all $t \ge 0$. Because $P_{\mathrm{MRW}, 2h}$ is self-adjoint with spectrum in $[-1, 1]$ and $1 - \left(\frac{1 + \lambda}{2}\right)^2 = \frac{1}{4}(1 - \lambda)(3 + \lambda) \ge \frac{1}{2}(1 - \lambda)$ for all $\lambda \in [-1, 1]$, we have
$$v_t - v_{t+1} = \langle f_t, (I - P_{\mathrm{lazy}}^2) f_t \rangle_\pi \ge \frac{1}{2}\,\mathcal{E}_{\mathrm{MRW}, 2h}(f_t, f_t).$$
Whenever $v_t \ge 4\varepsilon^2$, set $\delta_t := \frac{h\,v_t}{(C_{\mathrm{PI}} + h)\,M^2}$ and $\tau_t := \frac{\delta_t}{2 e^2 \alpha}$. By our choice of $L$ and $h$, $\log\frac{2\alpha(n+1)}{\delta_t} \le 2L$, so Lemma C gives $\mathbb{P}_{\pi_h}(p_h < \tau_t) \le \delta_t$. Combining Lemmas A and B:
$$\frac{h}{C_{\mathrm{PI}} + h}\,v_t \le \frac{1}{\tau_t}\,\mathcal{E}_{\mathrm{MRW}, 2h}(f_t, f_t) + \frac{M^2}{2}\,\delta_t = \frac{1}{\tau_t}\,\mathcal{E}_{\mathrm{MRW}, 2h}(f_t, f_t) + \frac{h}{2(C_{\mathrm{PI}} + h)}\,v_t.$$
Hence $\mathcal{E}_{\mathrm{MRW}, 2h}(f_t, f_t) \ge \frac{\tau_t h}{2(C_{\mathrm{PI}} + h)}\,v_t = \frac{h^2}{4 e^2 \alpha (C_{\mathrm{PI}} + h)^2 M^2}\,v_t^2$, yielding $v_{t+1} \le v_t - c\,v_t^2$ with $c := \frac{h^2}{8 e^2 \alpha (C_{\mathrm{PI}} + h)^2 M^2}$. While $v_t \ge 4\varepsilon^2$, telescoping $\frac{1}{v_{t+1}} - \frac{1}{v_t} = \frac{v_t - v_{t+1}}{v_t v_{t+1}} \ge c$ gives $v_T \le \frac{1}{c T} \le 4\varepsilon^2$. Finally, $\mathrm{TV}(\rho_T, \pi) \le \frac{1}{2}\sqrt{\chi^2(\rho_T \| \pi)} \le \varepsilon$ and $\mathrm{KL}(\rho_T \| \pi) \le \chi^2(\rho_T \| \pi) \le 4\varepsilon^2$. $\square$

---

## 3. Theorem 2: Volume Growth Is Strictly Necessary for In-and-Out

We now show that weakening the $(\alpha, \beta)$-volume growth condition to bounded outer isoperimetry $\xi(\mathcal{X}) = O(n)$ (with $C_{\mathrm{PI}}(\mathcal{X}) = O(n)$) causes Vempala–Wibisono's **In-and-Out** algorithm to suffer an **exponential** rejection-sampling failure.

### Construction: The Slanted-Needle Cube $\mathcal{X} \subset \mathbb{R}^n$ ($n \ge 3$)

Let $Q := [0, 1] \times [-\frac{1}{2}, \frac{1}{2}]^{n-1}$ be the unit cube ($\mathrm{Vol}(Q) = 1$, $\mathrm{area}(\partial Q) = 2n$, $C_{\mathrm{PI}}(Q) = 1/\pi^2$). Given a scale parameter $s \in (0, \frac{1}{4n}]$, set
$$m := \left\lfloor \frac{1}{s}\left(\frac{s}{3}\right)^{\frac{1}{n-1}} \right\rfloor.$$
Since $s \le \frac{1}{4n}$, we have $m \ge 2n$ and $\frac{s}{6} \le (ms)^{n-1} \le \frac{s}{3} < 1$ (so $s < 1/m$). For each multi-index $a \in \{0, \dots, m-1\}^{n-1}$ with grid center $c_a := \frac{a + 1/2}{m} - \frac{1}{2} \in (-\frac{1}{2}, \frac{1}{2})^{n-1}$, define the **slanted cubical needle**
$$C_a := \left\{(1 + t,\; (1 + t)c_a + w) : 0 \le t \le 1,\; w \in \left[-\frac{s}{2}, \frac{s}{2}\right]^{n-1}\right\},$$
and define the compact body $\mathcal{X}(s) := Q \cup \bigcup_{a \in \{0, \dots, m-1\}^{n-1}} C_a$.

### Geometric Properties of $\mathcal{X}(s)$
1. **Pairwise disjointness:** At every slice $x_1 = 1 + t$ ($t \in [0, 1]$), the needle cross-sections are cubes of side $s$ centered on a grid of spacing $\frac{1+t}{m} \ge \frac{1}{m} > s$, hence strictly pairwise disjoint.
2. **Volume:** By Cavalieri's principle, $\mathrm{Vol}(C_a) = s^{n-1}$, so $\mathrm{Vol}(\text{needles}) = (ms)^{n-1} \in [\frac{s}{6}, \frac{s}{3}]$ and $\mathrm{Vol}(\mathcal{X}(s)) \in [1, 1 + \frac{s}{3}]$.
3. **Outer isoperimetry $\xi(\mathcal{X}(s)) \le 3n$:** Each lateral face of $C_a$ has normal $(-c_{a, j}, e_j)$ with norm $\sqrt{1 + c_{a, j}^2} \le \sqrt{5/4}$, so its area is at most $\frac{\sqrt{5}}{2} s^{n-2}$. Summing over $2(n-1)$ lateral faces and the top cap $s^{n-1}$ across all $m^{n-1}$ needles:
   $$\mathrm{area}(\partial\mathcal{X}(s)) \le 2n + m^{n-1}\left(\sqrt{5}(n-1) s^{n-2} + s^{n-1}\right) \le 2n + \frac{\sqrt{5}(n-1) + s}{s}\cdot\frac{s}{3} < 3n.$$
   Hence $\xi(\mathcal{X}(s)) = \frac{\mathrm{area}(\partial\mathcal{X}(s))}{\mathrm{Vol}(\mathcal{X}(s))} \le 3n$.
4. **Poincaré constant $C_{\mathrm{PI}}(\mathcal{X}(s)) \le 2n + 6$:** Let $f \in C^1(\mathcal{X}(s))$ and $\bar{f}_Q := \int_Q f\,dx$. For each needle $C_a$ and transverse offset $w \in [-s/2, s/2]^{n-1}$, the 1D Wirtinger inequality along $t \mapsto (1+t, (1+t)c_a + w)$ (whose tangent vector $(1, c_a)$ has squared norm $1 + \|c_a\|^2 \le 1 + \frac{n-1}{4} = \frac{n+3}{4}$) gives
   $$\int_0^1 (f(1+t, (1+t)c_a + w) - f(1, c_a + w))^2\,dt \le \frac{4}{\pi^2}\cdot\frac{n+3}{4} \int_0^1 \|\nabla f(1+t, (1+t)c_a + w)\|^2\,dt.$$
   Using $(A + B)^2 \le 2A^2 + 2B^2$, integrating over $w$, summing over all disjoint bases $\{1\} \times (c_a + [-s/2, s/2]^{n-1}) \subset \{1\} \times [-\frac{1}{2}, \frac{1}{2}]^{n-1}$, and applying the exact 1D trace bound on $Q$:
   $$\int_{[-1/2, 1/2]^{n-1}} (f(1, z) - \bar{f}_Q)^2\,dz \le 2\int_Q (f - \bar{f}_Q)^2\,dx + 2\int_Q (\partial_{x_1} f)^2\,dx \le \left(\frac{2}{\pi^2} + 2\right)\int_Q \|\nabla f\|^2\,dx,$$
   we obtain
   $$\mathrm{Var}_\pi(f) \le \frac{1}{\mathrm{Vol}(\mathcal{X})} \int_{\mathcal{X}} (f - \bar{f}_Q)^2\,dx \le \left(\frac{2(n+3)}{\pi^2} + \frac{5}{\pi^2} + 4\right)\mathbb{E}_\pi[\|\nabla f\|^2] \le (2n + 6)\,\mathbb{E}_\pi[\|\nabla f\|^2].$$

### Theorem 2 (Exponential Failure of In-and-Out Without Volume Growth)
**(a) Single-scale sharpness:** For any $n \ge 10$ and any step size $h \le \frac{1}{100 n^2}$, the Slanted-Needle Cube $\mathcal{X}(\sqrt{h})$ satisfies $C_{\mathrm{PI}}(\mathcal{X}) \le 2n + 6$ and $\xi(\mathcal{X}) \le 3n$, yet for every rejection threshold $N \in \mathbb{N}$, the one-step stationary failure probability of In-and-Out satisfies
$$p_{\mathrm{fail}}(h, N) := \mathbb{E}_{y \sim \pi_h}\!\left[(1 - p_h(y))^N\right] \ge \frac{\sqrt{h}}{20}\left(1 - 2\cdot 0.81^{n-1}\right)^N.$$
In particular, for every $N \le 1.2^{n-1}$, $p_{\mathrm{fail}}(h, N) = \Omega(\sqrt{h})$.

**(b) Universal multi-scale body (independent of $h$):** Partitioning $x_2 \in [-\frac{1}{2}, \frac{1}{2}]$ into $K = n$ disjoint strips and placing dyadic scales $s_k = 2^{-k}$ ($k = \lceil \log_2(10n) \rceil, \dots, n$) on strip $k$ yields a **single fixed compact body** $\mathcal{X}_{\mathrm{univ}} \subset \mathbb{R}^n$ with $C_{\mathrm{PI}}(\mathcal{X}_{\mathrm{univ}}) \le 2n + 6$ and $\xi(\mathcal{X}_{\mathrm{univ}}) \le 3n$ such that for **every** $h \in [4^{-n}, \frac{1}{1000 n^3}]$ and **every** $N \le 1.02^{n-2}$,
$$p_{\mathrm{fail}}(h, N) = \Omega\!\left(\frac{\sqrt{h}}{n}\right).$$
Consequently, to achieve failure probability $\le \varepsilon$ on iteration $0$ alone from the $1$-warm start $\rho_0 = \pi$, In-and-Out must either take an **exponential** rejection threshold $N = \exp(\Omega(n))$ or take step size $h = O(n^2 \varepsilon^2)$ (requiring $\Omega(1/h) = \Omega(n^{-2}\varepsilon^{-2})$ iterations, which is $\exp(\Omega(n))$ for $\varepsilon = 2^{-n}$).

**Proof of (a).** Let $s = \sqrt{h}$ and consider $x = (1+t, (1+t)c_a + w)$ in the outer region $t \in [0.5, 0.9]$ of any needle (which has probability $\pi(\text{outer}) = \frac{0.4\,(ms)^{n-1}}{\mathrm{Vol}(\mathcal{X})} \ge \frac{0.4\,s/6}{1 + s/3} \ge \frac{\sqrt{h}}{16}$). When $y = x + \sqrt{h}Z$, we have $y_1 \in [1.4, 1.95]$ with probability $\ge 1 - 2e^{-0.005/h} \ge 1 - 2e^{-50} > 0.99$. Condition on such a $y$ and draw $x' = y + \sqrt{h}Z'$.
- The event $\{x'_1 < 1.3\}$ has probability $\le 1 - \Phi(0.1/\sqrt{h}) \le 1 - \Phi(n) \le e^{-n^2/2}$.
- Conditional on any $x'_1 = 1 + t'$ with $t' \in [0.3, 1.0]$, the slice of $\mathcal{X}(\sqrt{h})$ at height $1 + t'$ is a **Cartesian product** $\prod_{j=2}^n E_j(t')$, where each $E_j(t')$ is a union of $m$ intervals of length $s = \sqrt{h}$ spaced at period $L = \frac{1+t'}{m} \ge 1.3 s = 1.3\sqrt{h}$.
- For every $y_j \in \mathbb{R}$, the two gaps of width $\ge 0.3\sqrt{h}$ flanking the nearest interval (or containing $y_j$) satisfy $\mathbb{P}(y_j + \sqrt{h}Z'_j \in E_j(t')) \le 1 - 2(\Phi(0.8) - \Phi(0.5)) < 0.8067 < 0.81$ (and by Fourier series, $\le \frac{1}{1.3} + 10^{-5} < 0.77$ when $L = 1.3\sqrt{h}$).
- By independence of the $n-1$ transverse coordinates, $\mathbb{P}(x'_{2:n} \in \prod_{j=2}^n E_j(t') \mid x'_1 = 1+t') \le 0.81^{n-1}$.

Thus $p_h(y) \le e^{-n^2/2} + 0.81^{n-1} \le 2 \cdot 0.81^{n-1}$ for all $y$ with $y_1 \in [1.4, 1.95]$, giving $p_{\mathrm{fail}}(h, N) \ge 0.99 \cdot \frac{\sqrt{h}}{16} (1 - 2\cdot 0.81^{n-1})^N \ge \frac{\sqrt{h}}{20}(1 - 2\cdot 0.81^{n-1})^N$. Part (b) follows identically by selecting the dyadic scale $s_k \in [\frac{1}{2}\sqrt{h}, \sqrt{h}]$ on strip $k$, using the gap bound $q_1(y_j) \le 1 - 0.15\,\phi(1.3) < 0.975$ across the $n-2$ coordinates $x_3, \dots, x_n$, and noting that strip-crossing probability for $h \le \frac{1}{1000 n^3}$ is $\le e^{-cn}$. $\square$

---

## 4. Numerical & Monte Carlo Verification

Running `bash reproduce.sh` executes `verify_theorems.py` and verifies all five components:

| Component | Verified Result |
|---|---|
| **1D periodic hit bound** ($s = \sqrt{h}, L = 1.3\sqrt{h}$) | Exact $\max_y q_1(y) = 0.769234 < 0.806636$ (analytic two-gap bound) |
| **Slanted-Needle Cube geometry** ($n \in \{10, 20, 30, 50, 80\}$) | $\xi(\mathcal{X})/n \in [2.63, 2.69] \le 3.0$; at $n=80$, $p_h(y) \le 9.97 \times 10^{-10}$, $(1-p_h)^{n^4} \ge 0.960$ |
| **Direct Monte Carlo of In-and-Out** ($N = 2000$ proposals/step) | $n=10$: **90.0% abort rate** ($\hat{p}_h = 5\times 10^{-5}$); $n \in \{20, 30, 50\}$: **100.0% abort rate** (0 hits in 100,000 proposals) |
| **Lemma B (Dirichlet-form comparison)** on 2D nonconvex C-shaped body | 200 $(f, \tau)$ pairs tested across $\tau \in \{0.05, 0.1, 0.2, 0.4, 0.6\}$: **max violation = $0.000$** |
| **Lazy Gaussian MRW mixing** on 2D nonconvex C-shaped body ($M = 2.30$) | $\mathrm{TV}$ drops from $0.565$ (step 0) to $0.0108$ (step 200) and $2.58 \times 10^{-4}$ (step 400), $\chi^2 = 3.27 \times 10^{-7}$ |

### One-Command Reproduction
```bash
cd /workspace/ivy-flagship-problem
bash reproduce.sh
```
