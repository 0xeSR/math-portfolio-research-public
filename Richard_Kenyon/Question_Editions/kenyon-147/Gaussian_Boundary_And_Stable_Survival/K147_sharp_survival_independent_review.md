# Independent review: K147 stable/Gaussian killed survival asymptotic

**PASS for fixed-start survival**; source broad exceptional-weight geometric scaling remains unresolved.

Checked primary Bousquet-Mélou–Fusy–Raschel, arXiv:1905.04256, §3.3 Theorem 3.4 and equations (15),(16), as well as the time/SE weight substitution in (69),(70). They explicitly allow infinite face-weight variables in §3.3. Specialize their time to pt and the level-r weight to q_r/p. The W equation becomes the offspring PGF equation W=tφ(W), with φ(w)=p+Σ_{j≥0}d_j w^{j+1}. The survival series equals G_x(W)/t with G_x(w)=w/p times the two finite endpoint sums. In the denominator the strict r>i+k is essential, giving the coefficient d_{i+k+1} of z^{i+1}w^{k+1}. The extra p factor is correct: at a=b=0, t=0 survival coefficient is one since W/t→p. Formula extends nonnegative coefficientwise to infinite face support by monotone truncation; width cutoff need not preserve centering for that algebraic step.

Verified D(z,1)=Σ_{i≥1} c_i z^i/p and D_w(z,1)=zF(z)/p by interchanging nonnegative sums. c_i=f_{i−1}−f_i, f0=p by centering; A(z,1)=p u(z), A_w(z,1)=p z u(z)/(1−z). Fixed-a derivative finite since the face first-moment condition Σ r² q_r<∞ bounds each derivative. Differentiation of wΣ_{j=0}^b w^j and the A_i sum yields G'_x(1)=(b+1)(V_a+(b/2)U_a)=h(x) exactly, using V_a−V_{a−1}=U_a.

For L=N+1, Lagrange inversion yields [t^L]W^m=(m/L) P(Y_1+···+Y_L=−m), with zero when m>L. Y has mean zero and consecutive support −1,0, hence span one. This is not the two-dimensional lattice index. Stable aperiodic lattice local limit theorem gives pointwise m-fixed limit and uniform scaled mass bound. Since Σm g_m=G'_x(1)<∞ and all g_m≥0, dominated convergence directly yields P_x(τ>N)~h(x) f_α(0)/(N b_N). No finite variance, tail smoothness, rate of convergence, or renewal theorem is implicitly needed. Reversing and swapping coordinates gives the adjoint analog.

With Gaussian marginal variance 2 in the b_N normalization, f_2(0)=1/(2√π), consistent with the previously checked Brownian result. All inputs and proof separate from non-Gaussian two-end killed bridge local limits. The available BFR finite-support asymptotic is credited; the infinite-support stable-domain inference is the new scoped contribution, subject to outside literature/expert scrutiny.

This does not establish the original full exceptional-law classification, conditioned path convergence in the nonGaussian regime, or full principal Lean proof.
