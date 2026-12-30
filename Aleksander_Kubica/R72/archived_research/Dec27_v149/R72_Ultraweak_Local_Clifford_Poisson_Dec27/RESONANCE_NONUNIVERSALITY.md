# Exact obstruction to a universal resonant Poisson profile

The nonresonance condition in the ultraweak entropy/profile theorem cannot be removed if the only scale parameters retained are α=lim ln(1/P_n)/n and λ=lim t_n P_n. At resonance α=2ln d/k0 for integer k0>=1, two sequences with the same α and λ have demonstrably different exact complete-diamond limits.

Take arbitrary fixed d>=2 and any graph/schedule satisfying the prior polynomial-coverage theorem; homogeneous Pauli/Weyl two-unitary mixture suffices. On one physical site (others identity noise) let N=(1−P_n)Id+P_n Ad_W for fixed traceless unitary W (e.g. generalized Weyl shift). Its normalized Choi eigenvalues 1−P_n,P_n; Choi impurity exactly P_n for small P_n. Set t_n=round(λ/P_n), and consider
    P_n^+ = exp(−α n−sqrt(n)),
    P_n^- = exp(−α n+sqrt(n)).
Both obey ln(1/P_n)/n→α and t_n P_n→λ.

For plus sequence ln(t_n)=α n+sqrt(n)+O(1). The critical k0 active-fault upper uses f<=poly(n)/t_n, so ln(q f^k0)<=−k0 sqrt(n)+O(ln n)→−∞. All greater fixed k light as usual. All k<k0 heavy sparse; exact same Poisson mixture proof now gives d_min,d_restart,dτ -> Pr[Pois(λ)<k0].

For minus sequence ln(nt_n)=α n−sqrt(n)+O(ln n). The union heavy support through k0 has rank ratio exponent <=−k0 sqrt(n)+O(ln n)→−∞. All k>k0 light. Thus all three complete distances -> Pr[Pois(λ)<=k0].

The gap is positive e^-λ λ^k0/k0! for λ>0. Therefore α and λ alone provably fail to determine the limit at exact resonance. This does not resolve the finer finite-density critical profile when ln(t_n)−α n=O(ln n) or smaller; such profile must depend on additional subleading scales and possibly gate/noise structure. The theorem's resonance sandwich is sharp in the sense both endpoints occur at identical limiting α,λ. No priority claim.
