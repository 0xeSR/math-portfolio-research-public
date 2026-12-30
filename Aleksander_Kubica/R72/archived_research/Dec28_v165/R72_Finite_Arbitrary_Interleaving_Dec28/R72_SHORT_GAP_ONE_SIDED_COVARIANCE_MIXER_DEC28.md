# Exact short-gap one-sided covariance mixer (auxiliary toward beta=2 arbitrary coefficient)

Independent auxiliary lemma, no full new beta threshold claimed. For a fixed normalized HS traceless matrix A on n-site Hilbert space (need not unitary, op norm polynomial in n), consider relative matrix-vector space H=End(C^D) with normalized HS inner product, dimension q=D². One-sided multiplication M_A:X↦A X (or X A†), covariance CP map A_cov:C↦M_A C M_A† on End(H). Let T1,T2 be independent ideal adjoint covariance twirls of two fresh alternating exact2design local circuit stretches, each length L~sqrt n, hence exact global FIRST design on physical matrices and second moment op distance ≤eps=e^-cL from full Haar covariance projection Htwirl. Condition A and all exterior occupied-gate data independent these fresh stretches.

Then B=T2 A_cov T1 is a BISTOCHASTIC CP map on covariance matrices exactly, despite nonunitary A:
- B(I_H)=T2 A_cov(I_H)=T2 L_(AA†)=L_(E_U U AA† U†)=I_H by exact first1design and normalized tr A†A=1 (right version analogous).
- B†(I_H)=T1† A_cov†(I_H)=T1† L_(A†A)=I_H by same inverse first-design.
Thus it preserves normalized uniform covariance I_H/q and covariance trace.

Exact Haar sandwich B_H=Htwirl A_cov Htwirl likewise bistochastic. On scalar rank-one P_s=|I)(I| and uniform traceless Q=(I_H-P_s)/(q−1), scalar/traceless trace coordinates have c=|tr A|²=0, r_a=r_b=1, dcoeff=(q−2)/(q−1):
   s'=r/(q−1), r'=s+(q−2)r/(q−1).
On covariance trace-zero subspace, B_H has one nonzero eigenvalue −1/(q−1) along scalar-centered direction, zero on Haar-orthogonal complement; because Htwirl is orthogonal projection and B_H restricted invariant 2-space selfadjoint here, its HS op norm there is 1/(q−1). More explicitly trace-zero invariant direction v=P_s−I_H/q, B_H(v)=−v/(q−1), and Htwirl annihilates orthogonal complement.

Moment perturbation:
   ||B-B_H||_(HS→HS)
      <=||T2-H|| ||A_cov|| ||T1|| +||H|| ||A_cov|| ||T1-H||
      <=2 eps ||A||∞².
Both B and B_H preserve covariance trace and uniform, so restricted trace-zero covariance contraction
   ||B|_{Tr=0}||≤1/(q−1)+2 eps ||A||∞²=e^-Omega(sqrt n)
for polynomial cap A. 

For a sequence of one-sided free microclusters separated by empty microblocks length L~sqrt n, can split each empty gap into two disjoint half-length stretches, one after preceding, one before following. Moment gap still exp(-cL/2), each half has full matching first-design. At physical initial/final boundaries, if relative initial P_s or final scalar functional, mathematical Haar projection can be inserted respectively without effect; for actual full covariance mixer use interior sequence only. Condition occupied cluster gates, all fresh half-gaps independent. Each sandwiched one-sided step as above, uniform covariance invariant and trace-zero contraction multiplicative. Therefore r consecutive one-sided steps give covariance depolarization op error ≤exp(-c' r sqrt n), in particular r=Theta(sqrt n) yields global q-scale error without any contiguous n-scale fault-free ideal gap. This can be used as an alternative relative-history mixer where raw temporal occupancy is too dense for long clean intervals.

Remaining problem: two-sided matched microclusters and common marked raw clusters are non-TP/nonunital covariance defect maps. Their normalized trace on uniform covariance equals ONE exactly when both individual cluster maps have normalized trace on I=1, but they can create traceless covariance deviations with HS norm O(poly/sqrt q), not q^-1. Subsequent short-gap one-sided steps contract them, but to get full collision baseline q^-1 need weighted control of defect-origin deviations near the endpoint, or a spatially refined norm. No complete beta=2 arbitrary c or beta<2 proof asserted. The auxiliary exact mixer is a distinct mechanism beyond n-scale clean-gap conditioning.
