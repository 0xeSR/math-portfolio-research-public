# Subgaussian concentration for the exact fixed-size Gram–Schmidt walk

Source Harshaw, Sävje, Spielman, Zhang, *Balancing Covariates in Randomized Experiments with the Gram–Schmidt Walk Design*, https://arxiv.org/html/1911.03071v7 §11 (fixed-sized modification) and supplement S8.4 (states standard orthogonality analysis does not directly apply). Prior exact group-size property, original unconstrained subgaussian theorem, and published Lemma S2.5 are credited. The previously recovered GSW008 packet supplies covariance/ridge bounds only. Targeted search 2026-12-28 no same actual constrained-walk tail theorem matched. No independent new historical tally. No CLT or variance estimator claim.

## Result

For arbitrary finite real inner-product-space columns b_i with squared diameter at most K, any initial bounded z with integer expected treated count, any fixed priority order, and test v, the actual zero-sum constrained norm-minimizing GSW, terminating at w, satisfies

E exp(<B(w−z),v>) ≤ exp(K ||Proj(diffSpan(alive z)) v||²/2) ≤ exp(K||v||²/2).

Here diffSpan(A)=span{b_i−b_j:i,j∈A}. Zero-sum constraint means fixed treated count. All priorities are covered by relabeling columns and initialization, hence arbitrary independent mixtures over priorities (including uniform) inherit the same bound and common mean. For the source augmented columns, K≤4−2φ. Using the zero-sum identity with any intercept a and slope β, the source HT contrast can therefore use subgaussian proxy (4−2φ) times the ridge objective with an unpenalized intercept; the usual scalar scaling by n and exponential Markov gives two-sided Gaussian tails.

## Proof

At state z and pivot p, let A be alive and W=diffSpan(A without p). Let d=Bu be actual constrained minimum-norm direction with u_p=1 and ∑u_i=0. It lies in diffSpan(A), is orthogonal to W, and ||d||²≤K (compare u=e_p−e_q for any other alive q; such q exists since singleton fractional states are impossible for integer expected treated count). If pivot stays alive after shrink to A', let d' be its new direction, W'=diffSpan(A' without p). Difference u'−u has zero pivot entry, sum zero, support A without p, hence d'−d∈W and d'−d⊥W'. Thus d'−d⊥d, so ||d'||²=||d||²+||d'−d||². For any v, projection energy and Cauchy–Schwarz give (<d',v>−<d,v>)²≤||d'−d||²(energy(W,v)−energy(W',v)). This avoids requiring a fixed reference q across phase transitions.

Fix the phase-start difference space V, E=energy(V,v), current A0=||d||², B0=E−energy(W,v), η=<d,v>. Let M_x(η)=((1+x)/2)e^((1−x)η)+((1−x)/2)e^((−1−x)η), and F_x=e^(−A0 B0/2) M_x(η). Source published Lemma S2.5 (equation S35, https://arxiv.org/html/1911.03071v7#S17.SS5) states F_x is Loewner decreasing on PSD matrices [[A0,η],[η,B0]], |x|≤1. The new potential is Φ=e^(K E/2) F_x for x=z_p; at terminal Φ=1. The above geometric innovation inequalities say both current matrix and its child increment are PSD. Therefore retaining the pivot cannot increase Φ after comparing at the new pivot value.

On pivot freeze x'=±1, M_{x'}=1. New phase energy E'≤energy(W,v), and F_x≤1 (compare to zero matrix). Its potential is at most e^(K E'/2)≤e^(K E/2−A0 B0/2), since A0≤K. Thus freeze is also monotone. For the two stochastic endpoints δ=a,−c with probabilities α,1−α and zero mean, αe^(aη)M_{x+a}(η)+(1−α)e^(−cη)M_{x−c}(η)=M_x(η) exactly by exponential addition and linearity in x+δ after cancellation. Combining the deterministic child-potential inequalities with this identity yields the conditional supermartingale. Induct on the actual remaining fuel, at least alive-cardinality; every turn freezes ≥1 coordinate. At terminal Φ=1, initial F≤1, giving the displayed theorem.


## Internal proof of the source scalar monotonicity lemma

The source's published Lemma S2.5 was formerly a prior input. We now prove it within the full companion Lean closure. Write
A_x(t)=(1+x)e^t/2, B_x(t)=(1-x)e^{-t}/2,
m_x(t)=(A_x(t)-B_x(t))/(A_x(t)+B_x(t)).
For |x|≤1 the denominator is strictly positive and |m_x(t)|≤1. The derivative m'_x=1-m_x² lies in [0,1], and m_x(0)=x, so the mean value theorem gives |m_x(t)-x|≤|t|. The exact scalar moment M_x(t)=e^{-xt}(A_x(t)+B_x(t)) has derivative M'_x=M_x(m_x-x).

For two-by-two PSD matrices described by α,β≥0, η²≤αβ, and a PSD increment C,D≥0, δ²≤CD, the elementary inequality 2|ηδ|≤αD+βC follows by squaring and applying (αD-βC)²≥0. Along the line α_s=α+sC, β_s=β+sD, η_s=η+sδ for 0≤s≤1, these inequalities also show η_s²≤α_s β_s. Differentiate F_x(s)=M_x(η_s)e^{-α_s β_s/2}. The derivative is
F_x(s)[(m_x(η_s)-x)δ -(α_s D+β_s C)/2]≤0
by the derivative bound, the PSD cross inequality, and F_x≥0. Therefore F_x(1)≤F_x(0). This reproduces the exact earlier scalar lemma mathematically and in Lean, with no analytic premise beyond standard foundations.

## Verification status

Novel actual geometry, exact scalar endpoint identity, child transition Φ inequality, finite actual recursion and exponential endpoint are Lean-checked. The formerly parameterized SourceMonotone premise is now discharged by source_monotone_proved. Final all_balanced_subgaussian, all_balanced_subgaussian_norm and all_fixed_size_ridge_subgaussian have no unproved scalar premise. The original published Lemma S2.5 is credited, not a novelty claim. Independent root fresh replay of all seven new modules against 13 byte-identical prior independently replayed dependencies. No hidden axioms, no sorryAx in the verified new endpoints. Prior coherent fixed-priority source dependency closure from GSW008 is included. See logs and replay script.

AI disclosure: OpenAI assistance was used in mathematical exploration, formalization, verification, literature screening and drafting. Independent review remains necessary.
