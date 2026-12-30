import scripts.DefectActualMesoscopicSlopeExpansion
noncomputable section
open Polynomial Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicPolynomialSlope Vu.DefectActualMesoscopicLocalPolynomial
open Vu.DefectActualMesoscopicHeightMultiplier Vu.DefectActualMesoscopicSlopeExpansion
open Vu.DefectActualMesoscopicOuterFilter Vu.DefectActualMesoscopicFilteredExpansion
namespace Vu.DefectActualMesoscopicSlopeBounds
def B(M:ℕ)(l:ℝ):ℝ:=(2*l+3)*((M:ℝ)+1)^2
theorem degrees(M:ℕ)(l η:ℝ):(P₁ M l η).natDegree≤2*M+1 ∧ (P₂ M l η).natDegree≤2*M+1:=by
 have h:=Vu.DefectActualMesoscopicPolynomialSlope.degree M l η
 constructor
 · unfold P₁;apply natDegree_mul_le.trans
   have hl:(C η*X).natDegree≤1:=(natDegree_C_mul_le _ _).trans_eq natDegree_X
   omega
 · unfold P₂;apply (natDegree_C_mul_le _ _).trans;apply (natDegree_add_le _ _).trans
   apply max_le <;> try exact (Wdegree M l η).trans (Nat.le_succ _)
   exact (natDegree_C_mul_le _ _).trans (h.trans (Nat.le_succ _))
theorem caps(M:ℕ)(l η x:ℝ)(hl:1≤l)(hη:0≤η)(h₁:η≤1)(hx:|x|≤l):
 |(P₁ M l η).eval x|≤B M l∧|(P₂ M l η).eval x|≤B M l:=by
 have hS:=Vu.DefectActualMesoscopicPolynomialSlope.cap M l η x hl hη h₁ hx
 have hW:=Wcap M l η x (zero_lt_one.trans_le hl) hx
 have hw:|(W M l η).eval x|≤(M:ℝ):=hW.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hl))
 have hB:0≤l:=zero_le_one.trans hl
 simp only [P₁,P₂,eval_mul,eval_C,eval_X,eval_add,abs_mul,abs_of_nonneg hη]
 constructor
 · have hleft:=mul_le_mul h₁ hx (abs_nonneg x) zero_le_one
   apply (mul_le_mul hleft hS (abs_nonneg _) (by positivity)).trans
   unfold B;nlinarith only [hB,(show (0:ℝ)≤(M:ℝ) by positivity),mul_nonneg hB (Nat.cast_nonneg M),sq_nonneg (M:ℝ)]
 · have he:=abs_add_le ((W M l η).eval x) (η*(W₁ M l η).eval x)
   rw [abs_mul,abs_of_nonneg hη] at he
   have hh:=mul_le_mul h₁ hS (abs_nonneg _) zero_le_one
   apply (mul_le_mul h₁ (he.trans (add_le_add hw hh)) (abs_nonneg _) zero_le_one).trans
   unfold B;nlinarith only [hB,(show (0:ℝ)≤(M:ℝ) by positivity),mul_nonneg hB (Nat.cast_nonneg M),mul_nonneg hB (sq_nonneg (M:ℝ)),sq_nonneg (M:ℝ)]
theorem remote_cap {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω](D:RegularSpectralData d N Ω)(n:ℕ)(ω:Ω)(hd:0<d)(M:ℕ)(l η a:ℝ)(ha:0<a)(hl:a<l)(hl₁:1≤l)(hdeg:(d:ℝ)≤l)(hη:0<η)(hM:(M:ℝ)*η^2≤1)(i j:Fin 4)(s:ProposalSample (N n) d):
 ‖ctr D n ω (remote M l η a) i j s‖≤6*((decay l a)^M/a):=by
 letI:=uniformOrientedProposals_isProbability (N n) d (D.size_pos n) hd
 let f:=fun t:ProposalSample (N n) d=>D.spectralMultiplier n ω (remote M l η a) (D.proposalEndpoints n ω t i) (D.proposalEndpoints n ω t j)
 have hb:0≤(decay l a)^M/a:=div_nonneg (pow_nonneg (rate l a ha hl).1 _) ha.le
 have hc(t):‖f t‖≤3*((decay l a)^M/a):=by
   apply D.spectralCompression_norm_le n ω Finset.univ _ _ (by positivity);intro k _
   unfold remote;split_ifs with h
   · apply (tail_bound M l _ η hl₁ hη hM).trans;apply mul_le_mul_of_nonneg_left _ (by norm_num)
     simpa only [spectralParameter,Complex.ofReal_zero,zero_add] using exterior M l _ η a ha hl ((D.eigenvalue_abs_le_degree n ω k).trans hdeg) h
   · rw [norm_zero];positivity
 have hm:‖∫t,f t ∂uniformOrientedProposals (N n) d‖≤3*((decay l a)^M/a):=by
   simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ:=uniformOrientedProposals (N n) d) (Filter.Eventually.of_forall hc)
 change ‖f s-_‖≤_;apply (norm_sub_le _ _).trans;linarith only [hc s,hm]
#print axioms degrees
#print axioms caps
#print axioms remote_cap
end Vu.DefectActualMesoscopicSlopeBounds
