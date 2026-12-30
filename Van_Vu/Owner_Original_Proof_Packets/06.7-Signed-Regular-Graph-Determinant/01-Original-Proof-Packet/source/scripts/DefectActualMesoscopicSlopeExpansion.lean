import scripts.DefectActualMesoscopicHeightMultiplier
/-! The scaled height derivative uses the same near-window covariance
estimate, now with a uniformly bounded factor. -/
noncomputable section
open Polynomial Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicPolynomialFilter Vu.DefectActualMesoscopicFilteredExpansion
open Vu.DefectActualMesoscopicFilterSlope Vu.DefectActualMesoscopicHeightMultiplier
open Vu.DefectActualMesoscopicBulkWard Vu.DefectActualMesoscopicOuterFilter
namespace Vu.DefectActualMesoscopicSlopeExpansion
def mark(M:ℕ)(l x η:ℝ):ℂ:=(η:ℂ)/3*v M l x η*(ratio l (spectralParameter 0 η) x)^M
def remote(M:ℕ)(l η a x:ℝ):ℂ:=if a≤|x| then tail M l x η else 0
theorem cap(M:ℕ)(l x η:ℝ)(hl:1≤l)(hη:0<η)(hM:(M:ℝ)*η^2≤1)(hx:|x|≤l):
 ‖mark M l x η‖≤1:=by
 have h:=scaled M l x η hl hη hM
 have hr:=ratio_cap M l η x (zero_lt_one.trans_le hl) hx
 unfold mark;rw [norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
 norm_num;rw [norm_pow] at hr
 apply (mul_le_mul_of_nonneg_left hr (by positivity)).trans
 rw [mul_one];linarith only [h]
theorem near_eq(M:ℕ)(l x η:ℝ):tail M l x η=3*mark M l x η*((x:ℂ)-spectralParameter 0 η)⁻¹:=by
 unfold tail mark Vu.DefectActualMesoscopicPolynomialFilter.residual;ring
variable {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
variable (D:RegularSpectralData d N Ω)(n:ℕ)(ω:Ω)
def near(M:ℕ)(l η a:ℝ)(i j:Fin 4)(s:ProposalSample (N n) d):ℂ:=
 ∑k:small D n ω a,(mark M l (D.eigenvalue n ω k.val) η*w D n ω (spectralParameter 0 η) k.val)*(D.centeredProposalQuadratic n ω k.val i j s:ℂ)
set_option maxHeartbeats 800000 in
theorem actual(M:ℕ)(l η a₀:ℝ)(hl:0<l)(hη:0<η)(hd:0<d)(i j:Fin 4)(s:ProposalSample (N n) d):
 ctr D n ω (fun x=>full x η) i j s=pc D n ω (P₁ M l η) i j s+Complex.I*pc D n ω (P₂ M l η) i j s+
  3*near D n ω M l η a₀ i j s+ctr D n ω (remote M l η a₀) i j s:=by
 rw [pc_eq,pc_eq];simp only [ctr,D.centered_spectralMultiplier_proposal_expansion n ω hd]
 unfold near
 rw [Finset.sum_coe_sort (small D n ω a₀) (fun k=>(mark M l (D.eigenvalue n ω k) η*w D n ω (spectralParameter 0 η) k)*(D.centeredProposalQuadratic n ω k i j s:ℂ))]
 simp only [small,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro k _
 have he:=Vu.DefectActualMesoscopicHeightMultiplier.actual M l (D.eigenvalue n ω k) η hl hη
 by_cases h:|D.eigenvalue n ω k|<a₀
 · simp only [remote,if_pos h,if_neg (not_le.mpr h),mul_zero,zero_mul,add_zero,w]
   rw [near_eq] at he;linear_combination (N n:ℂ)⁻¹*(D.centeredProposalQuadratic n ω k i j s:ℂ)*he
 · simp only [remote,if_neg h,if_pos (le_of_not_gt h),zero_add,add_zero,mul_zero]
   linear_combination (N n:ℂ)⁻¹*(D.centeredProposalQuadratic n ω k i j s:ℂ)*he
#print axioms cap
#print axioms actual
end Vu.DefectActualMesoscopicSlopeExpansion
