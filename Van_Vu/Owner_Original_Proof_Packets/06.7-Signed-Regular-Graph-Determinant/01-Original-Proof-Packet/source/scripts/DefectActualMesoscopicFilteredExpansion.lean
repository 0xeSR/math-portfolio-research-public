import scripts.DefectActualMesoscopicLocalPolynomial
import scripts.DefectActualMesoscopicOuterFilter
import scripts.DefectActualMesoscopicBulkWardEvent
import GeneralizedBulk.Graph.CenteredCutoff
/-! Physical finite filtered decomposition, including the actual centered
proposal entry and all three coefficient ranges with no discarded remainder. -/
noncomputable section
open Polynomial Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicPolynomialFilter Vu.DefectActualMesoscopicLocalPolynomial
open Vu.DefectActualMesoscopicOuterFilter Vu.DefectActualMesoscopicBulkWard
namespace Vu.DefectActualMesoscopicFilteredExpansion
def Q₁(M:ℕ)(l η:ℝ):Polynomial ℝ:=X*W M l η
def Q₂(M:ℕ)(l η:ℝ):Polynomial ℝ:=C η*W M l η
def far(M:ℕ)(l η a x:ℝ):ℂ:=if a≤|x| then residual M l (spectralParameter 0 η) x else 0
theorem base_pure(l η:ℝ):base l (spectralParameter 0 η)=(b l η:ℂ):=by
 simp only [spectralParameter,Complex.ofReal_zero,zero_add,base,b,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_pow,mul_pow,Complex.I_sq];ring
theorem eval_ratio(l η x:ℝ)(hl:0<l):ratio l (spectralParameter 0 η) x=(((a l η).eval x:ℝ):ℂ):=by
 simp only [spectralParameter,Complex.ofReal_zero,zero_add,pure l x η hl,a,eval_mul,eval_C,eval_sub,eval_one,eval_pow,eval_X,b];push_cast;ring
theorem eval_split(M:ℕ)(l η x:ℝ)(hl:0<l):
 polynomialPart M l (spectralParameter 0 η) x=(((Q₁ M l η).eval x:ℝ):ℂ)+Complex.I*(((Q₂ M l η).eval x:ℝ):ℂ):=by
 simp only [polynomialPart,base_pure,eval_ratio l η x hl,Q₁,Q₂,eval_mul,eval_X,eval_C,W,eval_finset_sum,eval_pow]
 push_cast;simp only [spectralParameter,Complex.ofReal_zero,zero_add];ring
theorem ratio_cap(M:ℕ)(l η x:ℝ)(hl:0<l)(hx:|x|≤l):‖ratio l (spectralParameter 0 η) x^M‖≤1:=by
 rw [norm_pow,eval_ratio l η x hl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amult l η x hl hx).1]
 exact pow_le_one₀ (amult l η x hl hx).1 (amult l η x hl hx).2
variable {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
variable (D:RegularSpectralData d N Ω)(n:ℕ)(ω:Ω)
def ctr (f:ℝ→ℂ)(i j:Fin 4)(s:ProposalSample (N n) d):ℂ:=
 D.spectralMultiplier n ω f (D.proposalEndpoints n ω s i) (D.proposalEndpoints n ω s j)-
  ∫t,D.spectralMultiplier n ω f (D.proposalEndpoints n ω t i) (D.proposalEndpoints n ω t j) ∂uniformOrientedProposals (N n) d
def pc(Q:Polynomial ℝ)(i j:Fin 4)(s:ProposalSample (N n) d):ℂ:=D.polynomialProposalEntry n ω Q i j s-∫t,D.polynomialProposalEntry n ω Q i j t ∂uniformOrientedProposals (N n) d
theorem pc_eq(Q:Polynomial ℝ)(i j:Fin 4)(s:ProposalSample (N n) d):pc D n ω Q i j s=ctr D n ω (fun x=>((Q.eval x:ℝ):ℂ)) i j s:=by
 simp only [pc,ctr,polynomialProposalEntry,D.polynomialMatrix_eq_spectralMultiplier]
def small(a:ℝ):Finset (Fin (N n)):=Finset.univ.filter (fun k=>|D.eigenvalue n ω k|<a)
def bulk(M:ℕ)(l η a:ℝ)(i j:Fin 4)(s:ProposalSample (N n) d):ℂ:=
 ∑k:small D n ω a,((ratio l (spectralParameter 0 η) (D.eigenvalue n ω k.val))^M *w D n ω (spectralParameter 0 η) k.val)*(D.centeredProposalQuadratic n ω k.val i j s:ℂ)
set_option maxHeartbeats 1000000 in
theorem actual(M:ℕ)(l η a₀:ℝ)(hl:0<l)(hη:0<η)(hd:0<d)(i j:Fin 4)(s:ProposalSample (N n) d):
 D.resolvent n ω (spectralParameter 0 η) (D.proposalEndpoints n ω s i) (D.proposalEndpoints n ω s j)-D.proposalMean n ω (spectralParameter 0 η) i j=
 pc D n ω (Q₁ M l η) i j s+Complex.I*pc D n ω (Q₂ M l η) i j s+bulk D n ω M l η a₀ i j s+ctr D n ω (far M l η a₀) i j s:=by
 let z:=spectralParameter 0 η
 have hz:z.im=η:=by simp [z,spectralParameter]
 have hb:base l z≠0:=by rw [base_pure];exact Complex.ofReal_ne_zero.mpr (bpos l η).ne'
 have hl':(l:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hl.ne'
 have hx(x:ℝ):(x:ℂ)≠z:=by intro e;have he:=congrArg Complex.im e;simp only [Complex.ofReal_im,hz] at he;exact hη.ne he
 rw [D.centered_proposal_resolvent_expansion n ω hd _ (hz.trans_ne hη.ne'),pc_eq,pc_eq]
 simp only [ctr,D.centered_spectralMultiplier_proposal_expansion n ω hd]
 unfold bulk
 rw [Finset.sum_coe_sort (small D n ω a₀) (fun k=>((ratio l z (D.eigenvalue n ω k))^M*w D n ω z k)*(D.centeredProposalQuadratic n ω k i j s:ℂ))]
 simp only [small,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro k _
 let x:=D.eigenvalue n ω k
 have he:=split M l z x hl' hb (hx x);rw [eval_split M l η x hl] at he
 by_cases h:|x|<a₀
 · dsimp only [x,z] at h he ⊢
   simp only [far,if_pos h,if_neg (not_le.mpr h),mul_zero,zero_mul,add_zero,w]
   unfold Vu.DefectActualMesoscopicPolynomialFilter.residual at he;linear_combination (N n:ℂ)⁻¹*(D.centeredProposalQuadratic n ω k i j s:ℂ)*he
 · dsimp only [x,z] at h he ⊢
   simp only [far,if_neg h,if_pos (le_of_not_gt h),zero_add,add_zero,w]
   linear_combination (N n:ℂ)⁻¹*(D.centeredProposalQuadratic n ω k i j s:ℂ)*he
#print axioms eval_split
#print axioms ratio_cap
#print axioms actual
end Vu.DefectActualMesoscopicFilteredExpansion
