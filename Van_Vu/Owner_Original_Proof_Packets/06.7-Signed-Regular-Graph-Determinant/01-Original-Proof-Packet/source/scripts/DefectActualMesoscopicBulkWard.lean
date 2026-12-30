import GeneralizedBulk.Graph.ProposalVariance
import scripts.DefectActualMesoscopicPolynomialFilter
/-! The actual finite pair-sample L2 of a filtered bulk resolvent
compression. The diagonal Ward term retains the sharp 1/(N eta);
there is no discarded exterior term and no covariance input for
eigenvectors outside the specified bulk interval. -/
noncomputable section
open Filter MeasureTheory GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
namespace Vu.DefectActualMesoscopicBulkWard
variable {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
variable (D:GeneralizedBulk.External.RegularSpectralData d N Ω)(n:ℕ)(ω:Ω)
def w (z:ℂ)(i:Fin (N n)):ℂ:=(N n:ℂ)⁻¹*((D.eigenvalue n ω i:ℂ)-z)⁻¹
theorem actual (S:Finset (Fin (N n)))(z:ℂ)(hz:z.im≠0)(hd:0<d)(i j:Fin 4)(b:S→ℂ)(hb:∀k,‖b k‖≤1)
 (C e:ℝ)(hC:0≤C)(he:0≤e)
 (hcov:∀k∈S,∀l∈S,|∫t,D.centeredProposalQuadratic n ω k i j t*D.centeredProposalQuadratic n ω l i j t ∂uniformOrientedProposals (N n) d|≤C*(if k=l then 1 else 0)+e):
 (∫t,‖∑k:S,(b k*w D n ω z k.val)*(D.centeredProposalQuadratic n ω k.val i j t:ℂ)‖^2 ∂uniformOrientedProposals (N n) d)
 ≤C*(D.scalarResolvent n ω z).im/((N n:ℝ)*z.im)+e*(∑k:S,‖w D n ω z k.val‖)^2:=by
 let V:=fun k:S=>D.centeredProposalQuadraticLp n ω hd k.val i j
 have hc(k l:S):|∫t,D.centeredProposalQuadratic n ω k.val i j t*D.centeredProposalQuadratic n ω l.val i j t ∂uniformOrientedProposals (N n) d|≤C*(if k=l then 1 else 0)+e:=by
   simpa only [Subtype.ext_iff] using hcov k.val k.property l.val l.property
 have h:=integral_weighted_real_sum_sq_le (uniformOrientedProposals (N n) d) V
   (fun k:S=>D.centeredProposalQuadratic n ω k.val i j) (fun k:S=>b k*w D n ω z k.val) C e
   (fun k=>D.centeredProposalQuadraticLp_ae n ω hd k.val i j) hc
 have hα(k:S):‖b k*w D n ω z k.val‖≤‖w D n ω z k.val‖:=by rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)).trans_eq (one_mul _)
 have h₂:(∑k:S,‖b k*w D n ω z k.val‖^2)≤(D.scalarResolvent n ω z).im/((N n:ℝ)*z.im):=by
   calc
     _≤∑k:S,‖w D n ω z k.val‖^2:=Finset.sum_le_sum (fun k _=>pow_le_pow_left₀ (norm_nonneg _) (hα k) 2)
     _=∑k∈S,‖w D n ω z k‖^2:=Finset.sum_coe_sort S (fun k=>‖w D n ω z k‖^2)
     _≤∑k:Fin (N n),‖w D n ω z k‖^2:=Finset.sum_le_univ_sum_of_nonneg (fun _=>sq_nonneg _)
     _=_:=D.normalized_resolvent_coefficient_square_sum n ω z hz
 have h₁:(∑k:S,‖b k*w D n ω z k.val‖)≤∑k:S,‖w D n ω z k.val‖:=Finset.sum_le_sum (fun k _=>hα k)
 rw [mul_div_assoc];apply h.trans
 exact add_le_add (mul_le_mul_of_nonneg_left h₂ hC) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) h₁ 2) he)
#print axioms actual
end Vu.DefectActualMesoscopicBulkWard
