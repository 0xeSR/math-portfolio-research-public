import scripts.DefectActualMesoscopicRatioDerivative
import scripts.DefectActualMesoscopicHeightStep
import scripts.DefectActualMesoscopicFiniteBranch
/-! Actual normalized Stieltjes-height Ward estimate, including the
finite constant-eigenvector subtraction. Both raw coordinate means
and their scaled derivatives are polynomials of fixed degree in |m|. -/
noncomputable section
open Filter
open scoped Classical BigOperators Topology
open Vu.DefectActualSpectralLog Vu.DefectActualEdgeResolventMoments
open Vu.DefectActualMesoscopicCompression Vu.DefectActualWeightedCross
open Vu.DefectActualMesoscopicHeightStep Vu.DefectActualMesoscopicZeroBranch
namespace Vu.DefectActualMesoscopicMeanSlope
variable {N d:ℕ}
theorem invder(x η:ℝ)(hη:0<η):HasDerivAt (fun t=>(v x t)⁻¹) (Complex.I/(v x η)^2) η:=by
 have h:=Vu.DefectActualMesoscopicRatioDerivative.factor x η;change HasDerivAt (v x) (-Complex.I) η at h
 have hf:HasDerivAt (fun t=>1/v x t) (Complex.I/(v x η)^2) η:=by
   convert (hasDerivAt_const η (1:ℂ)).div h (shifted_eigenvalue_nonzero x η hη) using 1;ring
 simpa only [one_div] using hf
theorem absder(x η:ℝ)(hη:0<η):‖(η:ℂ)*(Complex.I/(v x η)^2)‖=(v x η)⁻¹.im:=by
 rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη,Complex.norm_I,iminv];ring
theorem scalar(G:Graph N d)(η:ℝ)(hη:0<η):
 DifferentiableAt ℝ (signal G) η ∧‖(η:ℂ)*deriv (signal G) η‖≤(signal G η).im:=by
 let H:=shifted_adjacency_hermitian G
 let F:=fun (t:ℝ)=>𝔼 i:Fin N,(v (H.eigenvalues i) t)⁻¹
 let V:=fun i:Fin N=>Complex.I/(v (H.eigenvalues i) η)^2
 have he:(signal G)=ᶠ[𝓝 η] F:=by
   filter_upwards [lt_mem_nhds hη] with t ht
   unfold F;rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin];exact congrArg (fun z:ℂ=>z/(N:ℂ)) (shifted_inverse_spectral_trace _ H t ht)
 have HD:HasDerivAt F (𝔼 i:Fin N,V i) η:=by
   unfold F V;simp only [Fintype.expect_eq_sum_div_card]
   exact (HasDerivAt.sum (u:=Finset.univ) (fun i _=>invder (H.eigenvalues i) η hη)).div_const _
 have HD':=HD.congr_of_eventuallyEq he
 refine ⟨HD'.differentiableAt,?_⟩
 rw [HD'.deriv,Finset.mul_expect,he.self_of_nhds];unfold F
 apply (RCLike.norm_expect_le (K:=ℝ)).trans;simp_rw [V,absder _ η hη];rw [Complex.im_expect]
theorem pole(η:ℝ)(hη:0<η)(hη₁:η≤1)(hN:0<N)(hd:1≤d):
 DifferentiableAt ℝ (R0 (N:=N) (d:=d)) η ∧‖(η:ℂ)*deriv (R0 (N:=N) (d:=d)) η‖≤1:=by
 have eq:R0 (N:=N) (d:=d)=fun t=>(v d t)⁻¹/(N:ℂ):=by funext t;unfold R0 v;simp only [one_div,mul_inv_rev,div_eq_mul_inv,Complex.ofReal_natCast,one_mul]
 rw [eq];have H:=(invder d η hη).div_const (N:ℂ);refine ⟨H.differentiableAt,?_⟩
 rw [H.deriv,←mul_div_assoc,norm_div,Complex.norm_natCast,absder _ _ hη]
 have hr:1≤‖v d η‖:=by
   have h₁:1≤(d:ℝ):=by exact_mod_cast hd
   apply h₁.trans;simpa only [v,Complex.sub_re,Complex.natCast_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,zero_mul,sub_zero] using Complex.re_le_norm (v d η)
 have hm:(v d η)⁻¹.im≤1:=by rw [iminv];exact (div_le_self hη.le (one_le_pow₀ hr)).trans hη₁
 apply (div_le_one (Nat.cast_pos.mpr hN)).mpr;exact hm.trans (by exact_mod_cast hN)
#print axioms scalar
#print axioms pole
end Vu.DefectActualMesoscopicMeanSlope
