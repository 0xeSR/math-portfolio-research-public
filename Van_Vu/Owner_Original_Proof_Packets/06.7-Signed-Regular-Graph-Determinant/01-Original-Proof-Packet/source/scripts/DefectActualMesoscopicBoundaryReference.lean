import scripts.DefectActualDiskReference
import scripts.DefectActualMesoscopicBranchRestart
import scripts.DefectActualMesoscopicDisplacement
import scripts.DefectActualTraceRootCoercivity
/-! Identify the actual finite graph trace, exact scalar displacement
and the normalized zero-energy HY boundary. All changes of spectral
normalization are explicit. -/
noncomputable section
open LocalLaw
open scoped Classical
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualDiskReference
open Vu.DefectActualMesoscopicBranchRestart Vu.DefectActualMicroscopicTransfer
open Vu.DefectActualEdgeResolventMoments Vu.DefectActualSpectralLog Vu.DefectActualMesoscopicDisplacement
open Vu.DefectActualPotentialDeriv Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualMesoscopicBoundaryReference
theorem boundary_eq(d:ℕ)(hd:3≤d):boundary d/(factor d:ℂ)=root d:=by
 have hf:0<factor d:=factor_pos d hd
 have hf':(factor d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hf.ne'
 have hq:((d-1:ℕ):ℂ)=(d:ℂ)-1:=by rw [Nat.cast_sub (by omega :1≤d),Nat.cast_one]
 have hd':(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have hm:(d:ℂ)-1≠0:=hq ▸ (Nat.cast_ne_zero.mpr (by omega):((d-1:ℕ):ℂ)≠0)
 unfold boundary root rationalTreeReference
 rw [Complex.I_sq,hq,show 1- -1/((d:ℂ)-1)=(d:ℂ)/((d:ℂ)-1) by field_simp]
 change Complex.I/((d:ℂ)/((d:ℂ)-1))/(factor d:ℂ)=((factor d/(d:ℝ):ℝ):ℂ)*Complex.I
 push_cast;field_simp [hf',hd',hm];ring_nf;rw [factor_square d hd];ring
theorem sig {N d:ℕ}(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η:ℝ)(hη:0<η):signal G η=Vu.DefectActualHolomorphicTrace.m G ((η:ℂ)*Complex.I):=
 congrArg (fun z:ℂ=>z/(N:ℂ)) (shifted_inverse_spectral_trace _ (shifted_adjacency_hermitian G) η hη)
theorem tree(d:ℕ)(hd:3≤d)(η:ℝ)(hη:0<η):‖center d η-root d‖≤6*η/(factor d)^2:=by
 have hf:=factor_pos d hd
 have hw:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη hf
 have h:=ref_zero d hd (param d η) hw
 rw [kestenMcKayStieltjes_eq_transform d hd _ hw] at h
 change ‖Vu.DefectActualMarkedTreeReference.m d (param d η)-boundary d‖≤_ at h
 rw [normalized_center d η hd hη] at h
 have hx:(factor d:ℂ)*center d η-boundary d=(factor d:ℂ)*(center d η-root d):=by
   rw [←boundary_eq d hd];field_simp [Complex.ofReal_ne_zero.mpr hf.ne'];ring
 rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hf] at h
 have hw':‖param d η‖=η/factor d:=by simp [param,norm_div,norm_mul,Real.norm_eq_abs,abs_of_pos hη,abs_of_pos hf]
 rw [hw'] at h
 apply (le_div_iff₀ (sq_pos_of_pos hf)).mpr
 have k:factor d*‖center d η-root d‖*factor d≤6*η:=(le_div_iff₀ hf).mp (h.trans_eq (by ring))
 linarith only [show ‖center d η-root d‖*factor d^2=factor d*‖center d η-root d‖*factor d by ring,k]
theorem dev {N d:ℕ}(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(t:ℝ)(hn:0<N)(hd:3≤d)(ht:0<t):
 |scalarDeviation G t|≤‖signal G (t/N)-root d‖+6*(t/N)/(factor d)^2:=by
 let η:=t/(N:ℝ)
 have hn':0<(N:ℝ):=Nat.cast_pos.mpr hn
 have hη:0<η:=div_pos ht hn'
 have hs:scalarDeviation G t=(signal G η-center d η).im:=by
   unfold scalarDeviation centeredLogDerivative
   rw [Vu.DefectActualTraceRootCoercivity.imaginary_center d η hd hη,Complex.sub_im]
   let z:=((Vu.DefectActualSimpleSwitchRatio.shifted G η)⁻¹).trace
   let a:=cavityU d η/(1+cavityU d η^2)
   change (z.im-(N:ℝ)*a)/(N:ℝ)=(z/((N:ℝ):ℂ)).im-((a:ℂ)*Complex.I).im
   rw [Complex.div_ofReal_im];simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
   field_simp [hn'.ne']
 rw [hs];apply (Complex.abs_im_le_norm _).trans
 exact (norm_sub_le_norm_sub_add_norm_sub _ (root d) _).trans (add_le_add_left ((norm_sub_rev _ _).le.trans (tree d hd η hη)) _)
#print axioms boundary_eq
#print axioms tree
#print axioms dev
end Vu.DefectActualMesoscopicBoundaryReference
