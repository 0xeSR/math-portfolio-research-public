import scripts.DefectActualConditionalAlternateJet
import scripts.DefectActualQuadraticTraceTail
import scripts.DefectActualTraceLipschitz
/-! The graphwise iid second jet is a deterministic affine function of
the trace, the holomorphic squared trace, and N times the squared trace
deviation. All four coefficients are uniformly bounded on the actual
tree parameter set, independently of size and smoothing height. -/
noncomputable section
open Matrix Metric LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualConditionalSwitchDrift Vu.DefectActualWeightedCross
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualCovarianceTraces Vu.DefectActualConditionalAlternateJet
 Vu.DefectActualTreeCavityNormalization Vu.DefectKestenMcKayCavityGlue
 Vu.DefectActualAlternateLinearMean Vu.DefectActualQuadraticTraceTail Vu.DefectAlternateNumeratorJet
namespace Vu.DefectActualAlternateJetTraceForm
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev Params:=Fin 5→ℂ
def coef (w:Params):Fin 4→ℂ:=
  let m:=w 0;let p:=w 1;let z:=w 2;let u:=w 3;let r:=w 4
  let L:=1-2*p;let S:=L+2*m;let k:=L*z*u+2*m
  let a:=4*m^2+2*L^2;let b:=12*m*L;let c:=8*m^2+L^2
  ![r*S-b*u*m-c*u^2*(1+2*z*m),r*(4*S*k+2*(1-z*u))-b*u-2*c*u^2*z,
    -a-b*u*z-c*u^2*z^2,-k^2]
def par (d:ℕ) (η:ℝ):Params:=![center d η,p₀ d η,Z η,(d:ℂ)⁻¹,((d:ℂ)-Z η)⁻¹]
theorem continuous_coef:Continuous coef:=by
  apply continuous_pi;intro i;fin_cases i <;> simp [coef] <;> fun_prop
theorem coeff_bound:∃C:ℝ,0≤C ∧∀w:Params,‖w‖≤1→∀i,‖coef w i‖≤C:=by
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:Params) 1).exists_bound_of_continuousOn continuous_coef.continuousOn
  refine ⟨max 0 C,le_max_left ..,?_⟩;intro w hw i
  have hm:w∈closedBall (0:Params) 1:=by simpa only [mem_closedBall,dist_zero_right] using hw
  exact (norm_le_pi_norm (coef w) i).trans ((hC w hm).trans (le_max_right ..))
theorem par_bound (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η) (h1:η≤1):‖par d η‖≤1:=by
  have hm:=Vu.DefectActualHYMarkedDeletion.center_norm d η hd hη
  have hg:=Vu.DefectActualOldMarkedCavity.cavity_norm d η hd hη
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hp:‖p₀ d η‖≤1:=by
    dsimp [p₀];rw [norm_mul,norm_neg];simpa only [one_mul] using mul_le_mul hm hg (norm_nonneg _) zero_le_one
  have hz:‖Z η‖≤1:=by simpa [Z,Real.norm_eq_abs,abs_of_pos hη] using h1
  have hu:‖(d:ℂ)⁻¹‖≤1:=by rw [norm_inv,Complex.norm_natCast];exact inv_le_one_of_one_le₀ hd1
  have hreal:(d:ℝ)≤‖(d:ℂ)-Z η‖:=by simpa [Z] using Complex.re_le_norm ((d:ℂ)-Z η)
  have hr:‖((d:ℂ)-Z η)⁻¹‖≤1:=by rw [norm_inv];exact inv_le_one_of_one_le₀ (hd1.trans hreal)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i;fin_cases i <;> first | exact hm | exact hp | exact hz | exact hu | exact hr
variable {N d:ℕ}
def diffTrace (G:Graph N d) (η:ℝ):ℂ:=(resolvent G η*resolvent G η).trace/(N:ℂ)
def av (G:Graph N d) (η:ℝ):ℂ:=B G (fun e f=>jet (center d η) (p₀ d η) 1 (marks G η (center d η) (p₀ d η) e f))
theorem scale0 (n r:ℂ) (hn:n≠0):n*(r/n^2)=r/n:=by field_simp [hn];ring
theorem scale1 (n u z m r:ℂ) (hn:n≠0):n*(u*(m+z*r)/n^2)=u*(m/n+z*(r/n)):=by field_simp [hn];ring
theorem scale2 (n u z m r:ℂ) (hn:n≠0):n*(u^2*(n+2*z*m+z^2*r)/n^2)=u^2*(1+2*z*(m/n)+z^2*(r/n)):=by field_simp [hn];ring
set_option maxRecDepth 6000 in
theorem actual (G:Graph N d) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η):
  let H:=signal G η-center d η;let c:=coef (par d η)
  (N:ℂ)*av G η=c 0+c 1*H+c 2*diffTrace G η+c 3*(N:ℂ)*H^2:=by
  intro H c
  let m:=center d η;let p:=p₀ d η;let z:=Z η;let u:=(d:ℂ)⁻¹
  have hhN:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have hm:signal G η=m+H:=by unfold H m;ring
  have hj:j G η p=z*u*H:=by
    unfold j;rw [show p=(1+Z η*m)/(d:ℂ) from Vu.DefectActualMeanBondInverse.tree_edge d η hη hd]
    change (1+z*signal G η)/(d:ℂ)-(1+z*m)/(d:ℂ)=_
    rw [hm];unfold u;ring
  have hs:h G η m=H:=rfl
  have hMean:meanLin G η m p=((1-2*p)*z*u+2*m)*H:=by rw [meanLin,hj,hs];ring
  have hR:(N:ℂ)*R0 (N:=N) (d:=d) η=((d:ℂ)-z)⁻¹:=by
    change (N:ℂ)*(1/((N:ℂ)*((d:ℂ)-z)))=_;rw [one_div,_root_.mul_inv_rev];rw [mul_left_comm, mul_inv_cancel₀ hhN, mul_one]
  have h0:(N:ℂ)*t₀ G η=diffTrace G η:=scale0 _ _ hhN
  have h1:(N:ℂ)*t₁ G η=u*(signal G η+z*diffTrace G η):=scale1 _ _ _ (resolvent G η).trace _ hhN
  have h2:(N:ℂ)*t₂ G η=u^2*(1+2*z*signal G η+z^2*diffTrace G η):=scale2 _ _ _ (resolvent G η).trace _ hhN
  have hw:=Vu.DefectActualConditionalAlternateJet.actual G η m p hN (by omega) hη
  change av G η=_ at hw
  let k:=(1-2*p)*z*u+2*m
  have mat:(N:ℂ)*av G η= -((N:ℂ)*(k*H)^2)+((1-2*p+2*m)*(1+4*(k*H))+2*(H-z*u*H))*((N:ℂ)*R0 (N:=N) (d:=d) η)-
      (4*m^2+2*(1-2*p)^2)*((N:ℂ)*t₀ G η)-12*m*(1-2*p)*((N:ℂ)*t₁ G η)-(8*m^2+(1-2*p)^2)*((N:ℂ)*t₂ G η):=by
    rw [hw,hMean,hs,hj];dsimp only [k];ring
  rw [mat,hR,h0,h1,h2,hm]
  dsimp only [c,coef,par,k,m,p,z,u]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons,Matrix.head_fin_const]
  ring
def risk (G:Graph N d) (η:ℝ):ℝ:=1+(N:ℝ)*‖signal G η-center d η‖^2+size G η
theorem bound:∃K:ℝ,0≤K ∧∀N d:ℕ,∀(G:Graph N d)(η:ℝ),0<N→3≤d→0<η→η≤1→(N:ℝ)*‖av G η‖≤K*risk G η:=by
  obtain ⟨C,hC,h⟩:=coeff_bound;refine ⟨2*C,by positivity,?_⟩
  intro N d G η hN hd hη h1
  let H:=signal G η-center d η;let c:=coef (par d η);let J:=diffTrace G η
  have hC':∀i,‖c i‖≤C:=h _ (par_bound d η hd hη h1)
  have hn:1≤(N:ℝ):=by exact_mod_cast hN
  have hH:‖H‖≤1+(N:ℝ)*‖H‖^2:=by nlinarith only [sq_nonneg (‖H‖-1/2),mul_le_mul_of_nonneg_right hn (sq_nonneg ‖H‖)]
  rw [←Complex.norm_natCast N,←norm_mul,actual G η hN hd hη]
  change ‖c 0+c 1*H+c 2*J+c 3*(N:ℂ)*H^2‖≤2*C*(1+(N:ℝ)*‖H‖^2+‖J‖)
  apply (norm_add_le ..).trans;apply le_trans (add_le_add_right (norm_add_le ..) _);apply le_trans (add_le_add_right (add_le_add_right (norm_add_le ..) _) _)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have ha:=mul_le_mul_of_nonneg_right (hC' 1) (norm_nonneg H)
  have hb:=mul_le_mul_of_nonneg_right (hC' 2) (norm_nonneg J)
  have hc:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC' 3) (Nat.cast_nonneg N)) (sq_nonneg ‖H‖)
  nlinarith only [hC' 0,ha,hb,hc,mul_le_mul_of_nonneg_left hH hC,mul_nonneg hC (norm_nonneg J)]
#print axioms continuous_coef
#print axioms coeff_bound
#print axioms par_bound
#print axioms actual
#print axioms bound
end Vu.DefectActualAlternateJetTraceForm
