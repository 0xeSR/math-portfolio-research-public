import scripts.DefectActualMesoscopicBoundaryReference
import scripts.DefectActualMesoscopicPolylogTest
import scripts.DefectActualMesoscopicCutTransfer
/-! On a common physical-branch event the uniform stochastic second
moment of the actual determinant tester gives the exact first-moment
bound C/t needed by FTC. Bad graphs are never assigned a logdet bound. -/
noncomputable section
open Set MeasureTheory GeneralizedBulk GeneralizedBulk.Graph
open scoped Classical BigOperators
open Vu.DefectActualMesoscopicBranchRestart Vu.DefectActualMesoscopicBoundaryReference
open Vu.DefectActualMicroscopicTransfer Vu.DefectActualSourceRescaling Vu.DefectActualMesoscopicGraphStationarity
open Vu.DefectActualEdgeResolventMoments Vu.DefectActualMesoscopicDisplacement Vu.DefectCanonicalSourceSpectrum
open Vu.DefectActualMesoscopicCutTransfer
namespace Vu.DefectActualMesoscopicBranchMoment
def B(d:ℕ):ℝ:=(505+24*densityZero d/(factor d)^2)/(4*densityZero d)
theorem point {N d:ℕ}(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(hn:0<N)(hd:3≤d)(t:ℝ)(ht:1≤t)(htN:t^2≤N)
 (he:t/N+1/N≤1/10000)(hw:‖signal G (t/N)-root d‖≤2*rad d):
 |scalarDeviation G t|≤B d*(1+t^2*A₀ G (t/N)^2)/t:=by
 let x:ℝ:=N;let η:=t/x;let w:=signal G η;let σ:=densityZero d;let a:=A₀ G η
 have hx:0<x:=Nat.cast_pos.mpr hn
 have ht':0<t:=zero_lt_one.trans_le ht
 have hη:0<η:=div_pos ht' hx
 have htx:t≤x:=by change t^2≤x at htN;nlinarith only [htN,mul_nonneg ht'.le (sub_nonneg.mpr ht)]
 have hη₁:η≤1:=(div_le_one hx).mpr htx
 have hp:0<σ:=densityZero_pos d hd
 have hhp:0≤w.im:=(norm_nonneg _).trans (Vu.DefectActualMesoscopicMeanSlope.scalar G η hη).2
 have h₀:=Vu.DefectActualMesoscopicFiniteBranch.actual hn hd hη.le hη₁ w hhp (stable hn hd hη.le hη₁ w hw he)
 have hc:=weakCap d hd w hw
 have h9:(1+‖w‖)^2≤9:=by nlinarith only [pow_le_pow_left₀ (by positivity:0≤1+‖w‖) (add_le_add_left hc 1) 2]
 have h9':=mul_le_mul_of_nonneg_left h9 (show 0≤28*(η+1/x) by positivity)
 have hA:4*σ*‖w-root d‖≤2*a+252*(η+1/x):=by
   change 4*σ*‖w-root d‖≤2*a+28*(η+1/x)*(1+‖w‖)^2 at h₀
   linarith only [h₀,h9']
 have hηt:η≤1/t:=by rw [div_le_div_iff₀ hx ht'];nlinarith only [htN]
 have hxt:1/x≤1/t:=one_div_le_one_div_of_le ht' htx
 have hA':4*σ*‖w-root d‖≤2*a+504/t:=hA.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hηt hxt) (show 0≤(252:ℝ) by norm_num)) _).trans_eq (by ring))
 have hdv:=dev G t hn hd ht'
 have hcc:6*η/(factor d)^2≤(6/(factor d)^2)/t:=by
   apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hηt (by norm_num:0≤(6:ℝ))) (sq_nonneg _)).trans_eq;ring
 have hD:4*σ*|scalarDeviation G t|≤2*a+504/t+4*σ*((6/(factor d)^2)/t):=by
   have h:=mul_le_mul_of_nonneg_left (hdv.trans (add_le_add_left hcc _)) (show 0≤4*σ by positivity)
   change 4*σ*|scalarDeviation G t|≤4*σ*(‖w-root d‖+_) at h
   linarith only [h,hA']
 have c:=mul_le_mul_of_nonneg_right hD ht'.le
 have hD':4*σ*(|scalarDeviation G t| *t)≤2*(a*t)+504+24*σ/(factor d)^2:=by
   calc
     _=4*σ*|scalarDeviation G t| *t:=by ring
     _≤_:=c
     _=_:=by field_simp [ht'.ne', (Vu.DefectActualTreeCavityNormalization.factor_pos d hd).ne'];ring
 have hZ:2*(a*t)≤1+t^2*a^2:=by nlinarith only [sq_nonneg (a*t-1)]
 have hy:0≤(504+24*σ/(factor d)^2)*(t^2*a^2):=by positivity
 apply (le_div_iff₀ ht').mpr
 change |scalarDeviation G t| *t≤(505+24*σ/(factor d)^2)/(4*σ)*(1+t^2*a^2)
 rw [div_mul_eq_mul_div];apply (le_div_iff₀ (show 0<4*σ by positivity)).mpr
 nlinarith only [hD',hZ,hy]
theorem moment {N d:ℕ}[Nonempty (RegularGraph N d)](C:Set (RegularGraph N d))(hn:0<N)(hd:3≤d)(t K:ℝ)
 (ht:1≤t)(htN:t^2≤N)(he:t/N+1/N≤1/10000)
 (hc:∀g∈C,‖signal (localGraph g) (t/N)-root d‖≤2*rad d)
 (hL:(∫g,A₀ (localGraph g) (t/N)^2 ∂regularGraphLaw N d)≤K/t^2):
 (∫g,if g∈C then |scalarDeviation (localGraph g) t| else 0 ∂regularGraphLaw N d)≤B d*(1+K)/t:=by
 have ht':0<t:=zero_lt_one.trans_le ht
 have hB:0<B d:=by have hp:=densityZero_pos d hd;unfold B;positivity
 rw [←avg] at hL ⊢
 apply (Finset.expect_le_expect (s:=Finset.univ) (g:=fun g=>B d/t*(1+t^2*A₀ (localGraph g) (t/N)^2)) _).trans
 · rw [←Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const,←Finset.mul_expect]
   have h:=mul_le_mul_of_nonneg_left hL (sq_nonneg t)
   have H:t^2*(𝔼 g:RegularGraph N d,A₀ (localGraph g) (t/N)^2)≤K:=h.trans_eq (by field_simp)
   exact (mul_le_mul_of_nonneg_left (add_le_add_left H 1) (div_nonneg hB.le ht'.le)).trans_eq (by ring)
 · intro g _;by_cases hg:g∈C
   · rw [if_pos hg];exact (point (localGraph g) hn hd t ht htN he (hc g hg)).trans_eq (by ring)
   · rw [if_neg hg];positivity
#print axioms point
#print axioms moment
end Vu.DefectActualMesoscopicBranchMoment
