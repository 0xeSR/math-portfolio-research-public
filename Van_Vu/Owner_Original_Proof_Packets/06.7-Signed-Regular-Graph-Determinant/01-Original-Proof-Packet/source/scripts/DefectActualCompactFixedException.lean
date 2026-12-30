import scripts.DefectActualCompactFixedRate
noncomputable section
open Filter LocalLaw
open scoped Topology BigOperators Classical
namespace Vu.DefectActualCompactFixedException
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def A (d r:ℕ):ℝ:=((1+d*1:ℕ):ℝ)*((2*(d+1)*(2*(r+2)+2)^2*(d-1)^(3*(r+2)+1):ℕ):ℝ)+
 ((1+1*d:ℕ):ℝ)^2*((d+1:ℕ):ℝ)^(4*r+5)
theorem actual (d r:ℕ) (c:ℝ) (hd:3≤d) (hc:0≤c) (hc1:c<1):
 ∀ᶠ N:ℕ in atTop,∀_hG:Nonempty (Graph N d),∀η:ℝ,
 Vu.DefectActualCompactFixedRate.exc N d 4 (logarithmicRadius (c/4) d N) (r:ℝ) η≤(6+2*A d r)/(N:ℝ):=by
 let K:=2*(r+2)+1
 have fo:=Vu.DefectActualOrdinaryFluxLimit.actual_scaled_flux_vanish d 0 c hd hc hc1 (fun _ _=>True)
 have fs:=Vu.DefectActualBicyclicFluxLimit.actual_scaled_flux_vanish d 1 0 c hd hc hc1 (fun _ _=>True)
 filter_upwards [fo.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),fs.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_ge_atTop (2*K*LocalLaw.RegularGraph.patternSwitchSlack d K),eventually_ge_atTop 1] with N hfo hfs hsl hn
 intro hG η
 letI:=hG
 have hn0:0<N:=by omega
 have hn':0<(N:ℝ):=by exact_mod_cast hn0
 have hn1:(1:ℝ)≤N:=by exact_mod_cast hn
 have hgb:=Vu.DefectActualCommonStarGeometry.common_failure (N:=N) (d:=d) (j:=1) (r+2) (4*r+5) K hd hn0 (le_refl _) (hsl.trans (Nat.le_mul_of_pos_right N (by omega)))
 have hb:Vu.FixedCompactRadius.Vu.DefectActualCommonStarScale.bad N d 1 (r:ℝ) η≤A d r/(N:ℝ):=by
   simpa only [Vu.FixedCompactRadius.Vu.DefectActualCommonStarScale.bad,Vu.CompactRadiusTransform.fixed,Nat.floor_natCast,A,add_div] using hgb
 simp only [pow_zero,mul_one] at hfo hfs
 have ho:=hfo.le
 have hs:=hfs.le
 have h₀:2/(N:ℝ)^4≤2/(N:ℝ):=by
   apply div_le_div_of_nonneg_left (by norm_num) hn'
   simpa using (pow_le_pow_right₀ hn1 (show 1≤4 by norm_num))
 unfold Vu.DefectActualCompactFixedRate.exc
 have hoa:Vu.DefectActualOrdinaryFluxLimit.flux N d (logarithmicRadius (c/4) d N) (fun _=>True)≤1/(N:ℝ):=by apply (le_div_iff₀ hn').mpr;convert ho using 1;ring
 have hsa:Vu.DefectActualBicyclicFluxLimit.flux N d 1 (logarithmicRadius (c/4) d N) (fun _=>True)≤1/(N:ℝ):=by apply (le_div_iff₀ hn').mpr;convert hs using 1;ring
 calc _≤2*(2/(N:ℝ))+2*(A d r/(N:ℝ))+1/(N:ℝ)+1/(N:ℝ):=by linarith only [h₀,hb,hoa,hsa]
      _=_:=by ring
#print axioms actual
end Vu.DefectActualCompactFixedException
