import scripts.DefectActualMesoscopicPhysicalContraction
import scripts.DefectActualMesoscopicVarianceGoodSet
import scripts.DefectActualMesoscopicCutTransfer
/-! Unconditional squared reversal-test estimate under the actual
simple regular graph law. Height is arbitrary in the stated range,
not fixed before graph size. -/
noncomputable section
open Filter Set MeasureTheory GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Analysis
open scoped BigOperators Classical Topology
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicGraphStationarity Vu.DefectActualMesoscopicCenterBudget
open Vu.DefectActualMesoscopicCappedPolynomial Vu.DefectActualMesoscopicCutTransfer Vu.DefectActualMesoscopicGrowingBudget
open Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicUnconditionalL2
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∃β γ a:ℝ,0<β ∧0<γ ∧0<a ∧∀q:ℕ,∃C:ℝ,0<C ∧∀ᶠ n in atTop,∀η:ℝ,0<η→η≤1→
 1≤(N n:ℝ)*η→(N n:ℝ)*η≤(N n:ℝ)^γ→(deg m (N n:ℝ):ℝ)*η^2≤1→
 let t:=(N n:ℝ)*η;let L:=a*(logarithmicCap (N n):ℝ)
 (∫g,A₀ (localGraph g) η^2 ∂regularGraphLaw (N n) (m+2))≤C*(1/t^2+(N n:ℝ)^(-β)+1/L^q):=by
 obtain ⟨β,γ,T,K,hβ,hγ,hT,hK,V,hV,H⟩:=Vu.DefectActualMesoscopicVarianceGoodSet.actual hm N hn hl
 obtain ⟨β',T',B,a,hβ',hT',hB,ha,U,hU,h⟩:=Vu.DefectActualMesoscopicCappedPolynomial.actual hm N hn hl
 obtain ⟨C6,h6,H6⟩:=h 6
 refine ⟨min β β',γ,a,lt_min hβ hβ',hγ,ha,?_⟩;intro q
 obtain ⟨Cq,hq,Hq⟩:=h q
 let C₀:=300000000*K^2*6^6*C6;let C:=C₀+5*(T+T')+5*Cq
 have hC₀:0≤C₀:=by dsimp [C₀];positivity
 have hC:0<C:=by dsimp [C];linarith only [hC₀,hT,hT',hq]
 refine ⟨C,hC,?_⟩
 have hlim:=logarithmicCap_tendsto_atTop N hl
 filter_upwards [H,H6,Hq,hlim.eventually_ge_atTop 1] with n hh h6n hqn hN₁
 intro η hη hη₁ ht htop hdeg t L
 let d:=m+2;let μ:=regularGraphLaw (N n) d
 let f:=fun g:RegularGraph (N n) d=>‖signal (localGraph g) η‖
 let m₀:=fun g:RegularGraph (N n) d=>M (signal (localGraph g) η)
 let Cn:=V n∩cut (U n) f B L
 letI:DecidablePred (fun g=>g∈Cn):=fun g=>Classical.propDecidable (g∈Cn)
 let cost:=fun g=>K*m₀ g/t
 have hL:0<L:=mul_pos ha (Nat.cast_pos.mpr (show 0<logarithmicCap (N n) by omega))
 have ht':0<t:=zero_lt_one.trans_le ht
 have hN:1≤(N n:ℝ):=by exact_mod_cast hn n
 have hx:=hqn.2 η hη hη₁ ht
 have hx₆:=h6n.2 η hη hη₁ ht
 have he:μ.real Cnᶜ≤(T+T')*(N n:ℝ)^(-(min β β'))+Cq/L^q:=by
   have htq:μ.real {g|g∈U n ∧ B+L≤f g}≤Cq/L^q:=(le_div_iff₀ (pow_pos hL q)).mpr (by rw [mul_comm];exact hx.2)
   apply (compl_cut (V n) (U n) f B L).trans
   have a₁:=Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left β β'));have a₂:=Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_right β β'))
   nlinarith only [hh.1,hqn.1,htq,mul_le_mul_of_nonneg_left a₁ hT.le,mul_le_mul_of_nonneg_left a₂ hT'.le]
 have hM:(𝔼 g:RegularGraph (N n) d,if g∈Cn then m₀ g^6 else 0)≤6^6*C6:=by
   apply (Finset.expect_le_expect (s:=Finset.univ) (g:=fun g=>6^6*(if g∈cut (U n) f B L then (1+f g)^6 else 0)) _).trans
   · rw [←Finset.mul_expect,avg];exact mul_le_mul_of_nonneg_left hx₆.1 (by positivity)
   · intro g _;by_cases hg:g∈Cn
     · have hu:g∈cut (U n) f B L:=hg.2;simp only [if_pos hg,if_pos hu,m₀,M,f,mul_pow,le_refl]
     · simp only [if_neg hg];split_ifs <;> positivity
 have hp(g:RegularGraph (N n) d)(hg:g∈Cn):=hh.2 g hg.1 η hη hη₁ ht htop hdeg
 letI:Nonempty (Vu.DefectActualMesoscopicCompression.Graph (N n) d):=(inferInstance:Nonempty (RegularGraph (N n) (m+2)))
 have hc:=Vu.DefectActualMesoscopicPhysicalContraction.actual η K (hn n) (show 3≤d by dsimp [d];omega) hη hη₁ hK (fun g=>g∈Cn) cost cost
   (fun g hg=> (hp g hg).1) (fun g hg=>(hp g hg).2.1) (fun _ _=>le_rfl) (fun _ _=>le_rfl) (fun g hg=>(hp g hg).2.2)
 have hr:=remove (N:=N n) (d:=d) η Cn
 change (𝔼 g:RegularGraph (N n) d,if g∈Cn then A₀ (localGraph g) η^2 else 0)≤(300000000*K^2/t^2)*(𝔼 g:RegularGraph (N n) d,if g∈Cn then m₀ g^6 else 0)+4*(𝔼 g:RegularGraph (N n) d,if g∈Cn then (0:ℝ) else 1) at hc
 have hprob:(𝔼 g:RegularGraph (N n) d,if g∈Cn then (0:ℝ) else 1)=μ.real Cnᶜ:=prob Cn
 have H':(∫g,A₀ (localGraph g) η^2 ∂μ)≤C₀/t^2+5*μ.real Cnᶜ:=by
   have hc₁:=mul_le_mul_of_nonneg_left hM (show 0≤300000000*K^2/t^2 by positivity)
   have hc₂:=add_le_add hc₁ (le_of_eq (congrArg (fun x:ℝ=>4*x) hprob))
   apply hr.trans;apply (add_le_add_right (hc.trans hc₂) _).trans_eq
   dsimp [C₀,μ];ring
 apply H'.trans;apply (add_le_add_left (mul_le_mul_of_nonneg_left he (show 0≤(5:ℝ) by norm_num)) _).trans
 have h1:0≤1/t^2:=by positivity
 have h2:0≤(N n:ℝ)^(-(min β β')):=Real.rpow_nonneg (Nat.cast_nonneg _) _
 have h3:0≤1/L^q:=by positivity
 have h4:C₀≤C:=by dsimp [C];linarith only [hT,hT',hq]
 have h5:5*(T+T')≤C:=by dsimp [C];linarith only [hC₀,hq]
 have h₆:5*Cq≤C:=by dsimp [C];linarith only [hC₀,hT,hT']
 calc
   _=C₀*(1/t^2)+(5*(T+T'))*((N n:ℝ)^(-(min β β')))+(5*Cq)*(1/L^q):=by ring
   _≤C*(1/t^2)+C*((N n:ℝ)^(-(min β β')))+C*(1/L^q):=add_le_add (add_le_add (mul_le_mul_of_nonneg_right h4 h1) (mul_le_mul_of_nonneg_right h5 h2)) (mul_le_mul_of_nonneg_right h₆ h3)
   _=_:=by ring
#print axioms actual
end Vu.DefectActualMesoscopicUnconditionalL2
