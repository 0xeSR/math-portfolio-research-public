import scripts.DefectActualMesoscopicGraphSlope
import scripts.DefectActualMesoscopicCenterBudget
/-! A single good graph set, all real mesoscopic heights. Once t=Nη
is below a small fixed positive power of N, both physical variances,
and the rejection mass, are ≤K(1+|m|)/t with fixed K. -/
noncomputable section
open Filter Set MeasureTheory GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical Topology
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicCompression Vu.DefectActualMesoscopicPhysicalEnergy
open Vu.DefectActualMesoscopicPhysicalSlope Vu.DefectActualEdgeResolventMoments Vu.DefectActualMesoscopicGrowingBudget
open Vu.DefectActualMesoscopicCenterBudget
namespace Vu.DefectActualMesoscopicVarianceGoodSet
theorem power{n t α γ:ℝ}(hn:1≤n)(ht:0<t)(h:γ≤α)(hc:t≤n^γ):n^(-α)≤1/t:=by
 have hN:0<n:=zero_lt_one.trans_le hn
 rw [Real.rpow_neg hN.le,one_div]
 exact (inv_le_inv₀ (Real.rpow_pos_of_pos hN _) ht).mpr (hc.trans (Real.rpow_le_rpow_of_exponent_le hn h))
theorem variance(w:ℂ){t K A f c:ℝ}(ht:0<t)(hK:1≤K)(hA:0≤A)(hc:0≤c)(hck:c≤K)(hak:A≤K)(hf:f≤1/t):
 c*w.im/t+A*f≤K*M w/t:=by
 have hk₀:0≤K:=zero_le_one.trans hK
 have h₁':c*w.im≤K*‖w‖:=(mul_le_mul_of_nonneg_left (Complex.im_le_norm w) hc).trans (mul_le_mul_of_nonneg_right hck (norm_nonneg w))
 have h₂: A*f≤K*(1/t):=(mul_le_mul_of_nonneg_left hf hA).trans (mul_le_mul_of_nonneg_right hak (by positivity))
 apply (add_le_add (div_le_div_of_nonneg_right h₁' ht.le) h₂).trans
 unfold M
 rw [show K*‖w‖/t+K*(1/t)=(K*‖w‖+K)/t by ring]
 apply div_le_div_of_nonneg_right _ ht.le;nlinarith only [hk₀,mul_nonneg hk₀ (norm_nonneg w)]
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∃β γ T K:ℝ,0<β ∧0<γ ∧0<T ∧1≤K ∧∃G:(n:ℕ)→Set (RegularGraph (N n) (m+2)),(∀n,MeasurableSet (G n)) ∧
 ∀ᶠ n in atTop,(regularGraphLaw (N n) (m+2)).real (G n)ᶜ≤T*(N n:ℝ)^(-β) ∧
 ∀g∈G n,∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→(N n:ℝ)*η≤(N n:ℝ)^γ→(deg m (N n:ℝ):ℝ)*η^2≤1→
 let G₀:=localGraph g;let μ:=signal G₀ η;let bound:=K*M μ/((N n:ℝ)*η)
 (∀i j:Fin 4,(𝔼 s:Pair G₀,‖cen (ent G₀ η i j) s‖^2)≤bound) ∧
 (∀i j:Fin 4,(𝔼 s:Pair G₀,‖physical G₀ η i j s‖^2)≤bound) ∧(2*((m+2:ℕ):ℝ)+4)/N n≤bound:=by
 obtain ⟨β,χ,A,T,hβ,hχ,hA,hT,G,hG,H⟩:=Vu.DefectActualMesoscopicGraphWard.actual hm N hn hl
 obtain ⟨β',χ',A',T',hβ',hχ',hA',hT',G',hG',H'⟩:=Vu.DefectActualMesoscopicGraphSlope.actual hm N hn hl
 let k:ℝ:=80+A+A'+2*((m+2:ℕ):ℝ)
 have hd:0≤((m+2:ℕ):ℝ):=Nat.cast_nonneg _
 have hk:1≤k:=by dsimp [k];linarith only [hA,hA',hd]
 refine ⟨min β β',min χ χ',T+T',k,lt_min hβ hβ',lt_min hχ hχ',add_pos hT hT',hk,fun n=>G n∩G' n,fun n=>(hG n).inter (hG' n),?_⟩
 filter_upwards [H,H'] with n h h'
 have hn₁:1≤(N n:ℝ):=by exact_mod_cast hn n
 letI:=regularGraphLaw_isProbability (N n) (m+2)
 constructor
 · rw [compl_inter];apply (measureReal_union_le _ _).trans
   have u:=Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg (min_le_left β β'))
   have v:=Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg (min_le_right β β'))
   nlinarith only [h.1,h'.1,mul_le_mul_of_nonneg_left u hT.le,mul_le_mul_of_nonneg_left v hT'.le]
 · intro g hg η hη hη₁ ht htop hdeg G₀ μ bound
   have ht':0<(N n:ℝ)*η:=zero_lt_one.trans_le ht
   have h₁:=variance μ ht' hk hA.le (show (0:ℝ)≤8 by norm_num) (show (8:ℝ)≤k by dsimp [k];linarith only [hA,hA',hd]) (show A≤k by dsimp [k];linarith only [hA',hd]) (power hn₁ ht' (min_le_left χ χ') htop)
   have h₂:=variance μ ht' hk hA'.le (show (0:ℝ)≤72 by norm_num) (show (72:ℝ)≤k by dsimp [k];linarith only [hA,hA',hd]) (show A'≤k by dsimp [k];linarith only [hA,hd]) (power hn₁ ht' (min_le_right χ χ') htop)
   refine ⟨fun i j=>(h.2 g hg.1 η hη hη₁ ht i j).trans h₁,fun i j=>(h'.2 g hg.2 η hη hη₁ ht hdeg i j).trans h₂,?_⟩
   have hN:0<(N n:ℝ):=Nat.cast_pos.mpr (hn n)
   have hrep:2*((m+2:ℕ):ℝ)+4≤k:=by dsimp [k];linarith only [hA,hA']
   have hm':1≤M μ:=by unfold M;linarith only [norm_nonneg μ]
   unfold bound;apply (div_le_div_of_nonneg_right hrep hN.le).trans
   apply (div_le_div_of_nonneg_left (zero_le_one.trans hk) ht' (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hη₁ hN.le)).trans
   exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hk) hm') ht'.le
#print axioms actual
end Vu.DefectActualMesoscopicVarianceGoodSet
