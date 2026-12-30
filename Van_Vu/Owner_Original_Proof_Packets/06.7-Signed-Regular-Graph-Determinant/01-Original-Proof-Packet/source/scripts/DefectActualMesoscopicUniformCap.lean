import scripts.DefectActualMesoscopicGraphWard
import GeneralizedBulk.Graph.GraphCappedMoments
/-! Uniform-in-real-height finite scalar capped moments under the true
finite graph law. The height and truncation may depend on graph size.
A fixed-Y eventual theorem is NOT interchanged with this choice. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External.RegularSpectralData GeneralizedBulk.Analysis GeneralizedBulk.Exterior
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicPhysicalEnergy
open Vu.DefectActualMesoscopicCompression Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicUniformCap
theorem fiber {d:ℕ}(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (n:ℕ)(g:RegularGraph (N n) d)(η:ℝ)(hη:0<η)(hd:0<d)(i j:Fin 4):
 (∫s:{s:EdgePairState (N n) d//edgePairGraph s=g},‖graphDeviation s.val (spectralParameter 0 η) i j‖^2 ∂finiteUniform {s:EdgePairState (N n) d//edgePairGraph s=g})=
 (𝔼 s:Pair (localGraph g),‖cen (ent (localGraph g) η i j) s‖^2):=by
 let ω:UniformEnsemble d N:=Function.update (fun k=>Classical.choice (inferInstance:Nonempty (RegularGraph (N k) d))) n g
 have hw:ω n=g:=by simp [ω]
 have h:=(canonicalSpectralData d N hn hl).graphFiber_variance_eq_proposal_variance n ω hd (spectralParameter 0 η) (by simpa using hη.ne') i j
 rw [←Vu.DefectActualMesoscopicGraphWard.universal d N hn hl n ω η hd i j] at h
 rw [canonicalSpectralData_spectralRegularGraph,hw] at h
 exact h
theorem height {N d:ℕ}(g:RegularGraph N d)(η:ℝ):graphHeight g (spectralParameter 0 η)=‖signal (localGraph g) η‖:=by
 unfold graphHeight graphNormalizedScalar graphResolvent signal Vu.DefectActualSimpleSwitchRatio.shifted
 simp only [spectralParameter,Complex.ofReal_zero,zero_add];congr 1;ring
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∃β T B step:ℝ,0<β ∧0<T ∧0<B ∧0<step ∧∃G:(n:ℕ)→Set (RegularGraph (N n) (m+2)),(∀n,MeasurableSet (G n)) ∧
 ∀ᶠ n in atTop,(regularGraphLaw (N n) (m+2)).real (G n)ᶜ≤T*(N n:ℝ)^(-β) ∧
 ∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→∀R q:ℕ,
 (∫g,min (goodExcess (G n) (fun g=>‖signal (localGraph g) η‖) B g) (step*(R:ℝ))^q ∂regularGraphLaw (N n) (m+2))≤
 step^q*(geometricMomentConstant q+2*((4+2*((m+2:ℕ):ℝ))/(N n:ℝ)+T*(N n:ℝ)^(-β))*(R:ℝ)*((R+1:ℕ):ℝ)^q):=by
 obtain ⟨β,χ,A,T,hβ,hχ,hA,hT,G,hG,h⟩:=Vu.DefectActualMesoscopicGraphWard.actual hm N hn hl
 have hd:0 < m+2:=by omega
 have hE:|(0:ℝ)|<((m+2:ℕ):ℝ):=by rw [abs_zero];exact_mod_cast hd
 obtain ⟨B,step,hB,hstep,H⟩:=exists_graph_capped_goodExcess_moments (m+2) hd 0 hE 1 zero_lt_one (8+A) (by positivity)
 refine ⟨β,T,B,step,hβ,hT,hB,hstep,G,hG,?_⟩
 filter_upwards [h] with n hn'
 refine ⟨hn'.1,?_⟩;intro η hη hη₁ ht R q
 have hc(g)(hg:g∈G n)(i j:Fin 4): (∫s:{s:EdgePairState (N n) (m+2)//edgePairGraph s=g},‖graphDeviation s.val (spectralParameter 0 η) i j‖^2 ∂finiteUniform {s:EdgePairState (N n) (m+2)//edgePairGraph s=g})≤(8+A)*(1+graphHeight g (spectralParameter 0 η)):=by
   rw [fiber N hn hl n g η hη hd i j,height]
   apply (hn'.2 g hg η hη hη₁ ht i j).trans
   have h₁:8*(signal (localGraph g) η).im/((N n:ℝ)*η)≤8*‖signal (localGraph g) η‖:=by
     apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Complex.im_le_norm _) (by norm_num)) (zero_le_one.trans ht)).trans
     exact div_le_self (by positivity) ht
   have hN:1≤(N n:ℝ):=by exact_mod_cast (show 1≤N n by exact hn n)
   have h₂:(N n:ℝ)^(-χ)≤1:=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hχ.le)
   nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hA.le,mul_nonneg hA.le (norm_nonneg (signal (localGraph g) η))]
 have hh:=H (N n) (hn n) η hη hη₁ ht (G n) hc R q
 simp_rw [height] at hh
 apply hh.trans;gcongr;exact hn'.1
#print axioms fiber
#print axioms height
#print axioms actual
end Vu.DefectActualMesoscopicUniformCap
