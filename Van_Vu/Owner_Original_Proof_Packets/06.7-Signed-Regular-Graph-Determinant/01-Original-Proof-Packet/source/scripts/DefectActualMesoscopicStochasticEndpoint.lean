import scripts.DefectActualMesoscopicCommonBranch
import scripts.DefectActualMesoscopicIntegerScales
import scripts.DefectActualMesoscopicMovingIntegral
import scripts.DefectActualOrderedTransportAssembly
/-! Endpoint of the actual microscopic stochastic argument. The sole
remaining assumption in the magnitude theorem is macroscopic/fixed-H;
no INDEPENDENT stochastic hypothesis about microscopic spectra or
two-switch residuals appears in this statement. Sign is separate. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology
open Vu.DefectUniformGraphEndpoint Vu.DefectActualMicroscopicTransfer Vu.DefectActualMesoscopicDisplacement
open Vu.DefectActualMesoscopicIntegerScales Vu.DefectUniformGraphTransportLedger
namespace Vu.DefectActualMesoscopicStochasticEndpoint
theorem smoothing {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)
 [hh:∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∀δ>0,Tendsto (fun n=>(regularGraphLaw (N n) (m+2)).real {g|δ< |realNormalized (N n) (m+2) g-smoothNormalized (N n) (m+2) 401 g|}) atTop (𝓝 0):=by
 let d:=m+2;have hd:3≤d:=by dsimp [d];omega
 let σ:=densityZero d;have hσ:0<σ:=densityZero_pos d hd
 let T:=fun n=>lower (N n);let J:=fun n=>upper (N n);let Y:=fun n=>σ*(T n:ℝ)
 obtain ⟨hT,hTl,hY,hs,ht,hc,hJ,H⟩:=Vu.DefectActualMesoscopicIntegerScales.actual N hn hi σ hσ
 have hn':∀n,0<N n:=fun n=>Nat.zero_lt_one.trans (hn n)
 letI:∀n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) (m+2)):=hh
 have hlo:∀ᶠ n in atTop,etaLower (N n) 401≤(J n:ℝ)/(N n:ℝ):=Eventually.of_forall fun n=>div_le_div_of_nonneg_right (H n).2 (Nat.cast_nonneg _)
 obtain ⟨C,hC,S,hS,hM⟩:=Vu.DefectActualMesoscopicCommonBranch.actual hm N T J hn' hi hT hTl (hc.mono (fun _ H=>H.2)) hJ hlo
 let good:=(fun (n:ℕ)(g:RegularGraph (N n) d)=>g∈S n)
 have hbad:Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|¬good n g}) atTop (𝓝 0):=hS
 have hba:∀ᶠ n in atTop,1≤Y n/densityZero d ∧Y n/densityZero d≤Real.log (N n:ℝ)^401:=by
   filter_upwards [hc] with n h;rw [(H n).1];exact ⟨by exact_mod_cast hT n,h.1⟩
 have hbound:∀ᶠ n in atTop,∀t∈Icc (Y n/densityZero d) (Real.log (N n:ℝ)^401),
    (∫g,if good n g then |scalarDeviation g t| else 0 ∂regularGraphLaw (N n) d)≤C/t:=by
   filter_upwards [hM] with n h;intro t ht'
   exact h t ⟨((H n).1.ge.trans ht'.1),ht'.2.trans (H n).2⟩
 have h₁:=Vu.DefectActualMesoscopicMovingIntegral.actual N d 401 Y C hC.le hd hn hi good hbad hba hbound
 have h₂:=Vu.DefectActualCenteredGrowingEndpoint.actual N d hd hn hi Y hY hs ht
 intro δ hδ
 apply squeeze_zero' (Eventually.of_forall (fun _=>measureReal_nonneg)) _ (by simpa only [add_zero] using (h₁ (δ/2) (half_pos hδ)).add (h₂ (δ/2) (half_pos hδ)))
 filter_upwards with n
 let F:=microscopicCenteredNormalized (N n) d (Y n);let X:=realNormalized (N n) d;let V:=smoothNormalized (N n) d 401
 have hE:{g:RegularGraph (N n) d|δ< |X g-V g|}⊆{g|δ/2< |F g-V g|}∪{g|δ/2< |F g-X g|}:=by
   intro g hg;by_contra h;push_neg at h
   have h₀:|F g-V g|≤δ/2:=le_of_not_gt (fun H=>h (Or.inl H))
   have h₁':|F g-X g|≤δ/2:=le_of_not_gt (fun H=>h (Or.inr H))
   have h₂':=abs_sub_le (X g) (F g) (V g)
   rw [abs_sub_comm (X g) (F g)] at h₂';exact (not_lt_of_ge (h₂'.trans (by linarith only [h₀,h₁']))) hg
 exact (measureReal_mono hE).trans (measureReal_union_le _ _)
theorem magnitude {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)
 [∀n,Nonempty (RegularGraph (N n) (m+2))]
 (coarse:∀H:ℝ,0<H→H≤1→∀u:ℝ,Tendsto (fun n=>charAtHeight (N n) (m+2) u H) atTop (𝓝 1)):
 Tendsto (fun n=>realLaw (N n) (m+2)) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧
 Tendsto (fun n=>(regularGraphLaw (N n) (m+2)).real {g|detReal g=0}) atTop (𝓝 0):=by
 have hd:3 ≤ m+2:=by omega
 have L:=Vu.DefectActualOrderedTransportAssembly.build N (m+2) hd hn hi coarse
 exact determinant_magnitude_limit_of_estimates N (m+2) 401 ⟨hd,hi,L.smoothed_limit N (m+2) 401 hn hi hd,smoothing hm N hn hi,
    Vu.DefectActualFixedMicroscopicEndpoint.nonsingular (m+2) hd N (fun n=>Nat.zero_lt_one.trans (hn n)) hi⟩
#print axioms smoothing
#print axioms magnitude
end Vu.DefectActualMesoscopicStochasticEndpoint
