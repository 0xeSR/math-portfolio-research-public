import scripts.DefectActualHHWScalarCap
import scripts.DefectSignedVerticalPhase
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open scoped Topology ENNReal BigOperators Classical
namespace Vu.DefectActualSignedComplexAnchor
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMicroscopicTransfer Vu.DefectActualHHWScalarCap
open Vu.DefectSignedVerticalPhase
theorem field_eq_anchor {N d:ℕ}(g:RegularGraph N d):
 field (scaledEigenvalue (localGraph g)) 1=anchor g (densityZero d):=by
 have h:=source_test_sum g (fun x:ℝ=>(((((N:ℝ)*densityZero d*x:ℝ):ℂ)-Complex.I)⁻¹))
 simpa only [field,pole,scaledEigenvalue,microScale,anchor,microscopicResolvent,sub_zero,zero_div,Complex.ofReal_zero,Complex.ofReal_one,one_mul] using h.symm
theorem actual (d:ℕ) (hd:3≤d) (N:ℕ→ℕ) (hN:∀n,0<N n) (hlim:Tendsto N atTop atTop) [∀n,Nonempty (RegularGraph (N n) d)]:
 ∀ε:ℝ,0<ε→∃R:ℝ,0<R ∧∀n,(Vu.DefectUniformGraphEndpoint.regularGraphLaw (N n) d).real {g|R < ‖field (scaledEigenvalue g) 1‖}<ε:=by
 let D:=canonicalSpectralData d N hN hlim;let P:=uniformEnsembleLaw d N
 have hE:(0:ℝ)^2<4*((d:ℝ)-1):=by
   have hd':(3:ℝ)≤d:=by exact_mod_cast hd
   nlinarith only [hd']
 have h:=D.anchor_cap_without_estimate_premises P (canonicalSpectralData_uniform d N hN hlim) hd 0 (densityZero d) hE (densityZero_pos d hd)
 intro ε hε;have he:0<ε/2:=half_pos hε
 obtain ⟨B,hB⟩:=h (ENNReal.ofReal (ε/2)) (ENNReal.ofReal_pos.mpr he)
 refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩;intro n
 have hphys:∀ω:UniformEnsemble d N,(D.microscopicCountingState n ω 0 (densityZero d) 0).val.2=anchor (ω n) (densityZero d):=fun _=>rfl
 have hm:MeasurableSet {g:RegularGraph (N n) d|max 1 B < ‖field (scaledEigenvalue (localGraph g)) 1‖}:=Set.toFinite _ |>.measurableSet
 have hp:(regularGraphLaw (N n) d) {g|max 1 B < ‖field (scaledEigenvalue (localGraph g)) 1‖}=P {ω|max 1 B < ‖field (scaledEigenvalue (localGraph (ω n))) 1‖}:=by
   rw [←uniformEnsembleLaw_map_eval d N n,Measure.map_apply (measurable_pi_apply n) hm];rfl
 have hsubset:{ω:UniformEnsemble d N|max 1 B < ‖field (scaledEigenvalue (localGraph (ω n))) 1‖}⊆{ω|B<‖(D.microscopicCountingState n ω 0 (densityZero d) 0).val.2‖}:=by
   intro ω hx;change B<‖_‖;rw [hphys];apply (le_max_right 1 B).trans_lt
   rwa [←field_eq_anchor]
 have hbound:((regularGraphLaw (N n) d) {g|max 1 B < ‖field (scaledEigenvalue (localGraph g)) 1‖})≤ENNReal.ofReal (ε/2):=by rw [hp];exact (measure_mono hsubset).trans (hB n)
 change ((regularGraphLaw (N n) d) {g|max 1 B < ‖field (scaledEigenvalue (localGraph g)) 1‖}).toReal<ε
 exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal he.le)).trans_lt (half_lt_self hε)
#print axioms actual
end Vu.DefectActualSignedComplexAnchor
