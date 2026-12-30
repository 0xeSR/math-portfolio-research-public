import GeneralizedBulk.Graph.CanonicalSpectralData
import scripts.DefectRealComplexSpectrumBridge
/-! Direct HHW-source canonical graphValue, graph measure, and logdet
targets. No graph relabeling or equality of separately chosen eigenvectors
is assumed: the counting measure bridge retains multiplicities. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace Vu.DefectCanonicalSourceSpectrum
open Vu.DefectRealComplexSpectrumBridge Vu.DefectActualSpectralLog Vu.DefectSpectralLogDeriv
variable {N d : ℕ}
abbrev localGraph (g : GeneralizedBulk.Graph.RegularGraph N d) : Vu.DefectUniformGraphEndpoint.RegularGraph N d := g
theorem sourceLaw_eq_local :
    (GeneralizedBulk.Graph.regularGraphLaw N d:Measure (Vu.DefectUniformGraphEndpoint.RegularGraph N d))=Vu.DefectUniformGraphEndpoint.regularGraphLaw N d := rfl
theorem source_measurable_relabel : Measurable (localGraph (N:=N) (d:=d)) := measurable_id
theorem source_pushforward_local :
    (GeneralizedBulk.Graph.regularGraphLaw N d).map (localGraph (N:=N) (d:=d))=Vu.DefectUniformGraphEndpoint.regularGraphLaw N d := by
  change Measure.map id (GeneralizedBulk.Graph.regularGraphLaw N d)=_
  rw [Measure.map_id]
  exact sourceLaw_eq_local
theorem source_graphValue_multiset (g : GeneralizedBulk.Graph.RegularGraph N d) :
    rootList (GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g)=rootList (actualEigenvalue (localGraph g)) := by
  let π:=GeneralizedBulk.Graph.CanonicalSpectrum.permutation (GeneralizedBulk.Graph.CanonicalSpectrum.hermitian g)
  have he : GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g=fun i=>realEigenvalue (localGraph g) (π i) := rfl
  rw [he]
  calc
    _ = (Finset.univ.val.map π).map (realEigenvalue (localGraph g)) := by
      simp only [rootList,Multiset.map_map,Function.comp_def]
    _ = _ := by rw [Multiset.map_univ_val_equiv];exact multiplicity_bridge (localGraph g)
theorem source_test_sum (g : GeneralizedBulk.Graph.RegularGraph N d) {M : Type*} [AddCommMonoid M] (f : ℝ→M) :
    (∑ i,f (GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g i))=∑ i,f (actualEigenvalue (localGraph g) i) :=
  test_sum (localGraph g) (GeneralizedBulk.Graph.CanonicalSpectrum.permutation (GeneralizedBulk.Graph.CanonicalSpectrum.hermitian g)) f
theorem source_smoothed_logdet (g : GeneralizedBulk.Graph.RegularGraph N d) (η : ℝ) (hη : 0<η) :
    Vu.DefectUniformGraphEndpoint.smoothedLogDet (localGraph g) η=∑ i,logTerm (GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g i) η :=
  permuted_real_smoothedLogDet (localGraph g)
    (GeneralizedBulk.Graph.CanonicalSpectrum.permutation (GeneralizedBulk.Graph.CanonicalSpectrum.hermitian g)) η hη
theorem source_counting_measure (g : GeneralizedBulk.Graph.RegularGraph N d) (f : ℝ→ℝ) :
    (∑ i,Measure.dirac (f (GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g i)))=
      ∑ i,Measure.dirac (f (actualEigenvalue (localGraph g) i)) :=
  source_test_sum g (fun x=>Measure.dirac (f x))
theorem source_counting_measure_map (f : ℝ→ℝ) :
    (GeneralizedBulk.Graph.regularGraphLaw N d).map (fun g=>∑ i,Measure.dirac
      (f (GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g i)))=
      (Vu.DefectUniformGraphEndpoint.regularGraphLaw N d).map (fun g=>∑ i,Measure.dirac
        (f (actualEigenvalue g i))) := by
  have he : (fun g : GeneralizedBulk.Graph.RegularGraph N d=>∑ i,Measure.dirac
      (f (GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g i)))=
      (fun g=>∑ i,Measure.dirac (f (actualEigenvalue (localGraph g) i))) :=
    funext (fun g=>source_counting_measure g f)
  rw [he]
  rfl

theorem source_logdet_map (η : ℝ) (hη : 0<η) :
    (GeneralizedBulk.Graph.regularGraphLaw N d).map (fun g=>∑ i,logTerm (GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g i) η)=
      (Vu.DefectUniformGraphEndpoint.regularGraphLaw N d).map (fun g=>Vu.DefectUniformGraphEndpoint.smoothedLogDet g η) := by
  have he : (fun g : GeneralizedBulk.Graph.RegularGraph N d=>∑ i,logTerm (GeneralizedBulk.Graph.CanonicalSpectrum.graphValue g i) η)=
      (fun g=>Vu.DefectUniformGraphEndpoint.smoothedLogDet (localGraph g) η) := funext (fun g=>(source_smoothed_logdet g η hη).symm)
  rw [he]
  rfl

#print axioms source_pushforward_local
#print axioms source_graphValue_multiset
#print axioms source_test_sum
#print axioms source_smoothed_logdet
#print axioms source_counting_measure
#print axioms source_counting_measure_map
#print axioms source_logdet_map
end Vu.DefectCanonicalSourceSpectrum
