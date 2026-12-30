import scripts.DefectActualCovarianceNativeWindow
import scripts.DefectActualRealCovarianceProjection
/-! Literal real parts under the two conjugate frequency phases. The
only pole survives with half its complex coefficient. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualNativeMomentWindow Vu.DefectActualChosenCovariance
 Vu.DefectActualDeletedPairComparison Vu.DefectActualThreeCompletions Vu.DefectReversiblePhaseStationarity
 Vu.DefectActualSwitchTransportODE Vu.DefectActualPhysicalCovarianceReduction Vu.DefectActualRealCovarianceProjection
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualTreeCavityNormalization
namespace Vu.DefectActualRealPhysicalCovariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def z (η:ℝ) (i j:Fin 4) (s:Proposal N d):ℂ:=deletedGreen η (deleted s) (site s i) (site s j)
def target (R:ℕ) (η c:ℝ) (P:Graph N d→Prop) (sb:Bool) (i j k t:Fin 4):ℂ:=
   masked (Ω R P) (fun G=>phase c (centeredX η G)*signalTerm sb i j k t G η)
theorem zero (R:ℕ) (η c:ℝ) (P:Graph N d→Prop) (i j k t:Fin 4):target R η c P false i j k t=0:=by
  simp [target,masked,signalTerm]
theorem flip (R:ℕ) (η c:ℝ) (P:Graph N d→Prop) (i j k t:Fin 4):
  target R η (-c) P true i j k t=star (target R η c P true i j k t):=by
  unfold target;rw [average_star];congr 1;funext G;rw [star_mul,neg_phase]
  by_cases h:((i=k ∧ j=t)∨(i=t ∧ j=k)) <;> simp [signalTerm,h,Complex.star_def,mul_comm]
theorem reduce (R:ℕ) (η γ β c M:ℝ) (hd:3≤d) (i j k t:Fin 4)
    (h:∀ (v:ℝ), v=c ∨ v= -c→∀ b:Bool,‖Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η v hd b i j k t‖≤M):
    let P:=spec N d β η hd;let p:=guard (admiss R (radius d γ η) P);let X:=fun s:Proposal N d=>centeredX η (graphOf s)
    ‖(N:ℂ)*rcov p X (z η i j) (z η k t) c-target R η c P true i j k t/2‖≤M:=by
  intro P p X
  let V:=fun v b=>(N:ℂ)*cov p X (z η i j) (z η k t) v b
  have hh(v:ℝ)(hv:v=c ∨ v= -c)(b:Bool):‖V v b-target R η v P b i j k t‖≤M:=h v hv b
  have A:=hh c (Or.inl rfl) false;have B:=hh c (Or.inl rfl) true
  have D:=hh (-c) (Or.inr rfl) false;have E:=hh (-c) (Or.inr rfl) true
  rw [zero,sub_zero] at A D
  rw [flip] at E
  have q:=project_bound A B D E
  rw [project]
  convert q using 2;unfold V;simp only [star_mul,star_natCast];ring
#print axioms zero
#print axioms flip
#print axioms reduce
end Vu.DefectActualRealPhysicalCovariance
