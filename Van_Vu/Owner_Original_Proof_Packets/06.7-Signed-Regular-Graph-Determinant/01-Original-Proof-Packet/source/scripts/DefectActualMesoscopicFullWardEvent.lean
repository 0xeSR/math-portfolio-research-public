import scripts.DefectActualMesoscopicFilteredVariance
/-! No covariance, localization, or exterior variance hypothesis remains.
The truncation degree may depend arbitrarily on graph size. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicFilteredExpansion Vu.DefectActualMesoscopicOuterFilter
open Vu.DefectActualMesoscopicAllRadiusGeometry
namespace Vu.DefectActualMesoscopicFullWardEvent
variable {N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
set_option maxHeartbeats 1800000 in
theorem actual {m:ℕ}(D:RegularSpectralData (m+2) N Ω)(P:Measure Ω)[IsProbabilityMeasure P]
 (hU:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) (m+2))(hm:0< m)(M:ℕ→ℕ):
 ∃a β χ A T:ℝ,0<a ∧a<((m+3:ℕ):ℝ) ∧0<β ∧0<χ ∧0<A ∧0<T ∧∃G:ℕ→Set Ω,(∀n,MeasurableSet (G n)) ∧
 ∀ᶠ n in atTop,P.real (G n)ᶜ≤T*(N n:ℝ)^(-β)+cost m (2*M n+1)*(N n:ℝ)^(-(1/2:ℝ)) ∧
 ∀ω∈G n,∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→∀i j:Fin 4,
 (∫s,‖D.resolvent n ω (spectralParameter 0 η) (D.proposalEndpoints n ω s i) (D.proposalEndpoints n ω s j)-D.proposalMean n ω (spectralParameter 0 η) i j‖^2 ∂uniformOrientedProposals (N n) (m+2))≤
 4*(32*(M n:ℝ)^2*(2*(N n:ℝ)^(1/2:ℝ)/(N n:ℝ)+4*(regularBallBound (m+2) (2*M n+1):ℝ)/(N n:ℝ))+
 (2*(D.scalarResolvent n ω (spectralParameter 0 η)).im/((N n:ℝ)*η)+A*(N n:ℝ)^(-χ))+(2*((decay (m+3:ℕ) a)^(M n)/a))^2):=by
 obtain ⟨gap,β,χ,A,T,hgap,hβ,hχ,hA,hT,E,hEm,hE⟩:=Vu.DefectActualMesoscopicBulkWardEvent.actual D P hU (by omega)
 let a:=min gap 1 /2;let l:ℝ:=((m+3:ℕ):ℝ)
 have ha:0<a:=half_pos (lt_min hgap zero_lt_one)
 have ha₁:a≤1/2:=by dsimp [a];linarith only [min_le_right gap 1]
 have hl₁:1<l:=by dsimp [l];exact_mod_cast (show 1< m+3 by omega)
 have hal:a<l:=by linarith only [ha₁,hl₁]
 have hl:((m+2:ℕ):ℝ)≤l:=by dsimp [l];exact_mod_cast (show m+2≤ m+3 by omega)
 let G:=fun n=>E n ∩ geometryGood m D (2*M n+1) n
 refine ⟨a,β,χ,A,T,ha,hal,hβ,hχ,hA,hT,G,fun n=>(hEm n).inter (measurableSet_geometryGood m D (2*M n+1) n),?_⟩
 filter_upwards [hE] with n he
 let hg:=events m D P hU (2*M n+1)
 have hgeo:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg.failure_bound n (Nat.zero_le n))
 change (P (geometryGood m D (2*M n+1) n)ᶜ).toReal≤(ENNReal.ofReal (cost m (2*M n+1)*(N n:ℝ)^(-(1/2:ℝ)))).toReal at hgeo
 rw [ENNReal.toReal_ofReal (mul_nonneg (pos m _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))] at hgeo
 constructor
 · change P.real (E n ∩ _)ᶜ≤_;rw [compl_inter];exact (measureReal_union_le _ _).trans (add_le_add he.1 hgeo)
 · intro ω hω η hη hη₁ hN i j
   apply Vu.DefectActualMesoscopicFilteredVariance.estimate D P hU n ω (M n) l η a ha hal hl hη (hη₁.trans hl₁.le) hω.2 i j
   apply he.2 ω hω.1 (small D n ω a) (fun k hk=>?_ ) η hη hN i j
    (fun k:small D n ω a=>(Vu.DefectActualMesoscopicPolynomialFilter.ratio l (spectralParameter 0 η) (D.eigenvalue n ω k.val))^(M n))
   · intro k;exact ratio_cap (M n) l η _ (zero_lt_one.trans hl₁) ((D.eigenvalue_abs_le_degree n ω k.val).trans hl)
   · have hx:|D.eigenvalue n ω k|<a:= (Finset.mem_filter.mp hk).2
     dsimp [a] at hx;linarith only [hx,min_le_left gap 1,hgap]
#print axioms actual
end Vu.DefectActualMesoscopicFullWardEvent
