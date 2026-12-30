import scripts.DefectActualCompactLogResponse
import scripts.DefectActualCompactFluxStationarity
import scripts.DefectActualChartPhaseTransport
import scripts.DefectActualOrdinaryFluxLimit
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio
open Vu.DefectActualSwitchTransportODE Vu.DefectReversiblePhaseStationarity
open Vu.DefectActualMesoscopicRemovableTest Vu.DefectActualBicyclicFlux
namespace Vu.DefectActualCompactPhaseResponse
variable {N d:ℕ}
def tau (N d:ℕ):Proposal N d≃Proposal N d:=switchEquiv N d (fun _=>True)
def D(s:Proposal N d)(η:ℝ):ℂ:=graphRatio (tau N d) graphOf η s
def F(s:Proposal N d)(η t:ℝ):ℂ:=phase t (centeredX η (graphOf s))
theorem point(s:Proposal N d)(η t:ℝ)(hη:0<η):
 ‖(F s η t-F (tau N d s) η t)*g (D s η)‖≤8*|t| * ‖D s η-1‖^2:=by
 have h:=Vu.DefectActualChartPhaseTransport.phase_lip t (centeredX η (graphOf s)) (centeredX η (graphOf (tau N d s)))
 have he:centeredX η (graphOf (tau N d s))-centeredX η (graphOf s)=Real.log ‖D s η‖:=by
   unfold centeredX;rw [sub_sub_sub_cancel_right];exact graphRatio_log_increment _ _ _ hη _
 rw [he] at h
 rw [norm_mul,norm_sub_rev];apply (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
 have hw:=Vu.DefectActualCompactLogResponse.actual (D s η) (graphRatio_nonzero _ _ _ hη _)
 calc _=|t| * (|Real.log ‖D s η‖| * ‖g (D s η)‖):=by ring
      _≤|t| * (8*‖D s η-1‖^2):=mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      _=_:=by ring
theorem actual(R:ℕ)(η t:ℝ)(hη:0<η):
 2*‖𝔼 s:Proposal N d,(if good R (graphOf s) then F s η t*g (D s η) else 0)‖≤
 8*|t| * (𝔼 s:Proposal N d,if good R (graphOf s) then ‖D s η-1‖^2 else 0)+2*Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True):=by
 let T':=tau N d;let P:=fun s:Proposal N d=>good R (graphOf s)
 have ht:Function.Involutive T':=restrictedFlip_involutive rawFlip (rawFlip_involutive N d) (fun _=>True)
 have hs:=Vu.DefectActualCompactFluxStationarity.actual T' ht P (fun s=>F s η t) (fun s=>g (D s η)) (fun s=>8*|t| * ‖D s η-1‖^2)
   (fun s=>by dsimp only [D];rw [graphRatio_reverse _ ht,inverse _ (graphRatio_nonzero _ _ _ hη _)]) (fun s=>(phase_norm _ _).le)
   (fun s=>bounded _) (fun s=>by positivity) (fun s _ _=>point s η t hη)
 apply hs.trans_eq
 apply congrArg₂ (·+·) _ rfl
 rw [Finset.mul_expect]
 apply Finset.expect_congr rfl;intro s _;change (if P s then _ else 0)=8*|t| * (if P s then _ else 0);by_cases hp:P s <;> simp [hp]
#print axioms point
#print axioms actual
end Vu.DefectActualCompactPhaseResponse
