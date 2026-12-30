import scripts.DefectActualPhysicalCrossEnergy
import scripts.DefectCrossProductStability
/-! Real nonlinear covariance gate. On each fixed physical graph, the
two-edge deletion can be replaced by deterministic tree rows in every
starred or unstarred cross product against an arbitrary bounded weight.
The total error is E/(N eta) times the actual normalized imaginary trace. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualPairedEntryCap
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryRejection Vu.DefectActualDeletedPairComparison
 Vu.DefectActualManyEdgeCompletion Vu.DefectActualVariableRemoteBlocks Vu.DefectActualCrossRows
 Vu.DefectActualMesoscopicCompression Vu.DefectActualRestrictedTraceTest Vu.DefectActualEdgeResolventMoments Vu.DefectCrossProductStability
namespace Vu.DefectActualCrossProductBudget
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def S (s:Proposal N d) (η:ℝ):ℝ:=Vu.DefectActualPhysicalCrossEnergy.energy s η
def L (s:Proposal N d) (η:ℝ) (i k:Bool):ℂ:=
  rowTransform (g d η) i k (fun a b=>raw (graphOf s) ((η:ℂ)*Complex.I) (v₂ s (0,a)) (v₂ s (1,b)))
def D (s:Proposal N d) (η:ℝ) (i k:Bool):ℂ:=
  deletedGreen η (deleted s) (v₂ s (0,i)) (v₂ s (1,k))
def K:ℝ:=Real.sqrt (Vu.DefectActualFixedRemoteJet.coeff 2)*(4+Real.sqrt (Vu.DefectActualFixedRemoteJet.coeff 2))
theorem s_nonneg (s:Proposal N d) (η:ℝ):0≤S s η:=by unfold S Vu.DefectActualPhysicalCrossEnergy.energy;positivity
theorem linear_cost (s:Proposal N d) (η:ℝ) (hd:3≤d) (hη:0<η) (i k:Bool):‖L s η i k‖^2≤4*S s η:=by
  let z:=(η:ℂ)*Complex.I;let G:=graphOf s;let A:=box (v₂ s) (raw G z);let V:=A-cutBase A
  have cross(a b:Bool):V (0,a) (1,b)=raw G z (v₂ s (0,a)) (v₂ s (1,b)):=by
    simp [V,cutBase,Vu.DefectActualVariableRemoteBlocks.diag,A,box_entry]
  apply (row_norm (g d η) (cavity_norm d η hd hη) i k _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change (∑a:Bool, ∑b:Bool, ‖raw G z (v₂ s (0,a)) (v₂ s (1,b))‖^2)≤∑u:I 2, ∑v:I 2, ‖V u v‖^2
  simp_rw [←cross]
  simp only [Fintype.sum_prod_type]
  calc
    _≤∑a:Bool, ∑v:Fin 2, ∑b:Bool, ‖V (0,a) (v,b)‖^2:=Finset.sum_le_sum (fun a _=>Finset.single_le_sum (f:=fun v:Fin 2=>∑b:Bool,‖V (0,a) (v,b)‖^2) (by intros;positivity) (Finset.mem_univ 1))
    _≤_:=Finset.single_le_sum (f:=fun u:Fin 2=>∑a:Bool, ∑v:Fin 2, ∑b:Bool, ‖V (u,a) (v,b)‖^2) (by intros;positivity) (Finset.mem_univ 0)
theorem point (s:Proposal N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R) (b i k j m:Bool):
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η))
  0≤E → E≤1 → 8*(Fintype.card (I 2):ℝ)*E≤1 → guard (admiss R r P) s →
    ‖D s η i k*op b (D s η j m)-L s η i k*op b (L s η j m)‖≤K*E*S s η:=by
  intro P E hE hE1 he hh
  exact Vu.DefectCrossProductStability.point b _ _ _ _ _ E (S s η) (Vu.DefectActualFixedRemoteJet.coeff_nonneg 2) hE hE1 (s_nonneg s η)
    (Vu.DefectActualPhysicalCrossJet.actual s hd η a C hη r l R hr hR i k hE he hh)
    (Vu.DefectActualPhysicalCrossJet.actual s hd η a C hη r l R hr hR j m hE he hh)
    (linear_cost s η hd hη i k) (linear_cost s η hd hη j m)
theorem actual (G:Graph N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R) (b i k j m:Bool)
    (F:Pair G→ℂ) (hF:∀s,‖F s‖≤1):
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η))
  0≤E → E≤1 → 8*(Fintype.card (I 2):ℝ)*E≤1 →
    ‖𝔼 s:Pair G,let t:=mk G s;if guard (admiss R r P) t then F s*(D t η i k*op b (D t η j m)-L t η i k*op b (L t η j m)) else 0‖
    ≤K*E*(8*((signal G η).im/((N:ℝ)*η))) :=by
  intro P E hE hE1 he
  rw [←Vu.DefectActualPhysicalCrossEnergy.exact_energy G η hη (by omega),Finset.mul_expect]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans
  apply Finset.expect_le_expect;intro s _
  let t:=mk G s
  by_cases hh:guard (admiss R r P) (mk G s)
  · simp only [if_pos hh,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hF s)).trans
    exact point t hd η a C hη r l R hr hR b i k j m hE hE1 he hh
  · simp only [if_neg hh,norm_zero]
    have hK:0≤K:=by unfold K;positivity
    exact mul_nonneg (mul_nonneg hK hE) (s_nonneg t η)
#print axioms linear_cost
#print axioms point
#print axioms actual
end Vu.DefectActualCrossProductBudget
