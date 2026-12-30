import scripts.DefectActualConditionalStarDifference
import scripts.DefectActualGlobalHYCap
/-! Turn the two Green-diagonal terms in the conditional Ward bound into
honest scalar budgets on the original ensemble, including the whole old
normalized trace even at non-tree vertices. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualAssembledChart Vu.DefectActualCoordinateWardLift Vu.DefectActualRemoteProfileMoment
  Vu.DefectActualRemoteRemainderMoment Vu.DefectActualStarSurgery Vu.DefectActualStarWitness
  Vu.DefectActualChartLocalSchurData Vu.DefectActualChartNeighborMinor Vu.DefectActualStarPhysicalChart
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectActualRootSchurComparison
  Vu.DefectActualSourceRescaling Vu.DefectActualConditionalStarDifference Vu.DefectActualCommonStarGeometry
  Vu.DefectActualPairedEntryCap
namespace Vu.DefectActualStarWardScalars
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
section Partial
variable (G:Graph N d) (E:Fin n≃Fin j×Fin d) (o:RootOrder G j) (hd:3≤d) (η:ℝ) (hη:0<η)
  (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.val o R≤1)
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "z₀" => ((η:ℂ)*Complex.I)
local notation "m₀" => center d η
local notation "h₀" => g d η
local notation "ε₀" => error a C d N l (param d η)
local notation "δ" => err d r η ε₀
local notation "η₁" => Vu.DefectActualRootSchurComparison.loss (rootSet o) m₀ δ
local notation "E₀" => event G E o r
local notation "cₙ" => (Fintype.card (I n):ℝ)
local notation "B₀" => ((ε₀+finiteReferenceConstant d)/factor d)
include hr hR hg hz hη in
theorem neighbor_cap (w:sample G n) (hw:E₀ w) (ho:usableNeighbors G E o) (hr1:1≤r) (hδ:0≤δ)
    (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2) (p:Fin n):
    (green (principal G (rootSet o)) z₀ (y G E o ho p) (y G E o ho p)).im≤‖h₀‖+η₁:=by
  let t:=chart G E o w
  let v:=attached G t E r hw.2 p
  have hh:=Vu.DefectActualChartNeighborMinor.neighbor G t hd η hη a C r l R hr hR hg hw.1 hw.2 hz hr1 hδ h1 small (E p).1 (E p).1 (E p).2 (E p).2
  rw [if_pos rfl] at hh
  have hw':‖green (principal G (T G t)) z₀ v v-h₀‖≤η₁:=by
    rw [←minor_kept G t z₀ v v];exact hh
  have ht:=norm_add_le (green (principal G (T G t)) z₀ v v-h₀) h₀;rw [sub_add_cancel] at ht
  exact (Complex.im_le_norm _).trans (ht.trans ((add_le_add_right hw' _).trans_eq (add_comm _ _)))
include hr hR hg hz hη in
theorem sum_ward (w:sample G n) (hw:E₀ w) (ho:usableNeighbors G E o) (hr1:1≤r) (hδ:0≤δ)
    (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2):
    (∑p:Fin n,9*cₙ^2*((green (principal G (rootSet o)) z₀ (y G E o ho p) (y G E o ho p)).im/η/(N:ℝ)))≤
        (n:ℝ)*(9*cₙ^2*((‖h₀‖+η₁)/η/(N:ℝ))):=by
  have hv:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (neighbor_cap G E o hd η hη a C r l R hr hR hg hz w hw ho hr1 hδ h1 small p) hη.le) (Nat.cast_nonneg N))
    (by positivity : 0≤9*cₙ^2))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hv
end Partial
theorem trace_scale (G:Graph N d) (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (l R:ℕ) (hR:4*l+1≤R)
    (hg:∀o,graphBallExcess G.val o R≤1) (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
    (hN:0<N) (T:Set (Fin N)) (m:ℂ) (δ₁:ℝ):
    scale G T η m δ₁≤2*((error a C d N l (param d η)+finiteReferenceConstant d)/factor d)/((N:ℝ)*η)+
       2*((Fintype.card (T×T):ℝ)^2*(2*(Fintype.card T:ℝ)*‖m⁻¹‖)^2*((‖m‖+δ₁)/η)^2/(N:ℝ)/(N:ℝ)):=by
  have hs:=Vu.DefectActualGlobalHYCap.signal_le G η _ hN (fun x=>literal_global G hd η hη a C l R hR hg hz x x)
  unfold scale
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)) _
#print axioms neighbor_cap
#print axioms sum_ward
#print axioms trace_scale
end Vu.DefectActualStarWardScalars
