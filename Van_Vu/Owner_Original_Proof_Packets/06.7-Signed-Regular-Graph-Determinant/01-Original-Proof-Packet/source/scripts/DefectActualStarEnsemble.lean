import scripts.DefectActualFirstRootAverage
/-! Ensemble averaging of the actual switched cross-entry residual. The
deterministic cost has an *affine* dependence on the original capped
single-edge moment. Guard it by the same graph-level structural/source
event as the native one-edge law. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualCoordinateWardLift Vu.DefectActualRemoteProfileMoment Vu.DefectActualStarSurgery
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectActualSourceRescaling
  Vu.DefectActualPairedEntryCap Vu.DefectActualScalarStarMean Vu.DefectActualFirstRootAverage
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualRegularSwitchLaw Vu.DefectActualBicyclicFlux
namespace Vu.DefectActualStarEnsemble
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem affine_guard {A:Type*} [Fintype A] [Nonempty A] (P:A→Prop) (X U:A→ℝ) (b c:ℝ) (hb:0≤b)
    (h:∀x,P x→X x≤b+c*U x):
    (𝔼 x:A,if P x then X x else 0)≤b+c*(𝔼 x:A,if P x then U x else 0):=by
  have hr(x:A):(if P x then X x else 0)≤b+c*(if P x then U x else 0):=by
    by_cases hp:P x
    · simpa only [if_pos hp] using h x hp
    · simpa only [if_neg hp,mul_zero,add_zero] using hb
  have hs:=Finset.expect_le_expect (s:=Finset.univ) (fun x _=>hr x)
  rwa [Finset.expect_add_distrib,←Finset.mul_expect,Fintype.expect_const] at hs
theorem merge (G:Graph N d) (η:ℝ) (m h:ℂ) (P:Prop):
    (if P then edgeTerm G η m h else 0)=
      (𝔼 e:OrientedEdge G,@ite ℝ (P ∧ ownClose G e η m h) (Classical.propDecidable _) (‖cavity G e η‖^2) 0):=by
  by_cases hp:P
  · simp only [if_pos hp,edgeTerm]
    apply Finset.expect_congr rfl;intro e _
    by_cases he:ownClose G e η m h
    · simp only [if_pos he,if_pos (And.intro hp he)]
    · simp only [if_neg he,if_neg (show ¬(P ∧ ownClose G e η m h) from fun hh=>he hh.2)]
  · have hn(e:OrientedEdge G):¬(P ∧ ownClose G e η m h):=fun hh=>hp hh.1
    simp only [if_neg hp,if_neg (hn _),Finset.expect_const_zero]
variable (E:Fin n≃Fin j×Fin d) (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ)
local notation "m₀" => center d η
local notation "h₀" => g d η
local notation "ε₀" => error a C d N l (param d η)
local notation "δ" => err d r η ε₀
local notation "L₀" => loss_j j m₀ δ
local notation "cₙ" => (Fintype.card (I n):ℝ)
local notation "κ" => kappa n L₀
local notation "B₀" => ((ε₀+finiteReferenceConstant d)/factor d)
def ok (G:Graph N d):Prop:=good R G ∧ RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
set_option maxHeartbeats 800000 in
include hη in
theorem actual [Nonempty (Graph N d)] (hN:0<N) (hr:r≤l) (hR:4*l+1≤R) (hr1:1≤r) (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (hL:0≤L₀) (sm:8*cₙ*L₀≤1) (hκ:0≤κ) (tiny:cₙ*κ≤1/8) (heps:max δ L₀≤1/16)
    (hB:0≤B₀) (i k:Fin n) (hik:i≠k):
    (𝔼 G:Graph N d,if ok hd η a C l R G then (𝔼 t:Coordinates G j,fullScore G E η r i k t) else 0)≤
      budget N n j m₀ h₀ δ η L₀ κ B₀ 0+(512*cₙ*κ^2)*
      (𝔼 G:Graph N d,𝔼 e:OrientedEdge G,@ite ℝ (ok hd η a C l R G ∧ ownClose G e η m₀ h₀)
          (Classical.propDecidable _) (‖cavity G e η‖^2) 0):=by
  let P:=ok (N:=N) hd η a C l R
  let X:=fun G:Graph N d=>𝔼 t:Coordinates G j,fullScore G E η r i k t
  let U:=fun G:Graph N d=>edgeTerm G η m₀ h₀
  let V:=budget N n j m₀ h₀ δ η L₀ κ B₀ 0
  let c:=512*cₙ*κ^2
  have hbase:0≤V:=budget_nonneg _ _ _ _ _ _ _ _ _ _ _ hδ hη.le hL hB (le_refl 0)
  have h(G:Graph N d)(hp:P G):X G≤V+c*U G:=by
    have hw:=Vu.DefectActualFirstRootAverage.actual G E hd η hη a C r l R hr hR hp.1 hp.2 hN hr1 hδ h1 small hL sm hκ tiny heps hB i k hik
    rw [budget_affine] at hw;exact hw
  have hw:=affine_guard P X U V c hbase h
  have hh(G:Graph N d):(if P G then U G else 0)=
      (𝔼 e:OrientedEdge G,@ite ℝ (ok hd η a C l R G ∧ ownClose G e η m₀ h₀) (Classical.propDecidable _) (‖cavity G e η‖^2) 0):=merge G η m₀ h₀ (P G)
  simpa only [hh] using hw
#print axioms affine_guard
#print axioms actual
end Vu.DefectActualStarEnsemble
