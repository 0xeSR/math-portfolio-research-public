import scripts.DefectActualConditionalStarMean
import scripts.DefectActualProjectedMate
import scripts.DefectActualStarWardScalars
/-! An actual toggled graph versus *original* linear-observable second
moment on the uniform remote mark law. After the finite source-event
tests, the bound is a deterministic scalar plus a single original
one-edge score (whose annealed law is already source-verified). -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData
  Vu.DefectActualChartNeighborMinor Vu.DefectActualRemoteRemainderMoment Vu.DefectActualCoordinateWardLift
  Vu.DefectActualRemoteProfileMoment Vu.DefectActualAssembledChart Vu.DefectActualStarWitness
  Vu.DefectActualSourceRescaling Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectActualRootSchurComparison
  Vu.DefectActualConditionalStarDifference Vu.DefectActualFixedRemoteJet Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualPairedEntryCap Vu.DefectActualTreeCavityNormalization Vu.DefectActualCappedEdgeMoment
namespace Vu.DefectActualScalarStarMean
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def edgeTerm (G:Graph N d) (η:ℝ) (m h:ℂ):ℝ:=𝔼 u:OrientedEdge G,if ownClose G u η m h then ‖cavity G u η‖^2 else 0
def rho (N s:ℕ) (m:ℂ) (δ η:ℝ):ℝ:=
  ((s:ℝ)^2)^2*(2*(s:ℝ)*‖m⁻¹‖)^2*((‖m‖+δ)/η)^2/(N:ℝ)/(N:ℝ)
def mateErr (N s:ℕ) (m:ℂ) (δ η:ℝ):ℝ:=
  663552*(((s:ℝ)^2)^2*(2*(s:ℝ)*‖m⁻¹‖)^2*δ^2*((‖m‖+δ)/η)/(N:ℝ))
def budget (N n s:ℕ) (m h:ℂ) (δ η L κ B U:ℝ):ℝ:=
  let c:ℝ:=Fintype.card (I n)
  let W:=2*B/((N:ℝ)*η)+2*rho N s m δ η
  2*(2*(coeff n*c^2*L^2*W)+32*rho N s m δ η)+
    128*c*κ^2*((n:ℝ)*(9*c^2*((‖h‖+L)/η/(N:ℝ)))+(2*(2*U+mateErr N s m δ η)+(n:ℝ)*162*c^12*W))
variable (G:Graph N d) (E:Fin n≃Fin j×Fin d) (o:RootOrder G j) (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ)
  (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.val o R≤1)
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "z₀" => ((η:ℂ)*Complex.I)
local notation "m₀" => center d η
local notation "h₀" => g d η
local notation "ε₀" => error a C d N l (param d η)
local notation "δ" => err d r η ε₀
local notation "η₁" => Vu.DefectActualRootSchurComparison.loss (rootSet o) m₀ δ
local notation "cₙ" => (Fintype.card (I n):ℝ)
local notation "κ" => Vu.DefectActualInsertionBlock.cap n η₁ (8*cₙ*η₁)
local notation "E₀" => event G E o r
local notation "B₀" => ((ε₀+finiteReferenceConstant d)/factor d)
set_option maxHeartbeats 1000000 in
include hr hR hg hz hη in
theorem actual (hN:0<N) (w:sample G n) (hw:E₀ w) (hr1:1≤r) (hδ:0≤δ) (h1:δ≤1)
    (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2) (hL:0≤η₁) (sm:8*cₙ*η₁≤1) (hκ:0≤κ)
    (tiny:cₙ*κ≤1/8) (heps:max δ η₁≤1/16) (i k:Fin n) (hik:i≠k):
    (𝔼 e:sample G n,Vu.DefectActualConditionalStarDifference.score G E o η r i k e)≤
       budget N n j m₀ h₀ δ η η₁ κ B₀ (edgeTerm G η m₀ h₀):=by
  let T:=rootSet o
  let hwitness:=usable_nbr G E o w r hw.2
  have hcard:Fintype.card T=j:=root_card G (chart G E o w) r hw.2
  have hc2:(Fintype.card (T×T):ℝ)=(j:ℝ)^2:=by rw [Fintype.card_prod,hcard,Nat.cast_mul,pow_two]
  have hρ:Vu.DefectActualTwoEdgeUnpuncture.loss T m₀ δ η=rho N j m₀ δ η:=by
    simp only [Vu.DefectActualTwoEdgeUnpuncture.loss,rho,hcard,hc2]
  let W:=2*B₀/((N:ℝ)*η)+2*rho N j m₀ δ η
  have hW:scale G T η m₀ δ≤W:=by
    have hw:=Vu.DefectActualStarWardScalars.trace_scale G hd η hη a C l R hR hg hz hN T m₀ δ
    simpa only [W,rho,hcard,hc2] using hw
  have hm:=Vu.DefectActualProjectedMate.actual G E o hd η hη a C r l R hr hR hg hz w hw hδ h1 small heps k
  dsimp only at hm
  have hM:(𝔼 u:OrientedEdge G,Vu.DefectActualPuncturedOwnLaw.cutScore G T η (Vu.DefectActualRemoteCutMean.projection G T E₀ k) u)≤
      2*edgeTerm G η m₀ h₀+mateErr N j m₀ δ η:=by
    simpa only [edgeTerm,mateErr,hcard,hc2,T] using hm
  have hrow:=Vu.DefectActualStarWardScalars.sum_ward G E o hd η hη a C r l R hr hR hg hz w hw hwitness hr1 hδ h1 small
  have hmain:=Vu.DefectActualConditionalStarMean.actual G E o hd η hη a C r l R hr hR hg hz hN w hw hwitness
    hr1 hδ h1 small hL sm hκ tiny i k hik
  rw [show Vu.DefectActualTwoEdgeUnpuncture.loss (rootSet o) m₀ δ η=rho N j m₀ δ η from hρ] at hmain
  apply hmain.trans
  unfold budget
  have hconst:0≤coeff n*cₙ^2*η₁^2:=mul_nonneg (mul_nonneg (coeff_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have h1':=mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hW hconst) (by norm_num : (0:ℝ)≤2)) (32*rho N j m₀ δ η)) (by norm_num : (0:ℝ)≤2)
  exact add_le_add h1' (mul_le_mul_of_nonneg_left (add_le_add hrow (add_le_add (mul_le_mul_of_nonneg_left hM (by norm_num))
    (mul_le_mul_of_nonneg_left hW (by positivity : 0≤(n:ℝ)*162*cₙ^12)))) (by positivity))
#print axioms actual
end Vu.DefectActualScalarStarMean
