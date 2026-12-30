import scripts.DefectActualChartNeighborMinor
/-! Selected old remote sites versus the actual punctured roots and
their original neighbors. The sup leg needed by every later restricted
Ward estimate is an outcome of the same sampled event. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualStarWitness Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData
  Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps
  Vu.DefectActualHYMarkedDeletion Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity
  Vu.DefectActualRootSchurComparison Vu.DefectActualRootStarDiagonal Vu.DefectActualChartNeighborMinor
  Vu.DefectActualSourceEntryClasses Vu.DefectActualStarEdgeMatrix
namespace Vu.DefectActualChartRemoteCaps
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev idx:=Vu.DefectActualPairedEntryCap.I
variable (G:Graph N d) (t:Coordinates G j) (E:Fin n≃Fin j×Fin d)
def v (i:idx n):Fin N:=chartSite (m G t) E i
theorem step(i:idx n):G.val.edist (left G t (.inr (E i.1))) (v G t E i)≤1:=Vu.DefectActualMarkedStarGeometry.step G t E i
variable (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (hg:∀o,graphBallExcess G.val o R≤1) (ha:avoids G (nonTreeCenters G.val (r+2)) t) (hf:far G t (4*r+5))
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "K" =>raw G ((η:ℂ)*Complex.I)
local notation "z₀" =>((η:ℂ)*Complex.I)
local notation "m₀" =>center d η
local notation "h₀" =>g d η
local notation "δ" =>err d r η (error a C d N l (param d η))
include hr hR hg hf hz hη in
theorem remote_root(i:idx n) (u:Fin j):‖K (v G t E i) (root G t u)‖≤δ:=by
  apply distant G hd η hη a C r l R hr hR hg hz
  apply apart G t r hf (.inr (E i.1)) (.inl u) (by simp) _ _ (step G t E i)
  change G.val.edist (root G t u) (root G t u)≤1;simp
include hr hR hg hf hz hη in
theorem remote_neighbor(i:idx n) (u:Fin j) (k:Fin d):‖K (v G t E i) (nbr G t u k)‖≤δ:=by
  apply distant G hd η hη a C r l R hr hR hg hz
  exact apart G t r hf (.inr (E i.1)) (.inl u) (by simp) _ _ (step G t E i) (SimpleGraph.edist_eq_one_iff_adj.mpr (Vu.DefectActualChartLocalSchurData.adj G t u k).symm).le
include hr hR hg ha hf hz hη in
theorem physical_mixed (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (i:idx n) (u:Fin j) (k:Fin d):
    ‖maskedDeletedGreen (G.val.adjMatrix ℂ) (T G t) z₀ (v G t E i) (nbr G t u k)‖≤loss (T G t) m₀ δ:=by
  have hm:m₀≠0:=by intro he;exact g_ne_zero d η hd hη (by simpa only [he,zero_mul,add_zero,mul_one] using center_law d η hd hη)
  have hi:v G t E i∉T G t:=by rw [v,Vu.DefectActualAcceptedExterior.old_site];exact Vu.DefectActualAcceptedExterior.kept G t E r hf true i
  have ha' (w:T G t):‖K (v G t E i) w.val-(0:ℂ)‖≤δ:=by
    obtain ⟨s,rfl⟩:=tag_surj G t w;simpa only [sub_zero] using remote_root G t E hd η hη a C r l R hr hR hg hf hz i s
  have hb' (w:T G t):‖K w.val (nbr G t u k)-ray (tag G t u) (-m₀*h₀) w‖≤δ:=by
    obtain ⟨s,rfl⟩:=tag_surj G t w
    change ‖K (root G t s) (nbr G t u k)-ray (tag G t u) (-m₀*h₀) (tag G t s)‖≤δ
    have sym:K (root G t s) (nbr G t u k)=K (nbr G t u k) (root G t s):=Vu.DefectActualSimpleSwitchRatio.shifted_inverse_symmetric G η _ _
    rw [sym];simpa only [ray,tag_eq G t r hf s u,eq_comm (a:=s) (b:=u)] using adjacent_kernel G t hd η hη a C r l R hr hR hg ha hf hz u s k
  have tiny (w:T G t):‖ray (tag G t u) (-m₀*h₀) w‖≤1:=by
    by_cases he:w=tag G t u
    · simp only [ray,if_pos he,norm_mul,norm_neg]
      exact (mul_le_mul (center_norm d η hd hη) (cavity_norm d η hd hη) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    · simp [ray,he]
  have hxy:‖K (v G t E i) (nbr G t u k)-0‖≤δ:=by simpa only [sub_zero] using remote_neighbor G t E hd η hη a C r l R hr hR hg hf hz i u k
  have hw:=Vu.DefectActualRootSchurComparison.actual (T G t) (G.val.adjMatrix ℂ) (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) z₀ m₀
    (by simpa [Complex.mul_im] using hη) _ _ hi (nbr_kept G t r hf u k) (fun _=>0) (ray (tag G t u) (-m₀*h₀)) 0 δ hm hδ h1
    (root_block G t hd η hη a C r l R hr hR hg ha hf hz) (by simpa only [root_card G t r hf] using small) ha' hb'
    (fun _=>by norm_num) tiny hxy
  simpa [Vu.DefectActualRootSchurLipschitz.sum3] using hw
#print axioms remote_root
#print axioms remote_neighbor
#print axioms physical_mixed
end Vu.DefectActualChartRemoteCaps
