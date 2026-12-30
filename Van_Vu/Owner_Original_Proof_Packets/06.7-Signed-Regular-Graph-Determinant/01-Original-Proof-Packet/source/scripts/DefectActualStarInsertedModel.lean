import scripts.DefectActualStarPhysicalChart
/-! Final source-grounded old/new terminal model on the *actual*
same-size toggled chart. Insertion stability from sampled good graph
and geometry alone; no far-graph heuristic or inverse estimate. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData Vu.DefectActualChartNeighborMinor
  Vu.DefectActualChartRemoteCaps Vu.DefectActualStarEdgeMatrix Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualStarPhysicalChart Vu.DefectActualInsertionBlock Vu.DefectActualRemoteRemainderMoment
  Vu.DefectActualStarWitness Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualOldMarkedCavity Vu.DefectActualRootSchurComparison
namespace Vu.DefectActualStarInsertedModel
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev idx:=Vu.DefectActualPairedEntryCap.I
variable (G:Graph N d) (t:Coordinates G j) (E:Fin n≃Fin j×Fin d)
  (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (hg:∀o,graphBallExcess G.val o R≤1) (ha:avoids G (nonTreeCenters G.val (r+2)) t) (hf:far G t (4*r+5))
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "z₀" => ((η:ℂ)*Complex.I)
local notation "m₀" => center d η
local notation "h₀" => g d η
local notation "δ" => err d r η (error a C d N l (param d η))
local notation "η₁" => loss (T G t) m₀ δ
local notation "cₙ" => (Fintype.card (idx n):ℝ)
local notation "F" => oldF G t E r hf
local notation "U" => attached G t E r hf
local notation "M₀" => principal G (T G t)
local notation "H₀" => (M₀-edges F)
local notation "newF" => matching F U
local notation "D₀" => (8*cₙ*η₁)
local notation "κ" => Vu.DefectActualInsertionBlock.cap n η₁ D₀
include hf in
theorem nbr_inj:Function.Injective (attached G t E r hf):=by
  intro i k he
  have hx:((E i).1,(E i).2,false)=((E k).1,(E k).2,false):=right_inj G t r hf
    (show right G t ((E i).1,(E i).2,false)=right G t ((E k).1,(E k).2,false) from congrArg Subtype.val he)
  apply E.injective
  exact Prod.ext (congrArg (fun x:Vu.DefectActualStarDegreeBalance.Port d j=>x.1) hx)
    (congrArg (fun x:Vu.DefectActualStarDegreeBalance.Port d j=>x.2.1) hx)
include hr hR hg ha hf hz hη in
theorem actual_block (hr1:1≤r) (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (hL:0≤η₁) (sm:8*cₙ*η₁≤1):
    (∀i k,‖green H₀ z₀ (newF i) (newF k)-(if i=k then h₀ else 0)‖≤κ) ∧
      (∀i k,‖green H₀ z₀ (F (i,true)) (newF k)‖≤κ):=by
  have hpos:0<((η:ℂ)*Complex.I).im:=by simpa [Complex.mul_im] using hη
  have ho(p q:idx n):‖green H₀ z₀ (F p) (F q)-(if p=q then h₀ else 0)‖≤D₀:=by
    obtain ⟨hkeep,hw⟩:=Vu.DefectActualChartRemoteMinor.cut_all G t E hd η hη a C r l R hr hR hg ha hf hz hδ h1 small hL (by nlinarith)
    exact hw p q
  have hb(p q:idx n):‖green H₀ z₀ (F p) (F q)‖≤2:=by
    have he:=norm_add_le (green H₀ z₀ (F p) (F q)-(if p=q then h₀ else 0)) (if p=q then h₀ else 0)
    rw [sub_add_cancel] at he
    have hcap:‖(if p=q then h₀ else 0)‖≤1:=by split <;> first | exact cavity_norm d η hd hη | norm_num
    exact he.trans ((add_le_add (ho p q) hcap).trans (by linarith))
  have hn (i k:Fin n):‖green M₀ z₀ (U i) (U k)-(if i=k then h₀ else 0)‖≤η₁:=by
    have hw:=neighbor G t hd η hη a C r l R hr hR hg ha hf hz hr1 hδ h1 small (E i).1 (E k).1 (E i).2 (E k).2
    have eq : nbr G t (E i).1 (E i).2=nbr G t (E k).1 (E k).2 ↔ i=k:=⟨fun h=>nbr_inj G t E r hf (Subtype.ext h),fun h=>h ▸ rfl⟩
    rw [←minor_kept G t z₀ (U i) (U k)]
    simpa only [eq] using hw
  have hmixed(k:idx n) (p:Fin n):‖green M₀ z₀ (F k) (U p)‖≤η₁:=by
    rw [←minor_kept G t z₀ (F k) (U p)]
    exact physical_mixed G t E hd η hη a C r l R hr hR hg ha hf hz hδ h1 small k (E p).1 (E p).2
  exact true_block M₀ ((Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G).submatrix _) z₀ hpos F U h₀ η₁ D₀ hL
    (mul_nonneg (by positivity) hL) hb ho hn (fun p k=>by rw [symmetric G t z₀ (U p) (F k)];exact hmixed k p) hmixed
#print axioms actual_block
end Vu.DefectActualStarInsertedModel
