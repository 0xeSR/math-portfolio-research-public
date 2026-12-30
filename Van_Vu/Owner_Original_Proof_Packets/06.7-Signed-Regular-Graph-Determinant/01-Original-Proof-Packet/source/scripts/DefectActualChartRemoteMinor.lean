import scripts.DefectActualChartRemoteCaps
import scripts.DefectActualRemoteRemainderMoment
/-! The complete old remote 2jd-by-2jd matrix after puncturing the
actual roots is close to the paired deterministic tree matrix. Both
the old matrix and its root correction are evaluated in the checked
original d-regular graph, then every remote edge is actually cut. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualStarWitness Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData
  Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps
  Vu.DefectActualHYMarkedDeletion Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity
  Vu.DefectActualRootSchurComparison Vu.DefectActualChartNeighborMinor Vu.DefectActualChartRemoteCaps
  Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion Vu.DefectActualStarEdgeMatrix
namespace Vu.DefectActualChartRemoteMinor
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev idx:=Vu.DefectActualPairedEntryCap.I
variable (G:Graph N d) (t:Coordinates G j) (E:Fin n≃Fin j×Fin d)
variable (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (hg:∀o,graphBallExcess G.val o R≤1) (ha:avoids G (nonTreeCenters G.val (r+2)) t) (hf:far G t (4*r+5))
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "K" =>raw G ((η:ℂ)*Complex.I)
local notation "z₀" =>((η:ℂ)*Complex.I)
local notation "m₀" =>center d η
local notation "h₀" =>g d η
local notation "δ" =>err d r η (error a C d N l (param d η))
include hr hR hg ha hf hz hη in
theorem physical (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2) (i k:idx n):
    ‖maskedDeletedGreen (G.val.adjMatrix ℂ) (T G t) z₀ (v G t E i) (v G t E k)-K₀ m₀ h₀ i k‖≤loss (T G t) m₀ δ:=by
  have hm:m₀≠0:=by intro he;exact g_ne_zero d η hd hη (by simpa only [he,zero_mul,add_zero,mul_one] using center_law d η hd hη)
  have hk(q:idx n):v G t E q∉T G t:=by rw [v,Vu.DefectActualAcceptedExterior.old_site];exact Vu.DefectActualAcceptedExterior.kept G t E r hf true q
  have ha' (q:idx n) (w:T G t):‖K (v G t E q) w.val-(0:ℂ)‖≤δ:=by
    obtain ⟨s,rfl⟩:=tag_surj G t w;simpa only [sub_zero] using remote_root G t E hd η hη a C r l R hr hR hg hf hz q s
  have hb' (w:T G t):‖K w.val (v G t E k)-(0:ℂ)‖≤δ:=by
    have sym:K w.val (v G t E k)=K (v G t E k) w.val:=Vu.DefectActualSimpleSwitchRatio.shifted_inverse_symmetric G η _ _
    rw [sym];exact ha' k w
  have hpos:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  have hold:=actual_old G hd η hη (v G t E) r l R hr hR hg (Vu.DefectActualMarkedStarGeometry.trees G t E r ha)
    (Vu.DefectActualMarkedStarGeometry.mates G t E) (Vu.DefectActualMarkedStarGeometry.separated G t E r hf)
    (error a C d N l (param d η)) (fun p q=>literal_pairs (G:LocalLaw.RegularGraph N d) hd a C l (param d η) hpos hz _ _) i k
  have hw:=Vu.DefectActualRootSchurComparison.actual (T G t) (G.val.adjMatrix ℂ) (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) z₀ m₀
    (by simpa [Complex.mul_im] using hη) _ _ (hk i) (hk k) (fun _=>0) (fun _=>0) (K₀ m₀ h₀ i k) δ hm hδ h1
    (root_block G t hd η hη a C r l R hr hR hg ha hf hz) (by simpa only [root_card G t r hf] using small) (ha' i) hb'
    (fun _=>by norm_num) (fun _=>by norm_num) hold
  simpa [Vu.DefectActualRootSchurLipschitz.sum3] using hw
include hr hR hg ha hf hz hη in
theorem cut_all (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (hL:0≤loss (T G t) m₀ δ) (sm:(Fintype.card (idx n):ℝ)*(2*loss (T G t) m₀ δ)≤1/2):
    ∃(keep:∀i,v G t E i∉T G t),let f:idx n→((T G t)ᶜ:Set (Fin N)):=fun i=>⟨v G t E i,keep i⟩
      let H:=Vu.DefectActualRemoteRemainderMoment.principal G (T G t)
      ∀i k,‖green (H-edges f) z₀ (f i) (f k)-(if i=k then h₀ else 0)‖≤8*(Fintype.card (idx n):ℝ)*loss (T G t) m₀ δ:=by
  have keep(i:idx n):v G t E i∉T G t:=by rw [v,Vu.DefectActualAcceptedExterior.old_site];exact Vu.DefectActualAcceptedExterior.kept G t E r hf true i
  refine ⟨keep,?_⟩
  intro f H i k
  have he(p q:idx n):‖green H z₀ (f p) (f q)-K₀ m₀ h₀ p q‖≤loss (T G t) m₀ δ:=by
    simpa only [maskedDeletedGreen,dif_pos (keep p),dif_pos (keep q),H,f,Vu.DefectActualRemoteRemainderMoment.principal] using
      physical G t E hd η hη a C r l R hr hR hg ha hf hz hδ h1 small p q
  have hw:=actual_many_cut H ((Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G).submatrix _) z₀ (by simpa [Complex.mul_im] using hη) f m₀ h₀
    (loss (T G t) m₀ δ) (cavity_norm d η hd hη) (center_law d η hd hη) hL sm he i k
  by_cases h:i=k <;> simpa [Matrix.one_apply,h] using hw
#print axioms physical
#print axioms cut_all
end Vu.DefectActualChartRemoteMinor
