import scripts.DefectActualChartLocalSchurData
import scripts.DefectActualRootStarDiagonal
/-! Exact j=1, j=2 (in fact arbitrary j) sampled-star root puncture:
the old *physical* neighbor minor is hI with an explicit error, using
only the native good graph/mark event, no assumed old entry sublemmas. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualStarWitness Vu.DefectActualCommonStarGeometry Vu.DefectActualChartLocalSchurData
  Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps
  Vu.DefectActualHYMarkedDeletion Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity
  Vu.DefectActualRootSchurComparison Vu.DefectActualRootStarDiagonal
namespace Vu.DefectActualChartNeighborMinor
variable {N d j:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable (G:Graph N d) (t:Coordinates G j)
abbrev T:Set (Fin N):=roots (m G t)
def tag (i:Fin j):T G t:=⟨root G t i,⟨i,rfl⟩⟩
theorem root_inj (r:ℕ) (hf:far G t (4*r+5)):Function.Injective (root G t):=fun i u h=>
  Sum.inl.inj (left_inj G t r hf (show left G t (.inl i)=left G t (.inl u) from h))
theorem tag_eq (r:ℕ) (hf:far G t (4*r+5)) (i u:Fin j):tag G t i=tag G t u ↔ i=u:=
  ⟨fun h=>root_inj G t r hf (congrArg Subtype.val h),fun h=>h ▸ rfl⟩
theorem tag_surj:Function.Surjective (tag G t):=by rintro ⟨x,⟨i,rfl⟩⟩;exact ⟨i,rfl⟩
theorem root_card (r:ℕ) (hf:far G t (4*r+5)):Fintype.card (T G t)=j:=by
  exact (Fintype.card_congr (Equiv.ofBijective (tag G t)
    ⟨fun i u h=>(tag_eq G t r hf i u).mp h,tag_surj G t⟩).symm).trans (Fintype.card_fin j)
theorem nbr_kept (r:ℕ) (hf:far G t (4*r+5)) (i:Fin j) (k:Fin d):nbr G t i k∉T G t:=by
  rintro ⟨u,hu⟩;exact left_right G t r hf (.inl u) (i,k,false) hu
variable (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (hg:∀o,graphBallExcess G.val o R≤1) (ha:avoids G (nonTreeCenters G.val (r+2)) t) (hf:far G t (4*r+5))
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "K" =>raw G ((η:ℂ)*Complex.I)
local notation "m₀" =>center d η
local notation "h₀" =>g d η
local notation "δ" =>err d r η (error a C d N l (param d η))
include hr hR hg ha hf hz hη in
theorem root_block (x y:T G t):‖K x.val y.val-(m₀ • (1:Matrix (T G t) (T G t) ℂ)) x y‖≤δ:=by
  obtain ⟨i,rfl⟩:=tag_surj G t x
  obtain ⟨u,rfl⟩:=tag_surj G t y
  have h:=root_kernel G t hd η hη a C r l R hr hR hg ha hf hz i u
  by_cases he:i=u <;> simp only [Matrix.smul_apply,Matrix.one_apply,tag_eq G t r hf i u,he,if_true,if_false,
    smul_eq_mul,mul_one,mul_zero] at h ⊢ <;> exact h
include hr hR hg ha hf hz hη in
theorem neighbor (hr1:1≤r) (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (i u:Fin j) (k v:Fin d):
    ‖maskedDeletedGreen (G.val.adjMatrix ℂ) (T G t) ((η:ℂ)*Complex.I) (nbr G t i k) (nbr G t u v)-
      (if nbr G t i k=nbr G t u v then h₀ else 0)‖≤loss (T G t) m₀ δ:=by
  have hm:m₀≠0:=by intro e;exact g_ne_zero d η hd hη (by simpa only [e,zero_mul,add_zero,mul_one] using center_law d η hd hη)
  apply actual_neighbors (T G t) _ (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) _ m₀ h₀
    (by simpa [Complex.mul_im] using hη) _ _ (nbr_kept G t r hf i k) (nbr_kept G t r hf u v) (tag G t i) (tag G t u) _
    δ hm (center_norm d η hd hη) (cavity_norm d η hd hη) (center_law d η hd hη) hδ h1 (root_block G t hd η hη a C r l R hr hR hg ha hf hz)
    (by simpa only [root_card G t r hf] using small)
  · intro w
    obtain ⟨s,rfl⟩:=tag_surj G t w
    simpa only [ray,tag_eq G t r hf s i,eq_comm (a:=s) (b:=i)] using adjacent_kernel G t hd η hη a C r l R hr hR hg ha hf hz i s k
  · intro w
    obtain ⟨s,rfl⟩:=tag_surj G t w
    have sym:K (root G t s) (nbr G t u v)=K (nbr G t u v) (root G t s):=Vu.DefectActualSimpleSwitchRatio.shifted_inverse_symmetric G η _ _
    change ‖K (root G t s) (nbr G t u v)-ray (tag G t u) (-m₀*h₀) (tag G t s)‖≤δ
    rw [sym];simpa only [ray,tag_eq G t r hf s u,eq_comm (a:=s) (b:=u)] using adjacent_kernel G t hd η hη a C r l R hr hR hg ha hf hz u s v
  · simpa only [tag_eq G t r hf i u] using neighbor_kernel G t hd η hη a C r l R hr hR hg ha hf hz hr1 i u k v
  · intro hh
    have he:(i,k,false)=(u,v,false):=right_inj G t r hf (show right G t (i,k,false)=right G t (u,v,false) from hh)
    exact congrArg (tag G t) (congrArg (fun p:Vu.DefectActualStarDegreeBalance.Port d j=>p.1) he)
#print axioms root_card
#print axioms root_block
#print axioms neighbor
end Vu.DefectActualChartNeighborMinor
