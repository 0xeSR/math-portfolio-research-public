import scripts.DefectActualSignedComplexAnchor
import scripts.DefectActualPhysicalGraphGap
import Vu.DefectSignedCharacteristicSplit
noncomputable section
open MeasureTheory Filter Set Matrix
open scoped BigOperators Classical Topology
open Vu.DefectUniformGraphEndpoint Vu.DefectActualSpectralLog Vu.DefectSignedVerticalPhase Vu.DefectChargedPhase Vu.DefectSignedCharacteristicSplit Vu.DefectActualMicroscopicTransfer
namespace Vu.DefectActualSignedVerticalBoundary
variable {N d:ℕ}
def smoothPhase(g:RegularGraph N d)(Y:ℝ):ℂ:=unitPhase ((g.val.adjMatrix ℂ-((microHeight N d Y:ℂ)*Complex.I) • (1:Matrix (Fin N) (Fin N) ℂ)).det)
theorem realphase(x:ℝ):unitPhase (x:ℂ)=(signMark x:ℂ):=by
 by_cases h:0<x
 · simp [unitPhase,signMark,h,Complex.real_smul,Real.norm_eq_abs,abs_of_pos h,h.ne']
 · by_cases h':x<0
   · simp [unitPhase,signMark,h,h',Complex.real_smul,Real.norm_eq_abs,abs_of_neg h',h'.ne]
   · have hx:x=0:=le_antisymm (le_of_not_gt h) (le_of_not_gt h');simp [hx,unitPhase,signMark]
theorem ident(g:RegularGraph N d)(hn:0<N)(hd:3≤d)(Y:ℝ):
 unitPhase (product (scaledEigenvalue g) Y)=smoothPhase g Y:=by
 let c:=microScale N d;have hc:0<c:=microScale_pos N d hn hd
 have hf(i:Fin N):pole (scaledEigenvalue g i) Y=(c:ℂ)*((actualEigenvalue g i:ℂ)-(Y/c:ℝ)*Complex.I):=by
   unfold scaledEigenvalue pole;change _=(microScale N d:ℂ)*_
   push_cast;field_simp [Complex.ofReal_ne_zero.mpr hc.ne'];ring
 have hh:product (scaledEigenvalue g) Y=(c:ℂ)^N*(g.val.adjMatrix ℂ-((microHeight N d Y:ℂ)*Complex.I) • (1:Matrix (Fin N) (Fin N) ℂ)).det:=by
   rw [shifted_det_eq_prod _ (shifted_adjacency_hermitian g)];simp only [product,hf,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin];rfl
 rw [hh,unitPhase_mul,←Complex.ofReal_pow,realphase,signMark,if_pos (pow_pos hc _),Complex.ofReal_one,one_mul];rfl
theorem at_zero(g:RegularGraph N d):smoothPhase g 0=(signMark (detReal g):ℂ):=by
 simp only [smoothPhase,microHeight,zero_div,Complex.ofReal_zero,zero_mul,zero_smul,sub_zero,actual_det_cast,realphase]
theorem actual(d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[hG:∀n,Nonempty (RegularGraph (N n) d)]
 (ε τ:ℝ)(hε:0<ε)(hτ:0<τ):∃Y₀:ℝ,0<Y₀ ∧ ∀Y:ℝ,0≤Y→Y≤Y₀→∀ᶠ n in atTop,(regularGraphLaw (N n) d).real {g|τ<‖smoothPhase g Y-(signMark (detReal g):ℂ)‖}<ε:=by
 letI:∀n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d):=hG
 obtain ⟨δ,hδ,hgap⟩:=Vu.DefectActualPhysicalGraphGap.actual d hd N hn hi (ε/2) (half_pos hε)
 obtain ⟨B,hB,hcap⟩:=Vu.DefectActualSignedComplexAnchor.actual d hd N hn hi (ε/2) (half_pos hε)
 let C:ℝ:=(1+δ⁻¹)*B;have hC:0<C:=by dsimp [C];positivity
 refine ⟨min 1 (τ/C),lt_min zero_lt_one (div_pos hτ hC),?_⟩
 intro Y hY hY₀
 have hY₁:=hY₀.trans (min_le_left _ _);have hcY:C*Y≤τ:=by rw [mul_comm];exact (le_div_iff₀ hC).mp (hY₀.trans (min_le_right _ _))
 filter_upwards [hgap] with n hh
 let A:Set (RegularGraph (N n) d):={g|∃i,|scaledEigenvalue g i|<δ}
 let B':Set (RegularGraph (N n) d):={g|B<‖field (scaledEigenvalue g) 1‖}
 have hs:{g:RegularGraph (N n) d|τ<‖smoothPhase g Y-(signMark (detReal g):ℂ)‖}⊆A∪B':=by
   intro g hg;by_contra bad
   have hx:∀i,δ≤|scaledEigenvalue g i|:=by intro i;exact le_of_not_gt (fun hi=>bad (Or.inl ⟨i,hi⟩))
   have hb:‖field (scaledEigenvalue g) 1‖≤B:=le_of_not_gt (fun hi=>bad (Or.inr hi))
   have hv:=vertical (scaledEigenvalue g) δ hδ hx Y ⟨hY,hY₁⟩
   rw [ident g (hn n) hd,ident g (hn n) hd,at_zero] at hv
   have hh':(1+δ⁻¹)*‖field (scaledEigenvalue g) 1‖*Y≤C*Y:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hY
   exact (not_lt_of_ge (hv.trans (hh'.trans hcY))) hg
 haveI:IsProbabilityMeasure (regularGraphLaw (N n) d):=regularGraphLaw_isProbability _ _
 have H:= (measureReal_mono (μ:=regularGraphLaw (N n) d) hs).trans (measureReal_union_le A B')
 exact H.trans_lt (by linarith only [hh,hcap n])
#print axioms actual
end Vu.DefectActualSignedVerticalBoundary
