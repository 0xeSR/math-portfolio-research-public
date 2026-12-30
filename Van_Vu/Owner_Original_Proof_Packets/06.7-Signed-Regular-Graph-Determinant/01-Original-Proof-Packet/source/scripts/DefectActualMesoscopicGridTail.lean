import scripts.DefectActualMesoscopicGridDescent
import scripts.DefectActualMesoscopicCutTransfer
/-! The entire interval of integer tests costs O(T^-1), independent
of its upper endpoint. In particular a logarithmically diverging
microscopic cutoff is allowed without any diagonal choice. -/
noncomputable section
open Set MeasureTheory GeneralizedBulk GeneralizedBulk.Graph
open scoped Classical BigOperators
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicGraphStationarity Vu.DefectActualMesoscopicCutTransfer
namespace Vu.DefectActualMesoscopicGridTail
theorem telesc(x:ℝ)(h:1≤x):1/x^2≤2*(1/x-1/(x+1)):=by
 have hx:0<x:=zero_lt_one.trans_le h
 have hp:0<x+1:=by positivity
 rw [show 2*(1/x-1/(x+1))=2/(x*(x+1)) by field_simp]
 apply (div_le_div_iff₀ (sq_pos_of_pos hx) (mul_pos hx hp)).mpr
 nlinarith only [mul_nonneg (sub_nonneg.mpr h) hx.le]
theorem union {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
 (E:ℕ→Set Ω)(a:ℕ)(ha:0<a)(C:ℝ)(hC:0≤C)(M:ℕ)
 (H:∀j:ℕ,j<M→μ.real (E (a+j))≤C/(a+j:ℕ)^2):
 μ.real {g|∃j:ℕ,j<M ∧g∈E (a+j)}≤2*C*(1/(a:ℝ)-1/(a+M:ℕ)):=by
 induction M with
 | zero=>simp
 | succ M ih=>
   have h₀:=ih (fun j hj=>H j (by omega))
   have he:{g:Ω|∃j:ℕ,j<M+1 ∧g∈E (a+j)}⊆{g|∃j:ℕ,j<M ∧g∈E (a+j)}∪E (a+M):=by
     intro g hg;obtain ⟨j,hj,hg⟩:=hg;by_cases h:j=M
     · exact Or.inr (h ▸ hg)
     · exact Or.inl ⟨j,by omega,hg⟩
   have hh:=telesc ((a+M:ℕ):ℝ) (by exact_mod_cast (show 1≤a+M by omega))
   apply ((measureReal_mono he).trans (measureReal_union_le _ _)).trans
   apply (add_le_add h₀ (H M (by omega))).trans
   have hp:=mul_le_mul_of_nonneg_left hh hC
   push_cast at hp ⊢
   rw [←add_assoc (a:ℝ) (M:ℝ) 1]
   calc
     _=2*C*(1/(a:ℝ)-1/((a:ℝ)+M))+C*(1/((a:ℝ)+M)^2):=by ring
     _≤_:= (add_le_add_left hp _).trans_eq (by ring)
theorem mark {N d:ℕ}[Nonempty (RegularGraph N d)](η a:ℝ)(ha:0<a):
 (regularGraphLaw N d).real {g|a<A₀ (localGraph g) η}≤(∫g,A₀ (localGraph g) η^2 ∂regularGraphLaw N d)/a^2:=by
 let C:Set (RegularGraph N d):={g|A₀ (localGraph g) η≤a}
 have he:{g:RegularGraph N d|a<A₀ (localGraph g) η}=Cᶜ:=by ext g;simp [C]
 rw [he,←prob C,←avg,le_div_iff₀ (sq_pos_of_pos ha),mul_comm,Finset.mul_expect]
 apply Finset.expect_le_expect;intro g _
 by_cases h:g∈C
 · simp only [if_pos h,mul_zero,sq_nonneg]
 · have hh:a<A₀ (localGraph g) η:=lt_of_not_ge h
   simpa only [if_neg h,mul_one] using (pow_le_pow_left₀ ha.le hh.le 2)
#print axioms union
#print axioms mark
end Vu.DefectActualMesoscopicGridTail
