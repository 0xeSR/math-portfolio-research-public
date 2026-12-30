import scripts.DefectActualMesoscopicCappedPolynomial
import scripts.DefectActualMesoscopicGraphStationarity
/-! Convert finite Graph expectation and cutoff to the literal published
probability law. In particular the branch tester is globally bounded,
so its unconditioned squared expectation costs only one extra copy
of the discarded graph probability. -/
noncomputable section
open Set MeasureTheory GeneralizedBulk GeneralizedBulk.Graph
open scoped Classical BigOperators
open Vu.DefectActualMesoscopicGraphStationarity Vu.DefectActualMesoscopicRemovableTest Vu.DefectActualMesoscopicCompression
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicCappedPolynomial
namespace Vu.DefectActualMesoscopicCutTransfer
variable {N d:ℕ}[Nonempty (RegularGraph N d)]
theorem avg(f:RegularGraph N d→ℝ):(𝔼 G:RegularGraph N d,f G)=∫G,f G ∂regularGraphLaw N d:=by
 unfold regularGraphLaw;rw [Fintype.expect_eq_sum_div_card,integral_finiteUniform_real];ring
theorem prob(C:Set (RegularGraph N d)):(𝔼 G:RegularGraph N d,if G∈C then (0:ℝ) else 1)=(regularGraphLaw N d).real Cᶜ:=by
 rw [avg]
 have eq:(fun G:RegularGraph N d=>if G∈C then (0:ℝ) else 1)=Cᶜ.indicator (fun _=>1):=by funext G;by_cases h:G∈C <;> simp [Set.indicator,h]
 rw [eq,integral_indicator (Set.to_countable _).measurableSet,setIntegral_const];simp only [smul_eq_mul,mul_one]
theorem remove(η:ℝ)(C:Set (RegularGraph N d)):
 (∫G,A₀ (localGraph G) η^2 ∂regularGraphLaw N d)≤
 (𝔼 G:RegularGraph N d,if G∈C then A₀ (localGraph G) η^2 else 0)+(regularGraphLaw N d).real Cᶜ:=by
 rw [←avg,←prob C,←Finset.expect_add_distrib];apply Finset.expect_le_expect;intro G _
 by_cases h:G∈C
 · simp [h]
 · simp only [h,if_false,zero_add];unfold A₀
   exact (pow_le_pow_left₀ (norm_nonneg _) (bounded _) 2).trans_eq (by norm_num)
theorem compl_cut(C U:Set (RegularGraph N d))(f:RegularGraph N d→ℝ)(B L:ℝ):
 (regularGraphLaw N d).real (C∩cut U f B L)ᶜ≤(regularGraphLaw N d).real Cᶜ+(regularGraphLaw N d).real Uᶜ+
 (regularGraphLaw N d).real {g|g∈U ∧ B+L≤f g}:=by
 letI:=regularGraphLaw_isProbability N d
 have hs:(C∩cut U f B L)ᶜ⊆(Cᶜ∪Uᶜ)∪{g|g∈U ∧ B+L≤f g}:=by
   intro g hg;by_cases hc:g∈C
   · by_cases hu:g∈U
     · apply Or.inr;refine ⟨hu,le_of_not_gt ?_⟩;intro h;exact hg ⟨hc,hu,h⟩
     · exact Or.inl (Or.inr hu)
   · exact Or.inl (Or.inl hc)
 apply (measureReal_mono hs).trans;exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
#print axioms remove
#print axioms compl_cut
end Vu.DefectActualMesoscopicCutTransfer
