import LPProbability
namespace LPLine
open Set Finset MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {I J : Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]

/-- A feasible competitor reverses an actually tight and positive slack.
Equality is counted as an error, for safety under arbitrary tie-breaking. -/
def reversedOrder (d : Data I J) (x y : V I) :=
  ∃ i j : Index I J,slack d.1 d.2.1 i x=0 ∧ 0<slack d.1 d.2.1 j x ∧ slack d.1 d.2.1 j y≤slack d.1 d.2.1 i y

def badLosses (d : Data I J) : Set ℝ≥0∞ :=
  {t | ∃ x y,uniqueOpt (feasible d.1 d.2.1) (dot d.2.2) x ∧ y∈feasible d.1 d.2.1 ∧ reversedOrder d x y ∧
    t = ENNReal.ofReal (dot d.2.2 x - dot d.2.2 y)}

/-- First possible order error, with value ∞ if there is no erroneous competitor.
This definition ignores data with multiple optima (separately null under random objective). -/
def orderDelta (d : Data I J) : ℝ≥0∞ := sInf (badLosses d)

def allBad (r : ℝ) : Set (Data I J) := ⋃ k : Index I J,(tiny r k ∪ down r k) ∪ up r k

theorem strict_tail_subset (r : ℝ) (hr:0<r) :
    {d : Data I J | orderDelta d < ENNReal.ofReal (gapCut r d.1)} ⊆ allBad r := by
  intro d hd
  change sInf (badLosses d)<_ at hd
  obtain ⟨s,hs,hslt⟩ := sInf_lt_iff.mp hd
  obtain ⟨x,y,hx,hy,⟨i,j,hi,hj,horder⟩,rfl⟩ := hs
  have hgap : dot d.2.2 x-dot d.2.2 y ≤ gapCut r d.1 :=
    (lt_of_not_ge (fun h => (not_lt_of_ge (ENNReal.ofReal_le_ofReal h)) hslt)).le
  have ht : (d,dot d.2.2 x) ∈ valGraph := ⟨⟨x,hx.1.1,rfl⟩,hx.1.2⟩
  have hv : atValue (d,dot d.2.2 x) x := ⟨hx.1.1,rfl⟩
  by_cases hsmall : slack d.1 d.2.1 j x≤margin r d.1
  · apply mem_iUnion.mpr
    refine ⟨j,Or.inl (Or.inl ⟨?_,((uniqueData_iff d).mpr ⟨x,hx⟩).2⟩)⟩
    exact (mem_valEvent _ _).mpr ⟨_,ht,x,hv,hj,hsmall⟩
  by_cases hdown : slack d.1 d.2.1 j y ≤ margin r d.1/2
  · apply mem_iUnion.mpr
    exact ⟨j,Or.inl (Or.inr ((mem_valEvent _ _).mpr ⟨_,ht,x,y,hv,hy,(lt_of_not_ge hsmall).le,hdown,hgap⟩))⟩
  · apply mem_iUnion.mpr
    exact ⟨i,Or.inr ((mem_valEvent _ _).mpr ⟨_,ht,x,y,hv,hy,hi,(lt_of_not_ge hdown).le.trans horder,hgap⟩)⟩

theorem allBad_mass (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) {r : ℝ} (hr : 0<r) :
    independentLaw μ v b₀ c₀ (allBad r) ≤ Fintype.card (Index I J) *
      (densityCap v * ENNReal.ofReal (2*r) + densityCap v * ENNReal.ofReal (2*(2*r)) + densityCap v * ENNReal.ofReal (2*(2*r))) := by
  let P := independentLaw μ v b₀ c₀
  apply (measure_iUnion_le _).trans
  calc
    _ ≤ ∑' _k : Index I J, (densityCap v * ENNReal.ofReal (2*r) + densityCap v * ENNReal.ofReal (2*(2*r)) + densityCap v * ENNReal.ofReal (2*(2*r))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
         (tiny_mass μ v hv b₀ c₀ k hr) (down_mass μ v hv b₀ c₀ k hr))) (up_mass μ v hv b₀ c₀ k hr))
    _ = _ := by simp [mul_add]

/-- The unconditional probability of small first order-error gap decays as the
square root of the gap, for ANY matrix distribution independent of b and c. -/
theorem normalized_order_tail (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) {ε : ℝ} (hε : 0<ε) :
    independentLaw μ v b₀ c₀ {d | orderDelta d ≤ ENNReal.ofReal (ε/(scale d.1)^2)} ≤
      Fintype.card (Index I J) *
      (densityCap v * ENNReal.ofReal (2*Real.sqrt (2*ε)) +
        densityCap v * ENNReal.ofReal (4*Real.sqrt (2*ε)) + densityCap v * ENNReal.ofReal (4*Real.sqrt (2*ε))) := by
  let r := Real.sqrt (2*ε)
  have hr : 0<r := Real.sqrt_pos.mpr (by positivity)
  have hsub : {d:Data I J | orderDelta d ≤ ENNReal.ofReal (ε/(scale d.1)^2)} ⊆ allBad r := by
    intro d hd
    apply strict_tail_subset r hr
    refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_)
    unfold gapCut r
    rw [Real.sq_sqrt (by positivity)]
    exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos (scale_pos d.1))
  apply (measure_mono hsub).trans
  simpa only [show (2:ℝ)*(2*r)=4*r by ring] using allBad_mass μ v hv b₀ c₀ hr

#print axioms normalized_order_tail
end
end LPLine
