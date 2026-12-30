import LPProbability
namespace LPLine
open Set Finset MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]

def ambV (i : I) (q s : ℚ) : Set (DVal I J) := {z | ∃ x y,atValue z x ∧ atValue z y ∧ x i≤(q:ℝ) ∧ (s:ℝ) ≤y i}
def amb (i : I) (q s : ℚ) := valEvent (ambV (J:=J) i q s)

theorem ambV_measurable (i:I) (q s:ℚ) : MeasurableSet (ambV (J:=J) i q s) := by
  let S : Set (DVal I J × (V I×V I)) := {z | atValue z.1 z.2.1 ∧ atValue z.1 z.2.2 ∧ z.2.1 i≤(q:ℝ) ∧ (s:ℝ) ≤z.2.2 i}
  suffices h : IsClosed S by
    simpa only [ambV,S,Set.mem_setOf_eq,Prod.exists] using exists_closed_measurable S h
  exact (atValue_closed.preimage (show Continuous (fun z:DVal I J×(V I×V I)=>(z.1,z.2.1)) by fun_prop)).inter
    ((atValue_closed.preimage (show Continuous (fun z:DVal I J×(V I×V I)=>(z.1,z.2.2)) by fun_prop)).inter
     ((isClosed_le (show Continuous (fun z:DVal I J×(V I×V I)=>z.2.1 i) by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (show Continuous (fun z:DVal I J×(V I×V I)=>z.2.2 i) by fun_prop))))

theorem amb_witness {i:I} {q s:ℚ} {d:Data I J} (h:d∈amb i q s) :
    ∃ x y,optimum (feasible d.1 d.2.1) (dot d.2.2) x ∧ optimum (feasible d.1 d.2.1) (dot d.2.2) y ∧ x i≤(q:ℝ) ∧ (s:ℝ)≤y i := by
  obtain ⟨t,ht,x,y,hx,hy,hq,hs⟩ := (mem_valEvent _ _).mp h
  exact ⟨x,y,⟨hx.1,fun z hz=>by rw [hx.2]; exact ht.2 z hz⟩,⟨hy.1,fun z hz=>by rw [hy.2]; exact ht.2 z hz⟩,hq,hs⟩

theorem amb_null (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) (i:I) (q s:ℚ) (hqs:q<s) : independentLaw μ v b₀ c₀ (amb i q s) = 0 := by
  apply le_antisymm _ (zero_le _)
  have hm := valEvent_measurable _ (ambV_measurable (J:=J) i q s)
  apply prod_uniform μ ((coordinateGaussian v b₀).prod (coordinateGaussian v c₀)) _ hm; intro A
  apply prod_uniform (coordinateGaussian v b₀) (coordinateGaussian v c₀) _ (measurable_prodMk_left hm); intro b
  let k : Index I J := Sum.inl i
  have ht := rawTube v hv c₀ (cdir A k) {c|(A,b,c)∈amb i q s}
    ((show Measurable (fun c:V I=>(A,b,c)) by fun_prop) hm) 0 0 (le_refl _) (by simp) (by
      intro c u w huw hu hw
      obtain ⟨_,x,_,hx,_,hs⟩ := amb_witness hu
      obtain ⟨y,_,hy,_,hq,_⟩ := amb_witness hw
      have hx' := (opt_tilt A b c k u x hx).2 y hy.1
      have hy' := (opt_tilt A b c k w y hy).2 x hx.1
      simp only [tilted,k,slack] at hx' hy'
      have hdiff : 0 < x i-y i := by
        have h : (q:ℝ)<(s:ℝ) := by exact_mod_cast hqs
        linarith
      by_contra! hn
      nlinarith [mul_pos hn hdiff])
  simpa using ht

theorem nonunique_null (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) : independentLaw μ v b₀ c₀ nonunique=0 := by
  let E : I → ℚ → ℚ → Set (Data I J) := fun i q s=> if q<s then amb i q s else ∅
  have hi : nonunique ⊆ ⋃ i, ⋃ q, ⋃ s, E i q s := by
    intro d hd
    obtain ⟨t,ht,x,y,hx,hy,hne⟩ := (mem_valEvent _ _).mp hd
    obtain ⟨i,hi⟩ : ∃ i,x i≠y i := not_forall.mp (fun h=>hne (funext h))
    have pick (x y : V I) (hx:atValue (d,t) x) (hy:atValue (d,t) y) (h:x i<y i) :
        d∈⋃ i, ⋃ q, ⋃ s, E i q s := by
      obtain ⟨q,hq,hqy⟩ := exists_rat_btwn h
      obtain ⟨s,hqs,hs⟩ := exists_rat_btwn hqy
      have hqs' : q<s := by exact_mod_cast hqs
      apply mem_iUnion.mpr; refine ⟨i,mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨s,?_⟩⟩⟩
      simp only [E,if_pos hqs']
      exact (mem_valEvent _ _).mpr ⟨t,ht,x,y,hx,hy,hq.le,hs.le⟩
    rcases lt_or_gt_of_ne hi with h|h
    · exact pick x y hx hy h
    · exact pick y x hy hx h
  apply measure_mono_null hi
  apply measure_iUnion_null; intro i; apply measure_iUnion_null; intro q
  apply measure_iUnion_null; intro s
  by_cases h : q<s
  · simpa only [E,if_pos h] using amb_null μ v hv b₀ c₀ i q s h
  · simp [E,h]

#print axioms nonunique_null
end
end LPLine
