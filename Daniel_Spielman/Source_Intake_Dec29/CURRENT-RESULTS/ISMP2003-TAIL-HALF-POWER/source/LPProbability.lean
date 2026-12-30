import LPEvents
import LPRawTube
namespace LPLine
open Set Finset MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {I J : Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]

theorem norm_le_absSum {K : Type*}[Fintype K] (x : V K) : ‖WithLp.toLp 2 x‖ ≤ ∑ i, |x i| := by
  have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s:=@Finset.univ K _) (f:=fun i=>|x i|) (fun _ _=>abs_nonneg _)
  simp only [sq_abs] at h2
  have h3 : 0≤∑ i,|x i| := by positivity
  change ‖WithLp.toLp 2 x‖^2=∑i,x i^2 at h
  nlinarith [norm_nonneg (WithLp.toLp 2 x)]

theorem bdir_norm (A : AMat I J) (k : Index I J) : ‖WithLp.toLp 2 (bdir A k)‖≤scale A := by
  apply (norm_le_absSum _).trans
  cases k with
  | inl i =>
    have h := Finset.sum_le_sum (s:=@Finset.univ J _) (fun j _=> Finset.single_le_sum (f:=fun i=>|A j i|) (fun w _=>abs_nonneg _) (Finset.mem_univ i))
    dsimp [bdir,scale]
    linarith
  | inr j => simpa [bdir,unit,apply_ite] using one_le_scale A

theorem cdir_norm (A : AMat I J) (k : Index I J) : ‖WithLp.toLp 2 (cdir A k)‖≤scale A := by
  apply (norm_le_absSum _).trans
  cases k with
  | inl i => simpa [cdir,unit,apply_ite] using one_le_scale A
  | inr j =>
    have h := Finset.single_le_sum (f:=fun j=>∑i,|A j i|) (fun _ _=>Finset.sum_nonneg (fun i _=>abs_nonneg _)) (Finset.mem_univ j)
    simp only [cdir,Pi.neg_apply,abs_neg,scale]
    linarith

theorem tiny_section (v : ℝ≥0) (hv : v≠0) (b₀ : V J) (A : AMat I J) (c : V I) (k : Index I J) {r : ℝ} (hr:0<r) :
    coordinateGaussian v b₀ {b|(A,b,c)∈tiny r k} ≤ densityCap v * ENNReal.ofReal (2*r) := by
  refine rawTube v hv _ (bdir A k) _ ((show Measurable (fun b:V J=>(A,b,c)) by fun_prop) (tiny_measurable r k))
    (margin r A) r hr.le ?_ ?_
  · calc
      _ ≤ margin r A * scale A := mul_le_mul_of_nonneg_left (bdir_norm A k) (div_nonneg hr.le (scale_pos A).le)
      _ = _ := div_mul_cancel₀ _ (scale_pos A).ne'
  · intro b s t hst hs ht
    obtain ⟨x,hx,hp,_⟩ := tiny_witness hs
    obtain ⟨y,hy,_,hq⟩ := tiny_witness ht
    exact primal_line A b c k hst x y hx hy hp hq

theorem factor_norm (A : AMat I J) (k : Index I J) {r : ℝ} (hr:0<r) :
    2*gapCut r A/margin r A * ‖WithLp.toLp 2 (cdir A k)‖≤2*r := by
  have hp := scale_pos A
  calc
    _ ≤ 2*gapCut r A/margin r A * scale A := by
      refine mul_le_mul_of_nonneg_left (cdir_norm A k) ?_
      unfold gapCut margin; positivity
    _ = _ := by unfold margin gapCut; field_simp <;> ring

theorem down_section (v : ℝ≥0) (hv : v≠0) (c₀ : V I) (A : AMat I J) (b : V J) (k : Index I J) {r : ℝ} (hr:0<r) :
    coordinateGaussian v c₀ {c|(A,b,c)∈down r k} ≤ densityCap v * ENNReal.ofReal (2*(2*r)) := by
  refine rawTube v hv _ (cdir A k) _ ((show Measurable (fun c:V I=>(A,b,c)) by fun_prop) (down_measurable r k))
    (2*gapCut r A/margin r A) _ (by positivity) (factor_norm A k hr) ?_
  intro c s t hst hs ht
  obtain ⟨x,_,hx,_,hlarge,_,_⟩ := down_witness hs
  obtain ⟨y,y',hy,hy',_,hsmall,hgap⟩ := down_witness ht
  exact down_actual A b c k (div_pos hr (scale_pos A)) hst x y y' hx hy hy' hlarge hsmall hgap

theorem up_section (v : ℝ≥0) (hv : v≠0) (c₀ : V I) (A : AMat I J) (b : V J) (k : Index I J) {r : ℝ} (hr:0<r) :
    coordinateGaussian v c₀ {c|(A,b,c)∈up r k} ≤ densityCap v * ENNReal.ofReal (2*(2*r)) := by
  refine rawTube v hv _ (cdir A k) _ ((show Measurable (fun c:V I=>(A,b,c)) by fun_prop) (up_measurable r k))
    (2*gapCut r A/margin r A) _ (by positivity) (factor_norm A k hr) ?_
  intro c s t hst hs ht
  obtain ⟨x,x',hx,hx',_,hlarge,hgap⟩ := up_witness hs
  obtain ⟨y,_,hy,_,hzero,_,_⟩ := up_witness ht
  exact up_actual A b c k (div_pos hr (scale_pos A)) hst x y x' hx hy hx' hzero hlarge hgap

def independentLaw (μ : Measure (AMat I J)) (v : ℝ≥0) (b₀ : V J) (c₀ : V I) : Measure (Data I J) :=
  μ.prod ((coordinateGaussian v b₀).prod (coordinateGaussian v c₀))

theorem prod_uniform {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν]
    (E : Set (α×β)) (hE : MeasurableSet E) (K : ℝ≥0∞)
    (h : ∀ a,ν (Prod.mk a ⁻¹' E)≤K) : μ.prod ν E≤K := by
  rw [Measure.prod_apply hE]
  exact (lintegral_mono h).trans_eq (by simp)

theorem tiny_mass (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) (k : Index I J) {r : ℝ} (hr : 0<r) :
    independentLaw μ v b₀ c₀ (tiny r k) ≤ densityCap v * ENNReal.ofReal (2*r) := by
  apply prod_uniform μ ((coordinateGaussian v b₀).prod (coordinateGaussian v c₀)) _ (tiny_measurable r k); intro A
  rw [Measure.prod_apply_symm (measurable_prodMk_left (tiny_measurable r k))]
  apply (lintegral_mono (fun c=> tiny_section v hv b₀ A c k hr)).trans_eq
  simp

theorem down_mass (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) (k : Index I J) {r : ℝ} (hr:0<r) :
    independentLaw μ v b₀ c₀ (down r k) ≤ densityCap v * ENNReal.ofReal (2*(2*r)) := by
  apply prod_uniform μ ((coordinateGaussian v b₀).prod (coordinateGaussian v c₀)) _ (down_measurable r k); intro A
  exact prod_uniform (coordinateGaussian v b₀) (coordinateGaussian v c₀) _ (measurable_prodMk_left (down_measurable r k)) _ (fun b=>down_section v hv c₀ A b k hr)

theorem up_mass (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) (k : Index I J) {r : ℝ} (hr:0<r) :
    independentLaw μ v b₀ c₀ (up r k) ≤ densityCap v * ENNReal.ofReal (2*(2*r)) := by
  apply prod_uniform μ ((coordinateGaussian v b₀).prod (coordinateGaussian v c₀)) _ (up_measurable r k); intro A
  exact prod_uniform (coordinateGaussian v b₀) (coordinateGaussian v c₀) _ (measurable_prodMk_left (up_measurable r k)) _ (fun b=>up_section v hv c₀ A b k hr)

#print axioms tiny_mass
#print axioms down_mass
#print axioms up_mass
end
end LPLine
