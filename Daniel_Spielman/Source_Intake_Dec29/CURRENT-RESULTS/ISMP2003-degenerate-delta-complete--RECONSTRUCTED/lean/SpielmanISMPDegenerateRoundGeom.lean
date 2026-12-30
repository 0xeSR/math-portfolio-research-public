import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
namespace ISMPDegenerateRound
open Set Finset Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
abbrev Y (I : Type*) := I → ℝ

/-- Restriction, embedded into the full slack space by zero extension. -/
def mask (T : Finset I) : Y I →ₗ[ℝ] Y I where
  toFun v i := if i∈T then v i else 0
  map_add' x y := by ext i; by_cases h:i∈T <;> simp [h]
  map_smul' c x := by ext i; by_cases h:i∈T <;> simp [h]

def maskedMap (A : E →L[ℝ] Y I) (T : Finset I) : E →ₗ[ℝ] Y I :=
  (mask T).comp A.toLinearMap

def slack (A : E →L[ℝ] Y I) (b : Y I) (x : E) : Y I := b-A x

def equations (A : E →L[ℝ] Y I) (b : Y I) (T : Finset I) : AffineSubspace ℝ E where
  carrier := {x | maskedMap A T x = mask T b}
  smul_vsub_vadd_mem := by
    intro c p q r hp hq hr
    change maskedMap A T p = mask T b at hp
    change maskedMap A T q = mask T b at hq
    change maskedMap A T r = mask T b at hr
    change maskedMap A T (c • (p-q)+r) = mask T b
    simp [map_add,map_sub,hp,hq,hr]

lemma mem_equations_iff (A : E →L[ℝ] Y I) (b : Y I) (T : Finset I) (x : E) :
    x∈equations A b T ↔ ∀ i∈T, slack A b x i=0 := by
  change maskedMap A T x = mask T b ↔ _
  constructor
  · intro h i hi
    have e:=congrFun h i
    change (if i∈T then A x i else 0) = (if i∈T then b i else 0) at e
    simp [hi] at e
    exact sub_eq_zero.mpr e.symm
  · intro h
    ext i
    by_cases hi:i∈T
    · have e:=h i hi
      change b i - A x i = 0 at e
      change (if i∈T then A x i else 0) = (if i∈T then b i else 0)
      simp [hi, (sub_eq_zero.mp e).symm]
    · simp [maskedMap,mask,hi]

lemma mask_slack_norm_le (A : E →L[ℝ] Y I) (b : Y I) (x : E)
    (T : Finset I) (t:ℝ) (ht:0≤t)
    (h0:∀i,0≤slack A b x i)(hT:∀i∈T,slack A b x i≤t) :
    ‖mask T (slack A b x)‖≤t := by
  apply (pi_norm_le_iff_of_nonneg ht).2
  intro i
  by_cases hi:i∈T
  · simpa [mask,hi,Real.norm_eq_abs,abs_of_nonneg (h0 i)] using hT i hi
  · simp [mask,hi,ht]

/-- Closed range and bounded linear right inverse, giving a consistent
active equality system and a nearby point whenever residual is sufficiently small. -/
theorem single_equation_correction (A : E →L[ℝ] Y I) (b : Y I) (T : Finset I) :
    ∃ η C:ℝ, 0<η ∧ 0<C ∧ ∀x:E, ‖mask T (slack A b x)‖<η →
      ∃z∈equations A b T, ‖z-x‖≤C*‖mask T (slack A b x)‖ := by
  let L := maskedMap A T
  let d := mask T b
  have hd (x:E) : mask T (slack A b x) = d-L x := by
    simp [slack,L,d,maskedMap,map_sub]
  by_cases hc : d∈LinearMap.range L
  · obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    let G := g.toContinuousLinearMap
    obtain ⟨C,hC,hbound⟩ := G.bound
    refine ⟨1,C,by norm_num,hC,?_⟩
    intro x hx
    let w : LinearMap.range L := ⟨d-L x,(LinearMap.range L).sub_mem hc (LinearMap.mem_range_self L x)⟩
    have hw : L (G w) = d-L x := by
      have hh := LinearMap.congr_fun hg w
      exact congrArg Subtype.val hh
    refine ⟨x+G w,?_,?_⟩
    · change L (x+G w)=d
      rw [map_add,hw]
      abel
    · rw [hd]
      have he := hbound w
      have eqw : ‖w‖=‖d-L x‖:=rfl
      rw [eqw] at he
      have hs : x+G w-x=G w:=by abel
      rw [hs]
      exact he
  · have hclosed : IsClosed ((LinearMap.range L : Submodule ℝ (Y I)) : Set (Y I)) :=
      (LinearMap.range L).closed_of_finiteDimensional
    have hopen : IsOpen (((LinearMap.range L : Submodule ℝ (Y I)) : Set (Y I))ᶜ) := hclosed.isOpen_compl
    obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hopen d hc
    refine ⟨η,1,hη,by norm_num,?_⟩
    intro x hx
    rw [hd] at hx
    have hh : L x ∈ Metric.ball d η := by
      rw [Metric.mem_ball,dist_comm,dist_eq_norm]
      exact hx
    exact False.elim ((hball hh) (LinearMap.mem_range_self L x))

/-- Any nearest Euclidean projection onto the chosen affine equations is
at least as close as the correction witness. This is the actual candidate
computed by solving its normal equations. -/
theorem projection_correction (A : E →L[ℝ] Y I) (b : Y I) (T : Finset I) :
    ∃ η C:ℝ, 0<η ∧ 0<C ∧ ∀x:E, ‖mask T (slack A b x)‖<η →
      ∃z∈equations A b T, (∀w∈equations A b T, ‖z-x‖≤‖w-x‖) ∧
        ‖z-x‖≤C*‖mask T (slack A b x)‖ := by
  obtain ⟨η,C,hη,hC,h⟩:=single_equation_correction A b T
  refine ⟨η,C,hη,hC,?_⟩
  intro x hx
  obtain ⟨w,hw,hwn⟩:=h x hx
  letI : Nonempty (equations A b T) := ⟨⟨w,hw⟩⟩
  let z : E := EuclideanGeometry.orthogonalProjection (equations A b T) x
  have hz : z∈equations A b T:=EuclideanGeometry.orthogonalProjection_mem x
  have hmin (w':E)(hw':w'∈equations A b T): ‖z-x‖≤‖w'-x‖ := by
    have hh : dist x z ≤ dist x w' := by
      change dist x (EuclideanGeometry.orthogonalProjection (equations A b T) x : E) ≤ _
      rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
      exact Metric.infDist_le_dist_of_mem hw'
    simpa [dist_comm,dist_eq_norm,norm_sub_rev] using hh
  exact ⟨z,hz,hmin,(hmin w hw).trans hwn⟩

#print axioms mem_equations_iff
#print axioms single_equation_correction
#print axioms projection_correction
end
end ISMPDegenerateRound
