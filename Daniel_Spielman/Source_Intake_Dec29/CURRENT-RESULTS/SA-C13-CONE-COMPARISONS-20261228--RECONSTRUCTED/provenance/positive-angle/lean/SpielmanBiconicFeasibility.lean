import SpielmanBiconicSliceGeometry
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Topology
open MeasureTheory Set Finset
open scoped RealInnerProductSpace
namespace BiconicSmoothed
variable {m n : ℕ}

noncomputable def applyMat (A : Mat m n) : V m→ₗ[ℝ] V n where
  toFun x := WithLp.toLp 2 (fun i=>∑ j : Fin m,A (i,j)*x j)
  map_add' x y := by
    ext i
    change (∑ j : Fin m,A (i,j)*(x j+y j))=(∑ j : Fin m,A (i,j)*x j)+(∑ j : Fin m,A (i,j)*y j)
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    change (∑ j : Fin m,A (i,j)*(c*x j))=c*(∑ j : Fin m,A (i,j)*x j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring

lemma applyMat_cont (x : V m) : Continuous (fun A : Mat m n=>applyMat A x) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  apply continuous_finset_sum
  intro j _
  exact (PiLp.continuous_apply 2 _ (i,j)).mul continuous_const

lemma payoff_eq_inner (A : Mat m n) (x : V m) (y : V n) :
    payoff A x y=⟪applyMat A x,y⟫ := by
  simp only [payoff,PiLp.inner_apply]
  change (∑ p : Fin n×Fin m,y p.1*x p.2*A p)=∑ i : Fin n,y i*(∑ j : Fin m,A (i,j)*x j)
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _; ring

lemma payoff_cont (y : V n) : Continuous (fun p : Mat m n×V m=>payoff p.1 p.2 y) := by
  have hc : Continuous (fun x : V m=>coeff x y) := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun p=>(continuous_const.mul (PiLp.continuous_apply 2 _ p.2))
  exact continuous_fst.inner (hc.comp continuous_snd)

def feasible (C : Set (V m)) (D : Set (V n)) : Set (Mat m n) :=
  {A | ∃ x,primal C D A x}

lemma feasible_closed (C : Set (V m)) (D : Set (V n)) (hC : IsClosed C) : IsClosed (feasible C D) := by
  let W := {x : V m // ‖x‖=1}
  have hc : IsCompact {x : V m | ‖x‖=1} := by
    simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:V m) 1
  letI : CompactSpace W := isCompact_iff_compactSpace.mp hc
  let T : Set (Mat m n×W) := {p | p.2.val∈C ∧ ∀ y∈D,payoff p.1 p.2.val y≤0}
  have hT : IsClosed T := by
    have h1 : IsClosed {p : Mat m n×W | p.2.val∈C} := hC.preimage (continuous_subtype_val.comp continuous_snd)
    have h2 (y : V n) : IsClosed {p : Mat m n×W | payoff p.1 p.2.val y≤0} :=
      isClosed_le ((payoff_cont y).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
    have he : T={p : Mat m n×W | p.2.val∈C}∩⋂ y : D,{p | payoff p.1 p.2.val y.val≤0} := by
      ext p; simp only [T,mem_setOf_eq,mem_inter_iff,mem_iInter,Subtype.forall]
    rw [he]
    exact h1.inter (isClosed_iInter fun y=>h2 y.val)
  have he : feasible C D=Prod.fst '' T := by
    ext A
    constructor
    · rintro ⟨x,hx,hxn,hxy⟩
      exact ⟨(A,⟨x,hxn⟩),⟨hx,hxy⟩,rfl⟩
    · rintro ⟨⟨A,x⟩,hT,rfl⟩
      exact ⟨x.val,hT.1,x.prop,hT.2⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hT

lemma interior_of_strict (C : ProperCone ℝ (V m)) (D : ProperCone ℝ (V n))
    (A : Mat m n) (x : V m) (hx : x∈C) (hxnorm : ‖x‖=1)
    (h : -applyMat A x∈interior (ProperCone.innerDual (D:Set (V n)) : Set (V n))) :
    A∈interior (feasible (C:Set (V m)) (D:Set (V n))) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (IsOpen.mem_nhds (isOpen_interior.preimage (applyMat_cont x).neg) h)
  intro B hB
  refine ⟨x,hx,hxnorm,fun y hy=>?_⟩
  have hb := (ProperCone.mem_innerDual.mp (interior_subset hB)) hy
  rw [payoff_eq_inner]
  change 0≤⟪y,-applyMat B x⟫ at hb
  rw [inner_neg_right] at hb
  linarith only [hb,real_inner_comm (applyMat B x) y]

#print axioms feasible_closed
#print axioms interior_of_strict
end BiconicSmoothed
