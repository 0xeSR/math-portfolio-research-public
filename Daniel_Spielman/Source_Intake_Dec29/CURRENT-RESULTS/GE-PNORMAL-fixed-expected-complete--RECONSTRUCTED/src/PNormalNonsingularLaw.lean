import PNormalPathLaw
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
open Finset
open scoped NNReal
noncomputable section
namespace PNormalUpper
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- The active rectangular representation has no right kernel on its active columns. -/
def KernelFree (A:I→J→ℝ)(R:Finset I)(C:Finset J):Prop :=
  ∀ x:J→ℝ,(∀ i∈R,∑ k∈C,A i k*x k=0)→∀ j∈C,x j=0

lemma kernelFree_column (p:ℝ)(A:I→J→ℝ)(R:Finset I)(C:Finset J)(j:J)
    (h:KernelFree A R C)(hj:j∈C):column p A R j≠0 := by
  by_contra hz
  have hzero (i:I) (hi:i∈R):A i j=0:=by
    by_contra hn
    have hw:=power_ne_zero (p:=p) hn
    have hle:power p (A i j)≤column p A R j:=by
      unfold column
      exact single_le_sum (f:=fun r=>power p (A r j)) (fun _ _=>zero_le _) hi
    rw [hz] at hle
    exact hw (le_antisymm hle (zero_le _))
  let x:J→ℝ:=fun k=>if k=j then 1 else 0
  have hker (i:I)(hi:i∈R):∑ k∈C,A i k*x k=0:=by
    simp [x,mul_ite,Finset.sum_ite_eq',hj,hzero i hi]
  have hh:=h x hker j hj
  simp [x] at hh

theorem kernelFree_schur (A:I→J→ℝ)(R:Finset I)(C:Finset J)(i:I)(j:J)
    (h:KernelFree A R C)(hi:i∈R)(hj:j∈C)(hn:A i j≠0):
    KernelFree (schur A i j) (R.erase i) (C.erase j):=by
  intro x hx k hk
  let b:=∑ c∈C.erase j,A i c*x c
  let y:J→ℝ:=fun c=>if c=j then -b/A i j else x c
  have hker (r:I)(hr:r∈R):∑ c∈C,A r c*y c=0:=by
    rw [←sum_erase_add C (fun c=>A r c*y c) hj]
    have hs:(∑ c∈C.erase j,A r c*y c)=∑ c∈C.erase j,A r c*x c:=by
      apply sum_congr rfl
      intro c hc
      simp [y,ne_of_mem_erase hc]
    rw [hs]
    by_cases he:r=i
    · subst r
      have hyj:y j=-b/A i j:=by simp [y]
      rw [hyj]
      change b+A i j*(-b/A i j)=0
      field_simp
      ring
    · have hrow:=hx r (mem_erase.mpr ⟨he,hr⟩)
      unfold schur mult at hrow
      simp_rw [sub_mul, mul_assoc] at hrow
      rw [sum_sub_distrib,←mul_sum] at hrow
      change (∑ c∈C.erase j,A r c*x c)-A r j/A i j*b=0 at hrow
      have hyj:y j=-b/A i j:=by simp [y]
      rw [hyj]
      nlinarith [hrow,show A r j*(-b/A i j)= -(A r j/A i j*b) by ring]
  have hy:=h y hker k (mem_of_mem_erase hk)
  simpa [y,ne_of_mem_erase hk] using hy

theorem pathEval_probability_one (p:ℝ)(hp:0<p)(js:List J)(A:I→J→ℝ)(R:Finset I)(C:Finset J)
    (hjs:js.Nodup)(hC:C=js.toFinset)(hR:R.card=js.length)(hA:KernelFree A R C):
    pathEval p (fun _=>1) js A R C=1:=by
  induction js generalizing A R C with
  | nil=>rfl
  | cons j js ih=>
    obtain ⟨hjnot,hjnd⟩:=List.nodup_cons.mp hjs
    have hj:j∈C:=by simp [hC]
    have hc:C.erase j=js.toFinset:=by
      ext k
      simp only [hC,List.toFinset_cons,mem_erase,mem_insert,List.mem_toFinset]
      by_cases hk:k=j
      · subst k; simp [hjnot]
      · simp [hk]
    unfold pathEval
    have hs: ∑ i∈R,weight p A R j i*
      pathEval p (fun _=>1) js (schur A i j) (R.erase i) (C.erase j)
      =∑ i∈R,weight p A R j i:=by
      apply sum_congr rfl
      intro i hi
      by_cases hn:A i j=0
      · simp [weight,hn,power_zero hp]
      · rw [ih _ _ _ hjnd hc (by have hcard:=card_erase_add_one hi; simp at hR; omega)
          (kernelFree_schur A R C i j hA hi hj hn),mul_one]
    rw [hs,sum_weight _ _ _ _ (kernelFree_column p A R C j hA hj)]

theorem full_kernelFree_of_det_ne_zero {n:ℕ}(A:Fin n→Fin n→ℝ)
    (hA:Matrix.det (A:Matrix (Fin n) (Fin n) ℝ)≠0):
    KernelFree A univ univ:=by
  intro x hx j _
  have hzero:Matrix.mulVec (A:Matrix (Fin n) (Fin n) ℝ) x=0:=by
    funext i
    simpa [Matrix.mulVec,dotProduct] using hx i (mem_univ i)
  have hz:=Matrix.eq_zero_of_mulVec_eq_zero hA hzero
  rw [hz]
  rfl

theorem actual_nonsingular_probability_one {n:ℕ}(p:ℝ)(hp:0<p)(A:Fin n→Fin n→ℝ)
    (hA:Matrix.det (A:Matrix (Fin n) (Fin n) ℝ)≠0):
    pathEval p (fun _=>1) (List.finRange n) A univ univ=1:=by
  apply pathEval_probability_one p hp
  · exact List.nodup_finRange n
  · ext x; simp
  · simp
  · exact full_kernelFree_of_det_ne_zero A hA

#print axioms kernelFree_schur
#print axioms actual_nonsingular_probability_one
end PNormalUpper
