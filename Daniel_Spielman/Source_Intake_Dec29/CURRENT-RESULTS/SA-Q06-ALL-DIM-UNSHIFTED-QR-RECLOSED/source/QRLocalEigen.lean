import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic
open scoped Topology BigOperators
open Filter
namespace QRSimple
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι:Type*) := ι×ι→ℝ
abbrev Vec (ι:Type*) := ι→ℝ

def diagonal (lam:Vec ι):Mat ι:=fun p=>if p.1=p.2 then lam p.1 else 0
def evec (i:ι)(x:Vec ι):Vec ι:=fun j=>if j=i then 1 else x j
def gap (l:Vec ι)(i j:ι):ℝ := if j=i then -1 else l j-l i
lemma gap_ne (l:Vec ι)(h:Function.Injective l)(i j:ι):gap l i j≠0:=by
  unfold gap; split_ifs with h' <;> simp_all [sub_eq_zero, h.eq_iff]

def chartFun (l:Vec ι)(i:ι)(p:Mat ι×Vec ι):Mat ι×Vec ι:=
  (p.1,fun j=>(∑ k,p.1 (j,k)*evec i p.2 k)-(l i+p.2 i)*evec i p.2 j)

def chartDeriv (l:Vec ι)(i:ι)(h:Function.Injective l): (Mat ι×Vec ι) ≃L[ℝ] (Mat ι×Vec ι) where
  toLinearEquiv :=
    { toFun:=fun p=>(p.1,fun j=>p.1 (j,i)+gap l i j*p.2 j)
      invFun:=fun p=>(p.1,fun j=>(p.2 j-p.1 (j,i))/gap l i j)
      left_inv:=by intro p; ext j <;> simp [gap_ne l h,sub_eq_add_neg] <;> field_simp [gap_ne l h] <;> ring
      right_inv:=by intro p; ext j <;> simp [gap_ne l h,sub_eq_add_neg] <;> field_simp [gap_ne l h] <;> ring
      map_add':=by intro p q; ext j <;> simp <;> ring
      map_smul':=by intro c p; ext j <;> simp <;> ring}
  continuous_toFun:=by
    apply Continuous.prodMk continuous_fst
    apply continuous_pi; intro j; exact ((continuous_apply (j,i)).comp continuous_fst).add (continuous_const.mul ((continuous_apply j).comp continuous_snd))
  continuous_invFun:=by
    apply Continuous.prodMk continuous_fst
    apply continuous_pi; intro j
    exact (((continuous_apply j).comp continuous_snd).sub ((continuous_apply (j,i)).comp continuous_fst)).div_const _

lemma chart_base (l:Vec ι)(i:ι): chartFun l i (diagonal l,0)=(diagonal l,0) := by
  ext j
  · rfl
  · simp [chartFun,diagonal,evec,ite_mul,mul_ite,eq_comm]
    split_ifs <;> simp_all

abbrev X (ι:Type*) := Mat ι×Vec ι

def projA (p:ι×ι):X ι→L[ℝ] ℝ := (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℝ _ _)
def projX (j:ι):X ι→L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
def evD (i j:ι):X ι→L[ℝ] ℝ := if j=i then 0 else projX j

lemma evec_deriv (i j:ι)(p:X ι):HasStrictFDerivAt (fun q:X ι=>evec i q.2 j) (evD i j) p := by
  by_cases h:j=i
  · simp [h,evec,evD]; exact hasStrictFDerivAt_const _ _
  · simp [h,evec,evD]; exact (projX j).hasStrictFDerivAt

lemma eig_strict_derivative (l:Vec ι)(i:ι)(h:Function.Injective l):
    HasStrictFDerivAt (chartFun l i) (chartDeriv l i h : X ι→L[ℝ] X ι) (diagonal l,0) := by
  let p:X ι:=(diagonal l,0)
  have first: HasStrictFDerivAt (fun q:X ι=>q.1) (ContinuousLinearMap.fst ℝ _ _) p :=
    (ContinuousLinearMap.fst ℝ (Mat ι) (Vec ι)).hasStrictFDerivAt
  have second (j:ι) :
      HasStrictFDerivAt (fun q:X ι=>(∑ k,q.1 (j,k)*evec i q.2 k)-(l i+q.2 i)*evec i q.2 j)
        ((projA (j,i)) + gap l i j • projX j) p := by
    have hsum := HasStrictFDerivAt.fun_sum (u:=Finset.univ) (fun k _ =>
      ((projA (j,k)).hasStrictFDerivAt (x:=p)).mul (evec_deriv i k p))
    have hmul := (((projX i).hasStrictFDerivAt (x:=p)).const_add (l i)).mul (evec_deriv i j p)
    have H:=hsum.sub hmul
    convert H using 1
    apply ContinuousLinearMap.ext
    intro q
    simp [p,projA,projX,diagonal,evec,evD,ite_mul,mul_ite,Finset.sum_add_distrib,eq_comm,gap]
    split_ifs <;> simp_all <;> try ring
    rw [Finset.sum_eq_single j]
    · simp_all; ring
    · intro b _ hb; by_cases hib:i=b <;> simp_all [Ne.symm hb]
    · simp
  have H:= first.prodMk (hasStrictFDerivAt_pi.mpr second)
  exact H

theorem local_eigen_solution (l:Vec ι)(h:Function.Injective l)(i:ι):
    ∃ U:Set (Mat ι),IsOpen U ∧ diagonal l∈U ∧ ∃ f:Mat ι→Vec ι, ContinuousOn f U ∧ f (diagonal l)=0 ∧
      ∀ A∈U,∀ j, (∑ k,A (j,k)*evec i (f A) k)=(l i+f A i)*evec i (f A) j := by
  let D:=chartDeriv l i h
  let p:X ι:=(diagonal l,0)
  let H:=eig_strict_derivative l i h
  let O:=H.toOpenPartialHomeomorph (chartFun l i)
  let g:Mat ι→X ι:=fun A=>(A,0)
  let U:=g ⁻¹' O.target
  have hg:Continuous g:=continuous_id.prodMk continuous_const
  have hp:chartFun l i p=p:=chart_base l i
  have hpO:p∈O.target:=by
    have a:=H.mem_toOpenPartialHomeomorph_source
    have b:=O.map_source a
    simpa [O,p,hp] using b
  refine ⟨U,O.open_target.preimage hg,hpO,fun A=>(O.symm (g A)).2,?_,?_,?_⟩
  · exact continuous_snd.comp_continuousOn (O.continuousOn_invFun.comp hg.continuousOn (fun _ h=>h))
  · change (O.symm p).2=0
    have hpo:O.symm (chartFun l i p)=p:=H.localInverse_apply_image
    rw [hp] at hpo
    exact congrArg Prod.snd hpo
  · intro A ha j
    have hright: chartFun l i (O.symm (g A))=g A:=O.right_inv ha
    have h1:=congrArg Prod.fst hright
    have h2:=congrArg (fun x:X ι=>x.2 j) hright
    change (O.symm (g A)).1=A at h1
    change (∑ k,(O.symm (g A)).1 (j,k)*evec i (O.symm (g A)).2 k)-
      (l i+(O.symm (g A)).2 i)*evec i (O.symm (g A)).2 j=0 at h2
    rw [h1] at h2
    linarith

#print axioms local_eigen_solution
end
end QRSimple
