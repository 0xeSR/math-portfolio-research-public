import QRLocalEigen
import QRRebuildMatrixChart
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open scoped Topology BigOperators
open Filter Set
namespace QRRebuild
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma basisFirst_apply (i j:ι):basisFirst i j=(if j=i then 1 else 0):=rfl

lemma op_column (D:Data ι)(j i:ι):(op D (basisFirst j)) i=D (i,j) := by
  simp [op_apply,basisFirst, mul_ite]

lemma ext_basis_op (A B:E ι→ₗ[ℝ] E ι)(h:∀j,A (basisFirst j)=B (basisFirst j)): A=B:=by
  apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
  intro j
  have hb:basisFirst j=EuclideanSpace.basisFun ι ℝ j:=by ext k; simp [basisFirst,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  simpa [hb] using h j

def entries (A:E ι→ₗ[ℝ] E ι):Data ι:=WithLp.toLp 2 (fun p=>(A (basisFirst p.2)) p.1)

lemma op_entries (A:E ι→ₗ[ℝ] E ι):op (entries A)=A :=by
  apply ext_basis_op; intro j; ext i; rw [op_column]; rfl

lemma entries_add (A B:E ι→ₗ[ℝ] E ι):entries (A+B)=entries A+entries B :=by ext p; rfl

lemma op_near_id (D:Data ι)(eps:ℝ)(heps:0≤eps)
    (h:∀i j,|D (i,j)-(if i=j then 1 else 0)|≤eps) (x:E ι) :
    ‖op D x-x‖ ≤ ((Fintype.card ι:ℝ)^2*eps)*‖x‖ :=by
  let n:ℝ:=Fintype.card ι
  have hn:1≤n:=by
    change (1:ℝ)≤(Fintype.card ι:ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α:=ι)))
  have hentry (i:ι):|(op D x-x) i|≤n*eps*‖x‖ :=by
    have he:(op D x-x) i=∑ j,(D (i,j)-(if i=j then 1 else 0))*x j:=by
      simp only [PiLp.sub_apply,op_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
      simp
    rw [he]
    have HA:=Finset.abs_sum_le_sum_abs (fun j=>(D (i,j)-(if i=j then 1 else 0))*x j) Finset.univ
    apply HA.trans _
    have hh (j:ι): |(D (i,j)-(if i=j then 1 else 0))*x j|≤eps*‖x‖:=by
      rw [abs_mul]
      exact mul_le_mul (h i j) (PiLp.norm_apply_le (p:=2) x j) (abs_nonneg _) heps
    have HH :=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hh j)
    simpa [n,Finset.sum_const,nsmul_eq_mul,mul_assoc] using HH
  have H : ‖op D x-x‖^2≤n*(n*eps*‖x‖)^2:=by
    rw [EuclideanSpace.real_norm_sq_eq]
    have HH :=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(show ((op D x-x) j)^2≤(n*eps*‖x‖)^2 by
      rw [←sq_abs]; nlinarith [hentry j,abs_nonneg ((op D x-x) j),show 0≤n*eps*‖x‖ by positivity]))
    simpa [n,Finset.sum_const,nsmul_eq_mul] using HH
  have nn:0≤n*eps*‖x‖:=by positivity
  have H' : n*(n*eps*‖x‖)^2≤(n*(n*eps*‖x‖))^2:=by
    have aa:n≤n^2:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right aa (sq_nonneg (n*eps*‖x‖))]
  change ‖op D x-x‖≤n^2*eps*‖x‖
  have hp:0≤n^2*eps*‖x‖:=by positivity
  have h2:‖op D x-x‖^2≤(n^2*eps*‖x‖)^2:=by calc
    _ ≤ _ := H.trans H'
    _ = _ :=by ring
  nlinarith [h2,norm_nonneg (op D x-x)]

lemma nearId_equiv (D:Data ι) (h:∀x:E ι, ‖op D x-x‖≤(1/16:ℝ)*‖x‖):
  ∃W:E ι≃ₗ[ℝ] E ι, W.toLinearMap=op D ∧
    (∀x,‖W x‖≤2*‖x‖) ∧ (∀x,‖W.symm x‖≤2*‖x‖) ∧
    ∀x,‖W.symm x-x‖≤(1/15:ℝ)*‖x‖ :=by
  have lower (x:E ι): (15/16:ℝ)*‖x‖≤‖op D x‖:=by
    have H:=norm_sub_le (op D x) (op D x-x)
    have eq:op D x-(op D x-x)=x:=by abel
    rw [eq] at H; linarith [h x]
  have inj:Function.Injective (op D):=by
    intro x y H
    have hh:op D (x-y)=0:=by rw [map_sub,H,sub_self]
    have a:=lower (x-y); rw [hh,norm_zero] at a
    have b:‖x-y‖=0:=by linarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp b)
  let W:=LinearEquiv.ofInjectiveEndo (op D) inj
  refine ⟨W,rfl,?_,?_,?_⟩
  · intro x; have H:=norm_add_le (op D x-x) x
    rw [sub_add_cancel] at H
    change ‖op D x‖≤_; linarith [h x,norm_nonneg x]
  · intro x
    have H:=lower (W.symm x)
    change (15/16:ℝ)*‖W.symm x‖≤‖W (W.symm x)‖ at H
    rw [W.apply_symm_apply] at H; linarith [norm_nonneg x]
  · intro x
    have H:=lower (W.symm x)
    change (15/16:ℝ)*‖W.symm x‖≤‖W (W.symm x)‖ at H
    rw [W.apply_symm_apply] at H
    have H':=h (W.symm x)
    change ‖W (W.symm x)-W.symm x‖≤_ at H'
    rw [W.apply_symm_apply,norm_sub_rev] at H'; linarith

/-- All continuous real simple eigenvalue branches and a uniformly conditioned
eigenbasis on a full coordinate neighborhood of a real simple diagonal matrix. -/
theorem diagonal_chart (l:QRSimple.Vec ι)(hl:Function.Injective l)(delta:ℝ)(hd:0<delta):
    ∃U:Set (QRSimple.Mat ι),IsOpen U ∧ QRSimple.diagonal l ∈ U ∧
      ∃lam:QRSimple.Mat ι→ι→ℝ, ContinuousOn lam U ∧ lam (QRSimple.diagonal l)=l ∧
      ∀ A∈U, ∃ W:E ι≃ₗ[ℝ] E ι,
        (∀x i,(W.symm (op (WithLp.toLp 2 A) x)) i=lam A i*(W.symm x) i) ∧
        (∀x,‖W x‖≤2*‖x‖) ∧ (∀x,‖W.symm x‖≤2*‖x‖) ∧
        (∀x,‖W.symm x-x‖≤(1/15:ℝ)*‖x‖) ∧
        ∀i,|lam A i-l i|≤delta :=by
  classical
  choose U hU hmem f hf hfbase heig using fun i=>QRSimple.local_eigen_solution l hl i
  let Z:=⋂i,U i
  have hZ:IsOpen Z:=isOpen_iInter_of_finite hU
  have hz:QRSimple.diagonal l∈Z:=Set.mem_iInter.mpr hmem
  have hfZ (i:ι):ContinuousOn (f i) Z:= (hf i).mono (Set.iInter_subset _ i)
  let eps:=min delta (1/(16*(Fintype.card ι:ℝ)^2))
  have heps:0<eps:=lt_min hd (by positivity)
  have hnormZ (i j:ι):ContinuousOn (fun A=>|f i A j|) Z :=
    ((continuous_apply j).comp_continuousOn (hfZ i)).abs
  let U':Set (QRSimple.Mat ι):=⋂ i,⋂ j,{A∈Z | |f i A j|<eps}
  have open' : IsOpen U':=by
    apply isOpen_iInter_of_finite; intro i
    apply isOpen_iInter_of_finite; intro j
    exact (hnormZ i j).isOpen_inter_preimage hZ isOpen_Iio
  have mem':QRSimple.diagonal l∈U':=by
    simp [U',hz,hfbase,heps]
  have sub:U'⊆Z:=by intro A hA; exact ((Set.mem_iInter.mp (Set.mem_iInter.mp hA (Classical.choice ‹Nonempty ι›)) (Classical.choice ‹Nonempty ι›))).1
  let lam:=fun A i=>l i+f i A i
  have hlam:ContinuousOn lam U':=by
    apply continuousOn_pi.mpr; intro i; exact continuousOn_const.add (((continuous_apply i).comp_continuousOn (hfZ i)).mono sub)
  refine ⟨U',open',mem',lam,hlam,?_,?_⟩
  · funext i; simp [lam,hfbase]
  · intro A hA
    let M:Data ι:=WithLp.toLp 2 (fun p=>QRSimple.evec p.2 (f p.2 A) p.1)
    have hM (i j:ι):|M (i,j)-(if i=j then 1 else 0)|≤eps:=by
      have HH:= (Set.mem_iInter.mp (Set.mem_iInter.mp hA j) i).2
      by_cases h:i=j <;> simp [M,QRSimple.evec,h,heps.le,HH.le]
    have hOp (x:E ι): ‖op M x-x‖≤(1/16:ℝ)*‖x‖:=by
      have H:=op_near_id M eps heps.le hM x
      have hh: (Fintype.card ι:ℝ)^2*eps≤1/16:=by
        have s:0<(Fintype.card ι:ℝ)^2:=by positivity
        have hm:eps≤1/(16*(Fintype.card ι:ℝ)^2):=min_le_right _ _
        have :=mul_le_mul_of_nonneg_left hm s.le
        field_simp at this
        nlinarith
      exact H.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    obtain ⟨W,hW,normW,normWi,nearW⟩:=nearId_equiv M hOp
    refine ⟨W,?_,normW,normWi,nearW,?_⟩
    · intro x i
      let D:Data ι:=WithLp.toLp 2 (QRSimple.diagonal (lam A))
      have hh: (op (WithLp.toLp 2 A)).comp W.toLinearMap =
            W.toLinearMap.comp (op D) :=by
        apply ext_basis_op; intro j; ext k
        have he:=heig j A (Set.mem_iInter.mp (sub hA) j) k
        simp only [LinearMap.comp_apply,hW,op_column]
        have col:op M (op D (basisFirst j)) k=lam A j*M (k,j):=by
          have e:op D (basisFirst j)=lam A j • basisFirst j:=by
            ext a; rw [op_column]; simp [D,QRSimple.diagonal,basisFirst]; split_ifs <;> simp_all
          rw [e,map_smul,PiLp.smul_apply,smul_eq_mul,op_column]
        rw [col]
        rw [op_apply]
        simp_rw [op_column]
        change (∑ a,A (k,a)*QRSimple.evec j (f j A) a)=_
        exact he
      have H:=congrArg (fun g:E ι→ₗ[ℝ] E ι=>g (W.symm x)) hh
      change op (WithLp.toLp 2 A) (W (W.symm x)) = W (op D (W.symm x)) at H
      rw [W.apply_symm_apply] at H
      rw [H,W.symm_apply_apply]
      simp [D,QRSimple.diagonal,op_apply,ite_mul]
    · intro i
      have HH:= (Set.mem_iInter.mp (Set.mem_iInter.mp hA i) i).2
      simp only [lam]; rw [add_sub_cancel_left]; exact HH.le.trans (min_le_left _ _)

#print axioms nearId_equiv
#print axioms diagonal_chart
end
end QRRebuild
