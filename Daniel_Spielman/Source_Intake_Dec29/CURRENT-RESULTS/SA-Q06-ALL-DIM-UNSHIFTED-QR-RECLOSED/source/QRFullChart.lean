import QRLocalChart
import QRCanonicalMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace
namespace QRRebuild
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma inner_basisFirst (i:ι)(x:E ι):⟪basisFirst i,x⟫=x i:=by
  have hb:basisFirst i=EuclideanSpace.basisFun ι ℝ i := by
    ext j; simp [basisFirst,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  rw [hb]; exact EuclideanSpace.basisFun_inner (ι := ι) (𝕜 := ℝ) x i

lemma mixing_isometry (i j:ι)(hij:i≠j):∃S:E ι≃ₗᵢ[ℝ] E ι,
    (3/5:ℝ)≤|(S.symm (basisFirst i)) i| ∧ (3/5:ℝ)≤|(S.symm (basisFirst i)) j| :=by
  let v:E ι:=(Real.sqrt 2)⁻¹ • (basisFirst i+basisFirst j)
  have hv:‖v‖=1:=by
    have eq:‖basisFirst i+basisFirst j‖^2=2:=by
      rw [norm_add_sq_real,basisFirst_norm,basisFirst_norm,inner_basisFirst,basisFirst_apply]
      simp [hij];norm_num
    have hn:‖basisFirst i+basisFirst j‖=Real.sqrt 2:=by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2,norm_nonneg (basisFirst i+basisFirst j)]
    dsimp only [v]; rw [norm_smul,hn,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))),inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  let S: E ι≃ₗᵢ[ℝ] E ι:=(Submodule.span ℝ {basisFirst i-v})ᗮ.reflection
  have hs:S (basisFirst i)=v:=Submodule.reflection_sub (by rw [basisFirst_norm,hv])
  have c : (3/5:ℝ)≤(Real.sqrt 2)⁻¹:=by
    have h:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
    rw [le_inv_comm₀ (by norm_num : (0:ℝ)<3/5) h]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  refine ⟨S.symm,?_,?_⟩
  · simp only [LinearIsometryEquiv.symm_symm,hs]; change _≤|v i|
    simpa [v,PiLp.smul_apply,PiLp.add_apply,basisFirst_apply,hij,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using c
  · simp only [LinearIsometryEquiv.symm_symm,hs]; change _≤|v j|
    simpa [v,PiLp.smul_apply,PiLp.add_apply,basisFirst_apply,hij.symm,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using c

def conjugate (S:E ι≃ₗᵢ[ℝ] E ι)(A:E ι→ₗ[ℝ] E ι):E ι→ₗ[ℝ] E ι :=
  S.symm.toLinearEquiv.toLinearMap.comp (A.comp S.toLinearEquiv.toLinearMap)

def chartCoordinates (S:E ι≃ₗᵢ[ℝ] E ι)(astar:Data ι)(z:Data ι):QRSimple.Mat ι :=
  (entries (conjugate S (op (astar+z)))).ofLp

lemma chartCoordinates_cont (S:E ι≃ₗᵢ[ℝ] E ι)(astar:Data ι):Continuous (chartCoordinates S astar) :=by
  apply continuous_pi; intro p
  change Continuous (fun z:Data ι=>(S.symm (op (astar+z) (S (basisFirst p.2)))) p.1)
  have h:Continuous (fun z:Data ι=>op (astar+z) (S (basisFirst p.2))) :=
    continuous_op_eval.comp ((continuous_const.add continuous_id).prodMk continuous_const)
  exact ((continuous_apply p.1).comp (PiLp.continuous_ofLp 2 _)).comp (S.symm.continuous.comp h)

theorem complete_chart (i j:ι)(hij:i≠j)(l:QRSimple.Vec ι)(hl:Function.Injective l)
    (hi:l i=1)(hj:l j= -1)(ho:∀k,k≠i→k≠j→(1/3:ℝ)≤l k∧l k≤7/16):
    ∃ astar:Data ι,∃ R0:ℝ,0<R0 ∧ ∃ f:Data ι→ℝ,Measurable f ∧ (∀ z,‖z‖≤R0→|f z|≤1) ∧
      ∀ z:Data ι,‖z‖≤R0→∃ (V:E ι≃ₗ[ℝ] E ι) (lam:ι→ℝ),
        (∀ x k,(V.symm (op (astar+z) x)) k=lam k*(V.symm x) k) ∧
        (∀ x,‖V x‖≤2*‖x‖) ∧ (∀ x,‖V.symm x‖≤2*‖x‖) ∧
        (1/2:ℝ)≤|(V.symm (basisFirst i)) i| ∧ (1/2:ℝ)≤|(V.symm (basisFirst i)) j| ∧
        |lam i-1|≤1/16 ∧ |lam j+1|≤1/16 ∧
        (∀ k,k≠i→k≠j→(1/4:ℝ)≤lam k ∧ lam k≤1/2) ∧
        diagScale ι*f z= -(lam i+lam j)/2 :=by
  classical
  obtain ⟨S,hSi,hSj⟩:=mixing_isometry i j hij
  let D:Data ι:=WithLp.toLp 2 (QRSimple.diagonal l)
  let astar:=entries (conjugate S.symm (op D))
  let G:=chartCoordinates S astar
  have g0:G 0=QRSimple.diagonal l:=by
    ext p
    change (S.symm (op (astar+0) (S (basisFirst p.2)))) p.1=_
    rw [add_zero]; unfold astar; rw [op_entries]
    simp only [conjugate,LinearMap.comp_apply,LinearIsometryEquiv.coe_toLinearEquiv,LinearEquiv.coe_coe,LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
    rw [op_column]
  have hG:=chartCoordinates_cont S astar
  let d:=diagScale ι
  have hd:0<d:=diagScale_pos
  obtain ⟨U,hU,hU0,lam,hlam,hl0,hchart⟩:=diagonal_chart l hl (1/16) (by norm_num)
  let H:=G ⁻¹' U
  have hH:IsOpen H:=hU.preimage hG
  have hH0:(0:Data ι)∈H:=by simpa [H,g0] using hU0
  let val:=fun z:Data ι=> -(lam (G z) i+lam (G z) j)/(2*d)
  have hc:ContinuousOn val H:= by
    have hh:=hlam.comp hG.continuousOn (fun _ h=>h)
    exact (((continuous_apply i).comp_continuousOn hh).add ((continuous_apply j).comp_continuousOn hh)).neg.div_const _
  have v0:val 0=0:=by simp [val,g0,hl0,hi,hj]
  let B:=H∩val ⁻¹' Ioo (-1:ℝ) 1
  have hB:IsOpen B:=hc.isOpen_inter_preimage hH isOpen_Ioo
  have b0:(0:Data ι)∈B:=⟨hH0,by simp [val,v0,g0,hl0,hi,hj]⟩
  obtain ⟨R,hr,hR⟩:=Metric.isOpen_iff.mp hB 0 b0
  let R0:=R/2
  have hr0:0<R0:=by positivity
  let K:=Metric.closedBall (0:Data ι) R0
  have ksub:K⊆B:=by
    intro z hz
    apply hR
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [R0] at hz; linarith
  let f:=K.piecewise val (fun _=>0)
  have hf:Measurable f:=ContinuousOn.measurable_piecewise (hc.mono (fun z hz=>(ksub hz).1)) continuous_const.continuousOn Metric.isClosed_closedBall.measurableSet
  refine ⟨astar,R0,hr0,f,hf,?_,?_⟩
  · intro z hz
    have zk:z∈K:=by simpa [K]
    change |K.piecewise val (fun _=>0) z|≤1
    rw [Set.piecewise_eq_of_mem _ _ _ zk]
    have h:= (ksub zk).2
    exact abs_le.mpr ⟨h.1.le,h.2.le⟩
  · intro z hz
    have zk:z∈K:=by simpa [K]
    obtain ⟨W,hspec,hW,hWi,hclose,near⟩:=hchart (G z) (ksub zk).1
    let V:=W.trans S.toLinearEquiv
    have chart_eq:op (WithLp.toLp 2 (G z))=conjugate S (op (astar+z)):=op_entries _
    have Vdiag (x:E ι)(k:ι): (V.symm (op (astar+z) x)) k =lam (G z) k*(V.symm x k):=by
      have hh:=hspec (S.symm x) k
      rw [chart_eq] at hh
      simpa [V,conjugate] using hh
    have Hclose:‖V.symm (basisFirst i)-S.symm (basisFirst i)‖≤1/15:=by
      have hh:=hclose (S.symm (basisFirst i))
      simpa [V,basisFirst_norm] using hh
    have overlap (k:ι)(hk:(3/5:ℝ)≤|(S.symm (basisFirst i)) k|):(1/2:ℝ)≤|(V.symm (basisFirst i)) k|:=by
      have hp:= (PiLp.norm_apply_le (p:=2) (V.symm (basisFirst i)-S.symm (basisFirst i)) k).trans Hclose
      have ht:=abs_add_le (V.symm (basisFirst i) k) (S.symm (basisFirst i) k-V.symm (basisFirst i) k)
      rw [show V.symm (basisFirst i) k+(S.symm (basisFirst i) k-V.symm (basisFirst i) k)=S.symm (basisFirst i) k by ring] at ht
      rw [PiLp.sub_apply,Real.norm_eq_abs,abs_sub_comm] at hp
      linarith
    refine ⟨V,lam (G z),Vdiag,?_,?_,overlap i hSi,overlap j hSj,?_,?_,?_,?_⟩
    · intro x; simpa [V] using hW x
    · intro x; simpa [V] using hWi (S.symm x)
    · simpa [hi] using near i
    · simpa [hj,sub_neg_eq_add] using near j
    · intro k h1 h2; have h:=abs_le.mp (near k); obtain ⟨a,b⟩:=ho k h1 h2; constructor <;> linarith
    · change d*K.piecewise val (fun _=>0) z=_
      rw [Set.piecewise_eq_of_mem _ _ _ zk]
      unfold val; field_simp [hd.ne'] <;> ring

def refLambda (n:ℕ)(i:Fin (n+2)):ℝ :=
  if i=0 then 1 else if i=1 then -1 else 1/3+(i.val:ℝ)/(16*(n+2:ℝ))

lemma ref_other (n:ℕ)(i:Fin (n+2))(h0:i≠0)(h1:i≠1):
    (1/3:ℝ)≤refLambda n i ∧ refLambda n i≤7/16 :=by
  simp only [refLambda,h0,h1,if_false]
  have hN:0<(n+2:ℝ):=by positivity
  have hi:0≤(i.val:ℝ):=Nat.cast_nonneg _
  have hit:(i.val:ℝ)<n+2:=by exact_mod_cast i.isLt
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h :=(div_le_div_of_nonneg_right hit.le (show 0≤16*(n+2:ℝ) by positivity))
    have H:(n+2:ℝ)/(16*(n+2:ℝ))=1/16:=by field_simp
    rw [H] at h; linarith

lemma ref_inj (n:ℕ):Function.Injective (refLambda n):=by
  intro i j h
  by_cases hi:i=0
  · subst i; by_cases hj:j=0
    · exact hj.symm
    · by_cases hj':j=1
      · norm_num [refLambda,hj,hj'] at h
      · have hh:=ref_other n j hj hj'; simp [refLambda,hj,hj'] at h hh; linarith
  · by_cases hi':i=1
    · subst i; by_cases hj:j=0
      · norm_num [refLambda,hj] at h
      · by_cases hj':j=1
        · exact hj'.symm
        · have hh:=ref_other n j hj hj'; simp [refLambda,hj,hj'] at h hh; linarith
    · by_cases hj:j=0
      · subst j; have hh:=ref_other n i hi hi'; simp [refLambda,hi,hi'] at h hh; linarith
      · by_cases hj':j=1
        · subst j; have hh:=ref_other n i hi hi'; simp [refLambda,hi,hi'] at h hh; linarith
        · simp [refLambda,hi,hi',hj,hj'] at h
          apply Fin.ext
          have p:0<(16*(n+2:ℝ)):=by positivity
          have h': (i.val:ℝ)/(16*(n+2:ℝ))=(j.val:ℝ)/(16*(n+2:ℝ)):=by linarith
          have h'' :=(div_left_inj' p.ne').mp h'
          exact_mod_cast h''

#print axioms complete_chart
#print axioms ref_inj
end
end QRRebuild
