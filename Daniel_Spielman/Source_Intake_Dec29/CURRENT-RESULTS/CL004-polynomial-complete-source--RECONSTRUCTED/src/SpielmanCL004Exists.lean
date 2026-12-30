import SpielmanCL004Source
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type*} [Fintype V] [DecidableEq V]

def feasibleSphere (G:Conn V d) (x:V→Fin d→E d) (j:Fin d) : Set (V→E d) :=
  {y | mass G y=vol G ∧ ∀ i l,l<j→⟪x i l,y i⟫=0}

lemma feasible_nonempty (G:Conn V d) (x:V→Fin d→E d) (j:Fin d)
    (ho:∀ i l k,l<k→k<j→⟪x i l,x i k⟫=0) :
    (feasibleSphere G x j).Nonempty := by
  let p (i:V) (l:Fin d):E d := if l<j then x i l else 0
  have hp (i:V) (l k:Fin d) (hne:l≠k):⟪p i l,p i k⟫=0 := by
    dsimp [p]
    by_cases hl:l<j <;> by_cases hk:k<j
    · simp only [if_pos hl,if_pos hk]
      rcases lt_or_gt_of_ne hne with h|h
      · exact ho i l k h hk
      · rw [real_inner_comm]; exact ho i k l h hl
    · simp [hl,hk]
    · simp [hl,hk]
    · simp [hl,hk]
  choose u hu using fun i=>complete_local_frame (p i) (hp i)
  refine ⟨fun i=>u i j,?_⟩
  constructor
  · simp [mass,vol,Orthonormal.norm_eq_one (u _).orthonormal]
  · intro i l hl
    have h:=hu i l
    change (if l<j then x i l else 0)=‖if l<j then x i l else 0‖ • u i l at h
    rw [if_pos hl] at h
    rw [h,real_inner_smul_left]
    simp [orthonormal_iff_ite.mp (u i).orthonormal,hl.ne]

lemma mass_continuous (G:Conn V d) : Continuous (mass G) := by
  unfold mass
  fun_prop

lemma energy_continuous (G:Conn V d) : Continuous (energy G) := by
  unfold energy
  fun_prop

lemma feasible_closed (G:Conn V d) (x:V→Fin d→E d) (j:Fin d) :
    IsClosed (feasibleSphere G x j) := by
  let A:Set (V→E d):={y|mass G y=vol G}
  let B (i:V) (l:{l:Fin d // l<j}):Set (V→E d):={y|⟪x i l.val,y i⟫=0}
  have hA:IsClosed A:=isClosed_eq (mass_continuous G) continuous_const
  have hB (i:V) (l:{l:Fin d // l<j}):IsClosed (B i l):=isClosed_eq
    (by fun_prop) continuous_const
  have he:feasibleSphere G x j=A∩⋂ i,⋂ l,B i l := by
    ext y
    simp only [feasibleSphere,A,B,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Subtype.forall]
  rw [he]
  exact hA.inter (isClosed_iInter fun i=>isClosed_iInter fun l=>hB i l)

lemma feasible_compact (G:Conn V d) (x:V→Fin d→E d) (j:Fin d)
    (hdeg:∀ i,0<deg G i) (hvol:0<vol G) : IsCompact (feasibleSphere G x j) := by
  let radius:ℝ:=∑ i,Real.sqrt (vol G/deg G i)
  have hr:0≤radius:=sum_nonneg fun i _=>Real.sqrt_nonneg _
  apply (isCompact_closedBall (0:V→E d) radius).of_isClosed_subset (feasible_closed G x j)
  intro y hy
  have hm:mass G y=vol G:=hy.1
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr]
  intro i
  have hh:deg G i*‖y i‖^2≤vol G:=by
    rw [←hm]; exact single_le_sum (f:=fun k=>deg G k*‖y k‖^2) (fun k _=>mul_nonneg (deg_nonneg G k) (sq_nonneg _)) (mem_univ i)
  have hs:‖y i‖^2≤vol G/deg G i:=(le_div_iff₀ (hdeg i)).2 (by linarith)
  have hsq:=Real.sq_sqrt (div_nonneg hvol.le (hdeg i).le)
  have hnorm:‖y i‖≤Real.sqrt (vol G/deg G i):=by
    nlinarith [norm_nonneg (y i),Real.sqrt_nonneg (vol G/deg G i)]
  exact hnorm.trans (single_le_sum (f:=fun k=>Real.sqrt (vol G/deg G k)) (fun k _=>Real.sqrt_nonneg _) (mem_univ i))

lemma mass_scale (G:Conn V d) (y:V→E d) (c:ℝ) :
    mass G (fun i=>c • y i)=c^2*mass G y := by
  unfold mass
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [show ∀ a b:ℝ,a*(c^2*b)=c^2*(a*b) by intros;ring,←mul_sum]

lemma energy_scale (G:Conn V d) (y:V→E d) (c:ℝ) :
    energy G (fun i=>c • y i)=c^2*energy G y := by
  unfold energy
  simp only [map_smul,←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [show ∀ a b:ℝ,a*(c^2*b)=c^2*(a*b) by intros;ring,←mul_sum]

/-- Every valid prefix has an attainable global quotient minimizer. -/
theorem exact_stage_exists (G:Conn V d) (x:V→Fin d→E d) (j:Fin d)
    (hdeg:∀ i,0<deg G i) (hvol:0<vol G)
    (ho:∀ i l k,l<k→k<j→⟪x i l,x i k⟫=0) :
    ∃ z:V→E d,z∈feasibleSphere G x j ∧ ∀y:V→E d,0<mass G y →
      (∀ i l,l<j→⟪x i l,y i⟫=0) → energy G z/vol G≤energy G y/mass G y := by
  obtain ⟨z,hz,hmin⟩:=(feasible_compact G x j hdeg hvol).exists_isMinOn
    (feasible_nonempty G x j ho) (energy_continuous G).continuousOn
  refine ⟨z,hz,?_⟩
  intro y hy hloc
  let c:=Real.sqrt (vol G/mass G y)
  let t:V→E d:=fun i=>c • y i
  have hc:c^2=vol G/mass G y:=Real.sq_sqrt (div_nonneg hvol.le hy.le)
  have ht:t∈feasibleSphere G x j:=by
    constructor
    · change mass G (fun i=>c • y i)=vol G
      rw [mass_scale,hc,div_mul_cancel₀ _ hy.ne']
    · intro i l hl
      change ⟪x i l,c • y i⟫=0
      rw [real_inner_smul_right,hloc i l hl,mul_zero]
  have hh:energy G z≤energy G t:=hmin ht
  change energy G z≤energy G (fun i=>c • y i) at hh
  rw [energy_scale,hc] at hh
  apply (div_le_div_iff₀ hvol hy).2
  have hm:=mul_le_mul_of_nonneg_right hh hy.le
  convert hm using 1
  field_simp
  <;> ring

/-- First t columns already constitute an exact sequential trace. -/
def ExactPrefix (G:Conn V d) (x:V→Fin d→E d) (t:ℕ) : Prop :=
  ∀ j:Fin d,j.val<t→
    mass G (fun i=>x i j)=vol G ∧
    (∀ i l,l<j→⟪x i l,x i j⟫=0) ∧
    (∀ y:V→E d,0<mass G y→(∀ i l,l<j→⟪x i l,y i⟫=0)→
      energy G (fun i=>x i j)/vol G≤energy G y/mass G y)

/-- A complete exact original sequential trace exists on every positive-degree input. -/
theorem exact_trace_exists (G:Conn V d) (hdeg:∀ i,0<deg G i) (hvol:0<vol G):
    ∃ x:V→Fin d→E d,ExactPrefix G x d := by
  classical
  have h (t:ℕ) (ht:t≤d):∃ x:V→Fin d→E d,ExactPrefix G x t := by
    induction t with
    | zero => exact ⟨fun _ _=>0,fun j hj=>by omega⟩
    | succ t ih =>
      obtain ⟨x,hx⟩:=ih (by omega)
      let j:Fin d:=⟨t,by omega⟩
      have hp:∀ i l k,l<k→k<j→⟪x i l,x i k⟫=0:=by
        intro i l k hl hk
        exact (hx k (show k.val<t from hk)).2.1 i l hl
      obtain ⟨z,hz,ho⟩:=exact_stage_exists G x j hdeg hvol hp
      let x' (i:V) (l:Fin d):E d:=if l=j then z i else x i l
      have hprev (i:V) (l:Fin d) (hl:l<j):x' i l=x i l:=by simp [x',hl.ne]
      have hcur (i:V):x' i j=z i:=by simp [x']
      refine ⟨x',?_⟩
      intro k hk
      by_cases hkj:k=j
      · subst k
        refine ⟨?_,?_,?_⟩
        · simpa only [hcur] using hz.1
        · intro i l hl
          rw [hprev i l hl,hcur];exact hz.2 i l hl
        · intro y hy hloc
          simp_rw [hcur]
          exact ho y hy (fun i l hl=>by simpa only [hprev i l hl] using hloc i l hl)
      · have hklt:k<j:=by
          change k.val<t
          have hh:k.val≠j.val:=fun he=>hkj (Fin.ext he)
          change k.val≠t at hh
          omega
        obtain ⟨hm,hloc,hmn⟩:=hx k (show k.val<t from hklt)
        refine ⟨?_,?_,?_⟩
        · simpa only [hprev _ k hklt] using hm
        · intro i l hl
          rw [hprev i l (hl.trans hklt),hprev i k hklt];exact hloc i l hl
        · intro y hy hf
          simp_rw [hprev _ k hklt]
          exact hmn y hy (fun i l hl=>by simpa only [hprev i l (hl.trans hklt)] using hf i l hl)
  exact h d le_rfl

/-- End-to-end exact source procedure exists; every normalized completion
of this actual constrained-optimization trace has the claimed error bound. -/
theorem actual_exact_trace_and_output (G:Conn V d) (g:V→Frame d) (γ:ℝ)
    (hdeg:∀ i,0<deg G i) (hvol:0<vol G) (hγ:0<γ)
    (hgap:∀ f:V→ℝ,0<variance G f→γ≤scalarEnergy G f/(2*variance G f)) :
    ∃ x:V→Fin d→E d, ExactPrefix G x d ∧
      (∃u:V→Frame d,∀ i j,x i j=‖x i j‖ • u i j) ∧
      ∀u:V→Frame d,(∀ i j,x i j=‖x i j‖ • u i j)→
        totalEnergy G u univ ≤
          d*((3+12/(2*γ))*(2*(d:ℝ)^2*totalEnergy G g univ+0*vol G))*
          (1+d*((3+12/(2*γ))*8*(d:ℝ)^2))^d := by
  obtain ⟨x,hx⟩:=exact_trace_exists G hdeg hvol
  refine ⟨x,hx,?_⟩
  apply actual_quotient_output G x g 0 γ le_rfl hγ hvol hgap
  · intro j;exact (hx j j.isLt).1
  · intro i j l hl;exact (hx j j.isLt).2.1 i l hl
  · intro j y hy hy'
    simpa only [add_zero] using (hx j j.isLt).2.2 y hy hy'

end
end CL004Recovery
#print axioms CL004Recovery.exact_stage_exists

#print axioms CL004Recovery.exact_trace_exists

#print axioms CL004Recovery.actual_exact_trace_and_output
