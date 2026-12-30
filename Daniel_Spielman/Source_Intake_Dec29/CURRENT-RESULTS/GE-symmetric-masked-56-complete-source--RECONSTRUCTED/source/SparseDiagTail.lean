import Mathlib.Analysis.Real.Pi.Bounds
import SparseDiagDet
import SpielmanSmoothedCondition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix
open MeasureTheory ProbabilityTheory Set Matrix Finset
open scoped ENNReal NNReal BigOperators
namespace SparseDiag
noncomputable section
def law (n:ℕ):Measure (Fin n→ℝ):=Measure.pi (fun _:Fin n=>gaussianReal 0 1)
instance lawProb (n:ℕ):IsProbabilityMeasure (law n):=by unfold law; infer_instance

def bad (B:M n)(δ:ℝ):Set (Fin n→ℝ):={g | |(perturb B g).det|<δ^n}
theorem det_meas (B:M n):Measurable (fun g:Fin n→ℝ=>(perturb B g).det):=by
  apply Continuous.measurable
  apply Continuous.matrix_det
  unfold perturb
  apply continuous_pi;intro i
  apply continuous_pi;intro j
  change Continuous (fun g:Fin n→ℝ=>B i j+Matrix.diagonal g i j)
  by_cases h:i=j
  · subst j; simp only [Matrix.diagonal_apply_eq];fun_prop
  · simp [Matrix.diagonal_apply_ne _ h] <;> fun_prop
theorem bad_meas (B:M n)(δ:ℝ):MeasurableSet (bad B δ):=measurableSet_lt (det_meas B).abs measurable_const

theorem unit_density_le : (Real.sqrt (2*Real.pi*(1:ℝ≥0)))⁻¹≤1 := by
  have hh:1≤Real.sqrt (2*Real.pi):=by rw [←Real.sqrt_one];apply Real.sqrt_le_sqrt;linarith [Real.pi_gt_three]
  simp only [NNReal.coe_one,mul_one]
  exact inv_le_one_of_one_le₀ hh

theorem affine_fiber (a b δ r:ℝ)(hδ:0<δ)(ha:r≤|a|)(hr:0<r):
  gaussianReal 0 1 {t:ℝ | |a*t+b|<r*δ}≤ENNReal.ofReal (2*δ):=by
  have ha0:a≠0:=by intro h;simp [h] at ha;linarith
  have habs:0 < |a|:=abs_pos.mpr ha0
  have hsub : {t:ℝ | |a*t+b|<r*δ}⊆Icc (-b/a-δ) (-b/a+δ):=by
    intro t ht
    change |a*t+b|<r*δ at ht
    have he:a*(t+b/a)=a*t+b:=by field_simp <;> ring
    rw [←he,abs_mul] at ht
    have ht':|a| * |t+b/a| < |a| * δ:=lt_of_lt_of_le ht (mul_le_mul_of_nonneg_right ha hδ.le)
    have hlt:= (mul_lt_mul_iff_of_pos_left habs).1 ht'
    have hh:=abs_lt.mp hlt
    rw [Set.mem_Icc,neg_div]
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  refine (measure_mono hsub).trans ?_
  have h:=SmoothedCondition.gaussian_interval_bound 0 (v:=1) one_ne_zero (-b/a-δ) (-b/a+δ)
  have he:(-b/a+δ)-(-b/a-δ)=2*δ:=by ring
  rw [he] at h
  exact h.trans ((mul_le_mul_right' ((ENNReal.ofReal_le_ofReal unit_density_le).trans (by simp)) _).trans_eq (one_mul _))

theorem diagonal_small_ball (n:ℕ)(B:M n)(δ:ℝ)(hδ:0<δ):
  law n (bad B δ)≤ENNReal.ofReal (2*(n:ℝ)*δ):=by
  induction n with
  | zero =>
    have he:bad B δ=∅:=by ext g; simp [bad,perturb,Matrix.det_fin_zero]
    rw [he,measure_empty]; exact zero_le _
  | succ n ih =>
    let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) (0:Fin (n+1))
    have hp : MeasurePreserving e.symm ((gaussianReal 0 1).prod (law n)) (law (n+1)) := by
      apply (MeasurePreserving.symm e)
      exact measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>gaussianReal 0 1) 0
    have he (t:ℝ)(g:Fin n→ℝ):e.symm (t,g)=Fin.cons t g:=by
      ext i; cases i using Fin.cases <;> simp [e,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,Fin.insertNth]
    let S: Set (ℝ×(Fin n→ℝ)):=e.symm ⁻¹' bad B δ
    have hS:MeasurableSet S:=(bad_meas B δ).preimage e.symm.measurable
    let T:=bad (minor B) δ
    have hT:MeasurableSet T:=bad_meas _ _
    have hmass:law (n+1) (bad B δ)=((gaussianReal 0 1).prod (law n)) S:=by
      rw [←hp.map_eq,Measure.map_apply e.symm.measurable (bad_meas B δ)]
    rw [hmass,Measure.prod_apply_symm hS]
    calc
      _ ≤ ∫⁻ g, T.indicator (fun _ => (1:ℝ≥0∞)) g+ENNReal.ofReal (2*δ) ∂law n:=by
        apply lintegral_mono
        intro g
        dsimp only
        by_cases hg:g∈T
        · rw [Set.indicator_of_mem hg]
          exact (show gaussianReal 0 1 _ ≤ 1 by rw [←measure_univ (μ:=gaussianReal 0 1)]; exact measure_mono (subset_univ _)).trans (le_add_right le_rfl)
        · rw [Set.indicator_of_notMem hg,zero_add]
          have ha:δ^n≤|(perturb (minor B) g).det|:=le_of_not_gt hg
          let a:ℝ:=(perturb (minor B) g).det
          let b:ℝ:=(perturb B (Fin.cons 0 g)).det
          have hs : (fun t:ℝ=>(t,g)) ⁻¹' S={t:ℝ | |a*t+b|<δ^n*δ}:=by
            ext t
            change |(perturb B (e.symm (t,g))).det|<δ^(n+1) ↔ _
            rw [he,det_affine,pow_succ,Set.mem_setOf_eq]
            unfold a b
            rw [add_comm,mul_comm t]
          rw [hs]
          exact affine_fiber a b δ (δ^n) hδ ha (by positivity)
      _ = law n T+ENNReal.ofReal (2*δ):=by
        rw [lintegral_add_left (measurable_const.indicator hT),lintegral_indicator hT,lintegral_const,
          one_mul,Measure.restrict_apply_univ,lintegral_const,measure_univ,mul_one]
      _ ≤ _ :=by
        have hi:=ih (minor B)
        apply le_trans (add_le_add_left hi _)
        rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        push_cast
        ring_nf <;> exact le_rfl
#print axioms affine_fiber
#print axioms diagonal_small_ball
end
end SparseDiag
