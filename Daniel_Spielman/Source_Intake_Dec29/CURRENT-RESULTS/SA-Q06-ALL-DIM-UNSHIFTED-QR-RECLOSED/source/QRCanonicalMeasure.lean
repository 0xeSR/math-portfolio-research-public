import QRCanonical
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
open MeasureTheory Set
open scoped Topology RealInnerProductSpace
namespace QRRebuild
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma continuous_op_eval : Continuous (fun p:Data ι×E ι=>op p.1 p.2) :=by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro i
  change Continuous fun p:Data ι×E ι=>∑ j,p.1 (i,j)*p.2 j
  exact continuous_finset_sum _ (fun j _=> (((continuous_apply (i,j)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst).mul
    (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd))

lemma vpowers_continuous (e:E ι)(k:ℕ): Continuous (fun q:Data ι=>vpowers (op q) e k) :=by
  induction k with
  | zero=>exact continuous_const
  | succ k ih=>exact continuous_op_eval.comp (continuous_id.prodMk ih)

variable {n:ℕ}
lemma measurable_powerProbe (k:ℕ):
    Measurable (fun q:Data (Fin (n+1))=>powerProbe (op q) k) :=by
  let y:=fun q:Data (Fin (n+1))=>vpowers (op q) (basisFirst 0) k
  have hy:Continuous y:=vpowers_continuous _ _
  have hy1:Continuous (fun q:Data (Fin (n+1))=>op q (y q)):=continuous_op_eval.comp (continuous_id.prodMk hy)
  unfold powerProbe
  change Measurable (fun q=>‖op q (y q)-(⟪y q,op q (y q)⟫/‖y q‖^2) • y q‖/‖y q‖)
  exact ((hy1.measurable.sub (((hy.inner hy1).measurable.div (hy.norm.measurable.pow_const _)).smul hy.measurable)).norm).div hy.norm.measurable

def canonicalSurvives (N:ℕ):Set (Data (Fin (n+1))) := {q | ∀k≤N,(1/64:ℝ)≤qrProbe (op q) k}

theorem canonicalSurvives_measurable (N:ℕ):MeasurableSet (canonicalSurvives (n:=n) N):=by
  rw [show canonicalSurvives (n:=n) N=⋂ k:ℕ,{q:Data (Fin (n+1)) | k≤N→(1/64:ℝ)≤powerProbe (op q) k} by
    ext q; simp only [canonicalSurvives,Set.mem_setOf_eq,Set.mem_iInter]; exact qr_survives_eq_power _ _ _ (by norm_num)]
  apply MeasurableSet.iInter
  intro k
  by_cases h:k≤N
  · simp only [h,true_implies]; exact measurableSet_le measurable_const (measurable_powerProbe k)
  · simp [h]

#print axioms canonicalSurvives_measurable
end
end QRRebuild
