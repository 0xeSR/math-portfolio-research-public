import SpielmanQRRecoveryFactor
import SpielmanGaussianModel
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal
namespace QRRecovery
open SmoothedGaussian
noncomputable section

abbrev QRSpace := EuclideanSpace ℝ (Fin 4)

def rawMat (x:QRSpace) : Mat := ⟨x 0,x 1,x 2,x 3⟩

def fields (A:QRSpace→Mat) : Prop := Measurable (fun x=>(A x).a) ∧ Measurable (fun x=>(A x).b) ∧
    Measurable (fun x=>(A x).c) ∧ Measurable (fun x=>(A x).d)

theorem fields_step (A:QRSpace→Mat) (h:fields A) : fields (fun x=>step (A x)) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  unfold fields
  simp only [step,rowSq,det,tr]
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

theorem fields_orbit (n:ℕ) : fields (fun x=>orbit (rawMat x) n) := by
  induction n with
  | zero => exact ⟨by change Measurable (fun x:QRSpace=>x 0); fun_prop,
                   by change Measurable (fun x:QRSpace=>x 1); fun_prop,
                   by change Measurable (fun x:QRSpace=>x 2); fun_prop,
                   by change Measurable (fun x:QRSpace=>x 3); fun_prop⟩
  | succ n ih => exact fields_step _ ih

def survives (N:ℕ) : Set QRSpace := {x | det (rawMat x)<0 ∧ 0<(rawMat x).c ∧ ∀ j≤N, (1/256:ℝ)<(orbit (rawMat x) j).c}

theorem prefix_measurable (N:ℕ) : MeasurableSet (survives N) := by
  have hD : Measurable (fun x=>det (rawMat x)) := by
    change Measurable (fun x:QRSpace=>x 0*x 3-x 1*x 2); fun_prop
  have hC : Measurable (fun x=>(rawMat x).c) := by change Measurable (fun x:QRSpace=>x 2); fun_prop
  have h : {x:QRSpace | ∀ j≤N, (1/256:ℝ)<(orbit (rawMat x) j).c}
    = ⋂ j : ℕ, ⋂ (_ : j≤N), {x:QRSpace | (1/256:ℝ)<(orbit (rawMat x) j).c} := by aesop
  unfold survives
  change MeasurableSet ({x:QRSpace | det (rawMat x)<0} ∩ ({x:QRSpace | 0<(rawMat x).c} ∩ {x:QRSpace | ∀ j≤N, (1/256:ℝ)<(orbit (rawMat x) j).c}))
  rw [h]
  exact (measurableSet_lt hD measurable_const).inter ((measurableSet_lt measurable_const hC).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (fields_orbit j).2.2.1))

#print axioms prefix_measurable
end
end QRRecovery
