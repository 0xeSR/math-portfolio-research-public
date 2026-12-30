import SymGEPPMeasurable
import SparseDiagTail
open MeasureTheory ProbabilityTheory Set Matrix Finset SmoothedGaussian
open scoped ENNReal NNReal
namespace SymGEPPRecovery
noncomputable section

theorem diag_det_null_fin (n:ℕ) (B:SparseDiag.M n) :
    SparseDiag.law n {g | (SparseDiag.perturb B g).det=0}=0 := by
  let p := SparseDiag.law n {g | (SparseDiag.perturb B g).det=0}
  change p=0
  by_contra hp
  have hpfin : p≠⊤ := measure_ne_top _ _
  have hreal : 0<p.toReal := ENNReal.toReal_pos hp hpfin
  let δ := p.toReal/(4*(n+1:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hs : {g | (SparseDiag.perturb B g).det=0} ⊆ SparseDiag.bad B δ := by
    intro g hg; change (SparseDiag.perturb B g).det=0 at hg
    change |(SparseDiag.perturb B g).det|<δ^n
    rw [hg,abs_zero]; positivity
  have hle : p≤ENNReal.ofReal (2*(n:ℝ)*δ) := (measure_mono hs).trans (SparseDiag.diagonal_small_ball n B δ hδ)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  dsimp [δ] at ht
  have ht' : 2*(n:ℝ)*(p.toReal/(4*(n+1:ℝ)))≤p.toReal/2 := by
    have h1 : (n:ℝ)/(n+1)≤1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 hreal.le
    have hEq : 2*(n:ℝ)*(p.toReal/(4*(n+1:ℝ)))=((n:ℝ)/(n+1))*p.toReal/2 := by field_simp <;> ring
    rw [hEq]; linarith
  linarith

def stdLaw (ι:Type*) [Fintype ι] : Measure (ι→ℝ) := Measure.pi (fun _=>gaussianReal 0 1)
instance stdLawProb (ι:Type*) [Fintype ι] : IsProbabilityMeasure (stdLaw ι) := by unfold stdLaw; infer_instance

theorem diag_det_null (ι:Type*) [Fintype ι] [DecidableEq ι] (B:Matrix ι ι ℝ) :
    stdLaw ι {g | (B+Matrix.diagonal g).det=0}=0 := by
  let e:=Fintype.equivFin ι
  let ee:=MeasurableEquiv.piCongrLeft (fun _:ι=>ℝ) e.symm
  let B' := B.submatrix e.symm e.symm
  let S : Set (ι→ℝ) := {g|(B+Matrix.diagonal g).det=0}
  have hS : MeasurableSet S := by
    apply measurableSet_eq_fun _ measurable_const
    apply Continuous.measurable; apply Continuous.matrix_det
    apply continuous_pi;intro i;apply continuous_pi;intro j
    change Continuous (fun g:ι→ℝ=>B i j+Matrix.diagonal g i j)
    by_cases h:i=j
    · subst j; simp [Matrix.diagonal_apply_eq];fun_prop
    · simp [Matrix.diagonal_apply_ne _ h] <;> fun_prop
  have hp : MeasurePreserving ee (SparseDiag.law (Fintype.card ι)) (stdLaw ι) :=
    measurePreserving_piCongrLeft (fun _ : ι=>gaussianReal 0 1) e.symm
  have hpre : ee ⁻¹' S = {g | (SparseDiag.perturb B' g).det=0} := by
    ext g
    have hEq : (B+Matrix.diagonal (ee g)).submatrix e.symm e.symm=SparseDiag.perturb B' g := by
      ext i j; by_cases h:i=j
      · subst j; simp [SparseDiag.perturb,B',ee,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Matrix.diagonal_apply]
      · have hn:e.symm i≠e.symm j := fun hh=>h (e.symm.injective hh)
        simp [SparseDiag.perturb,B',Matrix.diagonal_apply,h,hn]
    change (B+Matrix.diagonal (ee g)).det=0 ↔ (SparseDiag.perturb B' g).det=0
    rw [←hEq,Matrix.det_submatrix_equiv_self]
  change stdLaw ι S=0
  rw [←hp.map_eq,Measure.map_apply ee.measurable hS,hpre]
  exact diag_det_null_fin _ B'

def joined {n:ℕ} (p : (Side n×Side n)→ℝ) (d:Ix n→ℝ) : Noise n := WithLp.toLp 2 (Sum.elim p d)

def core {n:ℕ} (p : (Side n×Side n)→ℝ) : Matrix (Ix n) (Ix n) ℝ :=
  fun i j=>(scale n/σ n)*base i j+maskNoise (joined p (fun _=>0)) i j

theorem sigma_pos (n:ℕ) : 0<σ n := by unfold σ scale η; positivity

theorem mask_split {n:ℕ} (p : (Side n×Side n)→ℝ) (d:Ix n→ℝ) (i j:Ix n) :
    maskNoise (joined p d) i j=maskNoise (joined p (fun _=>0)) i j+Matrix.diagonal d i j := by
  cases i <;> cases j <;> simp [maskNoise,crossNoise,joined,Matrix.diagonal_apply] <;> split_ifs <;> simp_all

theorem normalized_split {n:ℕ} (p : (Side n×Side n)→ℝ) (d:Ix n→ℝ) :
    (normalized (joined p d):Matrix (Ix n) (Ix n) ℝ)=σ n • (core p+Matrix.diagonal d) := by
  ext i j; rw [normalized_model,mask_split]
  change scale n*base i j+σ n*(maskNoise (joined p (fun _=>0)) i j+Matrix.diagonal d i j)=σ n*((scale n/σ n)*base i j+maskNoise (joined p (fun _=>0)) i j+Matrix.diagonal d i j)
  field_simp [ne_of_gt (sigma_pos n)]
  ring

theorem normalized_det_null (n:ℕ) : isotropic (ι:=NoiseIdx n) 1 {g | Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)=0}=0 := by
  let S : Set (Noise n) := {g|Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)=0}
  have hS:MeasurableSet S := by
    apply measurableSet_eq_fun _ measurable_const
    apply Continuous.measurable; apply Continuous.matrix_det
    apply continuous_pi;intro i;apply continuous_pi;intro j
    unfold normalized raw
    have hh : Continuous (fun g:Noise n=>maskNoise g i j) := by
      have hc (p:NoiseIdx n):Continuous (fun g:Noise n=>g p):=by fun_prop
      cases i <;> cases j <;> simp only [maskNoise,crossNoise] <;> split_ifs <;> first | exact hc _ | exact continuous_const
    exact continuous_const.mul (continuous_const.add (continuous_const.mul hh))
  let eqv:=MeasurableEquiv.sumPiEquivProdPi (fun _:NoiseIdx n=>ℝ)
  have hp : MeasurePreserving eqv.symm ((stdLaw (Side n×Side n)).prod (stdLaw (Ix n))) (stdLaw (NoiseIdx n)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _:NoiseIdx n=>gaussianReal 0 1)
  have hm:Measurable (WithLp.toLp 2 : (NoiseIdx n→ℝ)→Noise n):=(MeasurableEquiv.toLp 2 _).measurable
  let U: Set ((Side n×Side n→ℝ)×(Ix n→ℝ)) := (fun x=>WithLp.toLp 2 (eqv.symm x)) ⁻¹' S
  have hU:MeasurableSet U:=hS.preimage (hm.comp eqv.symm.measurable)
  change isotropic 1 S=0
  unfold isotropic
  rw [Measure.map_apply hm hS]
  change stdLaw (NoiseIdx n) ((WithLp.toLp 2) ⁻¹' S)=0
  rw [←hp.map_eq,Measure.map_apply eqv.symm.measurable (hS.preimage hm)]
  change ((stdLaw (Side n×Side n)).prod (stdLaw (Ix n))) U=0
  rw [Measure.prod_apply hU]
  have hzero (p:Side n×Side n→ℝ) : stdLaw (Ix n) ((fun d=>(p,d)) ⁻¹' U)=0 := by
    have he: (fun d=>(p,d)) ⁻¹' U = {d | (core p+Matrix.diagonal d).det=0} := by
      ext d
      have heq : WithLp.toLp 2 (eqv.symm (p,d))=joined p d := rfl
      change Matrix.det (normalized (WithLp.toLp 2 (eqv.symm (p,d))):Matrix (Ix n) (Ix n) ℝ)=0 ↔ _
      rw [heq,normalized_split,Matrix.det_smul,Set.mem_setOf_eq,mul_eq_zero]
      simp [(sigma_pos n).ne']
    rw [he]; exact diag_det_null (Ix n) (core p)
  simp_rw [hzero,lintegral_zero]

#print axioms diag_det_null
#print axioms normalized_det_null
end
end SymGEPPRecovery
