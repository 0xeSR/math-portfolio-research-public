import LPClassifier
namespace LPLine
open Set Finset
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]
def spectral (A:AMat I J) : ℝ := ‖(Matrix.toEuclideanLin (A : Matrix J I ℝ)).toContinuousLinearMap‖
def dimFactor (I J:Type*) [Fintype I][Fintype J] : ℝ := 1+(Fintype.card I:ℝ)*Fintype.card J

theorem spectral_entry (A:AMat I J) (j:J) (i:I) : |A j i|≤spectral A := by
  let T := (Matrix.toEuclideanLin (A:Matrix J I ℝ)).toContinuousLinearMap
  let e := EuclideanSpace.single i (1:ℝ)
  have h1 := T.le_opNorm e
  have h2 := PiLp.norm_apply_le (T e) j
  have he : (T e) j=A j i := by
    change (Matrix.mulVec (A : Matrix J I ℝ) (Pi.single i 1)) j=_
    simp [Matrix.mulVec_single_one]
  rw [he,Real.norm_eq_abs] at h2
  simpa [spectral,T,e] using h2.trans h1

theorem scale_op (A:AMat I J) : scale A ≤ dimFactor I J*(spectral A+3) := by
  have h := Finset.sum_le_sum (s:=@Finset.univ J _) fun j _=> Finset.sum_le_sum (s:=@Finset.univ I _) fun i _=>spectral_entry A j i
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  unfold dimFactor scale
  have hp : 0 ≤ spectral A := norm_nonneg _
  nlinarith [show 0≤(Fintype.card I:ℝ)*Fintype.card J by positivity]

def sourceFactor (d:Data I J) (x:V I) (y:V J) := (spectral d.1+3)^7 * (1+‖WithLp.toLp 2 x‖+‖WithLp.toLp 2 y‖)^4

theorem factor_dom (d:Data I J) (x:V I) (y:V J) (ε:ℝ) (hε:0<ε) :
    ε/sourceFactor d x y ≤ ε*(dimFactor I J)^2/(scale d.1)^2 := by
  have hA : 0≤spectral d.1 := norm_nonneg _
  have h0 : 1≤spectral d.1+3 := by linarith
  have h1 : 1≤1+‖WithLp.toLp 2 x‖+‖WithLp.toLp 2 y‖ := by linarith [norm_nonneg (WithLp.toLp 2 x),norm_nonneg (WithLp.toLp 2 y)]
  have hpow : (spectral d.1+3)^2≤sourceFactor d x y := by
    apply (pow_le_pow_right₀ h0 (show 2≤7 by decide)).trans
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  have hd := pow_le_pow_left₀ (scale_pos d.1).le (scale_op d.1) 2
  rw [mul_pow] at hd
  have hdom := hd.trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
  have hf : 0<sourceFactor d x y := (show 0<(spectral d.1+3)^2 by positivity).trans_le hpow
  apply (div_le_div_iff₀ hf (sq_pos_of_pos (scale_pos d.1))).mpr
  calc
    _ ≤ ε*((dimFactor I J)^2*sourceFactor d x y) := mul_le_mul_of_nonneg_left hdom hε.le
    _ = _ := by ring
#print axioms factor_dom
end
end LPLine
