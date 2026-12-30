import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Matrix
namespace PNormal
noncomputable section
abbrev MatTwo:=Matrix (Fin 2) (Fin 2) ℝ

def smallA (e:ℝ):MatTwo:=!![e,1;1,0]
def smallL (e:ℝ):MatTwo:=!![1,0;1/e,1]
def smallU (e:ℝ):MatTwo:=!![e,1;0,-1/e]
def swapA (e:ℝ):MatTwo:=!![1,0;e,1]
def bigL (e:ℝ):MatTwo:=!![1,0;e,1]
def bigU :MatTwo:=1

def rowNorm (X:MatTwo):ℝ:=max (|X 0 0|+|X 0 1|) (|X 1 0|+|X 1 1|)
def rho0 (e:ℝ):ℝ:=rowNorm (smallL e)*rowNorm (smallU e)/rowNorm (smallA e)
def rho1 (e:ℝ):ℝ:=rowNorm (bigL e)*rowNorm bigU/rowNorm (smallA e)
def p0 (p e:ℝ):ℝ:=|e|^p/(|e|^p+1)
def expected2 (p e:ℝ):ℝ:=p0 p e*rho0 e+(1-p0 p e)*rho1 e

theorem small_det (e:ℝ):Matrix.det (smallA e) = -1:=by simp [smallA,Matrix.det_fin_two]
theorem small_LU (e:ℝ)(he:e≠0):smallL e*smallU e=smallA e:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [smallL,smallU,smallA,Matrix.mul_apply,Fin.sum_univ_two,he] <;> ring
theorem swapped_LU (e:ℝ):bigL e*bigU=swapA e:=by simp [bigL,bigU,swapA]
theorem swap_is_P (e:ℝ): (!![(0:ℝ),1;1,0]:MatTwo)*smallA e=swapA e:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [smallA,swapA,Matrix.mul_apply,Fin.sum_univ_two]

theorem rho0_lower (e:ℝ)(he:0<e)(he1:e≤1):1/(2*e^2)≤rho0 e:=by
  have hA : rowNorm (smallA e)=e+1:=by
    change max (|e|+|1|) (|1|+|0|)=e+1
    rw [abs_of_pos he,abs_one,abs_zero,add_zero]; exact max_eq_left (by linarith)
  have hL : 1/e≤rowNorm (smallL e):=by
    change 1/e≤max (|1|+|0|) (|1/e|+|1|)
    apply le_trans _ (le_max_right _ _)
    rw [abs_of_nonneg (by positivity : 0≤1/e)];norm_num
  have hU : 1/e≤rowNorm (smallU e):=by
    change 1/e≤max (|e|+|1|) (|0|+|-1/e|)
    apply le_trans _ (le_max_right _ _)
    rw [neg_div,abs_neg,abs_of_nonneg (by positivity : 0≤1/e),abs_zero,zero_add]
  have hprod := mul_le_mul hL hU (by positivity : 0≤1/e) ((by positivity : 0≤1/e).trans hL)
  unfold rho0
  rw [hA]
  apply (le_div_iff₀ (by positivity)).mpr
  have hh : (1/(2*e^2))*(e+1)≤(1/e)*(1/e):=by
    field_simp [he.ne'];nlinarith
  exact hh.trans hprod

theorem rho1_nonneg (e:ℝ):0≤rho1 e:=by unfold rho1 rowNorm;positivity

theorem exp_expected_lower (p t:ℝ)(hp:0<p)(ht:0≤t):
    Real.exp ((2-p)*t)/4≤expected2 p (Real.exp (-t)):=by
  let e:=Real.exp (-t)
  have he:0<e:=Real.exp_pos _
  have he1:e≤1:=by dsimp [e];rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
  have hep : e^p=Real.exp (-p*t):=by dsimp [e];rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp];congr 1;ring
  have hw:e^p≤1:=by rw [hep,←Real.exp_zero];exact Real.exp_le_exp.mpr (by nlinarith)
  have hp0:e^p/2≤p0 p e:=by
    unfold p0;rw [abs_of_pos he]
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) (by positivity : 0<e^p+1)).mpr
    nlinarith [Real.rpow_nonneg he.le p]
  have hp1:0≤1-p0 p e:=by
    unfold p0;rw [abs_of_pos he];apply sub_nonneg.mpr;apply (div_le_iff₀ (by positivity)).mpr;linarith
  have hl:=rho0_lower e he he1
  have hh:=mul_le_mul hp0 hl (by positivity : 0≤1/(2*e^2)) ((by positivity : 0≤e^p/2).trans hp0)
  have heq : (e^p/2)*(1/(2*e^2))=Real.exp ((2-p)*t)/4:=by
    rw [hep];dsimp [e]
    rw [Real.exp_neg]
    have hsq : (Real.exp t)^2=Real.exp (2*t):=by rw [pow_two,←Real.exp_add];congr 1;ring
    rw [inv_pow,hsq]
    simp [div_eq_mul_inv,Real.exp_ne_zero]
    rw [show Real.exp (-(p*t))*2⁻¹*(Real.exp (2*t)*2⁻¹)=(Real.exp (-(p*t))*Real.exp (2*t))*4⁻¹ by ring,←Real.exp_add]
    congr 2 <;> ring
  unfold expected2
  calc
    _=(e^p/2)*(1/(2*e^2)):=heq.symm
    _≤p0 p e*rho0 e:=hh
    _≤_:=le_add_of_nonneg_right (mul_nonneg hp1 (rho1_nonneg e))

theorem unbounded_two (p:ℝ)(hp:0<p)(hp2:p<2):∀ B:ℝ,∃ e:ℝ,0<e ∧ e≤1 ∧ B<expected2 p e:=by
  intro B
  let t:ℝ:=(Real.log (max 1 (4*B+1))+1)/(2-p)
  have hM:0<max (1:ℝ) (4*B+1):=(by positivity)
  have ht:0≤t:=by
    have hm:0≤Real.log (max 1 (4*B+1)):=Real.log_nonneg (le_max_left _ _)
    unfold t; exact div_nonneg (by linarith) (by linarith)
  have he:0<Real.exp (-t):=Real.exp_pos _
  have he1:Real.exp (-t)≤1:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨Real.exp (-t),he,he1,?_⟩
  apply lt_of_lt_of_le _ (exp_expected_lower p t hp ht)
  have hcalc:(2-p)*t=Real.log (max 1 (4*B+1))+1:=by unfold t;field_simp [show 2-p≠0 by linarith]
  rw [hcalc,Real.exp_add,Real.exp_log hM]
  have h1 : 1<Real.exp 1:=Real.one_lt_exp_iff.mpr (by norm_num)
  have hm := mul_lt_mul_of_pos_left h1 (show 0<max 1 (4*B+1) from hM)
  have hh:4*B+1≤max 1 (4*B+1):=le_max_right _ _
  linarith
#print axioms small_LU
#print axioms unbounded_two
end
end PNormal
