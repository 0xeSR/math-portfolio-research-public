import scripts.DefectActualMesoscopicPowerBudget
import scripts.DefectActualCenteredGrowingEndpoint
/-! Explicit integer lower and upper cutoffs, usable on the original
size sequence without choosing a diagonal subsequence. -/
noncomputable section
open Filter LocalLaw
open scoped Topology Classical
namespace Vu.DefectActualMesoscopicIntegerScales
def lower(N:ℕ):ℕ:=⌊(Real.log (N:ℝ))^(1/8:ℝ)⌋₊+1
def upper(N:ℕ):ℕ:=⌈(Real.log (N:ℝ))^401⌉₊
theorem actual (N:ℕ→ℕ)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)(σ:ℝ)(hσ:0<σ):
 let T:=fun n=>lower (N n);let J:=fun n=>upper (N n);let Y:=fun n=>σ*(T n:ℝ)
 (∀n,0<T n) ∧ Tendsto T atTop atTop ∧ (∀n,0<Y n) ∧
 Tendsto (fun n=>Real.sqrt (Real.log (N n:ℝ))/(Y n)^2) atTop atTop ∧
 Tendsto (fun n=>Y n/Real.sqrt (Real.log (N n:ℝ))) atTop (𝓝 0) ∧
 (∀ᶠ n in atTop,(T n:ℝ)≤Real.log (N n:ℝ)^401 ∧ (J n:ℝ)≤Real.log (N n:ℝ)^402 ∧ (J n:ℝ)^2≤N n) ∧
 Tendsto (fun n=>(J n:ℝ)/(N n:ℝ)) atTop (𝓝 0) ∧
 (∀n,Y n/σ=(T n:ℝ) ∧ Real.log (N n:ℝ)^401≤(J n:ℝ)):=by
 intro T J Y
 let l:=fun n=>Real.log (N n:ℝ)
 have hl(n):0<l n:=Real.log_pos (by exact_mod_cast hn n)
 have hN:Tendsto (fun n=>(N n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hi
 have hL:Tendsto l atTop atTop:=Real.tendsto_log_atTop.comp hN
 let p:=fun n=>(l n)^(1/8:ℝ)
 have hP:Tendsto p atTop atTop:=(tendsto_rpow_atTop (show 0<(1/8:ℝ) by norm_num)).comp hL
 have htN(n):0<T n:=Nat.succ_pos _
 have ht(n):0<(T n:ℝ):=Nat.cast_pos.mpr (htN n)
 have hT:Tendsto T atTop atTop:=tendsto_atTop_mono (fun _=>Nat.le_succ _) (tendsto_nat_floor_atTop.comp hP)
 have hY(n):0<Y n:=mul_pos hσ (ht n)
 have hup:∀ᶠ n in atTop,(T n:ℝ)≤2*p n:=by
   filter_upwards [hP.eventually_ge_atTop 1] with n hp
   change ((⌊p n⌋₊+1:ℕ):ℝ)≤2*p n
   push_cast;linarith only [Nat.floor_le (zero_le_one.trans hp),hp]
 have hs:Tendsto (fun n=>Real.sqrt (l n)/(Y n)^2) atTop atTop:=by
   have H:Tendsto (fun n=>(1/(4*σ^2))*(l n)^(1/4:ℝ)) atTop atTop:=((tendsto_rpow_atTop (show 0<(1/4:ℝ) by norm_num)).comp hL).const_mul_atTop (by positivity)
   apply tendsto_atTop_mono' atTop _ H
   filter_upwards [hup] with n Hn
   apply (le_div_iff₀ (sq_pos_of_pos (hY n))).mpr
   have hsq:=pow_le_pow_left₀ (hY n).le (mul_le_mul_of_nonneg_left Hn hσ.le) 2
   calc
     _≤(1/(4*σ^2))*(l n)^(1/4:ℝ)*(σ*(2*p n))^2:=mul_le_mul_of_nonneg_left hsq (by have :=hl n;positivity)
     _=Real.sqrt (l n):=by
       dsimp [p];rw [mul_pow,mul_pow,←Real.rpow_mul_natCast (hl n).le,Real.sqrt_eq_rpow]
       norm_num only [Nat.cast_ofNat]
       calc
         _=(l n)^(1/4:ℝ)*(l n)^(1/8*(2:ℝ)):=by field_simp [hσ.ne'];ring
         _=_:=by rw [←Real.rpow_add (hl n)];norm_num
 have hsm:Tendsto (fun n=>Y n/Real.sqrt (l n)) atTop (𝓝 0):=by
   have H:Tendsto (fun n=>2*σ*(l n)^(-(3/8):ℝ)) atTop (𝓝 0):=by simpa using ((tendsto_rpow_neg_atTop (show 0<(3/8:ℝ) by norm_num)).comp hL).const_mul (2*σ)
   apply squeeze_zero' (Eventually.of_forall (fun n=>div_nonneg (hY n).le (Real.sqrt_nonneg _))) _ H
   filter_upwards [hup] with n Hn
   apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hn hσ.le) (Real.sqrt_nonneg _)).trans_eq
   dsimp [p];rw [Real.sqrt_eq_rpow,div_eq_mul_inv,←Real.rpow_neg (hl n).le]
   calc
     _=2*σ*((l n)^(1/8:ℝ)*(l n)^(-(1/2):ℝ)):=by ring
     _=_:=by rw [←Real.rpow_add (hl n)];norm_num
 have htj:∀ᶠ n in atTop,(T n:ℝ)≤(l n)^401 ∧ (J n:ℝ)≤(l n)^402 ∧ (J n:ℝ)^2≤N n:=by
   filter_upwards [hup,hL.eventually_ge_atTop 2,hi.eventually (eventually_const_mul_log_rpow_le 1 804 1 zero_lt_one)] with n HH h2 hey
   have h1:1≤l n:=by linarith only [h2]
   have hp':p n≤l n:=(Real.rpow_le_rpow_of_exponent_le h1 (show (1/8:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _)
   have hq:(l n)^2≤(l n)^401:=pow_le_pow_right₀ h1 (by decide)
   have hj:(J n:ℝ)≤(l n)^401+1:=(Nat.ceil_lt_add_one (pow_nonneg (hl n).le 401)).le
   have h1':1≤(l n)^401:=one_le_pow₀ h1
   have ha:(J n:ℝ)≤(l n)^402:=by rw [pow_succ];nlinarith only [hj,h1',mul_nonneg (sub_nonneg.mpr h2) (pow_nonneg (hl n).le 401)]
   refine ⟨HH.trans ((mul_le_mul_of_nonneg_left hp' (by norm_num:0≤(2:ℝ))).trans ((show 2*l n≤(l n)^2 by nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (hl n).le]).trans hq)),ha,?_⟩
   have :=pow_le_pow_left₀ (Nat.cast_nonneg (J n)) ha 2
   apply this.trans
   rw [←pow_mul];simpa only [one_mul,Real.rpow_one,←Real.rpow_natCast] using hey
 have hJ:Tendsto (fun n=>(J n:ℝ)/(N n:ℝ)) atTop (𝓝 0):=by
   have H:Tendsto (fun n=>(l n)^402/(N n:ℝ)) atTop (𝓝 0):=by simpa only [Real.rpow_natCast,Real.rpow_one,Function.comp_apply] using ((log_rpow_isLittleO_nat (402:ℕ) 1 zero_lt_one).tendsto_div_nhds_zero.comp hi)
   apply squeeze_zero' (Eventually.of_forall (fun n=>by positivity)) _ H
   filter_upwards [htj] with n hh;exact div_le_div_of_nonneg_right hh.2.1 (Nat.cast_nonneg _)
 exact ⟨htN,hT,hY,hs,hsm,htj,hJ,fun n=>⟨by dsimp [Y];field_simp, Nat.le_ceil _⟩⟩
#print axioms actual
end Vu.DefectActualMesoscopicIntegerScales
