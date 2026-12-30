import scripts.DefectActualMesoscopicMixedPoint
/-! All marked products needed by the second tester have the right
quadratic error using only centered second moments. Includes rejection
in the same inequality and does not require sup bounds on marked entries. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualMesoscopicMixedPoint Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualMesoscopicCenteredQuotients Vu.DefectActualMesoscopicQuotientTaylor
namespace Vu.DefectActualMesoscopicMaskedMixed
def cost(M:ℝ):ℝ:=10+100*M*(1+M)+4*M^2+4*M
theorem masked_point (ok:Prop)[Decidable ok](f f₀ u v a b:ℂ)(r M:ℝ)(hr:0≤r)(hM:0≤M)
 (hu:‖u-a‖≤r)(ha:‖a‖≤M)(hb:‖b‖≤M)(hf:‖f‖≤2)(h₀:‖f₀‖≤2)(hdf:‖f-f₀‖≤40*(1+M)*r):
 ‖(if ok then f*u*v else 0)-f*a*b-f₀*((u-a)*b+a*(v-b))‖≤
 cost M*(r^2+‖v-b‖^2+(if ok then 0 else 1)):=by
 let s:=‖v-b‖
 have hs:0≤s:=norm_nonneg _
 have huv:2*r*s≤r^2+s^2:=by nlinarith only [sq_nonneg (r-s)]
 have hx:2*r≤1+r^2:=by nlinarith only [sq_nonneg (r-1)]
 have hy:2*s≤1+s^2:=by nlinarith only [sq_nonneg (s-1)]
 have ht:0≤r^2+s^2:=add_nonneg (sq_nonneg _) (sq_nonneg _)
 have hlin:‖(u-a)*b+a*(v-b)‖≤M*(r+s):=by
   apply (norm_add_le _ _).trans;rw [norm_mul,norm_mul]
   have h₁:=mul_le_mul hu hb (norm_nonneg _) hr
   have h₂:=mul_le_mul_of_nonneg_right ha hs
   nlinarith only [h₁,h₂]
 by_cases ho:ok
 · simp only [if_pos ho,add_zero]
   rw [show f*u*v-f*a*b-f₀*((u-a)*b+a*(v-b))=(f-f₀)*((u-a)*b+a*(v-b))+f*(u-a)*(v-b) by ring]
   apply (norm_add_le _ _).trans;rw [norm_mul,norm_mul,norm_mul]
   have h1:=mul_le_mul hdf hlin (norm_nonneg _) (by positivity)
   have h2:=mul_le_mul_of_nonneg_right (mul_le_mul hf hu (norm_nonneg _) (by norm_num)) hs
   change _≤cost M*(r^2+s^2)
   have h3: r*(r+s)≤2*(r^2+s^2):=by nlinarith only [huv,sq_nonneg s]
   have h4:=mul_le_mul_of_nonneg_left h3 (show 0≤40*(1+M)*M by positivity)
   have h5:0≤(cost M-(80*(1+M)*M+1))*(r^2+s^2):=by apply mul_nonneg _ ht;unfold cost;nlinarith only [hM,sq_nonneg M]
   nlinarith only [h1,h2,h4,h5,huv]
 · simp only [if_neg ho,zero_sub]
   apply (norm_sub_le _ _).trans;simp only [norm_neg,norm_mul]
   have h1:=mul_le_mul (mul_le_mul hf ha (norm_nonneg _) (by norm_num)) hb (norm_nonneg _) (by positivity)
   have h2:=mul_le_mul h₀ hlin (norm_nonneg _) (by norm_num)
   have h3:=mul_le_mul_of_nonneg_left (add_le_add hx hy) hM
   have hc:2*M*M+2*M≤cost M:=by unfold cost;nlinarith only [hM,sq_nonneg M]
   have hc':0≤cost M-M:=by unfold cost;nlinarith only [hM,sq_nonneg M]
   change _≤cost M*(r^2+s^2+1);nlinarith only [h1,h2,h3,hc,mul_nonneg hc' ht]
variable {S:Type*}[Fintype S][Nonempty S]
theorem mean_raw (ok:S→Prop)[DecidablePred ok](f:S→ℂ)(f₀ a b:ℂ)(u v:S→ℂ)(r:S→ℝ)(M:ℝ)(hM:0≤M)
 (hr:∀s,0≤r s)(hu:∀s,‖u s-a‖≤r s)(ha:‖a‖≤M)(hb:‖b‖≤M)(hf:∀s,‖f s‖≤2)(h₀:‖f₀‖≤2)
 (hdf:∀s,‖f s-f₀‖≤40*(1+M)*r s)(havgU:(𝔼 s:S,u s)=a)(havgV:(𝔼 s:S,v s)=b):
 ‖(𝔼 s:S,if ok s then f s*u s*v s else 0)-f₀*a*b‖≤
 ‖(𝔼 s:S,f s)-f₀‖*M^2+
 cost M*((𝔼 s:S,r s^2)+(𝔼 s:S,‖v s-b‖^2)+(𝔼 s:S,if ok s then (0:ℝ) else 1)):=by
 let z:=fun s=>(if ok s then f s*u s*v s else 0)-f s*a*b-f₀*((u s-a)*b+a*(v s-b))
 have hz:(𝔼 s:S,if ok s then f s*u s*v s else 0)-f₀*a*b=((𝔼 s:S,f s)-f₀)*a*b+(𝔼 s:S,z s):=by
   simp only [z,Finset.expect_sub_distrib,Finset.expect_add_distrib,←Finset.mul_expect,←Finset.expect_mul,Fintype.expect_const,havgU,havgV,sub_self,zero_mul,mul_zero,add_zero,sub_zero];ring
 have hZ:= (RCLike.norm_expect_le (K:=ℝ) (s:=Finset.univ) (f:=z)).trans
   (Finset.expect_le_expect (s:=Finset.univ) (fun s _=> masked_point (ok s) (f s) f₀ (u s) (v s) a b (r s) M (hr s) hM (hu s) ha hb (hf s) h₀ (hdf s)))
 rw [←Finset.mul_expect,Finset.expect_add_distrib,Finset.expect_add_distrib] at hZ
 rw [hz];apply (norm_add_le _ _).trans;rw [norm_mul,norm_mul]
 apply add_le_add _ hZ
 calc
   _=‖(𝔼 s:S,f s)-f₀‖*(‖a‖*‖b‖):=by ring
   _≤_:=mul_le_mul_of_nonneg_left (by rw [sq];exact mul_le_mul ha hb (norm_nonneg _) hM) (norm_nonneg _)
theorem actual {f:ℂ→ℂ}{K:ℂ→ℂ→ℂ}(F:jet f K 2 10 46)(H:centered S K)
 (ok:S→Prop)[DecidablePred ok](x y z u v:S→ℂ)(a b c μ ν:ℂ)(M:ℝ)(hM:0≤M)
 (hx:(𝔼 s:S,x s)=a)(hy:(𝔼 s:S,y s)=b)(hz:(𝔼 s:S,z s)=c)(hu:(𝔼 s:S,u s)=μ)(hv:(𝔼 s:S,v s)=ν)
 (ha:‖a‖≤M)(hb:‖b‖≤M)(hc:‖c‖≤M)(hμ:‖μ‖≤M)(hν:‖ν‖≤M)(hr:∀s,‖u s-μ‖≤radius (x s) (y s) (z s) a b c):
 let E:=(𝔼 s:S,energy (x s) (y s) (z s) a b c)
 ‖(𝔼 s:S,if ok s then f (detₛ (x s) (y s) (z s))*u s*v s else 0)-f (detₛ a b c)*μ*ν‖≤
 (10+276*M^2)*M^2*E+cost M*(E+(𝔼 s:S,‖v s-ν‖^2)+(𝔼 s:S,if ok s then (0:ℝ) else 1)):=by
 intro E
 have h:=mean_raw ok (fun s=>f (detₛ (x s) (y s) (z s))) (f (detₛ a b c)) μ ν u v (fun s=>radius (x s) (y s) (z s) a b c) M hM (fun _=>Real.sqrt_nonneg _) hr hμ hν
   (fun s=>F.cap _) (F.cap _) (fun s=>Vu.DefectActualMesoscopicMixedPoint.diff F a b c (x s) (y s) (z s) M hM ha hb hc) hu hv
 simp_rw [sqrad] at h
 have he:=Vu.DefectActualMesoscopicCenteredQuotients.mean F H x y z a b c M ha hb hc hx hy hz
 apply h.trans;apply add_le_add_right;change _≤(10+276*M^2)*M^2*E
 exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by dsimp [E];ring)
#print axioms actual
end Vu.DefectActualMesoscopicMaskedMixed
