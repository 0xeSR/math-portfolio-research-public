
import R141ScalarCalculus
import R141MarkedOccupancy
namespace R141GaussianIntegral
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential R141ScalarCalculus R141PoissonMarked
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def kernel (sup:SupExists (K:=K))(w t:K):K:=expReal sup (-(w*t+t*t/2))
def TailZero (f:K→K):Prop:=∀eps,0<eps→∃T,0≤T∧∀t,T≤t→Bound eps (f t)
theorem derivative_quadratic (w:K):
 Derivative (fun t=> -(w*t+t*t/2)) (fun t=> -(w+t)):=by
 intro x eps he
 refine ⟨eps,he,?_⟩
 intro y hy
 let d:=y-x
 have hd:0≤mag d:=mag_nonneg _
 have hdd:=OrderedRing.mul_le_mul_of_nonneg_right hy hd
 change mag d*mag d≤eps*mag d at hdd
 rw[mag_sq] at hdd
 have hdd0:0≤d*d:=by rw[←mag_sq];exact OrderedRing.mul_nonneg hd hd
 have e: -(w*y+y*y/2)-(-(w*x+x*x/2))-(-(w+x))*(y-x)= -(d*d/2):=by unfold d;grind
 rw[e]
 unfold Bound
 have h:=OrderedRing.mul_nonneg (show 0≤eps by grind) hd
 grind
theorem kernel_derivative (sup:SupExists (K:=K))(w:K):
 Derivative (kernel sup w) (fun t=> -(w+t)*kernel sup w t):=by
 have h:=derivative_chain (fun t=> -(w*t+t*t/2)) (fun t=> -(w+t))
    (expReal sup) (expReal sup) (derivative_quadratic w) (derivative_exp sup)
 have e:(fun t=>expReal sup (-(w*t+t*t/2)) * (-(w+t)))=(fun t=> -(w+t)*kernel sup w t):=by funext t;unfold kernel;grind
 rw[e] at h
 exact h
theorem kernel_zero (sup:SupExists (K:=K))(w:K):kernel sup w 0=1:=by
 unfold kernel
 have e: -(w*0+(0:K)*0/2)=0:=by grind
 rw[e,exp_zero]
theorem exp_ge_linear (sup:SupExists (K:=K))(x:K)(hx:0≤x):1+x≤expReal sup x:=by
 rw[exp_nonneg_argument sup x hx]
 exact R141MarkedOccupancy.partition_ge_linear sup x hx
theorem kernel_positive (sup:SupExists (K:=K))(w t:K):0<kernel sup w t:=exp_positive sup _
theorem kernel_bound (sup:SupExists (K:=K))(w t:K)(hw:0≤w)(ht:0≤t):
 kernel sup w t≤1∧(t*t/2)*kernel sup w t≤1:=by
 let u:=w*t+t*t/2
 have hwt:=OrderedRing.mul_nonneg hw ht
 have htt:=OrderedRing.mul_nonneg ht ht
 have hu:0≤u:=by unfold u;grind
 have h:=exp_ge_linear sup u hu
 have hPos:=kernel_positive sup w t
 have hEq:kernel sup w t=(expReal sup u)⁻¹:=exp_neg sup u
 have hne:expReal sup u≠0:=by have h:=exp_positive sup u;grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤kernel sup w t by grind)
 have hCancel:expReal sup u*kernel sup w t=1:=by rw[hEq];grind
 rw[hCancel] at h1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show (1:K)≤1+u by grind) (show 0≤kernel sup w t by grind)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show t*t/2≤1+u by unfold u;grind) (show 0≤kernel sup w t by grind)
 grind
theorem kernel_tail_zero (sup:SupExists (K:=K))(w:K)(hw:0≤w):
 TailZero (kernel sup w)∧TailZero (fun t=>t*kernel sup w t):=by
 have combined:∀eps,0<eps→∃T,0≤T∧∀t,T≤t→Bound eps (kernel sup w t)∧Bound eps (t*kernel sup w t):=by
   intro eps he
   let T:=1+2*eps⁻¹
   have hi:0<eps⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
   have hne:eps≠0:=by grind
   have hT:0≤T:=by unfold T;grind
   refine ⟨T,hT,?_⟩
   intro t ht
   have ht1:1≤t:=by unfold T at ht;grind
   have ht0:0≤t:=by grind
   have he2:=OrderedRing.mul_le_mul_of_nonneg_right (show 2*eps⁻¹≤t by unfold T at ht;grind) (show 0≤eps by grind)
   have e1:2*eps⁻¹*eps=2:=by grind
   rw[e1] at he2
   have hK:=kernel_positive sup w t
   have hk:=kernel_bound sup w t hw ht0
   have htK:=OrderedRing.mul_nonneg ht0 (show 0≤kernel sup w t by grind)
   have htk2:t*(t*kernel sup w t)≤2:=by
     have h3:=OrderedRing.mul_le_mul_of_nonneg_left hk.2 (show 0≤(2:K) by grind)
     grind
   have et:eps*t≥2:=by grind
   have hKeps:t*kernel sup w t≤eps:=by
     by_cases hc:t*kernel sup w t≤eps
     · exact hc
     · have hc':eps<t*kernel sup w t:=by grind
       have hmul:=OrderedRing.mul_lt_mul_of_pos_left hc' (show 0<t by grind)
       grind
   have hK1:=OrderedRing.mul_le_mul_of_nonneg_right ht1 (show 0≤kernel sup w t by grind)
   unfold Bound
   exact ⟨by grind,by grind⟩
 refine ⟨?_,?_⟩
 · intro eps he
   obtain ⟨T,hT,h⟩:=combined eps he
   exact ⟨T,hT,fun t ht=>(h t ht).1⟩
 · intro eps he
   obtain ⟨T,hT,h⟩:=combined eps he
   exact ⟨T,hT,fun t ht=>(h t ht).2⟩
end R141GaussianIntegral
#print axioms R141GaussianIntegral.kernel_derivative
#print axioms R141GaussianIntegral.kernel_tail_zero

namespace R141GaussianIntegral
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential R141ScalarCalculus
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def linearKernel (sup:SupExists (K:=K))(w t:K):K:=expReal sup (-(w*t))
theorem linear_kernel_derivative (sup:SupExists (K:=K))(w:K):
 Derivative (linearKernel sup w) (fun t=> -w*linearKernel sup w t):=by
 have h:=derivative_linear (-w) 0
 have f:(fun t=> -w*t+0)=(fun t=> -(w*t)):=by funext t;grind
 rw[f] at h
 have hh:=derivative_chain _ _ (expReal sup) (expReal sup) h (derivative_exp sup)
 have e:(fun t=>expReal sup (-(w*t)) * -w)=(fun t=> -w*linearKernel sup w t):=by funext t;unfold linearKernel;grind
 rw[e] at hh
 exact hh
theorem linear_tail_derivative (sup:SupExists (K:=K))(w:K):
 Derivative (fun t=>(1+w*t)*linearKernel sup w t) (fun t=> -(w*w*t)*linearKernel sup w t):=by
 have h:=derivative_linear w 1
 have e:(fun t=>w*t+1)=(fun t=>1+w*t):=by funext t;grind
 rw[e] at h
 have hh:=derivative_mul _ _ _ _ h (linear_kernel_derivative sup w)
 have g:(fun t=>w*linearKernel sup w t+(1+w*t)*(-w*linearKernel sup w t))=
   (fun t=> -(w*w*t)*linearKernel sup w t):=by funext t;grind
 rwa[g] at hh
theorem exp_quadratic_lower (sup:SupExists (K:=K))(u:K)(hu:0≤u):
 (1+u)*(1+u)≤4*expReal sup u:=by
 have h1:=exp_ge_linear sup (u/2) (by grind)
 have hp:0≤1+u/2:=by grind
 have hE:0≤expReal sup (u/2):=by have h:=exp_positive sup (u/2);grind
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 hp
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h1 hE
 have h4:(1+u/2)*(1+u/2)≤expReal sup (u/2)*expReal sup (u/2):=by grind
 have hh:=exp_add sup (u/2) (u/2)
 have e:u/2+u/2=u:=by grind
 rw[e] at hh
 rw[←hh] at h4
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left h4 (show 0≤(4:K) by grind)
 grind
theorem linear_tail_zero (sup:SupExists (K:=K))(w:K)(hw:0<w):
 TailZero (fun t=>(1+w*t)*linearKernel sup w t):=by
 intro eps he
 let T:=4*(eps*w)⁻¹
 have hEW:0<eps*w:=OrderedRing.mul_pos he hw
 have hI:0<(eps*w)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hEW
 have hNE:eps*w≠0:=by grind
 have hT:0≤T:=by unfold T;grind
 refine ⟨T,hT,?_⟩
 intro t ht
 let u:=w*t
 have ht0:0≤t:=by grind
 have hu:0≤u:=OrderedRing.mul_nonneg (by grind) ht0
 have hMu:=OrderedRing.mul_le_mul_of_nonneg_left ht (show 0≤eps*w by grind)
 have heq:eps*w*T=4:=by unfold T;grind
 rw[heq] at hMu
 have huE:4≤eps*(1+u):=by unfold u;grind
 have hE:=exp_quadratic_lower sup u hu
 have hp:=exp_positive sup u
 have hP:=exp_positive sup (-u)
 have hEc:expReal sup u*expReal sup (-u)=1:=by rw[exp_neg];grind
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hE (show 0≤expReal sup (-u) by grind)
 have hBound:(1+u)*((1+u)*expReal sup (-u))≤4:=by grind
 have hPos:0≤(1+u)*expReal sup (-u):=OrderedRing.mul_nonneg (by grind) (by grind)
 have hU:(1+u)*expReal sup (-u)≤eps:=by
   by_cases h:(1+u)*expReal sup (-u)≤eps
   · exact h
   · have h' :eps<(1+u)*expReal sup (-u):=by grind
     have hh:=OrderedRing.mul_lt_mul_of_pos_left h' (show 0<1+u by grind)
     grind
 unfold linearKernel Bound
 change -eps≤(1+u)*expReal sup (-u)∧(1+u)*expReal sup (-u)≤eps
 exact ⟨by grind,hU⟩
theorem kernel_le_linear (sup:SupExists (K:=K))(w t:K)(_hw:0≤w)(ht:0≤t):
 kernel sup w t≤linearKernel sup w t:=by
 unfold kernel linearKernel
 apply exp_monotone
 have h:=OrderedRing.mul_nonneg ht ht
 grind
theorem kernel_t_derivative (sup:SupExists (K:=K))(w:K):
 Derivative (fun t=>t*kernel sup w t) (fun t=>(1-t*(w+t))*kernel sup w t):=by
 have h:=derivative_linear (1:K) 0
 have e:(fun t=>(1:K)*t+0)=(fun t=>t):=by funext t;grind
 rw[e] at h
 have hh:=derivative_mul _ _ _ _ h (kernel_derivative sup w)
 have e':(fun t=>1*kernel sup w t+t*(-(w+t)*kernel sup w t))=
   (fun t=>(1-t*(w+t))*kernel sup w t):=by funext t;grind
 rwa[e'] at hh
end R141GaussianIntegral
#print axioms R141GaussianIntegral.linear_tail_derivative
#print axioms R141GaussianIntegral.linear_tail_zero
#print axioms R141GaussianIntegral.kernel_t_derivative

namespace R141GaussianIntegral
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential R141ScalarCalculus
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def unitInterval (t:K):K:=open Classical in if t≤1 then 1 else 0
-- Restricted improper integral over [0,∞). No Gaussian identities are fields.
structure TailIntegral (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] where
 valid:(K→K)→Prop
 I:(K→K)→K
 add:∀f g,valid f→valid g→valid (fun t=>f t+g t)
 scale:∀c f,valid f→valid (fun t=>c*f t)
 linear_add:∀f g,valid f→valid g→I (fun t=>f t+g t)=I f+I g
 linear_scale:∀c f,valid f→I (fun t=>c*f t)=c*I f
 nonneg:∀f,valid f→(∀t,0≤t→0≤f t)→0≤I f
 monotone:∀f g,valid f→valid g→(∀t,0≤t→f t≤g t)→I f≤I g
 ftc:∀F D,Derivative F D→TailZero F→valid D→I D= -F 0
 indicator_valid:valid unitInterval
 indicator_one:I unitInterval=1

theorem gaussian_tail_first_moments (sup:SupExists (K:=K))(P:TailIntegral K)(w:K)(hw:0≤w)
 (hk:P.valid (kernel sup w))(htk:P.valid (fun t=>t*kernel sup w t))
 (hl:0<w→P.valid (fun t=>t*linearKernel sup w t)):
 let a:=P.I (kernel sup w);let b:=P.I (fun t=>t*kernel sup w t)
 0≤a∧a≤2∧0≤b∧w*a+b=1∧w*w*b≤1:=by
 let a:=P.I (kernel sup w)
 let b:=P.I (fun t=>t*kernel sup w t)
 have ha:0≤a:=P.nonneg _ hk (fun t _=>by have h:=kernel_positive sup w t;grind)
 have hb:0≤b:=P.nonneg _ htk (fun t ht=>OrderedRing.mul_nonneg ht (by have h:=kernel_positive sup w t;grind))
 have ht:=P.add _ _ (P.scale w _ hk) htk
 have hEq:(fun t=> -(w+t)*kernel sup w t)=(fun t=> (-1:K)*(w*kernel sup w t+t*kernel sup w t)):=by funext t;grind
 have hd:P.valid (fun t=> -(w+t)*kernel sup w t):=by rw[hEq];exact P.scale (-1) _ ht
 have h:=P.ftc _ _ (kernel_derivative sup w) (kernel_tail_zero sup w hw).1 hd
 rw[hEq, P.linear_scale (-1) _ ht,P.linear_add _ _ (P.scale w _ hk) htk,P.linear_scale w _ hk,kernel_zero] at h
 have hid:w*a+b=1:=by unfold a b;grind
 have hwA:=OrderedRing.mul_nonneg hw ha
 have hb1:b≤1:=by grind
 have hA:=P.monotone (kernel sup w) (fun t=>unitInterval t+t*kernel sup w t) hk
     (P.add _ _ P.indicator_valid htk) (by
       intro t ht
       have hK:=kernel_positive sup w t
       have hK1:kernel sup w t≤1:=(kernel_bound sup w t hw ht).1
       have hTk:=OrderedRing.mul_nonneg ht (show 0≤kernel sup w t by grind)
       unfold unitInterval
       by_cases he:t≤1
       · rw[if_pos he];grind
       · rw[if_neg he]
         have hT:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤t by grind) (show 0≤kernel sup w t by grind)
         grind)
 rw[P.linear_add _ _ P.indicator_valid htk,P.indicator_one] at hA
 have ha2:a≤2:=by unfold a b at *;grind
 have hWB:w*w*b≤1:=by
   by_cases h0:w=0
   · rw[h0];grind
   · have hp:0<w:=by grind
     have hlv:=hl hp
     have hL:P.valid (fun t=> -(w*w*t)*linearKernel sup w t):=by
       have e:(fun t=> -(w*w*t)*linearKernel sup w t)=(fun t=> -(w*w)*(t*linearKernel sup w t)):=by funext t;grind
       rw[e];exact P.scale _ _ hlv
     have h:=P.ftc _ _ (linear_tail_derivative sup w) (linear_tail_zero sup w hp) hL
     have e:(fun t=> -(w*w*t)*linearKernel sup w t)=(fun t=> -(w*w)*(t*linearKernel sup w t)):=by funext t;grind
     rw[e,P.linear_scale _ _ hlv] at h
     have e0:linearKernel sup w 0=1:=by
       unfold linearKernel
       have e': -(w*0)=0:=by grind
       rw[e',exp_zero]
     rw[e0] at h
     have hh:w*w*P.I (fun t=>t*linearKernel sup w t)=1:=by grind
     have hcmp:=P.monotone (fun t=>t*kernel sup w t) (fun t=>t*linearKernel sup w t) htk hlv
       (fun t ht=>OrderedRing.mul_le_mul_of_nonneg_left (kernel_le_linear sup w t hw ht) ht)
     have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hcmp (OrderedRing.mul_nonneg hw hw)
     unfold b;grind
 exact ⟨ha,ha2,hb,hid,hWB⟩

theorem gaussian_base_moments (sup:SupExists (K:=K))(P:TailIntegral K)
 (hk:P.valid (kernel sup 0))(htk:P.valid (fun t=>t*kernel sup 0 t))
 (httk:P.valid (fun t=>t*t*kernel sup 0 t)):
 let a:=P.I (kernel sup 0)
 P.I (fun t=>t*kernel sup 0 t)=1∧P.I (fun t=>t*t*kernel sup 0 t)=a∧1≤a∧a≤2:=by
 let a:=P.I (kernel sup 0)
 have m:=gaussian_tail_first_moments sup P 0 (by grind) hk htk (fun hp=>False.elim (by grind))
 have hb:P.I (fun t=>t*kernel sup 0 t)=1:=by
   have h:=m.2.2.2.1
   grind
 have hDD:(fun t=>(1-t*(0+t))*kernel sup 0 t)=(fun t=>kernel sup 0 t+(-1:K)*(t*t*kernel sup 0 t)):=by funext t;grind
 have hDF:P.valid (fun t=>(1-t*(0+t))*kernel sup 0 t):=by
   rw[hDD];exact P.add _ _ hk (P.scale (-1) _ httk)
 have h:=P.ftc _ _ (kernel_t_derivative sup 0) (kernel_tail_zero sup 0 (by grind)).2 hDF
 rw[hDD,P.linear_add _ _ hk (P.scale (-1) _ httk),P.linear_scale _ _ httk,kernel_zero] at h
 have h2:P.I (fun t=>t*t*kernel sup 0 t)=a:=by unfold a;grind
 have hc:=P.monotone (fun t=>2*(t*kernel sup 0 t)) (fun t=>t*t*kernel sup 0 t+kernel sup 0 t)
    (P.scale 2 _ htk) (P.add _ _ httk hk) (by
      intro t ht
      have hp:=kernel_positive sup 0 t
      have hsq:0≤(t-1)*(t-1):=by rw[←mag_sq];exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)
      have hmul:=OrderedRing.mul_nonneg hsq (show 0≤kernel sup 0 t by grind)
      grind)
 rw[P.linear_scale _ _ htk,P.linear_add _ _ httk hk,hb,h2] at hc
 have hA:1≤a:=by unfold a at *;grind
 exact ⟨hb,h2,hA,m.2.1⟩
end R141GaussianIntegral
#print axioms R141GaussianIntegral.gaussian_tail_first_moments
#print axioms R141GaussianIntegral.gaussian_base_moments

