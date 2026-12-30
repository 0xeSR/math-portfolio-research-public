import SmartTorus
namespace SmartScaling
open Lean.Grind SmartTorus
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem positive_product_bound (a b A B s:K)(hA:0<A)(hB:0<B)(hs:0<s)(hsq:s*s=A*B)
 (h:∀t:K,0<t→2*t*s≤a*A+t*t*b*B):0<a∧0<b∧1≤a*b:=by
 have ha:0<a:=by
   by_cases ha:0<a
   · exact ha
   · let d:=absK (b*B)+1
     have habs:=abs_bound (b*B)
     have hd:0<d:=by unfold d;grind
     let t:=s/d
     have ht:0<t:=SmartTight.positive_div s d hs hd
     have htd:t*d=s:=by unfold t;grind
     have hbd:b*B≤d:=by unfold d;grind
     have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hbd (by grind:0≤t)
     have hMul':=OrderedRing.mul_le_mul_of_nonneg_left hMul (by grind:0≤t)
     have haa:=OrderedRing.mul_nonneg (by grind:0≤-a) (by grind:0≤A)
     have hpos:=OrderedRing.mul_pos ht hs
     have hh:=h t ht
     have hbound:t*t*b*B≤t*s:=by
       calc
         t*t*b*B = t*(t*(b*B)) := by grind
         _ ≤ t*(t*d) := hMul'
         _ = t*s := by rw[htd]
     have haa':a*A≤0:=by grind
     grind only
 have hb:0<b:=by
   by_cases hb:0<b
   · exact hb
   · have hp:=OrderedRing.mul_pos ha hA
     let t:K:=(a*A+1)/s
     have ht:0<t:=SmartTight.positive_div _ _ (by grind) hs
     have hts:t*s=a*A+1:=by unfold t;grind
     have hq:=SmartTight.sq_nonneg t
     have hbb:=OrderedRing.mul_nonneg (by grind:0≤-b) (by grind:0≤B)
     have hbb':=OrderedRing.mul_nonneg hq hbb
     have hh:=h t ht
     have hbterm:t*t*b*B≤0:=by grind
     grind only
 refine ⟨ha,hb,?_⟩
 have hbB:=OrderedRing.mul_pos hb hB
 let t:=s/(b*B)
 have ht:0<t:=SmartTight.positive_div _ _ hs hbB
 have hts:t*(b*B)=s:=by unfold t;grind
 have hh:=h t ht
 have hterm:t*t*b*B=t*s:=by calc
   t*t*b*B=t*(t*(b*B)):=by grind
   _=t*s:=by rw[hts]
 rw[hterm] at hh
 have hh':t*s≤a*A:=by grind only
 have hprod:=OrderedRing.mul_le_mul_of_nonneg_right hh' (by grind:0≤b*B)
 have heq:(t*s)*(b*B)=A*B:=by grind
 rw[heq] at hprod
 have hAB:=OrderedRing.mul_pos hA hB
 by_cases hle:1≤a*b
 · exact hle
 · have hbad:=OrderedRing.mul_lt_mul_of_pos_right (a:=a*b) (b:=1) (by grind) hAB
   grind
theorem abs_product (a b P Q:K)(_hP:0≤P)(hQ:0≤Q)(ha:absK a≤P)(hb:absK b≤Q):-(a*b)≤P*Q:=by
 have hA:=abs_bound a;have hB:=abs_bound b
 by_cases h0:0≤a
 · have h1:=OrderedRing.mul_le_mul_of_nonneg_left hB.2.2 h0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb h0
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right hA.2.1 hQ
   have h4:=OrderedRing.mul_le_mul_of_nonneg_right ha hQ
   grind
 · have ha0:0≤ -a:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hB.2.1 ha0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb ha0
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right hA.2.2 hQ
   have h4:=OrderedRing.mul_le_mul_of_nonneg_right ha hQ
   grind
theorem from_five (α β lam Lam m A B P Q T w₁ w₂ ω c aRoot bRoot pRoot qRoot:K)
 (hlam:0<lam)(hLam:lam≤Lam)(hm:0≤m)
 (haRoot:0<aRoot)(hbRoot:0<bRoot)(hpRoot:0<pRoot)(hqRoot:0<qRoot)
 (haSq:aRoot*aRoot=A)(hbSq:bRoot*bRoot=B)(hpSq:pRoot*pRoot=P)(hqSq:qRoot*qRoot=Q)
 (hAP:A≤Lam*P)(hBQ:B≤Lam*Q)
 (hT1:m*lam+w₁*w₁/A≤T)(hT2:m*lam+w₂*w₂/B≤T)
 (hω:absK ω≤w₁*w₂)(hc:absK c≤pRoot*qRoot)
 (h5:∀t:K,0<t→2*t*(aRoot*bRoot)+(P+t*t*Q)*T+2*t*c*(ω/(aRoot*bRoot))≤(1+α)*A+t*t*((1+β)*B)):
 0<1+α-m*lam/Lam∧0<1+β-m*lam/Lam∧1≤(1+α-m*lam/Lam)*(1+β-m*lam/Lam):=by
 have hLp:0<Lam:=by grind
 have hA:0<A:=by have h:=OrderedRing.mul_pos haRoot haRoot;grind
 have hB:0<B:=by have h:=OrderedRing.mul_pos hbRoot hbRoot;grind
 have hP:0<P:=by have h:=OrderedRing.mul_pos hpRoot hpRoot;grind
 have hQ:0<Q:=by have h:=OrderedRing.mul_pos hqRoot hqRoot;grind
 have hs:=OrderedRing.mul_pos haRoot hbRoot
 have hsq:(aRoot*bRoot)*(aRoot*bRoot)=A*B:=by grind
 let k:=m*lam/Lam
 have hk:0≤k:=by
   have hi:=SmartTight.positive_inv Lam hLp
   have hm1:=OrderedRing.mul_nonneg hm (by grind:0≤lam)
   have hh:=OrderedRing.mul_nonneg hm1 (by grind:0≤Lam⁻¹)
   unfold k;grind
 apply positive_product_bound (1+α-k) (1+β-k) A B (aRoot*bRoot) hA hB hs hsq
 intro t ht
 let u:=pRoot*(w₁/aRoot)
 let v:=t*qRoot*(w₂/bRoot)
 have hu:u*u=P*(w₁*w₁/A):=by unfold u;grind
 have hv:v*v=t*t*Q*(w₂*w₂/B):=by unfold v;grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hT1 (by grind:0≤P)
 have htQ:=OrderedRing.mul_nonneg (SmartTight.sq_nonneg t) (by grind:0≤Q)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hT2 htQ
 have h1':P*(m*lam)+u*u≤P*T:=by grind
 have h2':t*t*Q*(m*lam)+v*v≤t*t*Q*T:=by grind
 have hww:0≤w₁*w₂:=by have h:=abs_bound ω;grind
 have hpp:0≤pRoot*qRoot:=by have h:=OrderedRing.mul_pos hpRoot hqRoot;grind
 have habs:=abs_product c ω (pRoot*qRoot) (w₁*w₂) hpp hww hc hω
 have hcoef:0≤2*t/(aRoot*bRoot):=by have hh:=SmartTight.positive_div (2*t) (aRoot*bRoot) (by grind) hs;grind
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left habs hcoef
 have hcross:-(2*t*c*(ω/(aRoot*bRoot)))≤2*u*v:=by
   have he:(2*t/(aRoot*bRoot))*(pRoot*qRoot*(w₁*w₂))=2*u*v:=by unfold u v;grind
   rw[he] at hmul
   grind
 have huv:=SmartTight.sq_nonneg (u-v)
 have htrace:(P+t*t*Q)*(m*lam)≤(P+t*t*Q)*T+2*t*c*(ω/(aRoot*bRoot)):=by grind
 have hk1:=OrderedRing.mul_le_mul_of_nonneg_left hAP hk
 have hk2:=OrderedRing.mul_le_mul_of_nonneg_left hBQ hk
 have hkP:k*A≤P*(m*lam):=by
   have htmp:k*(Lam*P)=P*(m*lam):=by unfold k;grind
   rw[htmp] at hk1
   exact hk1
 have hkQ:k*B≤Q*(m*lam):=by
   have htmp:k*(Lam*Q)=Q*(m*lam):=by unfold k;grind
   rw[htmp] at hk2
   exact hk2
 have hkQt:=OrderedRing.mul_le_mul_of_nonneg_left hkQ (SmartTight.sq_nonneg t)
 have hh:=h5 t ht
 grind
theorem not_both_small (α β k:K)(_ha:0<1+α-k)(hb:0<1+β-k)(h:1≤(1+α-k)*(1+β-k)):k≤α∨k≤β:=by
 by_cases ha':k≤α
 · exact Or.inl ha'
 · by_cases hb':k≤β
   · exact Or.inr hb'
   · have hh:=OrderedRing.mul_lt_mul_of_pos_right (a:=1+α-k) (b:=1) (by grind) hb
     grind
theorem opposite_or_zero_plane (α β:K)(_ha:0<1+α)(hb:0<1+β)(h:(1+α)*(1+β)=1):
 (α=0∧β=0)∨(0<α∧β<0)∨(α<0∧0<β):=by
 by_cases h0:α=0
 · rw[h0] at h
   exact Or.inl ⟨h0,by grind⟩
 · by_cases hn:0<α
   · right;left
     refine ⟨hn,?_⟩
     by_cases hh:β<0
     · exact hh
     · have hprod:=OrderedRing.mul_nonneg (by grind:0≤α) (by grind:0≤β)
       grind
   · right;right
     refine ⟨by grind,?_⟩
     by_cases hh:0<β
     · exact hh
     · have hprod:=OrderedRing.mul_lt_mul_of_pos_right (a:=1+α) (b:=1) (by grind) hb
       grind
structure Mat2 where
 a:K
 b:K
 c:K
 d:K
def symmetric (M:Mat2 (K:=K)):Prop:=M.b=M.c
def det (M:Mat2 (K:=K)):K:=M.a*M.d-M.b*M.c
def product (M N:Mat2 (K:=K)):Mat2 (K:=K):=⟨M.a*N.a+M.b*N.c,M.a*N.b+M.b*N.d,M.c*N.a+M.d*N.c,M.c*N.b+M.d*N.d⟩
def scale (a:K)(M:Mat2 (K:=K)):Mat2 (K:=K):=⟨a*M.a,a*M.b,a*M.c,a*M.d⟩
def transpose (M:Mat2 (K:=K)):Mat2 (K:=K):=⟨M.a,M.c,M.b,M.d⟩
def inv (M:Mat2 (K:=K)):Mat2 (K:=K):=scale (det M)⁻¹ ⟨M.d,-M.b,-M.c,M.a⟩
def J:Mat2 (K:=K):=⟨0,-1,1,0⟩
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Mat2_ext (M N:Mat2 (K:=K))(ha:M.a=N.a)(hb:M.b=N.b)(hc:M.c=N.c)(hd:M.d=N.d):M=N:=by cases M;cases N;congr
theorem inv_adjugate (M:Mat2 (K:=K))(h:symmetric M):inv M=scale (det M)⁻¹ (product (product (transpose J) M) J):=by
 unfold symmetric at h
 apply Mat2_ext <;> simp [inv,scale,product,transpose,J] <;> grind
theorem rotated_inverse (M:Mat2 (K:=K))(h:symmetric M):scale (-1) (product (product (transpose J) (inv M)) J)=scale (-(det M)⁻¹) M:=by
 unfold symmetric at h
 apply Mat2_ext <;> simp [inv,scale,product,transpose,J] <;> grind
theorem planar_transform (F:Mat2 (K:=K)→K)(hom:∀t M,0<t→F (scale t M)=t*F M)(M:Mat2 (K:=K))(h:symmetric M)(hd:det M<0)(hF:F M=0):
 F (scale (-1) (product (product (transpose J) (inv M)) J))=0:=by
 have hi:=SmartTight.positive_inv (-(det M)) (by grind)
 have hneg:-(det M)⁻¹=(-det M)⁻¹:=by grind
 rw[rotated_inverse M h,hom _ _ (by rw[hneg];exact hi),hF]
 grind
theorem exponent_transform (α:K)(ha:0<1+α):0<1+(-α/(1+α))∧(1+α)*(1+(-α/(1+α)))=1:=by
 have hi:=SmartTight.positive_inv (1+α) ha
 have he:1+(-α/(1+α))=(1+α)⁻¹:=by grind
 rw[he];exact ⟨hi,by grind⟩
#print axioms SmartScaling.from_five
#print axioms SmartScaling.planar_transform
#print axioms SmartScaling.exponent_transform
end Field
end SmartScaling
