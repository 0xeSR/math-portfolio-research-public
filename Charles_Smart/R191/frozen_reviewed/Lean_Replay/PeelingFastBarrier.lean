import SmartPeeling
import PeelingChargeBudget
namespace PeelingFastBarrier
open Lean.Grind SmartPeeling PeelingChargeBudget
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def CubeRootData (root:K→K):Prop:=∀z:K,0≤z→0≤root z∧cube (root z)=z
theorem root_pos (root:K→K)(h:CubeRootData root)(z:K)(hz:0<z):0<root z:=by
 obtain ⟨h1,h2⟩:=h z (by grind)
 by_cases hp:0<root z
 · exact hp
 · have hx:root z=0:=by grind
   unfold cube at h2
   rw[hx] at h2;grind
def Y (top x y:K):K:=(top-y)/(1+x*x)
noncomputable def zeta (root:K→K)(a s z:K):K:=
 (3/2)*root (5*a*a)*root (z*z)+(4*root (5/s)/(s*s))*cube (posPart (z-s))
noncomputable def slope (root:K→K)(a s z:K):K:=
 root (5*a*a)/(root z)+3*(4*root (5/s)/(s*s))*posPart (z-s)*posPart (z-s)

theorem sq_nonneg (a:K):0≤a*a:=by
 by_cases h:0≤a
 · exact OrderedRing.mul_nonneg h h
 · have h1:=OrderedRing.mul_nonneg (show 0≤-a by grind) (show 0≤-a by grind)
   grind
theorem pospart_nonneg (a:K):0≤posPart a:=by unfold posPart;split <;> grind
omit [LT K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pospart_zero (a:K)(h:a≤0):posPart a=0:=by
 unfold posPart;split <;> grind
theorem div_pos (a b:K)(ha:0<a)(hb:0<b):0<a/b:=by
 have hi:0<b⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hb
 have h:=OrderedRing.mul_pos ha hi
 grind
theorem div_nonneg (a b:K)(ha:0≤a)(hb:0<b):0≤a/b:=by
 have hi:0<b⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hb
 have h:=OrderedRing.mul_nonneg ha (show 0≤b⁻¹ by grind)
 grind

theorem zeta_nonneg (root:K→K)(h:CubeRootData root)(a s z:K)(hs:0<s):
 0≤zeta root a s z:=by
 have ha:0≤5*a*a:=by have:=OrderedRing.mul_nonneg (show (0:K)≤5 by grind) (sq_nonneg a);grind
 have h1:0≤root (5*a*a):=(h _ ha).1
 have h2:0≤root (z*z):=(h _ (sq_nonneg z)).1
 have h3:0<5/s:=div_pos _ _ (by grind) hs
 have h4:0≤root (5/s):=(h _ (by grind)).1
 have hss:0<s*s:=OrderedRing.mul_pos hs hs
 have hm:0≤4*root (5/s)/(s*s):=div_nonneg _ _ (by have:=OrderedRing.mul_nonneg (show (0:K)≤4 by grind) h4;grind) hss
 have hp:=pospart_nonneg (z-s)
 have hpp:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hp hp) hp
 have hM:=OrderedRing.mul_nonneg hm hpp
 have hB:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show (0:K)≤3/2 by grind) h1) h2
 unfold zeta cube;grind

theorem zeta_small (root:K→K)(h:CubeRootData root)(a s z b:K)
 (hs:0<s)(hz:0≤z)(hzs:z≤s)(hb:0≤b)(hB:cube b=a*a*s*s):
 zeta root a s z≤3*b:=by
 have h5:0≤5*a*a:=by have:=OrderedRing.mul_nonneg (show (0:K)≤5 by grind) (sq_nonneg a);grind
 have h1:=h (5*a*a) h5
 have h2:=h (z*z) (sq_nonneg z)
 have h3:=pospart_zero (z-s) (by grind)
 unfold zeta
 rw[h3]
 have hZ:cube (0:K)=0:=by unfold cube;grind
 rw[hZ]
 have he:(3/2)*root (5*a*a)*root (z*z)+4*root (5/s)/(s*s)*0=(3/2)*root (5*a*a)*root (z*z):=by grind
 rw[he]
 apply cube_reflect _ _ (by have:=OrderedRing.mul_nonneg (show (0:K)≤3 by grind) hb;grind)
 have hz2: z*z≤s*s:=by
   have hp:=OrderedRing.mul_le_mul_of_nonneg_right hzs hz
   have hq:=OrderedRing.mul_le_mul_of_nonneg_left hzs (show 0≤s by grind)
   grind
 have hA:=OrderedRing.mul_le_mul_of_nonneg_right hz2 (sq_nonneg a)
 have hC:=OrderedRing.mul_le_mul_of_nonneg_left hA (show (0:K)≤135/8 by grind)
 have hD:=OrderedRing.mul_le_mul_of_nonneg_right (show (135:K)/8≤27 by grind)
   (show 0≤a*a*s*s by have:=OrderedRing.mul_nonneg (sq_nonneg a) (sq_nonneg s);grind)
 have hEq:cube ((3/2)*root (5*a*a)*root (z*z))=(135/8)*a*a*z*z:=by
   have he:cube ((3/2)*root (5*a*a)*root (z*z))= (27/8)*cube (root (5*a*a))*cube (root (z*z)):=by unfold cube;grind
   rw[he,h1.2,h2.2];grind
 have hbEq:cube (3*b)=27*a*a*s*s:=by
   have he:cube (3*b)=27*cube b:=by unfold cube;grind
   rw[he,hB];grind
 rw[hEq,hbEq]
 grind

theorem slope_positive (root:K→K)(h:CubeRootData root)(a s z:K)(ha:0<a)(hs:0<s)(hz:0<z):
 0<slope root a s z:=by
 have ha5:0<5*a*a:=by have:=OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:K)<5 by grind) ha) ha;grind
 have hr:=root_pos root h _ ha5
 have hrz:=root_pos root h _ hz
 have hA:=div_pos _ _ hr hrz
 have hS:=div_pos (5:K) s (by grind) hs
 have hM:=div_pos (4*root (5/s)) (s*s) (OrderedRing.mul_pos (by grind) (root_pos root h _ hS)) (OrderedRing.mul_pos hs hs)
 have hp:=pospart_nonneg (z-s)
 have hh:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show (0:K)≤3 by grind) (show 0≤4*root (5/s)/(s*s) by grind)) hp) hp
 unfold slope;grind

theorem slope_local_lower (root:K→K)(h:CubeRootData root)(a s z:K)(ha:0<a)(hs:0<s)(hz:0<z):
 5*a*a≤cube (slope root a s z)*z:=by
 have ha5:0<5*a*a:=by have:=OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:K)<5 by grind) ha) ha;grind
 have hr:=root_pos root h _ ha5
 have hrz:=root_pos root h _ hz
 have hA:=div_pos _ _ hr hrz
 have hrC:root z*(root z)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hS:=div_pos (5:K) s (by grind) hs
 have hM:=div_pos (4*root (5/s)) (s*s) (OrderedRing.mul_pos (by grind) (root_pos root h _ hS)) (OrderedRing.mul_pos hs hs)
 have hp:=pospart_nonneg (z-s)
 have hh:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show (0:K)≤3 by grind) (show 0≤4*root (5/s)/(s*s) by grind)) hp) hp
 have hcmp:root (5*a*a)/root z≤slope root a s z:=by unfold slope;grind
 have hc:=cube_mono _ _ (by grind) hcmp
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hc (show 0≤z by grind)
 have hr1: cube (root (5*a*a))=5*a*a:=(h _ (by grind)).2
 have hr2:cube (root z)=z:=(h _ (by grind)).2
 have he:cube (root (5*a*a)/root z)*z=5*a*a:=by
   have hEq:(root (5*a*a)/root z)*root z=root (5*a*a):=Field.div_mul_cancel (by grind)
   have hCube:cube (root (5*a*a)/root z)*cube (root z)=cube ((root (5*a*a)/root z)*root z):=by unfold cube;grind
   rw[hr2,hEq,hr1] at hCube
   exact hCube
 rwa[he] at hm

theorem slope_global_lower (root:K→K)(h:CubeRootData root)(a s z:K)(ha:0<a)(hs:0<s)(hz:0<z)
 (hfar:3*s/2≤z):5≤cube (slope root a s z)*z:=by
 have ha5:0<5*a*a:=by have:=OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:K)<5 by grind) ha) ha;grind
 have hr:=root_pos root h _ ha5
 have hrz:=root_pos root h _ hz
 have hA:=div_pos _ _ hr hrz
 have hS:=div_pos (5:K) s (by grind) hs
 have hR:=root_pos root h _ hS
 let M:=4*root (5/s)/(s*s)
 have hM:0<M:=div_pos _ _ (OrderedRing.mul_pos (by grind) hR) (OrderedRing.mul_pos hs hs)
 have hz1:0≤z-s:=by grind
 have hp:posPart (z-s)=z-s:=posPart_pos _ hz1
 have hsq:(s/2)*(s/2)≤(z-s)*(z-s):=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show s/2≤z-s by grind) (show 0≤s/2 by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show s/2≤z-s by grind) hz1
   grind
 have hcmp:=OrderedRing.mul_le_mul_of_nonneg_left hsq (show 0≤M by grind)
 have hcan:(s*s)*(s*s)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hEq:M*((s/2)*(s/2))=root (5/s):=by
   unfold M
   grind
 rw[hEq] at hcmp
 have hL:root (5/s)≤slope root a s z:=by
   unfold slope
   rw[hp]
   change root (5/s)≤root (5*a*a)/root z+3*M*(z-s)*(z-s)
   have h2:=OrderedRing.mul_nonneg (show (0:K)≤M by grind) (sq_nonneg (z-s))
   grind
 have hC:=cube_mono _ _ (by grind) hL
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hC (show 0≤z by grind)
 rw[(h _ (by grind:0≤5/s)).2] at h1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show s≤z by grind) (show 0≤5/s by grind)
 have hE:(5/s)*s=5:=Field.div_mul_cancel (by grind)
 grind


theorem strict_at_barrier (root:K→K)(hRoot:CubeRootData root)(a s z x f px py xx xy yy beta2:K)
 (ha:0<a)(hs:0<s)(hz:0<z)(hx:-1≤x∧x≤1)(hf:0≤f∧f≤1)
 (hlocal:z<3*s/2→f≤a)
 (hY1:py*(-(1+x*x))=1)(hY2:px+(-2*x*z)*py=0)
 (hY3:xx+2*(-2*x*z)*xy+(-2*x*z)*(-2*x*z)*yy+py*(-2*z)=0):
 f*f<peel ((slope root a s z)*px) ((slope root a s z)*py)
 ((slope root a s z)*xx+beta2*px*px)
 ((slope root a s z)*xy+beta2*px*py)
 ((slope root a s z)*yy+beta2*py*py):=by
 have hP:=graph_fast_barrier x z px py xx xy yy hx hz hY1 hY2 hY3
 have hr:=slope_positive root hRoot a s z ha hs hz
 by_cases h:z<3*s/2
 · have hL:=slope_local_lower root hRoot a s z ha hs hz
   have hF:=hlocal h
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hF hf.1
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hF (show 0≤a by grind)
   have hS:=strict_fast px py xx xy yy z (slope root a s z) beta2 a hz hr ha hP (by unfold cube at hL;exact hL)
   grind
 · have hL:=slope_global_lower root hRoot a s z ha hs hz (by grind)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hf.2 hf.1
   have hS:=strict_fast px py xx xy yy z (slope root a s z) beta2 1 hz hr (by grind) hP (by unfold cube at hL;grind)
   grind

def LineMaximum (u phi:PointFun K)(x y:K):Prop:=
 ∀v w:K,∃d:K,0<d∧∀h:K,0<h→h<d→
 u (x+h*v) (y+h*w)-u x y≤phi (x+h*v) (y+h*w)-phi x y
theorem upper_quad_max (u phi:PointFun K)(x y px py xx xy yy δ:K)(hδ:0<δ)
 (hT:LineTaylor phi x y px py xx xy yy)(hM:LineMaximum u phi x y):
 LineUpperQuad u x y px py (xx+δ) xy (yy+δ):=by
 intro a b
 by_cases h:a=0∧b=0
 · obtain ⟨rfl,rfl⟩:=h
   refine ⟨1,by grind,?_⟩
   intro t ht hlt
   have h1:x+t*0=x:=by grind
   have h2:y+t*0=y:=by grind
   rw[h1,h2]
   grind
 · have ha:=sq_nonneg a
   have hb:=sq_nonneg b
   have hsum:0<a*a+b*b:=by
     by_cases ha0:a=0
     · have hb0:b≠0:=by grind
       have hp:0<b*b:=by
         by_cases hh:0<b
         · exact OrderedRing.mul_pos hh hh
         · have hh:0< -b:=by grind
           have hp:=OrderedRing.mul_pos hh hh
           grind
       grind
     · have hp:0<a*a:=by
         by_cases hh:0<a
         · exact OrderedRing.mul_pos hh hh
         · have hh:0< -a:=by grind
           have hp:=OrderedRing.mul_pos hh hh
           grind
       grind
   let e:=δ*(a*a+b*b)/2
   have he:0<e:=div_pos _ _ (OrderedRing.mul_pos hδ hsum) (by grind)
   obtain ⟨d,hd,hD⟩:=hT a b e he
   obtain ⟨r,hr,hR⟩:=hM a b
   obtain ⟨q,hq,hqd,hqr⟩:=small_pos d r hd hr
   refine ⟨q,hq,?_⟩
   intro t ht htq
   have h1:=(hD t ht (by grind)).2
   have h2:=hR t ht (by grind)
   clear hD hR hT hM
   dsimp[e] at h1
   grind

theorem no_strict_max (u phi rho:PointFun K)(D:K→K→Prop)(x y px py xx xy yy:K)
 (hu:Subsol u rho D)(hx:D x y)
 (hTaylor:LineTaylor phi x y px py xx xy yy)
 (hStrict:rho x y*rho x y<peel px py xx xy yy):
 ¬LineMaximum u phi x y:=by
 intro hM
 have hR:=sq_nonneg (rho x y)
 have hCurv:rho x y*rho x y<curvature px py xx xy yy:=by
   unfold peel posPart at hStrict
   split at hStrict <;> grind
 let p2:=px*px+py*py
 have hp:0≤p2:=by have h1:=sq_nonneg px;have h2:=sq_nonneg py;unfold p2;grind
 let δ:K:=(curvature px py xx xy yy-rho x y*rho x y)/(2*(p2+1))
 have hδ:0<δ:=div_pos _ _ (by grind) (by grind)
 have hEq:δ*(2*(p2+1))=curvature px py xx xy yy-rho x y*rho x y:=Field.div_mul_cancel (by grind)
 have hdp:=OrderedRing.mul_le_mul_of_nonneg_left (show 0≤p2 by grind) (show 0≤δ by grind)
 have hShift:curvature px py (xx+δ) xy (yy+δ)=curvature px py xx xy yy-δ*p2:=by unfold curvature p2;grind
 have hGt:rho x y*rho x y<curvature px py (xx+δ) xy (yy+δ):=by rw[hShift];grind
 have hQ:=upper_quad_max u phi x y px py xx xy yy δ hδ hTaylor hM
 have hP:=hu x y hx px py (xx+δ) xy (yy+δ) hQ
 unfold peel at hP
 rw[posPart_pos _ (by grind)] at hP
 grind


def sqClosed (x y:K):Prop:= -1≤x∧x≤1∧-1≤y∧y≤1
def sqOpen (x y:K):Prop:= -1<x∧x<1∧-1<y∧y<1
def CapSpec (cap:K→K)(u:PointFun K):Prop:=
 (∀t,0≤cap t)∧
 (∀t x y,sqClosed x y→t≤y→u x y≤cap t)∧
 (∀t c,0≤c→(∀x y,sqClosed x y→t≤y→u x y≤c)→cap t≤c)
noncomputable def phi (root:K→K)(a s top T:K)(x y:K):K:=T+zeta root a s (Y top x y)
def TaylorInterface (root:K→K):Prop:=
 ∀a s top T:K,0<a→0<s→∀x y,sqOpen x y→y<top→
 ∃px py xx xy yy b2:K,
  py*(-(1+x*x))=1∧
  px+(-2*x*Y top x y)*py=0∧
  xx+2*(-2*x*Y top x y)*xy+(-2*x*Y top x y)*(-2*x*Y top x y)*yy+py*(-2*Y top x y)=0∧
  LineTaylor (phi root a s top T) x y
    ((slope root a s (Y top x y))*px) ((slope root a s (Y top x y))*py)
    ((slope root a s (Y top x y))*xx+b2*px*px)
    ((slope root a s (Y top x y))*xy+b2*px*py)
    ((slope root a s (Y top x y))*yy+b2*py*py)
def CompactMaxInterface (u:PointFun K)(root:K→K):Prop:=
 ∀a s top T x y:K,0<a→0<s→sqClosed x y→y≤top→
 ∃X Y':K,sqClosed X Y'∧Y'≤top∧
 ∀v w,sqClosed v w→w≤top→
   u v w-phi root a s top T v w≤u X Y'-phi root a s top T X Y'
theorem Y_pos (top x y:K)(h:y<top):0<Y top x y:=by
 unfold Y
 have hs:=sq_nonneg x
 exact div_pos _ _ (by grind) (by grind)
theorem Y_le (top s x y:K)(hs:0<s)(_hy:y<top)(h:top-s≤y):Y top x y≤s:=by
 have hP:0<1+x*x:=by have:=sq_nonneg x;grind
 have hi:0<(1+x*x)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hP
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show top-y≤s*(1+x*x) by
    have hh:=OrderedRing.mul_nonneg (show 0≤s by grind) (sq_nonneg x);grind) (show 0≤(1+x*x)⁻¹ by grind)
 have h2:s*(1+x*x)*(1+x*x)⁻¹=s:=by
   have hc:(1+x*x)*(1+x*x)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 rw[h2] at h1
 unfold Y
 grind
theorem near_top_density (top s x y:K)(hx:-1≤x∧x≤1)(hz:0<Y top x y)
 (h:Y top x y<3*s/2):top-3*s<y:=by
 have hs:=sq_nonneg x
 have hsq:x*x≤1:=by
   have hh:=OrderedRing.mul_nonneg (show 0≤1-x by grind) (show 0≤1+x by grind)
   grind
 have h1:Y top x y*(1+x*x)=top-y:=by unfold Y;exact Field.div_mul_cancel (by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show 1+x*x≤2 by grind) (show 0≤Y top x y by grind)
 grind
theorem global_max_line (u v:PointFun K)(top x y:K)(hxy:sqOpen x y)(hy:y<top)
 (hM:∀a b,sqClosed a b→b≤top→u a b-v a b≤u x y-v x y):
 LineMaximum u v x y:=by
 intro a b
 have hx1:0<x+1:=by unfold sqOpen at hxy;grind
 have hx2:0<1-x:=by unfold sqOpen at hxy;grind
 have hy1:0<y+1:=by unfold sqOpen at hxy;grind
 have hy2:0<1-y:=by unfold sqOpen at hxy;grind
 have ht:0<top-y:=by grind
 obtain ⟨d1,hd1,h11,h12⟩:=small_pos (x+1) (1-x) hx1 hx2
 obtain ⟨d2,hd2,h21,h22⟩:=small_pos (y+1) (1-y) hy1 hy2
 obtain ⟨d3,hd3,h31,h32⟩:=small_pos d1 d2 hd1 hd2
 obtain ⟨d,hd,hd3',hdt⟩:=small_pos d3 (top-y) hd3 ht
 let c:=LayeredPeeling.absK a+LayeredPeeling.absK b+1
 have hc:0<c:=by have h1:=LayeredPeeling.abs_nonneg a;have h2:=LayeredPeeling.abs_nonneg b;unfold c;grind
 let r:=d/c
 have hr:0<r:=div_pos _ _ hd hc
 refine ⟨r,hr,?_⟩
 intro t ht htr
 have hm:=OrderedRing.mul_lt_mul_of_pos_right htr hc
 have hEq:r*c=d:=Field.div_mul_cancel (by grind)
 rw[hEq] at hm
 have habA:= (LayeredPeeling.abs_le_iff a (LayeredPeeling.absK a)).mp (by grind)
 have habB:= (LayeredPeeling.abs_le_iff b (LayeredPeeling.absK b)).mp (by grind)
 have hA1:=OrderedRing.mul_le_mul_of_nonneg_left habA.2 (show 0≤t by grind)
 have hA2:=OrderedRing.mul_le_mul_of_nonneg_left habA.1 (show 0≤t by grind)
 have hB1:=OrderedRing.mul_le_mul_of_nonneg_left habB.2 (show 0≤t by grind)
 have hB2:=OrderedRing.mul_le_mul_of_nonneg_left habB.1 (show 0≤t by grind)
 have hPA:=OrderedRing.mul_le_mul_of_nonneg_left (show LayeredPeeling.absK a≤c by unfold c;have:=LayeredPeeling.abs_nonneg b;grind) (show 0≤t by grind)
 have hPB:=OrderedRing.mul_le_mul_of_nonneg_left (show LayeredPeeling.absK b≤c by unfold c;have:=LayeredPeeling.abs_nonneg a;grind) (show 0≤t by grind)
 have hClosed:sqClosed (x+t*a) (y+t*b):=by unfold sqClosed;grind
 have htop:y+t*b≤top:=by grind
 have hM':=hM _ _ hClosed htop
 grind

theorem fast_law_positive (u:PointFun K)(f cap root:K→K)
 (hr:CubeRootData root)(hTaylor:TaylorInterface root)(hMax:CompactMaxInterface u root)
 (hu:Subsol u (fun _ y=>f y) sqOpen)
 (hBd:∀x y,sqClosed x y→¬sqOpen x y→u x y=0)
 (hf:∀y,0≤f y∧f y≤1)(hCap:CapSpec cap u)
 (top s a b:K)(_htop:top≤1)(hs:0<s)(ha:0<a)(hb:0≤b)(hRoot:cube b=a*a*s*s)
 (hLocal:∀y,top-3*s<y→y<top→f y≤a):cap (top-s)≤cap top+3*b:=by
 have hT:0≤cap top:=hCap.1 top
 have hPhi:∀x y,sqClosed x y→y≤top→u x y≤phi root a s top (cap top) x y:=by
   intro x y hxy hyt
   by_cases hbad:u x y≤phi root a s top (cap top) x y
   · exact hbad
   · exfalso
     obtain ⟨X,Y',hXY,hY',hM⟩:=hMax a s top (cap top) x y ha hs hxy hyt
     have hh:=hM x y hxy hyt
     have hPos:u X Y'>phi root a s top (cap top) X Y':=by grind
     have hZ:=zeta_nonneg root hr a s (Y top X Y') hs
     have hPhi0:0≤phi root a s top (cap top) X Y':=by unfold phi;grind
     have hOpen:sqOpen X Y':=by
       by_cases he:sqOpen X Y'
       · exact he
       · have h0:=hBd X Y' hXY he;grind
     have hYt:Y'<top:=by
       by_cases he:Y'<top
       · exact he
       · have hU:=hCap.2.1 top X Y' hXY (by grind)
         unfold phi at hPos;grind
     have hXY1: -1≤X∧X≤1:=⟨hXY.1,hXY.2.1⟩
     have hYP:=Y_pos top X Y' hYt
     obtain ⟨px,py,xx,xy,yy,b2,h1,h2,h3,hTay⟩:=hTaylor a s top (cap top) ha hs X Y' hOpen hYt
     have hStrict:=strict_at_barrier root hr a s (Y top X Y') X (f Y') px py xx xy yy b2
        ha hs hYP hXY1 (hf Y') (fun h=>hLocal Y' (near_top_density top s X Y' hXY1 hYP h) hYt) h1 h2 h3
     have hLine:=global_max_line u (phi root a s top (cap top)) top X Y' hOpen hYt hM
     exact no_strict_max u (phi root a s top (cap top)) (fun _ y=>f y) sqOpen X Y' _ _ _ _ _ hu hOpen hTay hStrict hLine
 apply hCap.2.2
 · have hh:=OrderedRing.mul_nonneg (show (0:K)≤3 by grind) hb
   grind
 · intro x y hxy hy
   by_cases hyt:top≤y
   · have h:=hCap.2.1 top x y hxy hyt
     have hb1:=OrderedRing.mul_nonneg (show (0:K)≤3 by grind) hb
     grind
   · have hlt:y<top:=by grind
     have hU:=hPhi x y hxy (by grind)
     have hY:=Y_pos top x y hlt
     have hYle:=Y_le top s x y hs hlt hy
     have hZ:=zeta_small root hr a s (Y top x y) b hs (by grind) hYle hb hRoot
     unfold phi at hU
     grind

theorem full_fast_law (u:PointFun K)(f cap root:K→K)
 (hr:CubeRootData root)(hTaylor:TaylorInterface root)(hMax:CompactMaxInterface u root)
 (hu:Subsol u (fun _ y=>f y) sqOpen)
 (hBd:∀x y,sqClosed x y→¬sqOpen x y→u x y=0)
 (hf:∀y,0≤f y∧f y≤1)(hCap:CapSpec cap u):
 FastLaw cap f:=by
 intro top s a b ht hs ha hb hroot hLocal
 by_cases hpos:0<a
 · exact fast_law_positive u f cap root hr hTaylor hMax hu hBd hf hCap top s a b ht hs hpos hb hroot hLocal
 · have hA:a=0:=by grind
   subst a
   by_cases h:cap (top-s)≤cap top+3*b
   · exact h
   · have hB0:0≤3*b:=OrderedRing.mul_nonneg (by grind) hb
     let e:K:=(cap (top-s)-cap top)/6
     have he:0<e:=div_pos _ _ (by grind) (by grind)
     have hE:0<cube e:=by unfold cube;exact OrderedRing.mul_pos (OrderedRing.mul_pos he he) he
     have hS:0<s*s+1:=by have:=sq_nonneg s;grind
     have hQ:0<cube e/(s*s+1):=div_pos _ _ hE hS
     obtain ⟨a,ha,ha1,ha2⟩:=small_pos 1 (cube e/(s*s+1)) (by grind) hQ
     let B:=root (a*a*s*s)
     have hMass:0≤a*a*s*s:=by have:=OrderedRing.mul_nonneg (sq_nonneg a) (sq_nonneg s);grind
     have hB:=hr _ hMass
     have hBnon:0≤B:=hB.1
     have hRoot:cube B=a*a*s*s:=hB.2
     have h1:=OrderedRing.mul_lt_mul_of_pos_right ha2 hS
     have hEq:(cube e/(s*s+1))*(s*s+1)=cube e:=Field.div_mul_cancel (by grind)
     rw[hEq] at h1
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show a≤1 by grind) (show 0≤a by grind)
     have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
     have hLt:a*a*s*s<cube e:=by grind
     have hBe:B<e:=by
       by_cases hh:B<e
       · exact hh
       · have hC:=cube_mono e B (by grind) (by grind)
         rw[hRoot] at hC
         grind
     have hF:=fast_law_positive u f cap root hr hTaylor hMax hu hBd hf hCap top s a B ht hs ha hBnon hRoot
       (fun y hy1 hy2=>by have hh:=hLocal y hy1 hy2;grind)
     unfold e at hBe
     grind
end PeelingFastBarrier




#print axioms PeelingFastBarrier.zeta_small
#print axioms PeelingFastBarrier.slope_local_lower
#print axioms PeelingFastBarrier.slope_global_lower
#print axioms PeelingFastBarrier.no_strict_max
#print axioms PeelingFastBarrier.full_fast_law

