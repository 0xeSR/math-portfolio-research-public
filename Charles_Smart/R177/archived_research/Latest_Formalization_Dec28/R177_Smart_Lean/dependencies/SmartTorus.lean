import SmartTight
namespace SmartTorus
open Lean.Grind
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
abbrev P2:=K×K
abbrev P3:=K×K×K
def plus2 (x y:P2 (K:=K)):P2 (K:=K):=(x.1+y.1,x.2+y.2)
def minus2 (x y:P2 (K:=K)):P2 (K:=K):=(x.1-y.1,x.2-y.2)
def plus3 (x y:P3 (K:=K)):P3 (K:=K):=(x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def minus3 (x y:P3 (K:=K)):P3 (K:=K):=(x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)
def scale3 (a:K)(x:P3 (K:=K)):P3 (K:=K):=(a*x.1,a*x.2.1,a*x.2.2)
def dot2 (x y:P2 (K:=K)):K:=x.1*y.1+x.2*y.2
def dot3 (x y:P3 (K:=K)):K:=x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def norm2 (x:P2 (K:=K)):K:=dot2 x x
def norm3 (x:P3 (K:=K)):K:=dot3 x x
def ds2 (x y:P2 (K:=K)):K:=norm2 (minus2 x y)
def ds3 (x y:P3 (K:=K)):K:=norm3 (minus3 x y)
def radSq (x:P3 (K:=K)):K:=x.1*x.1+x.2.1*x.2.1
theorem radSq_nonneg (x:P3 (K:=K)):0≤radSq x:=by
 have h1:=SmartTight.sq_nonneg x.1
 have h2:=SmartTight.sq_nonneg x.2.1
 unfold radSq;grind
class HasSquareRoots (K:Type) [Field K] [LE K]:Prop where
 exists_root :∀a:K,0≤a→∃r:K,0≤r∧r*r=a
variable [HasSquareRoots K]
noncomputable def radius (x:P3 (K:=K)):K:=Classical.choose (HasSquareRoots.exists_root (radSq x) (radSq_nonneg x))
theorem radius_spec (x:P3 (K:=K)):0≤radius x∧radius x*radius x=radSq x:=Classical.choose_spec (HasSquareRoots.exists_root (radSq x) (radSq_nonneg x))
theorem radius_unique (x:P3 (K:=K))(r:K)(hr:0≤r)(h:r*r=radSq x):radius x=r:=by
 have hh:=radius_spec x
 have h1:=SmartTight.sq_le_sign (radius x) r hr (by grind)
 have h2:=SmartTight.sq_le_sign r (radius x) hh.1 (by grind)
 grind
noncomputable def proj (x:P3 (K:=K)):P2 (K:=K):=(radius x-2,x.2.2)
def disk (x:P2 (K:=K)):Prop:=norm2 x<1
def diskClosed (x:P2 (K:=K)):Prop:=norm2 x≤1
def diskBoundary (x:P2 (K:=K)):Prop:=norm2 x=1
def torus (x:P3 (K:=K)):Prop:=disk (proj x)
def torusClosed (x:P3 (K:=K)):Prop:=diskClosed (proj x)
def torusBoundary (x:P3 (K:=K)):Prop:=diskBoundary (proj x)
theorem radius_bounds (x:P3 (K:=K))(h:torusClosed x):1≤radius x∧radius x≤3:=by
 have hz:=SmartTight.sq_nonneg x.2.2
 have hh:(radius x-2)*(radius x-2)≤1:=by
   change (radius x-2)*(radius x-2)+x.2.2*x.2.2≤1 at h
   grind
 have h1:=SmartTight.sq_le_sign (radius x-2) (1:K) (by grind) (by grind)
 have h2:=SmartTight.sq_le_sign (2-radius x) (1:K) (by grind) (by grind)
 grind
theorem radius_pos (x:P3 (K:=K))(h:torus x):0<radius x:=by
 have hh:=radius_bounds x (by
   change norm2 (proj x)≤1
   have ht:norm2 (proj x)<1:=h
   grind)
 grind
theorem radial_lipschitz (x y:P3 (K:=K)):ds2 (proj x) (proj y)≤ds3 x y:=by
 have hx:=radius_spec x
 have hy:=radius_spec y
 have hs:=SmartTight.sq_nonneg (x.1*y.2.1-x.2.1*y.1)
 have hd:(x.1*y.1+x.2.1*y.2.1)*(x.1*y.1+x.2.1*y.2.1)≤(radius x*radius y)*(radius x*radius y):=by
   have hx' :=hx.2;have hy':=hy.2
   unfold radSq at hx' hy'
   have he:(radius x*radius y)*(radius x*radius y)=(x.1*y.1+x.2.1*y.2.1)*(x.1*y.1+x.2.1*y.2.1)+(x.1*y.2.1-x.2.1*y.1)*(x.1*y.2.1-x.2.1*y.1):=by grind
   rw[he];grind
 have hdot:=SmartTight.sq_le_sign _ _ (OrderedRing.mul_nonneg hx.1 hy.1) hd
 unfold ds2 ds3 norm2 norm3 dot2 dot3 minus2 minus3 proj
 have hx':=hx.2;have hy':=hy.2
 unfold radSq at hx' hy'
 grind
def diskEmbed (q:P2 (K:=K)):P3 (K:=K):=(q.1+2,0,q.2)
theorem proj_embed (q:P2 (K:=K))(h:diskClosed q):proj (diskEmbed q)=q:=by
 have hz:=SmartTight.sq_nonneg q.2
 have hq:q.1*q.1≤1:=by unfold diskClosed norm2 dot2 at h;grind
 have hq1:=SmartTight.sq_le_sign q.1 1 (by grind) (by grind)
 have hq2:=SmartTight.sq_le_sign (-q.1) 1 (by grind) (by grind)
 have hr:radius (diskEmbed q)=q.1+2:=radius_unique _ _ (by grind) (by unfold radSq diskEmbed;grind)
 change (radius (diskEmbed q)-2,q.2)=q
 rw[hr]
 apply Prod.ext <;> simp <;> grind
noncomputable def radialUnit (x:P3 (K:=K)):P3 (K:=K):=(x.1/radius x,x.2.1/radius x,0)
noncomputable def tangentUnit (x:P3 (K:=K)):P3 (K:=K):=(-x.2.1/radius x,x.1/radius x,0)
def vertical:P3 (K:=K):=(0,0,1)
noncomputable def plane (x:P3 (K:=K))(h:P2 (K:=K)):P3 (K:=K):=(h.1*x.1/radius x,h.1*x.2.1/radius x,h.2)
noncomputable def compress (x p:P3 (K:=K)):P2 (K:=K):=((p.1*x.1+p.2.1*x.2.1)/radius x,p.2.2)
theorem circle_unit (x:P3 (K:=K))(hr:0<radius x):
 norm3 (radialUnit x)=1∧norm3 (tangentUnit x)=1∧dot3 (radialUnit x) (tangentUnit x)=0:=by
 have hx:radius x*radius x=x.1*x.1+x.2.1*x.2.1:=(radius_spec x).2
 have hn:radius x≠0:=by grind
 unfold norm3 dot3 radialUnit tangentUnit
 grind
theorem plane_norm (x:P3 (K:=K))(hr:0<radius x)(h:P2 (K:=K)):norm3 (plane x h)=norm2 h:=by
 have hx:radius x*radius x=x.1*x.1+x.2.1*x.2.1:=(radius_spec x).2
 have hn:radius x≠0:=by grind
 unfold plane norm3 norm2 dot3 dot2
 grind
theorem plane_dot (x p:P3 (K:=K))(h:P2 (K:=K)):dot3 p (plane x h)=dot2 (compress x p) h:=by
 unfold plane compress dot2 dot3
 grind
theorem plane_proj (x:P3 (K:=K))(hr:0<radius x)(h:P2 (K:=K))(hh:0≤radius x+h.1):
 proj (plus3 x (plane x h))=plus2 (proj x) h:=by
 have hx:radius x*radius x=x.1*x.1+x.2.1*x.2.1:=(radius_spec x).2
 have hn:radius x≠0:=by grind
 have he:radius (plus3 x (plane x h))=radius x+h.1:=by
   apply radius_unique _ _ hh
   unfold radSq plus3 plane
   grind
 change (radius (plus3 x (plane x h))-2,x.2.2+h.2)=(radius x-2+h.1,x.2.2+h.2)
 rw[he]
 apply Prod.ext <;> simp <;> grind
theorem plane_diff (x:P3 (K:=K))(h:P2 (K:=K)):minus3 (plus3 x (plane x h)) x=plane x h:=by
 unfold minus3 plus3
 apply Prod.ext
 · simp;grind
 · apply Prod.ext <;> simp <;> grind
theorem plane_compress (x p:P3 (K:=K))(hr:0<radius x)(hp:dot3 p (tangentUnit x)=0):plane x (compress x p)=p:=by
 have hn:radius x≠0:=by grind
 have hx:radius x*radius x=x.1*x.1+x.2.1*x.2.1:=(radius_spec x).2
 unfold plane compress dot3 tangentUnit at *
 congr <;> grind
def rawR (x:P3 (K:=K)):P3 (K:=K):=(x.1,x.2.1,0)
def rawT (x:P3 (K:=K)):P3 (K:=K):=(-x.2.1,x.1,0)
noncomputable def absK (a:K):K:=by classical exact if 0≤a then a else -a
omit [HasSquareRoots K] in
theorem abs_bound (a:K):0≤absK a∧a≤absK a∧-a≤absK a:=by
 unfold absK;split <;> grind
omit [HasSquareRoots K] in
theorem sq_small (t:K)(ht:0≤t)(h1:t≤1):0≤t*t∧t*t≤1:=by
 have h0:=SmartTight.sq_nonneg t
 have hp:=OrderedRing.mul_nonneg (by grind:0≤1-t) (by grind:0≤1+t)
 grind
omit [HasSquareRoots K] in
theorem denom_pos (t:K):0<1+t*t:=by have:=SmartTight.sq_nonneg t;grind
noncomputable def alpha (t:K):K:=2*t/(1+t*t)
omit [HasSquareRoots K] in
theorem alpha_pos (t:K)(ht:0<t):0<alpha t:=SmartTight.positive_div _ _ (by grind) (denom_pos t)
omit [HasSquareRoots K] in
theorem alpha_eq (t:K):alpha t*(1+t*t)=2*t:=by
 unfold alpha
 have hd:=denom_pos t
 grind
omit [HasSquareRoots K] in
theorem alpha_le (t:K)(ht:0≤t):alpha t≤2*t:=by
 have hd:=denom_pos t
 have hs:=SmartTight.sq_nonneg t
 have hi:=SmartTight.positive_inv _ hd
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right (a:=2*t) (b:=2*t*(1+t*t)) (by have h:=OrderedRing.mul_nonneg ht (by grind:0≤t*t);grind) (by grind:0≤(1+t*t)⁻¹)
 have he1:2*t*(1+t*t)*(1+t*t)⁻¹=2*t:=by grind
 rw[he1] at hh
 have he2:2*t*(1+t*t)⁻¹=alpha t:=by unfold alpha;grind
 rwa[he2] at hh
noncomputable def wrot (x:P3 (K:=K))(s t:K):P3 (K:=K):=plus3 (scale3 s (rawT x)) (scale3 (-t) (rawR x))
noncomputable def rotate (x:P3 (K:=K))(s t:K):P3 (K:=K):=plus3 x (scale3 (alpha t) (wrot x s t))
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rotate_diff (x:P3 (K:=K))(s t:K):minus3 (rotate x s t) x=scale3 (alpha t) (wrot x s t):=by
 unfold rotate minus3 plus3
 apply Prod.ext
 · simp;grind
 · apply Prod.ext <;> simp <;> grind
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rotation_poly (x y a s t:K)(hs:s*s=1):
 (x+a*(s*(-y)+(-t)*x))*(x+a*(s*(-y)+(-t)*x))+(y+a*(s*x+(-t)*y))*(y+a*(s*x+(-t)*y))
 =x*x+y*y+(a*a*(1+t*t)-2*a*t)*(x*x+y*y):=by grind
theorem rotate_radius (x:P3 (K:=K))(s t:K)(hs:s*s=1):radius (rotate x s t)=radius x:=by
 have hx:=radius_spec x
 apply radius_unique _ _ hx.1
 have hd:=denom_pos t
 have hα:=alpha_eq t
 have hdα:alpha t*alpha t*(1+t*t)=2*alpha t*t:=by grind
 have hgeom:radSq (rotate x s t)=radSq x+(alpha t*alpha t*(1+t*t)-2*alpha t*t)*radSq x:=by
   exact rotation_poly x.1 x.2.1 (alpha t) s t hs
 rw[hgeom,hdα, hx.2]
 grind
theorem rotate_proj (x:P3 (K:=K))(s t:K)(hs:s*s=1):proj (rotate x s t)=proj x:=by
 unfold proj
 rw[rotate_radius x s t hs]
 apply Prod.ext
 · rfl
 · unfold rotate plus3 scale3 wrot rawR rawT
   change x.2.2+alpha t*(s*0+(-t)*0)=x.2.2
   grind
theorem wrot_norm (x:P3 (K:=K))(s t:K)(hs:s*s=1):norm3 (wrot x s t)=(1+t*t)*(radius x*radius x):=by
 have hx:radius x*radius x=radSq x:=(radius_spec x).2
 rw[hx]
 unfold norm3 dot3 wrot plus3 scale3 rawR rawT radSq
 grind
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scale_norm (a:K)(x:P3 (K:=K)):norm3 (scale3 a x)=a*a*norm3 x:=by unfold norm3 dot3 scale3;grind
theorem rotate_distance (x:P3 (K:=K))(s t:K)(hs:s*s=1):ds3 (rotate x s t) x=4*t*t*(radius x*radius x)/(1+t*t):=by
 unfold ds3
 rw[rotate_diff,scale_norm,wrot_norm x s t hs]
 unfold alpha
 have hd:1+t*t≠0:=by have:=denom_pos t;grind
 grind
theorem rotate_ne (x:P3 (K:=K))(s t:K)(hs:s*s=1)(ht:0<t)(hr:0<radius x):rotate x s t≠x:=by
 intro he
 have h:=rotate_distance x s t hs
 have h1:0<4*t*t:=by exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind:0<(4:K)) ht) ht
 have h2:=OrderedRing.mul_pos hr hr
 have h3:=SmartTight.positive_div _ _ (OrderedRing.mul_pos h1 h2) (denom_pos t)
 rw[he] at h
 unfold ds3 norm3 dot3 minus3 at h
 grind
theorem rotate_close (x:P3 (K:=K))(s t δ:K)(hs:s*s=1)(ht:0<t)(_hδ:0<δ)(hr:0<radius x)(hsmall:t<δ/(2*radius x+1)):
 ds3 (rotate x s t) x<δ*δ:=by
 have hd:=denom_pos t
 have hInv:=SmartTight.positive_inv _ hd
 have hden:0<2*radius x+1:=by grind
 have hsmall':=OrderedRing.mul_lt_mul_of_pos_right hsmall hden
 have hcancel:(δ/(2*radius x+1))*(2*radius x+1)=δ:=by grind
 rw[hcancel] at hsmall'
 have htR:0≤2*t*radius x:=by exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind:0≤(2:K)) (by grind)) (by grind)
 have hlt:2*t*radius x<δ:=by grind
 have hsquare:=SmartTight.sq_lt_of_between _ _ htR hlt
 have hsq0:=SmartTight.sq_nonneg (2*t*radius x)
 have hs0:=SmartTight.sq_nonneg t
 have h1:1/(1+t*t)≤1:=by
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_right (a:=1) (b:=1+t*t) (by grind) (by grind:0≤(1+t*t)⁻¹)
   grind
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 hsq0
 rw [rotate_distance x s t hs]
 grind
structure Quad3 where
 a:K
 b:K
 c:K
 d:K
 e:K
 f:K
structure Quad2 where
 a:K
 b:K
 c:K
def Q3 (H:Quad3 (K:=K))(x:P3 (K:=K)):K:=H.a*x.1*x.1+H.b*x.2.1*x.2.1+H.c*x.2.2*x.2.2+2*H.d*x.1*x.2.1+2*H.e*x.1*x.2.2+2*H.f*x.2.1*x.2.2
def Q2 (H:Quad2 (K:=K))(x:P2 (K:=K)):K:=H.a*x.1*x.1+H.b*x.2*x.2+2*H.c*x.1*x.2
def bil3 (H:Quad3 (K:=K))(x y:P3 (K:=K)):K:=
 H.a*x.1*y.1+H.b*x.2.1*y.2.1+H.c*x.2.2*y.2.2+H.d*(x.1*y.2.1+x.2.1*y.1)+H.e*(x.1*y.2.2+x.2.2*y.1)+H.f*(x.2.1*y.2.2+x.2.2*y.2.1)
noncomputable def compressQ (x:P3 (K:=K))(H:Quad3 (K:=K)):Quad2 (K:=K):=
 ⟨Q3 H (radialUnit x),Q3 H vertical,bil3 H (radialUnit x) vertical⟩
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quad_expand (H:Quad3 (K:=K))(u v:P3 (K:=K))(a b:K):
 Q3 H (plus3 (scale3 a u) (scale3 b v))=Q3 H u*a*a+Q3 H v*b*b+2*bil3 H u v*a*b:=by
 unfold Q3 bil3 plus3 scale3
 grind
theorem plane_quad (x:P3 (K:=K))(H:Quad3 (K:=K))(h:P2 (K:=K)):Q3 H (plane x h)=Q2 (compressQ x H) h:=by
 have he:plane x h=plus3 (scale3 h.1 (radialUnit x)) (scale3 h.2 vertical):=by
   unfold plane plus3 scale3 radialUnit vertical
   apply Prod.ext
   · simp;grind
   · apply Prod.ext <;> simp <;> grind
 rw[he,quad_expand]
 rfl
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scale_quad (H:Quad3 (K:=K))(a:K)(x:P3 (K:=K)):Q3 H (scale3 a x)=a*a*Q3 H x:=by unfold Q3 scale3;grind
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem wrot_quad (x:P3 (K:=K))(H:Quad3 (K:=K))(s t:K)(hs:s*s=1):
 Q3 H (wrot x s t)=Q3 H (rawT x)-2*s*t*bil3 H (rawT x) (rawR x)+t*t*Q3 H (rawR x):=by
 unfold Q3 bil3 wrot rawR rawT plus3 scale3
 grind
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem wrot_dot (x p:P3 (K:=K))(s t:K):dot3 p (wrot x s t)=s*dot3 p (rawT x)-t*dot3 p (rawR x):=by unfold dot3 wrot plus3 scale3;grind
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scale_dot (p x:P3 (K:=K))(a:K):dot3 p (scale3 a x)=a*dot3 p x:=by unfold dot3 scale3;grind
omit [HasSquareRoots K] in
theorem signed_abs_bound (s a:K)(hs:s*s=1):s*a≤absK a:=by
 have h:s=1∨s=(-1:K):=by grind
 rcases h with h|h <;> rw[h] <;> have h:=abs_bound a <;> grind
omit [HasSquareRoots K] in
theorem quad_wrot_upper (x:P3 (K:=K))(H:Quad3 (K:=K))(s t:K)(hs:s*s=1)(ht:0≤t)(ht1:t≤1):
 Q3 H (wrot x s t)≤absK (Q3 H (rawT x))+2*absK (bil3 H (rawT x) (rawR x))+absK (Q3 H (rawR x)):=by
 let A:=Q3 H (rawT x)
 let B:=bil3 H (rawT x) (rawR x)
 let C:=Q3 H (rawR x)
 have hA:=abs_bound A;have hB:=abs_bound B;have hC:=abs_bound C
 have hsgn:(-s)*(-s)=1:=by grind
 have hb:=signed_abs_bound (-s) B hsgn
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb (by grind:0≤2*t)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right (a:=2*t) (b:=2) (by grind) hB.1
 have htSq:=sq_small t ht ht1
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hC.2.1 htSq.1
 have h5:=OrderedRing.mul_le_mul_of_nonneg_right htSq.2 hC.1
 rw[wrot_quad x H s t hs]
 change A-2*s*t*B+t*t*C≤absK A+2*absK B+absK C
 grind
noncomputable def jetBound (x:P3 (K:=K))(H:Quad3 (K:=K)):K:=
 absK (Q3 H (rawT x))+2*absK (bil3 H (rawT x) (rawR x))+absK (Q3 H (rawR x))+2*(radius x*radius x)+1
theorem jetBound_pos (x:P3 (K:=K))(H:Quad3 (K:=K)):0<jetBound x H:=by
 have hA:=abs_bound (Q3 H (rawT x))
 have hB:=abs_bound (bil3 H (rawT x) (rawR x))
 have hC:=abs_bound (Q3 H (rawR x))
 have hr:=SmartTight.sq_nonneg (radius x)
 unfold jetBound
 grind
theorem jetBound_upper (x:P3 (K:=K))(H:Quad3 (K:=K))(s t:K)(hs:s*s=1)(ht:0≤t)(ht1:t≤1):
 Q3 H (wrot x s t)/2+norm3 (wrot x s t)≤jetBound x H:=by
 let A:=absK (Q3 H (rawT x))+2*absK (bil3 H (rawT x) (rawR x))+absK (Q3 H (rawR x))
 have hq:Q3 H (wrot x s t)≤A:=quad_wrot_upper x H s t hs ht ht1
 have hA:0≤A:=by
   have h1:=abs_bound (Q3 H (rawT x))
   have h2:=abs_bound (bil3 H (rawT x) (rawR x))
   have h3:=abs_bound (Q3 H (rawR x))
   unfold A;grind
 have hq2:=OrderedRing.mul_le_mul_of_nonneg_right hq (by have hh:=SmartTight.positive_inv (2:K) (by grind);grind:0≤(2:K)⁻¹)
 have hr:=SmartTight.sq_nonneg (radius x)
 have htSq:=sq_small t ht ht1
 have hnorm: norm3 (wrot x s t)≤2*(radius x*radius x):=by
   rw[wrot_norm x s t hs]
   exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) hr
 unfold jetBound
 change Q3 H (wrot x s t)/2+norm3 (wrot x s t)≤A+2*(radius x*radius x)+1
 grind
def Jet3 (u:P3 (K:=K)→K)(x p:P3 (K:=K))(H:Quad3 (K:=K)):Prop:=
 ∀ε:K,0<ε→∃δ:K,0<δ∧∀y,torus y→ds3 y x<δ*δ→u y-u x≤dot3 p (minus3 y x)+Q3 H (minus3 y x)/2+ε*ds3 y x
def Jet2 (u:P2 (K:=K)→K)(x p:P2 (K:=K))(H:Quad2 (K:=K)):Prop:=
 ∀ε:K,0<ε→∃δ:K,0<δ∧∀y,disk y→ds2 y x<δ*δ→u y-u x≤dot2 p (minus2 y x)+Q2 H (minus2 y x)/2+ε*ds2 y x
noncomputable def lift (u:P2 (K:=K)→K)(x:P3 (K:=K)):K:=u (proj x)
theorem orbit_sign (u:P2 (K:=K)→K)(x p:P3 (K:=K))(H:Quad3 (K:=K))(hx:torus x)(hJ:Jet3 (lift u) x p H)(s:K)(hs:s*s=1):
 0≤s*dot3 p (rawT x):=by
 by_cases h:0≤s*dot3 p (rawT x)
 · exact h
 · obtain ⟨δ,hδ,hjet⟩:=hJ 1 (by grind)
   have hr:=radius_pos x hx
   let B:=jetBound x H
   let R:=absK (dot3 p (rawR x))
   let T:=s*dot3 p (rawT x)
   have hB:0<B:=jetBound_pos x H
   have hR:=abs_bound (dot3 p (rawR x))
   have hD:0<R+2*B+1:=by unfold R;grind
   have hT:T<0:=by unfold T;grind
   have hrD:0<2*radius x+1:=by grind
   have hsmall1:0<δ/(2*radius x+1):=SmartTight.positive_div _ _ hδ hrD
   have hsmall2:0<(-T)/(R+2*B+1):=SmartTight.positive_div _ _ (by grind) hD
   obtain ⟨v,hv,hv1,hv2⟩:=SmartTight.minpos (1:K) (δ/(2*radius x+1)) (by grind) hsmall1
   obtain ⟨t,ht,htv,ht2⟩:=SmartTight.minpos v ((-T)/(R+2*B+1)) hv hsmall2
   have ht1:t<1:=by grind
   have htδ:t<δ/(2*radius x+1):=by grind
   have hnear:=rotate_close x s t δ hs ht hδ hr htδ
   have hp:=rotate_proj x s t hs
   have hy:torus (rotate x s t):=by unfold torus;rw[hp];exact hx
   have hj:=hjet (rotate x s t) hy hnear
   have hEq:lift u (rotate x s t)=lift u x:=by unfold lift;rw[hp]
   rw[hEq] at hj
   unfold ds3 at hj
   rw[rotate_diff,scale_dot,scale_quad,scale_norm,wrot_dot] at hj
   have ha:=alpha_pos t ht
   have ha2:=alpha_le t (by grind)
   have hb:=jetBound_upper x H s t hs (by grind) (by grind)
   have hb':Q3 H (wrot x s t)/2+norm3 (wrot x s t)≤B:=hb
   let inner:=T-t*dot3 p (rawR x)+alpha t*(Q3 H (wrot x s t)/2+norm3 (wrot x s t))
   have hn:0≤inner:=by
     by_cases hh:0≤inner
     · exact hh
     · have hneg:0 < -inner:=by grind
       have hprod:=OrderedRing.mul_pos ha hneg
       unfold inner T at hprod
       grind
   have hab:=OrderedRing.mul_le_mul_of_nonneg_left hb' (by grind:0≤alpha t)
   have hab2:=OrderedRing.mul_le_mul_of_nonneg_right ha2 (by grind:0≤B)
   have hRneg:-dot3 p (rawR x)≤R:=hR.2.2
   have hRmul:=OrderedRing.mul_le_mul_of_nonneg_left hRneg (by grind:0≤t)
   have hl:=OrderedRing.mul_lt_mul_of_pos_right ht2 hD
   have hcan:((-T)/(R+2*B+1))*(R+2*B+1)=-T:=by grind
   rw[hcan] at hl
   unfold inner at hn
   grind
theorem orbit_tangent_zero (u:P2 (K:=K)→K)(x p:P3 (K:=K))(H:Quad3 (K:=K))(hx:torus x)(hJ:Jet3 (lift u) x p H):
 dot3 p (tangentUnit x)=0:=by
 have h1:=orbit_sign u x p H hx hJ 1 (by grind)
 have h2:=orbit_sign u x p H hx hJ (-1) (by grind)
 have he:dot3 p (rawT x)=0:=by grind
 have hrel:dot3 p (tangentUnit x)=dot3 p (rawT x)/radius x:=by unfold dot3 tangentUnit rawT;grind
 rw[hrel,he];grind
theorem jet_restrict (u:P2 (K:=K)→K)(x p:P3 (K:=K))(H:Quad3 (K:=K))(hx:torus x)(hJ:Jet3 (lift u) x p H):
 Jet2 u (proj x) (compress x p) (compressQ x H):=by
 intro ε hε
 obtain ⟨δ,hδ,hl⟩:=hJ ε hε
 have hr:=radius_pos x hx
 obtain ⟨d,hd,hdδ,hdr⟩:=SmartTight.minpos δ (radius x) hδ hr
 refine ⟨d,hd,?_⟩
 intro y hy hnear
 let h:=minus2 y (proj x)
 let z:=plus3 x (plane x h)
 have hnear':norm2 h<d*d:=hnear
 have hsq:h.1*h.1<d*d:=by
   have h0:=SmartTight.sq_nonneg h.2
   unfold norm2 dot2 at hnear'
   grind
 have habs:=SmartTight.abs_lt_from_square h.1 d hd hsq
 have hrh:0≤radius x+h.1:=by grind
 have hpz:proj z=y:=by
   unfold z
   rw[plane_proj x hr h hrh]
   unfold plus2 h minus2
   apply Prod.ext <;> simp <;> grind
 have hz:torus z:=by unfold torus;rw[hpz];exact hy
 have hdist:ds3 z x=ds2 y (proj x):=by
   change norm3 (minus3 (plus3 x (plane x h)) x)=norm2 h
   rw[plane_diff,plane_norm x hr h]
 have hs:=SmartTight.sq_lt_of_between d δ (by grind) hdδ
 have hnear3:ds3 z x<δ*δ:=by rw[hdist];grind
 have hh:=hl z hz hnear3
 unfold lift at hh
 rw [hpz,hdist] at hh
 have hdiff:minus3 z x=plane x h:=plane_diff x h
 rw[hdiff,plane_dot x p h,plane_quad x H h] at hh
 exact hh
def Sub2 (u g:P2 (K:=K)→K):Prop:=∀x,disk x→∀p H,Jet2 u x p H→
 (0<norm2 p→g x*norm2 p≤Q2 H p)∧
 (norm2 p=0→∀ε:K,0<ε→∃e:P2 (K:=K),norm2 e=1∧g x-ε≤Q2 H e)
def Sub3 (u g:P3 (K:=K)→K):Prop:=∀x,torus x→∀p H,Jet3 u x p H→
 (0<norm3 p→g x*norm3 p≤Q3 H p)∧
 (norm3 p=0→∀ε:K,0<ε→∃e:P3 (K:=K),norm3 e=1∧g x-ε≤Q3 H e)
theorem sub_lift (u g:P2 (K:=K)→K)(hs:Sub2 u g):Sub3 (lift u) (lift g):=by
 intro x hx p H hJ
 have hT:=orbit_tangent_zero u x p H hx hJ
 have hr:=radius_pos x hx
 have he:=plane_compress x p hr hT
 have hJ2:=jet_restrict u x p H hx hJ
 have hsub:=hs (proj x) hx (compress x p) (compressQ x H) hJ2
 have hn:=plane_norm x hr (compress x p)
 rw[he] at hn
 have hq:=plane_quad x H (compress x p)
 rw[he] at hq
 constructor
 · intro hp;rw[hn,hq];exact hsub.1 (by rw[←hn];exact hp)
 · intro hp ε hε
   obtain ⟨e,he1,he2⟩:=hsub.2 (by rw[←hn];exact hp) ε hε
   exact ⟨plane x e,by rw[plane_norm x hr e,he1],by rw[plane_quad];exact he2⟩
def Sol2 (u g:P2 (K:=K)→K):Prop:=Sub2 u g∧Sub2 (fun x=> -u x) (fun x=> -g x)
def Sol3 (u g:P3 (K:=K)→K):Prop:=Sub3 u g∧Sub3 (fun x=> -u x) (fun x=> -g x)
theorem sol_lift (u g:P2 (K:=K)→K)(hs:Sol2 u g):Sol3 (lift u) (lift g):=
 ⟨sub_lift u g hs.1,sub_lift (fun x=> -u x) (fun x=> -g x) hs.2⟩
theorem level_orbit (u v:P2 (K:=K)→K)(x:P3 (K:=K))(hx:torus x)(δ:K)(hδ:0<δ):
 ∃y:P3 (K:=K),torus y∧y≠x∧ds3 y x<δ*δ∧lift u y=lift u x∧lift v y=lift v x:=by
 have hr:=radius_pos x hx
 have hD:0<2*radius x+1:=by grind
 have hh:=SmartTight.positive_div δ _ hδ hD
 obtain ⟨t,ht,ht1,htδ⟩:=SmartTight.minpos (1:K) (δ/(2*radius x+1)) (by grind) hh
 let y:=rotate x 1 t
 have hp:proj y=proj x:=rotate_proj x 1 t (by grind)
 have hy:torus y:=by unfold torus;rw[hp];exact hx
 exact ⟨y,hy,rotate_ne x 1 t (by grind) ht hr,rotate_close x 1 t δ (by grind) ht hδ hr htδ,by unfold lift;rw[hp],by unfold lift;rw[hp]⟩
def Continuous2 (u:P2 (K:=K)→K):Prop:=
 ∀x,diskClosed x→∀ε:K,0<ε→∃δ:K,0<δ∧∀y,diskClosed y→ds2 y x<δ*δ→(u y-u x)*(u y-u x)<ε*ε
def Continuous3 (u:P3 (K:=K)→K):Prop:=
 ∀x,torusClosed x→∀ε:K,0<ε→∃δ:K,0<δ∧∀y,torusClosed y→ds3 y x<δ*δ→(u y-u x)*(u y-u x)<ε*ε
def Lip2 (u:P2 (K:=K)→K)(L:K):Prop:=0≤L∧∀x y,diskClosed x→diskClosed y→(u x-u y)*(u x-u y)≤L*L*ds2 x y
def Lip3 (u:P3 (K:=K)→K)(L:K):Prop:=0≤L∧∀x y,torusClosed x→torusClosed y→(u x-u y)*(u x-u y)≤L*L*ds3 x y
theorem lift_cont (u:P2 (K:=K)→K)(hc:Continuous2 u):Continuous3 (lift u):=by
 intro x hx ε he
 obtain ⟨δ,hδ,h⟩:=hc (proj x) hx ε he
 refine ⟨δ,hδ,?_⟩
 intro y hy hdist
 have hle:=radial_lipschitz y x
 exact h (proj y) hy (by grind)
theorem lift_lip (u:P2 (K:=K)→K)(L:K)(h: Lip2 u L):Lip3 (lift u) L:=by
 refine ⟨h.1,?_⟩
 intro x y hx hy
 have hh:=h.2 (proj x) (proj y) hx hy
 have hle:=radial_lipschitz x y
 have hp:=OrderedRing.mul_le_mul_of_nonneg_left hle (SmartTight.sq_nonneg L)
 unfold lift
 grind
theorem lift_boundary (u:P2 (K:=K)→K)(h:∀x,diskBoundary x→u x=0):∀x,torusBoundary x→lift u x=0:=fun x hx=>h (proj x) hx
theorem lift_nonunique (u v:P2 (K:=K)→K)(h:∃x,disk x∧v x<u x):∃x,torus x∧lift v x<lift u x:=by
 obtain ⟨q,hq,hgap⟩:=h
 have hqc:diskClosed q:=by change norm2 q≤1;have hh:norm2 q<1:=hq;grind
 let x:=diskEmbed q
 have hp:=proj_embed q hqc
 refine ⟨x,?_,?_⟩
 · change disk (proj (diskEmbed q))
   rw[hp];exact hq
 · unfold lift x;rw[hp];exact hgap
theorem torus_bounded (x:P3 (K:=K))(hx:torusClosed x):norm3 x≤10:=by
 have hr:=radius_bounds x hx
 have hspec:=radius_spec x
 have hr9:radius x*radius x≤9:=by
   have hprod:=OrderedRing.mul_nonneg (by grind:0≤3-radius x) (by grind:0≤3+radius x)
   grind
 have hz:=SmartTight.sq_nonneg (radius x-2)
 have h: (radius x-2)*(radius x-2)+x.2.2*x.2.2≤1:=hx
 have hrad:=hspec.2
 unfold radSq at hrad
 unfold norm3 dot3
 grind
structure Counterexample where
 u:P3 (K:=K)→K
 v:P3 (K:=K)→K
 g:P3 (K:=K)→K
 solU:Sol3 u g
 solV:Sol3 v g
 contU:Continuous3 u
 contV:Continuous3 v
 lipG:∃L:K,Lip3 g L
 bdry:∀x,torusBoundary x→u x=0∧v x=0
 compareFails:∃x,torus x∧v x<u x
 noIsolatedExtrema:∀x,torus x→∀δ:K,0<δ→∃y,torus y∧y≠x∧ds3 y x<δ*δ∧u y=u x∧v y=v x
theorem pointwise_comparison_counterexample (a b g:P2 (K:=K)→K)
 (ha:Sol2 a g)(hb:Sol2 b g)(hca:Continuous2 a)(hcb:Continuous2 b)
 (hg:∃L:K,Lip2 g L)(hbd:∀x,diskBoundary x→a x=0∧b x=0)
 (hne:∃x,disk x∧b x<a x):Nonempty (Counterexample (K:=K)):=by
 obtain ⟨L,hL⟩:=hg
 exact ⟨⟨lift a,lift b,lift g,sol_lift a g ha,sol_lift b g hb,lift_cont a hca,lift_cont b hcb,⟨L,lift_lip g L hL⟩,
   fun x hx=>hbd (proj x) hx,lift_nonunique a b hne,fun x hx δ hd=>level_orbit a b x hx δ hd⟩⟩
#print axioms SmartTorus.pointwise_comparison_counterexample
#print axioms SmartTorus.sol_lift
#print axioms SmartTorus.orbit_tangent_zero
#print axioms SmartTorus.jet_restrict
end Field
end SmartTorus
