import Std
namespace SmartPeeling
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def posPart (a:K):K:=@ite K (0≤a) (Classical.propDecidable _) a 0
def curvature (px py xx xy yy:K):K:=-(py*py*xx-2*px*py*xy+px*px*yy)
noncomputable def peel (px py xx xy yy:K):K:=posPart (curvature px py xx xy yy)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem posPart_le (a b:K)(hb:0≤b)(h:a≤b):posPart a≤b:=by unfold posPart;split <;> grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem posPart_pos (a:K)(ha:0≤a):posPart a=a:=by unfold posPart;rw[if_pos ha]
theorem posPart_scale (a c:K)(hc:0<c):posPart (c*a)=c*posPart a:=by
 by_cases h:0≤a
 · rw[posPart_pos _ h,posPart_pos _ (OrderedRing.mul_nonneg (by grind) h)]
 · have hn:=OrderedRing.mul_neg_of_pos_of_neg hc (show a<0 by grind)
   unfold posPart
   rw[if_neg h,if_neg (show ¬0≤c*a by grind)]
   grind
-- Local derivatives of an inverse of a graph y=g(x,t):
-- py=1/gt, px+gx*py=0, xx+2 gx xy+gx² yy+py*gxx=0.
theorem graph_operator (gx gt gxx px py xx xy yy:K)(hgt:gt<0)
 (hY:py*gt=1)(hX:px+gx*py=0)(hXX:xx+2*gx*xy+gx*gx*yy+py*gxx=0):
 peel px py xx xy yy=posPart (-gxx)/((-gt)*(-gt)*(-gt)):=by
 let c:K:=((-gt)*(-gt)*(-gt))⁻¹
 have hprod:0<(-gt)*(-gt)*(-gt):=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (by grind)
 have hc:0<c:=Field.IsOrdered.inv_pos_iff.mpr hprod
 have hcan:((-gt)*(-gt)*(-gt))*c=1:=Field.mul_inv_cancel (by grind)
 have hpy:py*py*py*c⁻¹= -1:=by
   have hn:((-gt)*(-gt)*(-gt))≠0:=by grind
   have hI:c⁻¹=(-gt)*(-gt)*(-gt):=by unfold c;grind
   rw[hI];grind
 have hce:py*py*py= -c:=by
   have h1:(py*py*py)*((-gt)*(-gt)*(-gt))= -1:=by grind
   grind
 have hcur:curvature px py xx xy yy=c*(-gxx):=by
   unfold curvature
   grind
 unfold peel
 rw[hcur,posPart_scale _ _ hc]
 unfold c
 grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem compose_curvature (px py xx xy yy r s:K):
 curvature (r*px) (r*py) (r*xx+s*px*px) (r*xy+s*px*py) (r*yy+s*py*py)=r*r*r*curvature px py xx xy yy:=by
 unfold curvature;grind

theorem compose_peel (px py xx xy yy r s:K)(hr:0<r):
 peel (r*px) (r*py) (r*xx+s*px*px) (r*xy+s*px*py) (r*yy+s*py*py)=r*r*r*peel px py xx xy yy:=by
 unfold peel
 rw[compose_curvature,posPart_scale _ _ (OrderedRing.mul_pos (OrderedRing.mul_pos hr hr) hr)]

theorem graph_fast_barrier (x Y px py xx xy yy:K)(hX:-1≤x∧x≤1)(hY:0<Y)
 (h1:py*(-(1+x*x))=1)(h2:px+(-2*x*Y)*py=0)
 (h3:xx+2*(-2*x*Y)*xy+(-2*x*Y)*(-2*x*Y)*yy+py*(-2*Y)=0):
 Y/4≤peel px py xx xy yy:=by
 have hs:0≤x*x:=by
   by_cases h:0≤x
   · exact OrderedRing.mul_nonneg h h
   · have hp:=OrderedRing.mul_nonneg (show 0≤-x by grind) (show 0≤-x by grind);grind
 have hsq:x*x≤1:=by
   have h:=OrderedRing.mul_nonneg (show 0≤1-x by grind) (show 0≤1+x by grind);grind
 have h0:0<1+x*x:=by grind
 have hpos:0<(1+x*x)*(1+x*x)*(1+x*x):=OrderedRing.mul_pos (OrderedRing.mul_pos h0 h0) h0
 have hsmall:(1+x*x)*(1+x*x)*(1+x*x)≤8:=by
   have hA:=OrderedRing.mul_le_mul_of_nonneg_left (show 1+x*x≤2 by grind) (show 0≤1+x*x by grind)
   have hB:=OrderedRing.mul_le_mul_of_nonneg_right (show 1+x*x≤2 by grind) (show (0:K)≤2 by grind)
   have hC:=OrderedRing.mul_le_mul_of_nonneg_right (show (1+x*x)*(1+x*x)≤4 by grind) (show 0≤1+x*x by grind)
   grind
 have h:=graph_operator (-2*x*Y) (-(1+x*x)) (-2*Y) px py xx xy yy (by grind) h1 h2 h3
 have hp:0≤-(-2*Y):=by grind
 rw[posPart_pos _ hp] at h
 have hne:(-(-(1+x*x)))*(-(-(1+x*x)))*(-(-(1+x*x)))≠0:=by grind
 have hc:=Field.div_mul_cancel (x:= -(-2*Y)) hne
 have hn:peel px py xx xy yy*((1+x*x)*(1+x*x)*(1+x*x))=2*Y:=by
   have hneg:-(-(1+x*x))=1+x*x:=by grind
   rw[hneg] at h hc
   rw[h,hc]
   grind
 by_cases ht:Y/4≤peel px py xx xy yy
 · exact ht
 · have h1:=OrderedRing.mul_lt_mul_of_pos_right (show peel px py xx xy yy<Y/4 by grind) hpos
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hsmall (show 0≤Y/4 by grind)
   grind

theorem mul_cancel_le (a b c:K)(hc:0<c)(h:a*c≤b*c):a≤b:=by
 by_cases ha:a≤b
 · exact ha
 · have hn:=OrderedRing.mul_lt_mul_of_pos_right (show b<a by grind) hc
   grind

theorem slow_graph (gx gt gxx px py xx xy yy W d rho:K)
 (hW:0<W)(hg:W≤-gt)(hd:0≤d)(hρ:d≤rho)
 (hY:py*gt=1)(hX:px+gx*py=0)(hXX:xx+2*gx*xy+gx*gx*yy+py*gxx=0)
 (hcurve:gxx=-(W*W*W*d*d)):
 peel px py xx xy yy≤rho*rho:=by
 have hh:gt<0:=by grind
 have h:=graph_operator gx gt gxx px py xx xy yy hh hY hX hXX
 have hpos:0<(-gt)*(-gt)*(-gt):=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (by grind)
 have hWc:0<W*W*W:=OrderedRing.mul_pos (OrderedRing.mul_pos hW hW) hW
 have hd2:0≤d*d:=OrderedRing.mul_nonneg hd hd
 have hpart:0≤-gxx:=by
   have hm:=OrderedRing.mul_nonneg (show 0≤W*W*W by grind) hd2
   grind
 rw[posPart_pos _ hpart] at h
 have hmul:peel px py xx xy yy*((-gt)*(-gt)*(-gt))=W*W*W*d*d:=by
   rw[h,Field.div_mul_cancel (show (-gt)*(-gt)*(-gt)≠0 by grind)]
   grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hg (show 0≤W*W by
   exact OrderedRing.mul_nonneg (by grind) (by grind))
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hg (show 0≤W*(-gt) by exact OrderedRing.mul_nonneg (by grind) (by grind))
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hg (show 0≤(-gt)*(-gt) by exact OrderedRing.mul_nonneg (by grind) (by grind))
 have hWle:W*W*W≤(-gt)*(-gt)*(-gt):=by grind
 have h4:=OrderedRing.mul_le_mul_of_nonneg_right hWle hd2
 have h5:=OrderedRing.mul_le_mul_of_nonneg_right hρ hd
 have h6:=OrderedRing.mul_le_mul_of_nonneg_left hρ (show 0≤rho by grind)
 have h7:=OrderedRing.mul_le_mul_of_nonneg_right (show d*d≤rho*rho by grind) (show 0≤(-gt)*(-gt)*(-gt) by grind)
 apply mul_cancel_le _ _ _ hpos
 grind

theorem strict_fast (px py xx xy yy Y r s a:K)
 (_hY:0<Y)(hr:0<r)(ha:0<a)
 (hP:Y/4≤peel px py xx xy yy)(hR:5*a*a≤r*r*r*Y):
 a*a<peel (r*px) (r*py) (r*xx+s*px*px) (r*xy+s*px*py) (r*yy+s*py*py):=by
 rw[compose_peel _ _ _ _ _ _ _ hr]
 have hpos:=OrderedRing.mul_pos (OrderedRing.mul_pos hr hr) hr
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hP (show 0≤r*r*r by grind)
 have ha2:=OrderedRing.mul_pos ha ha
 grind

-- The differential test operator is decreasing in the tangential Hessian.
theorem upper_test_peel (px py xx xy yy Xx Xy Yy f:K)
 (hf:0≤f)(hC:peel px py xx xy yy≤f*f)
 (hH:0≤py*py*(Xx-xx)-2*px*py*(Xy-xy)+px*px*(Yy-yy)):
 peel px py Xx Xy Yy≤f*f:=by
 have hh:curvature px py Xx Xy Yy≤curvature px py xx xy yy:=by unfold curvature;grind
 have hv:curvature px py xx xy yy≤peel px py xx xy yy:=by unfold peel posPart;split <;> grind
 exact posPart_le _ _ (OrderedRing.mul_nonneg hf hf) (by grind)

def OneSided (u:K→K)(x l r:K):Prop:=
 ∀e:K,0<e→∃d:K,0<d∧∀h:K,0<h→h<d→
   (l-e)*h≤u x-u (x-h)∧u x-u (x-h)≤(l+e)*h∧
   (r-e)*h≤u (x+h)-u x∧u (x+h)-u x≤(r+e)*h
def UpperLineTest (u:K→K)(x p:K):Prop:=
 ∀e:K,0<e→∃d:K,0<d∧∀h:K,0<h→h<d→
    u (x+h)-u x≤(p+e)*h∧u x-u (x-h)≥(p-e)*h
theorem upward_kink_no_test (u:K→K)(x l r p:K)(h:l<r)(hs:OneSided u x l r):
 ¬UpperLineTest u x p:=by
 intro ht
 let e:K:=(r-l)/8
 have he:0<e:=by
   have h8:0<(8:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hh:=OrderedRing.mul_pos (show 0<r-l by grind) h8
   unfold e;grind
 obtain ⟨d,hd,hs'⟩:=hs e he
 obtain ⟨b,hb,ht'⟩:=ht e he
 let a:K:=@ite K (d≤b) (Classical.propDecidable _) d b
 have ha:0<a∧a≤d∧a≤b:=by unfold a;split <;> grind
 let v:K:=a/2
 have hv:0<v∧v<d∧v<b:=by
   have hinv:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hmul:=OrderedRing.mul_pos ha.1 hinv
   unfold v;grind
 obtain ⟨hL1,hL2,hR1,hR2⟩:=hs' v hv.1 hv.2.1
 obtain ⟨hU,hD⟩:=ht' v hv.1 hv.2.2
 have hl:=mul_cancel_le (p-e) (l+e) v hv.1 (by grind)
 have hr:=mul_cancel_le (r-e) (p+e) v hv.1 (by grind)
 dsimp[e] at hl hr
 grind

def debt : Nat→K
 | 0=>1/8
 | n+1=>debt n / 2
theorem debt_pos (n:Nat):0<(debt n:K):=by
 induction n with
 | zero =>
   unfold debt
   have h:0<(8:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   grind
 | succ n ih =>
   unfold debt
   have h:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hh:=OrderedRing.mul_pos ih h
   grind
theorem debt_le (n:Nat):(debt n:K)≤1/8:=by
 induction n with
 | zero => change (1:K)/8≤1/8;grind
 | succ n ih =>
   have h:=debt_pos (K:=K) n
   unfold debt
   grind
def debtSum : Nat→K
 | 0=>0
 | n+1=>debtSum n+debt n
theorem debtSum_identity (n:Nat):(debtSum n:K)+2*debt n=1/4:=by
 induction n with
 | zero => unfold debtSum debt;grind
 | succ n ih => rw[debtSum,debt];grind
theorem debtSum_nonneg (n:Nat):0≤(debtSum n:K):=by
 induction n with
 | zero => simp [debtSum]
 | succ n ih => unfold debtSum;have h:=debt_pos (K:=K) n;grind
theorem debtSum_le (n:Nat):(debtSum n:K)≤1/4:=by
 have h:=debtSum_identity (K:=K) n
 have h1:=debt_pos (K:=K) n
 have h2:=OrderedRing.mul_pos (show (0:K)<2 by grind) h1
 have hh:(debtSum n:K)≤debtSum n+2*debt n:=by grind
 rwa[ h ] at hh

def productFactor (r:Nat→K):Nat→K
 | 0=>1
 | n+1=>productFactor r n*(1-r n)
theorem productFactor_bound (r:Nat→K)(h:∀n,r n≤debt n)(n:Nat):
 1-debtSum n≤productFactor r n:=by
 induction n with
 | zero => unfold productFactor debtSum;grind
 | succ n ih =>
   have hz:=debt_le (K:=K) n
   have hsum:=debtSum_le (K:=K) n
   have hsum0:=debtSum_nonneg (K:=K) n
   have hd:=debt_pos (K:=K) n
   have hr:=h n
   have hp:=OrderedRing.mul_le_mul_of_nonneg_right ih (show 0≤1-r n by grind)
   have hq:=OrderedRing.mul_le_mul_of_nonneg_left (show 1-debt n≤1-r n by grind) (show 0≤1-debtSum n by grind)
   have hh:=OrderedRing.mul_nonneg hsum0 (show 0≤debt n by grind)
   unfold productFactor debtSum
   grind
theorem velocity_bound (W:K)(hW:0<W)(r:Nat→K)(h:∀n,r n≤debt n)(n:Nat):
 W≤2*W*productFactor r n:=by
 have h1:=productFactor_bound r h n
 have h2:=debtSum_le (K:=K) n
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left (show (1:K)/2≤productFactor r n by grind) (show 0≤2*W by grind)
 grind

-- A literal inverse-front differential certificate at a smooth point.
structure FrontJet (K:Type) [Field K] where
 gx:K
 gt:K
 gxx:K
 px:K
 py:K
 xx:K
 xy:K
 yy:K
 d:K
 inverse_y:py*gt=1
 inverse_x:px+gx*py=0
 inverse_xx:xx+2*gx*xy+gx*gx*yy+py*gxx=0

def SmoothFrontData (W:K)(j:FrontJet K)(rho:K):Prop:=
 0≤j.d∧j.d≤rho∧j.gxx= -(W*W*W*j.d*j.d)
def TestTangentData (j:FrontJet K)(px py xx xy yy:K):Prop:=
 px=j.px∧py=j.py∧
 0≤j.py*j.py*(xx-j.xx)-2*j.px*j.py*(xy-j.xy)+j.px*j.px*(yy-j.yy)
theorem finite_smooth_front (W:K)(hW:0<W)(r:Nat→K)(h:∀n,r n≤debt n)
 (n:Nat)(j:FrontJet K)(rho:K)(hV:-j.gt=2*W*productFactor r n)
 (hData:SmoothFrontData W j rho)(px py xx xy yy:K)(hT:TestTangentData j px py xx xy yy):
 peel px py xx xy yy≤rho*rho:=by
 have hspeed:=velocity_bound W hW r h n
 rw[←hV] at hspeed
 have hc:=slow_graph j.gx j.gt j.gxx j.px j.py j.xx j.xy j.yy W j.d rho
   hW hspeed hData.1 hData.2.1 j.inverse_y j.inverse_x j.inverse_xx hData.2.2
 obtain ⟨hx,hy,hH⟩:=hT
 rw[hx,hy]
 exact upper_test_peel _ _ _ _ _ _ _ _ _ (by have:=hData.1;have:=hData.2.1;grind) hc hH

abbrev PointFun (K:Type):=K→K→K
def LineUpperQuad (u:PointFun K)(x y px py xx xy yy:K):Prop:=
 ∀a b:K,∃δ:K,0<δ∧∀h:K,0<h→h<δ→
 u (x+h*a) (y+h*b)-u x y≤
 h*(px*a+py*b)+(h*h/2)*(xx*a*a+2*xy*a*b+yy*b*b)
def LineTaylor (u:PointFun K)(x y px py xx xy yy:K):Prop:=
 ∀a b e:K,0<e→∃δ:K,0<δ∧∀h:K,0<h→h<δ→
 h*(px*a+py*b)+(h*h/2)*(xx*a*a+2*xy*a*b+yy*b*b)-e*h*h≤u (x+h*a) (y+h*b)-u x y
 ∧u (x+h*a) (y+h*b)-u x y≤h*(px*a+py*b)+(h*h/2)*(xx*a*a+2*xy*a*b+yy*b*b)+e*h*h

theorem small_pos (a b:K)(ha:0<a)(hb:0<b):∃h:K,0<h∧h<a∧h<b:=by
 let m:K:=@ite K (a≤b) (Classical.propDecidable _) a b
 have hm:0<m∧m≤a∧m≤b:=by unfold m;split <;> grind
 let h:=m/2
 have hI:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hh:=OrderedRing.mul_pos hm.1 hI
 refine ⟨h,?_⟩
 unfold h;grind

theorem linear_from_small (a b d:K)(hd:0<d)(h:∀t:K,0<t→t<d→a*t≤b*t*t):a≤0:=by
 by_cases ha:a≤0
 · exact ha
 · have ha0:0<a:=by grind
   by_cases hb:0<b
   · have hi:0<b⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hb
     have hab:0<a*b⁻¹:=OrderedRing.mul_pos ha0 hi
     obtain ⟨t,ht,htd,htb⟩:=small_pos d (a*b⁻¹) hd hab
     have h1:=h t ht htd
     have h2:=mul_cancel_le a (b*t) t ht (by grind)
     have h3:=OrderedRing.mul_lt_mul_of_pos_left htb hb
     have hcan:b*b⁻¹=1:=Field.mul_inv_cancel (by grind)
     have he:b*(a*b⁻¹)=a:=by grind
     rw[he] at h3
     clear h
     grind
   · obtain ⟨t,ht,htd,_⟩:=small_pos d d hd hd
     have h1:=h t ht htd
     have h2:=mul_cancel_le a (b*t) t ht (by grind)
     have hp:=OrderedRing.mul_nonneg (show 0≤-b by grind) (show 0≤t by grind)
     grind

theorem jet_touch_direction (u:PointFun K)(x y px py xx xy yy Px Py Xx Xy Yy a b:K)
 (hT:LineTaylor u x y px py xx xy yy)(hQ:LineUpperQuad u x y Px Py Xx Xy Yy):
 px*a+py*b≤Px*a+Py*b:=by
 obtain ⟨d,hd,hD⟩:=hT a b 1 (by grind)
 obtain ⟨e,he,hE⟩:=hQ a b
 let m:K:=@ite K (d≤e) (Classical.propDecidable _) d e
 have hm:0<m∧m≤d∧m≤e:=by unfold m;split <;> grind
 have hh:px*a+py*b-Px*a-Py*b≤0:=by
   apply linear_from_small (px*a+py*b-Px*a-Py*b)
     ((Xx*a*a+2*Xy*a*b+Yy*b*b-xx*a*a-2*xy*a*b-yy*b*b)/2+1) m hm.1
   intro t ht htM
   have h1:=(hD t ht (by grind)).1
   have h2:=hE t ht (by grind)
   clear hD hE hT hQ
   grind
 grind

theorem jet_touch_grad (u:PointFun K)(x y px py xx xy yy Px Py Xx Xy Yy:K)
 (hT:LineTaylor u x y px py xx xy yy)(hQ:LineUpperQuad u x y Px Py Xx Xy Yy):
 px=Px∧py=Py:=by
 have h1:=jet_touch_direction u x y px py xx xy yy Px Py Xx Xy Yy 1 0 hT hQ
 have h2:=jet_touch_direction u x y px py xx xy yy Px Py Xx Xy Yy (-1) 0 hT hQ
 have h3:=jet_touch_direction u x y px py xx xy yy Px Py Xx Xy Yy 0 1 hT hQ
 have h4:=jet_touch_direction u x y px py xx xy yy Px Py Xx Xy Yy 0 (-1) hT hQ
 grind

theorem jet_touch_hess (u:PointFun K)(x y px py xx xy yy Xx Xy Yy a b:K)
 (hT:LineTaylor u x y px py xx xy yy)(hQ:LineUpperQuad u x y px py Xx Xy Yy):
 0≤(Xx-xx)*a*a+2*(Xy-xy)*a*b+(Yy-yy)*b*b:=by
 let c:= (xx-Xx)*a*a+2*(xy-Xy)*a*b+(yy-Yy)*b*b
 by_cases hc:0<c
 · let E:=c/4
   have hi:0<(4:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hpos:=OrderedRing.mul_pos hc hi
   have hE:0<E:=by unfold E;grind
   obtain ⟨d,hd,hD⟩:=hT a b E hE
   obtain ⟨e,he,hC⟩:=hQ a b
   obtain ⟨t,ht,htd,hte⟩:=small_pos d e hd he
   have h1:=(hD t ht htd).1
   have h2:=hC t ht hte
   have hp:0<t*t:=OrderedRing.mul_pos ht ht
   have hh:0<c*(t*t):=OrderedRing.mul_pos hc hp
   dsimp[E,c] at h1 hh
   grind
 · dsimp[c] at hc
   grind

theorem actual_smooth_front_upper (u:PointFun K)(x y W:K)(hW:0<W)
 (r:Nat→K)(h:∀n,r n≤debt n)(n:Nat)(j:FrontJet K)(rho:K)
 (hV:-j.gt=2*W*productFactor r n)(hData:SmoothFrontData W j rho)
 (hTaylor:LineTaylor u x y j.px j.py j.xx j.xy j.yy)
 (px py xx xy yy:K)(hQ:LineUpperQuad u x y px py xx xy yy):
 peel px py xx xy yy≤rho*rho:=by
 obtain ⟨hx,hy⟩:=jet_touch_grad _ _ _ _ _ _ _ _ _ _ _ _ _ hTaylor hQ
 subst px;subst py
 have hH:=jet_touch_hess _ _ _ _ _ _ _ _ _ _ _ j.py (-j.px) hTaylor hQ
 apply finite_smooth_front W hW r h n j rho hV hData
 unfold TestTangentData
 exact ⟨rfl,rfl,by grind⟩

theorem upper_line_from_quad (u:PointFun K)(x y px py xx xy yy:K)
 (hQ:LineUpperQuad u x y px py xx xy yy):
 UpperLineTest (fun t=>u t y) x px:=by
 intro e he
 obtain ⟨d,hd,hD⟩:=hQ 1 0
 obtain ⟨b,hb,hB⟩:=hQ (-1) 0
 let C:K:=@ite K (xx≤0) (Classical.propDecidable _) 1 (1+xx)
 have hC:0<C∧xx≤C:=by unfold C;split <;> grind
 have hInv:0<C⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hC.1
 have hR:0<e*C⁻¹:=OrderedRing.mul_pos he hInv
 obtain ⟨a,ha,had,hab⟩:=small_pos d b hd hb
 obtain ⟨q,hq,hqa,hqr⟩:=small_pos a (e*C⁻¹) ha hR
 refine ⟨q,hq,?_⟩
 intro t ht htq
 have h1:=hD t ht (by grind)
 have h2:=hB t ht (by grind)
 have h3:=OrderedRing.mul_lt_mul_of_pos_left (show t<e*C⁻¹ by grind) hC.1
 have hcan:C*C⁻¹=1:=Field.mul_inv_cancel (by grind)
 have heq:C*(e*C⁻¹)=e:=by grind
 rw[heq] at h3
 clear hD hB hQ
 have h4:=OrderedRing.mul_le_mul_of_nonneg_right hC.2 (show 0≤t by grind)
 have h5:=OrderedRing.mul_le_mul_of_nonneg_right (show xx*t≤e by grind) (show 0≤t by grind)
 have h6:=OrderedRing.mul_nonneg (show 0≤e by grind) (show 0≤t by grind)
 constructor
 · have heq1:x+t*1=x+t:=by grind
   have heq2:y+t*0=y:=by grind
   rw[heq1,heq2] at h1
   grind
 · have heq1:x+t*(-1)=x-t:=by grind
   have heq2:y+t*0=y:=by grind
   rw[heq1,heq2] at h2
   grind

def Subsol (u rho:PointFun K)(D:K→K→Prop):Prop:=
 ∀x y, D x y→∀px py xx xy yy,LineUpperQuad u x y px py xx xy yy→
 peel px py xx xy yy≤rho x y*rho x y

def FrontCover (u rho:PointFun K)(D:K→K→Prop)(W:K):Prop:=
 ∀x y,D x y→
   (∃n:Nat,∃r:Nat→K,∃j:FrontJet K,
      (∀i,r i≤debt i)∧(-j.gt=2*W*productFactor r n)∧
      SmoothFrontData W j (rho x y)∧LineTaylor u x y j.px j.py j.xx j.xy j.yy)
   ∨(∃l r:K,l<r∧OneSided (fun x=>u x y) x l r)
theorem front_subsol (u rho:PointFun K)(D:K→K→Prop)(W:K)(hW:0<W)
 (hCover:FrontCover u rho D W):Subsol u rho D:=by
 intro x y hD px py xx xy yy hQ
 rcases hCover x y hD with ⟨n,r,j,hr,hV,hData,hT⟩|⟨l,r,hlr,hOne⟩
 · exact actual_smooth_front_upper u x y W hW r hr n j (rho x y) hV hData hT px py xx xy yy hQ
 · exfalso
   exact upward_kink_no_test _ _ _ _ _ hlr hOne (upper_line_from_quad u x y px py xx xy yy hQ)

theorem posPart_ge (a:K):a≤posPart a:=by unfold posPart;split <;> grind
theorem posPart_ge_zero (a:K):0≤posPart a:=by unfold posPart;split <;> grind
theorem upper_quad_transfer (u v:PointFun K)(x y px py xx xy yy:K)
 (hEq:u x y=v x y)(hLe:∀a b,u a b≤v a b)
 (hQ:LineUpperQuad v x y px py xx xy yy):LineUpperQuad u x y px py xx xy yy:=by
 intro a b
 obtain ⟨d,hd,h⟩:=hQ a b
 refine ⟨d,hd,?_⟩
 intro t ht htd
 have h1:=h t ht htd
 have h2:=hLe (x+t*a) (y+t*b)
 grind

theorem zero_line_taylor (x y:K):LineTaylor (fun _ _=>0) x y 0 0 0 0 0:=by
 intro a b e he
 refine ⟨1,by grind,?_⟩
 intro t ht hlt
 have hh:=OrderedRing.mul_nonneg (show 0≤e by grind) (OrderedRing.mul_nonneg (show 0≤t by grind) (show 0≤t by grind))
 grind

theorem zero_subsol (rho:PointFun K)(D:K→K→Prop):Subsol (fun _ _=>0) rho D:=by
 intro x y hD px py xx xy yy hQ
 obtain ⟨hx,hy⟩:=jet_touch_grad _ _ _ _ _ _ _ _ _ _ _ _ _ (zero_line_taylor x y) hQ
 subst px;subst py
 have h0:peel 0 0 xx xy yy=0:=by
   unfold peel curvature
   have h:-(0*0*xx-2*0*0*xy+0*0*yy)=0:=by grind
   rw[h,posPart_pos _ (by grind)]
 rw[h0]
 by_cases h:0≤rho x y
 · exact OrderedRing.mul_nonneg h h
 · have hh:=OrderedRing.mul_nonneg (show 0≤-(rho x y) by grind) (show 0≤-(rho x y) by grind)
   grind

theorem clip_subsol (u rho:PointFun K)(D:K→K→Prop)(h:Subsol u rho D):
 Subsol (fun x y=>posPart (u x y)) rho D:=by
 intro x y hD px py xx xy yy hQ
 by_cases h0:0≤u x y
 · have hEq:u x y=posPart (u x y):=(posPart_pos _ h0).symm
   apply h x y hD px py xx xy yy
   exact upper_quad_transfer u _ _ _ _ _ _ _ _ hEq (fun a b=>posPart_ge (u a b)) hQ
 · have hEq:0=posPart (u x y):=by unfold posPart;rw[if_neg h0]
   apply zero_subsol rho D x y hD px py xx xy yy
   exact upper_quad_transfer (fun _ _=>0) _ _ _ _ _ _ _ _ hEq (fun a b=>posPart_ge_zero (u a b)) hQ

-- This checks the actual complete piecewise inverse-front upper-jet condition.
-- FrontCover depends on local Taylor data and first-derivative corner data,
-- not on any raw upper-jet inequality or the desired subsolution.
theorem full_clipped_front (u rho:PointFun K)(D:K→K→Prop)(W:K)(hW:0<W)
 (hCover:FrontCover u rho D W):Subsol (fun x y=>posPart (u x y)) rho D:=
 clip_subsol u rho D (front_subsol u rho D W hW hCover)
end SmartPeeling





#print axioms SmartPeeling.graph_operator
#print axioms SmartPeeling.graph_fast_barrier
#print axioms SmartPeeling.strict_fast
#print axioms SmartPeeling.slow_graph
#print axioms SmartPeeling.velocity_bound
#print axioms SmartPeeling.upward_kink_no_test
#print axioms SmartPeeling.jet_touch_grad
#print axioms SmartPeeling.jet_touch_hess
#print axioms SmartPeeling.full_clipped_front

