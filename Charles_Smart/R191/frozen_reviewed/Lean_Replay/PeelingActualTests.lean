import PeelingFastBarrier
namespace PeelingActualTests
open Lean.Grind SmartPeeling LayeredPeeling PeelingFastBarrier PeelingChargeBudget
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def quad (px py xx xy yy a b:K):K:=px*a+py*b+(xx*a*a+2*xy*a*b+yy*b*b)/2
def BoxUpper (u:PointFun K)(x y px py xx xy yy:K):Prop:=
 ∃r:K,0<r∧∀a b:K,absK a<r→absK b<r→
 u (x+a) (y+b)-u x y≤quad px py xx xy yy a b
def BoxLower (u:PointFun K)(x y px py xx xy yy:K):Prop:=
 ∃r:K,0<r∧∀a b:K,absK a<r→absK b<r→
 quad px py xx xy yy a b≤u (x+a) (y+b)-u x y
def BoxTaylor (u:PointFun K)(x y px py xx xy yy:K):Prop:=
 ∀e:K,0<e→∃r:K,0<r∧∀a b:K,absK a<r→absK b<r→
 quad px py xx xy yy a b-e*(a*a+b*b)≤u (x+a) (y+b)-u x y∧
 u (x+a) (y+b)-u x y≤quad px py xx xy yy a b+e*(a*a+b*b)
def ActualSubsol (u rho:PointFun K)(D:K→K→Prop):Prop:=
 ∀x y,D x y→∀px py xx xy yy,BoxUpper u x y px py xx xy yy→peel px py xx xy yy≤rho x y*rho x y
def ActualSupsol (u rho:PointFun K)(D:K→K→Prop):Prop:=
 ∀x y,D x y→∀px py xx xy yy,BoxLower u x y px py xx xy yy→rho x y*rho x y≤peel px py xx xy yy

theorem abs_scale_pos (t a:K)(ht:0≤t):absK (t*a)=t*absK a:=by
 unfold absK
 by_cases ha:0≤a
 · have h:=OrderedRing.mul_nonneg ht ha
   rw[if_pos h,if_pos ha]
 · by_cases h1:0≤t*a
   · have hh:=OrderedRing.mul_nonneg ht (show 0≤-a by grind)
     rw[if_pos h1,if_neg ha];grind
   · rw[if_neg h1,if_neg ha];grind

theorem box_upper_to_line (u:PointFun K)(x y px py xx xy yy:K)(h:BoxUpper u x y px py xx xy yy):
 LineUpperQuad u x y px py xx xy yy:=by
 obtain ⟨r,hr,h⟩:=h
 intro a b
 let c:=absK a+absK b+1
 have hc:0<c:=by unfold c;have h1:=abs_nonneg a;have h2:=abs_nonneg b;grind
 let d:=r/c
 have hd:0<d:=div_pos _ _ hr hc
 refine ⟨d,hd,?_⟩
 intro t ht htd
 have h1:=OrderedRing.mul_lt_mul_of_pos_right htd hc
 have hEq:d*c=r:=Field.div_mul_cancel (by grind)
 rw[hEq] at h1
 have hA:=OrderedRing.mul_le_mul_of_nonneg_left (show absK a≤c by unfold c;have:=abs_nonneg b;grind) (show 0≤t by grind)
 have hB:=OrderedRing.mul_le_mul_of_nonneg_left (show absK b≤c by unfold c;have:=abs_nonneg a;grind) (show 0≤t by grind)
 have h2:absK (t*a)<r:=by rw[abs_scale_pos _ _ (by grind)];grind
 have h3:absK (t*b)<r:=by rw[abs_scale_pos _ _ (by grind)];grind
 have hh:=h (t*a) (t*b) h2 h3
 unfold quad at hh
 grind

theorem line_subsol_implies_actual (u rho:PointFun K)(D:K→K→Prop)(h:Subsol u rho D):
 ActualSubsol u rho D:=by
 intro x y hxy px py xx xy yy hQ
 exact h x y hxy px py xx xy yy (box_upper_to_line _ _ _ _ _ _ _ _ hQ)
def BoxMax (u phi:PointFun K)(x y:K):Prop:=
 ∃r:K,0<r∧∀a b:K,absK a<r→absK b<r→
 u (x+a) (y+b)-u x y≤phi (x+a) (y+b)-phi x y
theorem actual_upper_max (u phi:PointFun K)(x y px py xx xy yy δ:K)(hδ:0<δ)
 (hT:BoxTaylor phi x y px py xx xy yy)(hM:BoxMax u phi x y):
 BoxUpper u x y px py (xx+δ) xy (yy+δ):=by
 have hE:0<δ/2:=div_pos _ _ hδ (by grind)
 obtain ⟨r,hr,hR⟩:=hT (δ/2) hE
 obtain ⟨s,hs,hS⟩:=hM
 obtain ⟨q,hq,hqr,hqs⟩:=small_pos r s hr hs
 refine ⟨q,hq,?_⟩
 intro a b ha hb
 have h1:=(hR a b (by grind) (by grind)).2
 have h2:=hS a b (by grind) (by grind)
 unfold quad at *
 grind

theorem no_strict_max_box (u phi rho:PointFun K)(D:K→K→Prop)(x y px py xx xy yy:K)
 (hu:ActualSubsol u rho D)(hx:D x y)
 (hTaylor:BoxTaylor phi x y px py xx xy yy)
 (hStrict:rho x y*rho x y<peel px py xx xy yy):
 ¬BoxMax u phi x y:=by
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
 have hQ:=actual_upper_max u phi x y px py xx xy yy δ hδ hTaylor hM
 have hP:=hu x y hx px py (xx+δ) xy (yy+δ) hQ
 unfold peel at hP
 rw[posPart_pos _ (by grind)] at hP
 grind
theorem global_max_box (u v:PointFun K)(top x y:K)(hxy:sqOpen x y)(hy:y<top)
 (hM:∀a b,sqClosed a b→b≤top→u a b-v a b≤u x y-v x y):
 BoxMax u v x y:=by
 have hx1:0<x+1:=by unfold sqOpen at hxy;grind
 have hx2:0<1-x:=by unfold sqOpen at hxy;grind
 have hy1:0<y+1:=by unfold sqOpen at hxy;grind
 have hy2:0<1-y:=by unfold sqOpen at hxy;grind
 have ht:0<top-y:=by grind
 obtain ⟨d1,hd1,h11,h12⟩:=small_pos (x+1) (1-x) hx1 hx2
 obtain ⟨d2,hd2,h21,h22⟩:=small_pos (y+1) (1-y) hy1 hy2
 obtain ⟨d3,hd3,h31,h32⟩:=small_pos d1 d2 hd1 hd2
 obtain ⟨d,hd,hd3',hdt⟩:=small_pos d3 (top-y) hd3 ht
 refine ⟨d,hd,?_⟩
 intro a b ha hb
 rw[abs_lt_iff] at ha hb
 have hc:sqClosed (x+a) (y+b):=by unfold sqClosed;grind
 have hh:=hM (x+a) (y+b) hc (by grind)
 grind
def ActualTaylorInterface (root:K→K):Prop:=
 ∀a s top T:K,0<a→0<s→∀x y,sqOpen x y→y<top→
 ∃px py xx xy yy b2:K,
  py*(-(1+x*x))=1∧
  px+(-2*x*Y top x y)*py=0∧
  xx+2*(-2*x*Y top x y)*xy+(-2*x*Y top x y)*(-2*x*Y top x y)*yy+py*(-2*Y top x y)=0∧
  BoxTaylor (phi root a s top T) x y
    ((slope root a s (Y top x y))*px) ((slope root a s (Y top x y))*py)
    ((slope root a s (Y top x y))*xx+b2*px*px)
    ((slope root a s (Y top x y))*xy+b2*px*py)
    ((slope root a s (Y top x y))*yy+b2*py*py)
theorem fast_law_positive_actual (u:PointFun K)(f cap root:K→K)
 (hr:CubeRootData root)(hTaylor:ActualTaylorInterface root)(hMax:CompactMaxInterface u root)
 (hu:ActualSubsol u (fun _ y=>f y) sqOpen)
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
     have hLine:=global_max_box u (phi root a s top (cap top)) top X Y' hOpen hYt hM
     exact no_strict_max_box u (phi root a s top (cap top)) (fun _ y=>f y) sqOpen X Y' _ _ _ _ _ hu hOpen hTay hStrict hLine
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

theorem full_fast_law_actual (u:PointFun K)(f cap root:K→K)
 (hr:CubeRootData root)(hTaylor:ActualTaylorInterface root)(hMax:CompactMaxInterface u root)
 (hu:ActualSubsol u (fun _ y=>f y) sqOpen)
 (hBd:∀x y,sqClosed x y→¬sqOpen x y→u x y=0)
 (hf:∀y,0≤f y∧f y≤1)(hCap:CapSpec cap u):
 FastLaw cap f:=by
 intro top s a b ht hs ha hb hroot hLocal
 by_cases hpos:0<a
 · exact fast_law_positive_actual u f cap root hr hTaylor hMax hu hBd hf hCap top s a b ht hs hpos hb hroot hLocal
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
     have hF:=fast_law_positive_actual u f cap root hr hTaylor hMax hu hBd hf hCap top s a B ht hs ha hBnon hRoot
       (fun y hy1 hy2=>by have hh:=hLocal y hy1 hy2;grind)
     unfold e at hBe
     grind
end PeelingActualTests

