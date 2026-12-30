import SmartTorus
namespace SmartTorusDomain
open Lean.Grind SmartTorus
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K]
def seg3 (x y:P3 (K:=K))(t:K):P3 (K:=K):=plus3 (scale3 (1-t) x) (scale3 t y)
def seg2 (x y:P2 (K:=K))(t:K):P2 (K:=K):=((1-t)*x.1+t*y.1,(1-t)*x.2+t*y.2)
def scale2 (a:K)(x:P2 (K:=K)):P2 (K:=K):=(a*x.1,a*x.2)
noncomputable def core (x:P3 (K:=K)):P3 (K:=K):=(2*x.1/radius x,2*x.2.1/radius x,0)
def Core (x:P3 (K:=K)):Prop:=radSq x=4∧x.2.2=0
def segmentInside (x y:P3 (K:=K)):Prop:=∀t:K,0≤t→t≤1→torus (seg3 x y t)
inductive Polygonal : P3 (K:=K)→P3 (K:=K)→Prop where
 | segment {x y}:segmentInside x y→Polygonal x y
 | cat {x y z}:Polygonal x y→Polygonal y z→Polygonal x z
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K] in
theorem norm2_scale (x:P2 (K:=K))(a:K):norm2 (scale2 a x)=a*a*norm2 x:=by unfold norm2 dot2 scale2;grind
omit [HasSquareRoots K] in
theorem norm2_nonneg (x:P2 (K:=K)):0≤norm2 x:=by
 have h1:=SmartTight.sq_nonneg x.1
 have h2:=SmartTight.sq_nonneg x.2
 unfold norm2 dot2;grind
omit [HasSquareRoots K] in
theorem disk_scale (x:P2 (K:=K))(hx:disk x)(a:K)(ha0:0≤a)(ha1:a≤1):disk (scale2 a x):=by
 unfold disk
 rw[norm2_scale]
 have h:=norm2_nonneg x
 have ha:=sq_small a ha0 ha1
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right ha.2 h
 have hlt:norm2 x<1:=hx
 grind
theorem core_spec (x:P3 (K:=K))(hr:0<radius x):Core (core x):=by
 have hx:=radius_spec x
 have hr':radius x*radius x=radSq x:=hx.2
 unfold radSq at hr'
 unfold Core core radSq
 grind
theorem core_radius (x:P3 (K:=K))(h:Core x):radius x=2:=radius_unique x 2 (by grind) (by have h1:=h.1;grind)
theorem core_inside (x:P3 (K:=K))(h:Core x):torus x:=by
 have hr:=core_radius x h
 have hz:=h.2
 unfold torus disk norm2 dot2 proj
 rw[hr,hz];grind
theorem core_segment (x:P3 (K:=K))(hx:torus x):segmentInside x (core x):=by
 intro t ht0 ht1
 have hr:=radius_pos x hx
 have h:=radius_bounds x (by change norm2 (proj x)≤1;have hlt:norm2 (proj x)<1:=hx;grind)
 let v:=scale2 (-t) (proj x)
 have he:seg3 x (core x) t=plus3 x (plane x v):=by
   unfold seg3 core plus3 scale3 plane v scale2 proj
   have hn:radius x≠0:=by grind
   apply Prod.ext
   · simp;grind
   · apply Prod.ext <;> simp <;> grind
 have hv:0≤radius x+v.1:=by
   change 0≤radius x+(-t)*(radius x-2)
   have h1:=OrderedRing.mul_nonneg (by grind:0≤1-t) (by have :=h.1;grind : 0≤radius x)
   grind
 have hp:=plane_proj x hr v hv
 rw[←he] at hp
 have hp':plus2 (proj x) v=scale2 (1-t) (proj x):=by
   unfold plus2 v scale2
   apply Prod.ext <;> simp <;> grind
 rw[hp'] at hp
 unfold torus
 rw[hp]
 exact disk_scale (proj x) hx (1-t) (by grind) (by grind)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K] in
theorem seg_reverse (x y:P3 (K:=K))(t:K):seg3 x y t=seg3 y x (1-t):=by
 unfold seg3 plus3 scale3
 apply Prod.ext
 · simp;grind
 · apply Prod.ext <;> simp <;> grind
theorem segment_reverse (x y:P3 (K:=K))(h:segmentInside x y):segmentInside y x:=by intro t h0 h1;rw[seg_reverse];exact h (1-t) (by grind) (by grind)
def hdot (x y:P3 (K:=K)):K:=x.1*y.1+x.2.1*y.2.1
omit [HasSquareRoots K] in
theorem hdot_bound (x y:P3 (K:=K))(hx:Core x)(hy:Core y):hdot x y≤4:=by
 have h1:=SmartTight.sq_nonneg (x.1-y.1)
 have h2:=SmartTight.sq_nonneg (x.2.1-y.2.1)
 have hx':=hx.1;have hy':=hy.1
 unfold hdot radSq at *
 grind
theorem core_chord (x y:P3 (K:=K))(hx:Core x)(hy:Core y)(hd:0≤hdot x y):segmentInside x y:=by
 intro t ht0 ht1
 let z:=seg3 x y t
 have hz:z.2.2=0:=by
   have hx':=hx.2;have hy':=hy.2
   unfold z seg3 plus3 scale3
   simp [hx',hy'];grind
 have he:radSq z=4*((1-t)*(1-t)+t*t)+2*(1-t)*t*hdot x y:=by
   have hx':=hx.1;have hy':=hy.1
   unfold radSq z seg3 plus3 scale3 hdot at *
   grind
 have htProd:0≤2*(1-t)*t:=OrderedRing.mul_nonneg (by grind) ht0
 have hp:=OrderedRing.mul_nonneg htProd hd
 have hsq:=SmartTight.sq_nonneg (1-2*t)
 have hlo:2≤radSq z:=by rw[he];grind
 have hb:=hdot_bound x y hx hy
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hb htProd
 have hhi:radSq z≤4:=by rw[he];grind
 have hr:=radius_spec z
 have hr1:1<radius z:=by
   by_cases h:1<radius z
   · exact h
   · have hp:=OrderedRing.mul_nonneg (by grind:0≤1-radius z) (by grind:0≤1+radius z)
     grind
 have hr2:radius z≤2:=by
   exact SmartTight.sq_le_sign (radius z) 2 (by grind) (by grind)
 change torus z
 unfold torus disk norm2 dot2 proj
 rw[hz]
 have hlt:=OrderedRing.mul_pos (by grind:0<radius z-1) (by grind:0<3-radius z)
 grind
def turn (x:P3 (K:=K))(s:K):P3 (K:=K):=(s*(-x.2.1),s*x.1,0)
omit [HasSquareRoots K] in
theorem turn_core (x:P3 (K:=K))(hx:Core x)(s:K)(hs:s*s=1):Core (turn x s):=by
 have hx':=hx.1
 unfold Core turn radSq at *
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K] in
theorem turn_orthogonal (x:P3 (K:=K))(s:K):hdot x (turn x s)=0:=by unfold hdot turn;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K] in
theorem turn_dot (x y:P3 (K:=K))(s:K):hdot (turn x s) y=s*hdot (turn x 1) y:=by unfold hdot turn;grind
theorem core_polygon (x y:P3 (K:=K))(hx:Core x)(hy:Core y):Polygonal x y:=by
 classical
 by_cases h:0≤hdot x y
 · exact .segment (core_chord x y hx hy h)
 · let s:K:=if 0≤hdot (turn x 1) y then 1 else -1
   have hs:s*s=1:=by unfold s;split <;> grind
   let z:=turn x s
   have hz:Core z:=turn_core x hx s hs
   have h1:0≤hdot x z:=by unfold z;rw[turn_orthogonal];grind
   have h2:0≤hdot z y:=by
     unfold z;rw[turn_dot]
     unfold s;split <;> grind
   exact .cat (.segment (core_chord x z hx hz h1)) (.segment (core_chord z y hz hy h2))
theorem torus_polygonally_connected (x y:P3 (K:=K))(hx:torus x)(hy:torus y):Polygonal x y:=by
 have hc1:=core_spec x (radius_pos x hx)
 have hc2:=core_spec y (radius_pos y hy)
 exact .cat (.segment (core_segment x hx)) (.cat (core_polygon (core x) (core y) hc1 hc2) (.segment (segment_reverse y (core y) (core_segment y hy))))
omit [HasSquareRoots K] in
theorem coord_inside_disk (p:P2 (K:=K))(hp:disk p):(-1:K)<p.1∧p.1<1∧(-1:K)<p.2∧p.2<1:=by
 have h1:=SmartTight.sq_nonneg p.1
 have h2:=SmartTight.sq_nonneg p.2
 change p.1*p.1+p.2*p.2<1 at hp
 have h1':p.1*p.1<1*1:=by grind
 have h2':p.2*p.2<1*1:=by grind
 have ha:=SmartTight.abs_lt_from_square p.1 1 (by grind) h1'
 have hb:=SmartTight.abs_lt_from_square p.2 1 (by grind) h2'
 exact ⟨ha.1,ha.2,hb.1,hb.2⟩
omit [HasSquareRoots K] in
theorem ds2_close (x y:P2 (K:=K))(δ:K)(hd:0<δ)(h:ds2 y x<δ*δ):
 -δ<y.1-x.1∧y.1-x.1<δ∧-δ<y.2-x.2∧y.2-x.2<δ:=by
 change (y.1-x.1)*(y.1-x.1)+(y.2-x.2)*(y.2-x.2)<δ*δ at h
 have h1:=SmartTight.sq_nonneg (y.1-x.1)
 have h2:=SmartTight.sq_nonneg (y.2-x.2)
 have ha:=SmartTight.abs_lt_from_square (y.1-x.1) δ hd (by grind)
 have hb:=SmartTight.abs_lt_from_square (y.2-x.2) δ hd (by grind)
 exact ⟨ha.1,ha.2,hb.1,hb.2⟩
omit [HasSquareRoots K] in
theorem mul_bounded (a b δ:K)(hd:0<δ)(ha1:(-1:K)<a)(ha2:a<1)(hb1:-δ<b)(hb2:b<δ):a*b≤δ:=by
 by_cases ha:0≤a
 · have hb:b≤δ:=by grind
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hb ha
   have hh':=OrderedRing.mul_le_mul_of_nonneg_right (a:=a) (b:=1) (by grind) (by grind:0≤δ)
   grind
 · have hb:-b≤δ:=by grind
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hb (by grind:0≤-a)
   have hh':=OrderedRing.mul_le_mul_of_nonneg_right (a:=-a) (b:=1) (by grind) (by grind:0≤δ)
   grind
omit [HasSquareRoots K] in
theorem disk_open (x:P2 (K:=K))(hx:disk x):∃δ:K,0<δ∧∀y,ds2 y x<δ*δ→disk y:=by
 have hcoord:=coord_inside_disk x hx
 let gap:=1-norm2 x
 have hg:0<gap:=by unfold gap;have hh:norm2 x<1:=hx;grind
 obtain ⟨δ,hd,hd1,hd2⟩:=SmartTight.minpos (1:K) (gap/5) (by grind) (SmartTight.positive_div _ _ hg (by grind))
 refine ⟨δ,hd,?_⟩
 intro y hy
 have hclose:=ds2_close x y δ hd hy
 have hp1:=mul_bounded x.1 (y.1-x.1) δ hd hcoord.1 hcoord.2.1 hclose.1 hclose.2.1
 have hp2:=mul_bounded x.2 (y.2-x.2) δ hd hcoord.2.2.1 hcoord.2.2.2 hclose.2.2.1 hclose.2.2.2
 have he: norm2 y=norm2 x+2*x.1*(y.1-x.1)+2*x.2*(y.2-x.2)+ds2 y x:=by simp only[norm2,dot2,ds2,minus2];grind
 have hδsq:=OrderedRing.mul_lt_mul_of_pos_left hd1 hd
 have hgap:5*δ<gap:=by grind
 unfold gap at hgap
 unfold disk
 grind
theorem torus_open (x:P3 (K:=K))(hx:torus x):∃δ:K,0<δ∧∀y,ds3 y x<δ*δ→torus y:=by
 obtain ⟨δ,hd,hl⟩:=disk_open (proj x) hx
 exact ⟨δ,hd,fun y hy=>hl (proj y) (by have hh:=radial_lipschitz y x;grind)⟩
omit [HasSquareRoots K] in
theorem product_box (a b δ:K)(_hδ:0<δ)(hb1:-δ<b)(hb2:b<δ):a*b≤absK a*δ∧-(a*b)≤absK a*δ:=by
 unfold absK
 by_cases ha:0≤a
 · rw[if_pos ha]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (a:=b) (b:=δ) (by grind) ha
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (a:=-b) (b:=δ) (by grind) ha
   grind
 · rw[if_neg ha]
   have ha':0≤-a:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (a:=b) (b:=δ) (by grind) ha'
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (a:=-b) (b:=δ) (by grind) ha'
   grind
omit [HasSquareRoots K] in
theorem disk_outside_open (x:P2 (K:=K))(hx:1<norm2 x):∃δ:K,0<δ∧∀y,ds2 y x<δ*δ→1<norm2 y:=by
 let gap:=norm2 x-1
 let M:=2*absK x.1+2*absK x.2+1
 have hg:0<gap:=by unfold gap;grind
 have hM:0<M:=by have ha:=abs_bound x.1;have hb:=abs_bound x.2;unfold M;grind
 obtain ⟨δ,hd,hd1,hd2⟩:=SmartTight.minpos (1:K) (gap/M) (by grind) (SmartTight.positive_div _ _ hg hM)
 refine ⟨δ,hd,?_⟩
 intro y hy
 have hclose:=ds2_close x y δ hd hy
 have h1:=product_box x.1 (y.1-x.1) δ hd hclose.1 hclose.2.1
 have h2:=product_box x.2 (y.2-x.2) δ hd hclose.2.2.1 hclose.2.2.2
 have he: norm2 y=norm2 x+2*x.1*(y.1-x.1)+2*x.2*(y.2-x.2)+ds2 y x:=by simp only[norm2,dot2,ds2,minus2];grind
 have hδ:=OrderedRing.mul_lt_mul_of_pos_right hd2 hM
 have hm1:(gap/M)*M=gap:=by grind
 rw[hm1] at hδ
 have hdist:0≤ds2 y x:=norm2_nonneg (minus2 y x)
 unfold gap M at hδ
 grind
theorem torus_outside_open (x:P3 (K:=K))(hx:1<norm2 (proj x)):∃δ:K,0<δ∧∀y,ds3 y x<δ*δ→1<norm2 (proj y):=by
 obtain ⟨δ,hd,hl⟩:=disk_outside_open (proj x) hx
 exact ⟨δ,hd,fun y hy=>hl (proj y) (by have hh:=radial_lipschitz y x;grind)⟩
theorem boundary_near_both (x:P3 (K:=K))(hx:torusBoundary x)(δ:K)(hδ:0<δ):
 (∃y,ds3 y x<δ*δ∧torus y)∧(∃y,ds3 y x<δ*δ∧¬torusClosed y):=by
 have hxc:torusClosed x:=by change norm2 (proj x)≤1;have hh:norm2 (proj x)=1:=hx;grind
 have hrb:=radius_bounds x hxc
 have hr:0<radius x:=by grind
 let q:=proj x
 have hq:norm2 q=1:=hx
 have hq1:q.1*q.1≤1:=by
   have hz:=SmartTight.sq_nonneg q.2
   unfold norm2 dot2 at hq;grind
 have hb1:=SmartTight.sq_le_sign q.1 1 (by grind) (by grind)
 have hb2:=SmartTight.sq_le_sign (-q.1) 1 (by grind) (by grind)
 obtain ⟨t,ht,ht1,htδ⟩:=SmartTight.minpos (1:K) δ (by grind) hδ
 let hin:=scale2 (-t) q
 let hout:=scale2 t q
 let yin:=plus3 x (plane x hin)
 let yout:=plus3 x (plane x hout)
 have hRin:0≤radius x+hin.1:=by
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hb1 (by grind:0≤t)
   change 0≤radius x+(-t)*q.1
   grind
 have hRout:0≤radius x+hout.1:=by
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hb2 (by grind:0≤t)
   change 0≤radius x+t*q.1
   grind
 have hPin:proj yin=scale2 (1-t) q:=by
   unfold yin;rw [plane_proj x hr hin hRin]
   change plus2 q (scale2 (-t) q)=_
   unfold plus2 scale2
   apply Prod.ext <;> simp <;> grind
 have hPout:proj yout=scale2 (1+t) q:=by
   unfold yout;rw [plane_proj x hr hout hRout]
   change plus2 q (scale2 t q)=_
   unfold plus2 scale2
   apply Prod.ext <;> simp <;> grind
 have hin_dist:ds3 yin x=t*t:=by
   unfold yin ds3
   rw[plane_diff,plane_norm x hr,show hin=scale2 (-t) q by rfl,norm2_scale,hq]
   grind
 have hout_dist:ds3 yout x=t*t:=by
   unfold yout ds3
   rw[plane_diff,plane_norm x hr,show hout=scale2 t q by rfl,norm2_scale,hq]
   grind
 have hnear:=SmartTight.sq_lt_of_between t δ (by grind) htδ
 have hyin:torus yin:=by
   unfold torus disk
   rw[hPin,norm2_scale,hq]
   have hh:=SmartTight.sq_lt_of_between (1-t) 1 (by grind) (by grind)
   grind
 have hyout:¬torusClosed yout:=by
   unfold torusClosed diskClosed
   rw[hPout,norm2_scale,hq]
   have hh:=OrderedRing.mul_pos ht (by grind:0<2+t)
   grind
 exact ⟨⟨yin,by rw[hin_dist];exact hnear,hyin⟩,⟨yout,by rw[hout_dist];exact hnear,hyout⟩⟩
def InClosure (D:P3 (K:=K)→Prop)(x:P3 (K:=K)):Prop:=∀δ:K,0<δ→∃y,ds3 y x<δ*δ∧D y
theorem closure_exact (x:P3 (K:=K)):InClosure torus x↔torusClosed x:=by
 constructor
 · intro h
   by_cases hh:torusClosed x
   · exact hh
   · have hf:1<norm2 (proj x):=by unfold torusClosed diskClosed at hh;grind
     obtain ⟨δ,hd,hl⟩:=torus_outside_open x hf
     obtain ⟨y,hy,hyt⟩:=h δ hd
     have hp:=hl y hy
     change norm2 (proj y)<1 at hyt
     grind
 · intro h δ hd
   by_cases hx:torus x
   · refine ⟨x,?_,hx⟩
     unfold ds3 norm3 dot3 minus3
     have hp:=OrderedRing.mul_pos hd hd
     grind
   · have hb:torusBoundary x:=by
       change norm2 (proj x)=1
       change norm2 (proj x)≤1 at h
       unfold torus disk at hx
       grind
     exact (boundary_near_both x hb δ hd).1
theorem frontier_exact (x:P3 (K:=K)):InClosure torus x∧InClosure (fun y=>¬torus y) x↔torusBoundary x:=by
 constructor
 · rintro ⟨hin,hout⟩
   have hc:torusClosed x:=(closure_exact x).mp hin
   by_cases hx:torus x
   · obtain ⟨δ,hd,h⟩:=torus_open x hx
     obtain ⟨y,hy,hny⟩:=hout δ hd
     exact False.elim (hny (h y hy))
   · change norm2 (proj x)=1
     change norm2 (proj x)≤1 at hc
     unfold torus disk at hx
     grind
 · intro hb
   constructor
   · intro δ hd
     exact (boundary_near_both x hb δ hd).1
   · intro δ hd
     obtain ⟨y,hy,hny⟩:=(boundary_near_both x hb δ hd).2
     refine ⟨y,hy,?_⟩
     intro h
     apply hny
     change norm2 (proj y)≤1
     change norm2 (proj y)<1 at h
     grind
def poly (x:P3 (K:=K)):K:=(radSq x+x.2.2*x.2.2+3)*(radSq x+x.2.2*x.2.2+3)-16*radSq x
def polyGrad (x:P3 (K:=K)):P3 (K:=K):=
 (4*x.1*(radSq x+x.2.2*x.2.2-5),4*x.2.1*(radSq x+x.2.2*x.2.2-5),4*x.2.2*(radSq x+x.2.2*x.2.2+3))
theorem regular_boundary (x:P3 (K:=K))(hx:torusBoundary x):poly x=0∧0<norm3 (polyGrad x):=by
 have hc:torusClosed x:=by change norm2 (proj x)≤1;have hh:norm2 (proj x)=1:=hx;grind
 have hrb:=radius_bounds x hc
 have hr:0<radius x:=by grind
 have hq:norm2 (proj x)=1:=hx
 have hsq:=radius_spec x
 have hR:radSq x+x.2.2*x.2.2+3=4*radius x:=by
   have hsq':=hsq.2
   unfold norm2 dot2 proj at hq
   grind
 have hp:poly x=0:=by unfold poly;rw[hR];grind
 have hg:polyGrad x=scale3 (8*radius x) (plane x (2*(radius x-2),2*x.2.2)):=by
   unfold polyGrad scale3 plane
   have he:radSq x+x.2.2*x.2.2-5=4*radius x-8:=by grind
   rw[he,hR]
   apply Prod.ext
   · simp;grind
   · apply Prod.ext <;> simp <;> grind
 have hN:norm2 (2*(radius x-2),2*x.2.2)=4:=by unfold norm2 dot2 proj at *;grind
 rw[hg,scale_norm,plane_norm x hr _,hN]
 have hp8:=OrderedRing.mul_pos (by grind:0<(8:K)) hr
 have hpos:=OrderedRing.mul_pos (OrderedRing.mul_pos hp8 hp8) (by grind:0<(4:K))
 exact ⟨hp,hpos⟩
omit [HasSquareRoots K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem polynomial_first_order (x h:P3 (K:=K)):
 poly (plus3 x h)-poly x-dot3 (polyGrad x) h
 =2*(norm3 x+3)*norm3 h+(2*dot3 x h+norm3 h)*(2*dot3 x h+norm3 h)-16*radSq h:=by
 simp only[poly,polyGrad,plus3,dot3,norm3,radSq]
 grind
#print axioms SmartTorusDomain.frontier_exact
#print axioms SmartTorusDomain.polynomial_first_order
#print axioms SmartTorusDomain.regular_boundary
#print axioms SmartTorusDomain.torus_polygonally_connected
#print axioms SmartTorusDomain.torus_open
end Field
end SmartTorusDomain
