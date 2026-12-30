import Std
namespace SmartTight
open Lean.Grind
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
class CompleteOrder (K:Type) [LE K] where
 supremum (P:K→Prop) : (∃x,P x)→(∃z,∀x,P x→x≤z)→∃s,(∀x,P x→x≤s)∧∀z,(∀x,P x→x≤z)→s≤z
theorem positive_inv (q:K)(hq:0<q):0<q⁻¹:=by
 by_cases h:0<q⁻¹
 · exact h
 · have hle:q⁻¹≤0:=by grind
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hle (by grind : 0≤q)
   grind
theorem positive_div (x y:K)(hx:0<x)(hy:0<y):0<x/y:=by
 have h:=OrderedRing.mul_pos hx (positive_inv y hy)
 grind
theorem minpos (x y:K)(hx:0<x)(hy:0<y):∃d:K,0<d∧d<x∧d<y:=by
 by_cases h:x≤y
 · refine ⟨x/2,positive_div x 2 hx (by grind),?_⟩
   grind
 · refine ⟨y/2,positive_div y 2 hy (by grind),?_⟩
   grind
theorem interval_local_to_global [CompleteOrder K]
 (f:K→K)(a b c L:K)(hab:a≤b)(hc:0≤c)(hL:0≤L)
 (gl:∀s t,a≤s→s≤t→t≤b→f t-f s≤L*(t-s))
 (loc:∀t,a≤t→t<b→∃δ:K,0<δ∧∀s,t≤s→s≤b→s<t+δ→f s-f t≤c*(s-t)):
 f b-f a≤c*(b-a):=by
 let P:K→Prop:=fun t=>a≤t∧t≤b∧∀r,a≤r→r≤t→f r-f a≤c*(r-a)
 have ha:P a:=by
   refine ⟨by grind,hab,?_⟩
   intro r hr hr'
   have he:r=a:=by grind
   rw [he];grind
 obtain ⟨s,hu,hl⟩:=CompleteOrder.supremum P ⟨a,ha⟩ ⟨b,fun t ht=>ht.2.1⟩
 have hs1:a≤s:=hu a ha
 have hs2:s≤b:=hl b (fun t ht=>ht.2.1)
 have lower:∀r,r<s→∃t,P t∧r<t:=by
   intro r hr
   by_cases hh:∃t,P t∧r<t
   · exact hh
   · have hb:∀t,P t→t≤r:=by
       intro t ht
       by_cases hh':t≤r
       · exact hh'
       · exact False.elim (hh ⟨t,ht,by grind⟩)
     have hx:=hl r hb
     grind
 have goodBelow:∀r,a≤r→r<s→f r-f a≤c*(r-a):=by
   intro r hr hlt
   obtain ⟨t,ht,htr⟩:=lower r hlt
   exact ht.2.2 r hr (by grind)
 have goodS:f s-f a≤c*(s-a):=by
   by_cases h:s=a
   · rw[h];grind
   · by_cases hh:f s-f a≤c*(s-a)
     · exact hh
     · let gap:=f s-f a-c*(s-a)
       have hg:0<gap:=by unfold gap;grind
       have hLp:0<L+1:=by grind
       let d:=gap/(L+1)
       have hd:0<d:=positive_div gap (L+1) hg hLp
       obtain ⟨t,ht,htt⟩:=lower (s-d) (by grind)
       have hts:t≤s:=hu t ht
       have hbound:=gl t s ht.1 hts hs2
       have htg:=ht.2.2 t ht.1 (by grind)
       have hst:0≤s-t:=by grind
       have hprod:=OrderedRing.mul_nonneg hc hst
       have hlt:=OrderedRing.mul_lt_mul_of_pos_left (a:=s-t) (b:=d) (by grind) hLp
       have hd_eq:(L+1)*d=gap:=by unfold d;grind
       grind
 have hs:P s:=⟨hs1,hs2,fun r hra hrs=>by
   by_cases he:r=s
   · rw[he];exact goodS
   · exact goodBelow r hra (by grind)⟩
 have he:s=b:=by
   by_cases he:s=b
   · exact he
   · have hb:s<b:=by grind
     obtain ⟨δ,hδ,hlocal⟩:=loc s hs1 hb
     obtain ⟨d,hd,hd1,hd2⟩:=minpos δ (b-s) hδ (by grind)
     have hnext:P (s+d):=by
       refine ⟨by grind,by grind,?_⟩
       intro r hra hr
       by_cases hh:r≤s
       · exact hs.2.2 r hra hh
       · have hh':=hlocal r (by grind) (by grind) (by grind)
         grind
     have hh:=hu (s+d) hnext
     grind
 rw[←he]
 exact goodS
theorem local_to_interior [CompleteOrder K](f:K→K)(c L:K)(hc:0≤c)(hL:0≤L)
 (gl:∀s t,0≤s→s≤t→t≤1→f t-f s≤L*(t-s))
 (loc:∀t,0<t→t<1→∃δ:K,0<δ∧∀s,t≤s→s<1→s<t+δ→f s-f t≤c*(s-t))
 (a b:K)(ha:0<a)(hab:a≤b)(hb:b<1):f b-f a≤c*(b-a):=by
 apply interval_local_to_global f a b c L hab hc hL
 · intro s t hs hst ht;exact gl s t (by grind) hst (by grind)
 · intro t ha' hb'
   obtain ⟨δ,hδ,h⟩:=loc t (by grind) (by grind)
   exact ⟨δ,hδ,fun s hts hs hδ'=>h s hts (by grind) hδ'⟩
theorem local_to_left [CompleteOrder K](f:K→K)(c L:K)(hc:0≤c)(hL:0≤L)
 (gl:∀s t,0≤s→s≤t→t≤1→f t-f s≤L*(t-s))
 (loc:∀t,0<t→t<1→∃δ:K,0<δ∧∀s,t≤s→s<1→s<t+δ→f s-f t≤c*(s-t))
 (b:K)(hb:0<b)(hb1:b<1):f b-f 0≤c*b:=by
 by_cases h:f b-f 0≤c*b
 · exact h
 · let gap:=f b-f 0-c*b
   have hg:0<gap:=by unfold gap;grind
   have hLp:0<L+1:=by grind
   obtain ⟨d,hd,hd1,hd2⟩:=minpos b (gap/(L+1)) hb (positive_div gap (L+1) hg hLp)
   have h1:=local_to_interior f c L hc hL gl loc d b hd (by grind) hb1
   have h2:=gl 0 d (by grind) (by grind) (by grind)
   have hp:=OrderedRing.mul_nonneg hc (by grind : 0≤d)
   have hh:=OrderedRing.mul_lt_mul_of_pos_left hd2 hLp
   have he:(L+1)*(gap/(L+1))=gap:=by grind
   grind
theorem local_to_right [CompleteOrder K](f:K→K)(c L:K)(hc:0≤c)(hL:0≤L)
 (gl:∀s t,0≤s→s≤t→t≤1→f t-f s≤L*(t-s))
 (loc:∀t,0<t→t<1→∃δ:K,0<δ∧∀s,t≤s→s<1→s<t+δ→f s-f t≤c*(s-t))
 (a:K)(ha:0<a)(ha1:a<1):f 1-f a≤c*(1-a):=by
 by_cases h:f 1-f a≤c*(1-a)
 · exact h
 · let gap:=f 1-f a-c*(1-a)
   have hg:0<gap:=by unfold gap;grind
   have hLp:0<L+1:=by grind
   obtain ⟨d,hd,hd1,hd2⟩:=minpos (1-a) (gap/(L+1)) (by grind) (positive_div gap (L+1) hg hLp)
   have h1:=local_to_interior f c L hc hL gl loc a (1-d) ha (by grind) (by grind)
   have h2:=gl (1-d) 1 (by grind) (by grind) (by grind)
   have hp:=OrderedRing.mul_nonneg hc (by grind : 0≤d)
   have hh:=OrderedRing.mul_lt_mul_of_pos_left hd2 hLp
   have he:(L+1)*(gap/(L+1))=gap:=by grind
   grind
theorem sq_le_sign (x y:K)(hy:0≤y)(h:x*x≤y*y):x≤y:=by
 by_cases hle:x≤y
 · exact hle
 · have hp:=OrderedRing.mul_pos (by grind:0<x-y) (by grind:0<x+y)
   grind
theorem sq_nonneg (x:K):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have hh:0≤-x:=by grind
   have hp:=OrderedRing.mul_nonneg hh hh
   grind
theorem sq_lt_of_between (x r:K)(h:0≤x)(hr:x<r):x*x<r*r:=by
 have hp:=OrderedRing.mul_pos (by grind:0<r-x) (by grind:0<r+x)
 grind
theorem abs_lt_from_square (x r:K)(hr:0<r)(hs:x*x<r*r):-r<x∧x<r:=by
 constructor
 · by_cases h:-r<x
   · exact h
   · have h1:=OrderedRing.mul_nonneg (by grind:0≤-r-x) (by grind:0≤r-x)
     grind
 · by_cases h:x<r
   · exact h
   · have h1:=OrderedRing.mul_nonneg (by grind:0≤x-r) (by grind:0≤x+r)
     grind
def sumV : {n:Nat}→(Fin n→K)→K
 | 0,_=>0
 | n+1,f=>f 0+sumV (fun i:Fin n=>f ⟨i.val+1,by omega⟩)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_zero (n:Nat):sumV (fun _:Fin n=>(0:K))=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[sumV,ih];grind
theorem sumV_nonneg {n:Nat}(f:Fin n→K)(h:∀i,0≤f i):0≤sumV f:=by
 induction n with
 | zero=>simp[sumV]
 | succ n ih=>
   have h0:=h 0
   have ht:=ih (fun i=>f ⟨i.val+1,by omega⟩) (fun _=>h _)
   simp only[sumV];grind
theorem sumV_mono {n:Nat}(f g:Fin n→K)(h:∀i,f i≤g i):sumV f≤sumV g:=by
 induction n with
 | zero=>simp[sumV]
 | succ n ih=>
   have h0:=h 0
   have ht:=ih (fun i=>f ⟨i.val+1,by omega⟩) (fun i=>g ⟨i.val+1,by omega⟩) (fun _=>h _)
   simp only[sumV];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_mul_left {n:Nat}(f:Fin n→K)(a:K):sumV (fun i=>a*f i)=a*sumV f:=by
 induction n with
 | zero=>simp[sumV];grind
 | succ n ih=>simp only[sumV,ih];grind
theorem sumV_coord_le {n:Nat}(f:Fin n→K)(hf:∀i,0≤f i)(i:Fin n):f i≤sumV f:=by
 induction n with
 | zero=>exact Fin.elim0 i
 | succ n ih=>
   simp only[sumV]
   by_cases h:i.val=0
   · have hi:i=0:=Fin.ext h
     rw [hi]
     have ht:=sumV_nonneg (fun i:Fin n=>f ⟨i.val+1,by omega⟩) (fun _=>hf _)
     grind
   · let j:Fin n:=⟨i.val-1,by omega⟩
     have he:⟨j.val+1,by omega⟩=i:=by apply Fin.ext;change j.val+1=i.val;dsimp[j];omega
     have hh:=ih (fun i:Fin n=>f ⟨i.val+1,by omega⟩) (fun _=>hf _) j
     rw [he] at hh
     have h0:=hf 0
     grind
abbrev Vec (n:Nat):Type:=Fin n→K
def distSq {n:Nat}(x y:Vec (K:=K) n):K:=sumV (fun i=>(x i-y i)*(x i-y i))
theorem distSq_nonneg {n:Nat}(x y:Vec (K:=K) n):0≤distSq x y:=sumV_nonneg _ (fun _=>sq_nonneg _)
theorem coord_sq_le {n:Nat}(x y:Vec (K:=K) n)(i:Fin n):(x i-y i)*(x i-y i)≤distSq x y:=sumV_coord_le (fun i=>(x i-y i)*(x i-y i)) (fun _=>sq_nonneg _) i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem distSq_same {n:Nat}(x:Vec (K:=K) n):distSq x x=0:=by
 unfold distSq
 have he:(fun i=> (x i-x i)*(x i-x i))=(fun _=>0):=by funext i;grind
 rw[he,sumV_zero]
def closed {n:Nat}(x:Vec (K:=K) n):Prop:=∀i,0≤x i∧x i≤1
def opened {n:Nat}(x:Vec (K:=K) n):Prop:=∀i,0<x i∧x i<1
def boundary {n:Nat}(x:Vec (K:=K) n):Prop:=closed x∧∃i,x i=0∨x i=1
def GLip {n:Nat}(v:Vec (K:=K) n→Vec (K:=K) n)(L:K):Prop:=
 0≤L∧∀x y,closed x→closed y→distSq (v x) (v y)≤L*L*distSq x y
def LocalBound {n:Nat}(v:Vec (K:=K) n→Vec (K:=K) n)(x:Vec (K:=K) n)(c:K):Prop:=
 0≤c∧∃r:K,0<r∧∀a b,opened a→opened b→distSq x a<r*r→distSq x b<r*r→distSq (v a) (v b)≤c*c*distSq a b
def LocalLE {n:Nat}(v:Vec (K:=K) n→Vec (K:=K) n)(x:Vec (K:=K) n)(c:K):Prop:=
 ∀ε:K,0<ε→LocalBound v x (c+ε)
def ExactLocal {n:Nat}(v:Vec (K:=K) n→Vec (K:=K) n)(x:Vec (K:=K) n)(c:K):Prop:=
 0≤c∧LocalLE v x c∧∀d:K,0≤d→d<c→¬LocalBound v x d
def line {n:Nat}(x:Vec (K:=K) (n+1))(t:K):Vec (K:=K) (n+1):=fun i=>if i.val=0 then t else x i
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_zero {n:Nat}(x:Vec (K:=K) (n+1))(t:K):line x t 0=t:=by simp[line]
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_self {n:Nat}(x:Vec (K:=K) (n+1)):line x (x 0)=x:=by
 funext i
 unfold line
 split
 · have he:i=0:=Fin.ext ‹_›;rw[he]
 · rfl
theorem line_closed {n:Nat}(x:Vec (K:=K) (n+1))(h:opened x)(t:K)(ht0:0≤t)(ht1:t≤1):closed (line x t):=by
 intro i
 unfold line;split
 · exact ⟨ht0,ht1⟩
 · have hh:=h i;grind
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_open {n:Nat}(x:Vec (K:=K) (n+1))(h:opened x)(t:K)(ht0:0<t)(ht1:t<1):opened (line x t):=by
 intro i
 unfold line;split
 · exact ⟨ht0,ht1⟩
 · exact h i
theorem line_bdry_zero {n:Nat}(x:Vec (K:=K) (n+1))(h:opened x):boundary (line x 0):=
 ⟨line_closed x h 0 (by grind) (by grind),⟨0,Or.inl (line_zero x 0)⟩⟩
theorem line_bdry_one {n:Nat}(x:Vec (K:=K) (n+1))(h:opened x):boundary (line x 1):=
 ⟨line_closed x h 1 (by grind) (by grind),⟨0,Or.inr (line_zero x 1)⟩⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_dist {n:Nat}(x:Vec (K:=K) (n+1))(s t:K):distSq (line x s) (line x t)=(s-t)*(s-t):=by
 unfold distSq
 simp only[sumV,line_zero]
 have h:(fun i:Fin n=> (line x s ⟨i.val+1,by omega⟩-line x t ⟨i.val+1,by omega⟩)*(line x s ⟨i.val+1,by omega⟩-line x t ⟨i.val+1,by omega⟩))=(fun _=>0):=by
   funext i;simp[line];grind
 rw[h,sumV_zero];grind
theorem field_slope {n:Nat}(v:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))(x:Vec (K:=K) (n+1))(s t L:K)
 (hst:s≤t)(hL:0≤L)(h:distSq (v (line x s)) (v (line x t))≤L*L*distSq (line x s) (line x t)):
 v (line x t) 0-v (line x s) 0≤L*(t-s):=by
 rw[line_dist] at h
 have hh:=coord_sq_le (v (line x s)) (v (line x t)) 0
 have hh' : (v (line x t) 0-v (line x s) 0)*(v (line x t) 0-v (line x s) 0)≤(L*(t-s))*(L*(t-s)):=by grind
 exact sq_le_sign _ _ (OrderedRing.mul_nonneg hL (by grind)) hh'
theorem line_global_slope {n:Nat}(v:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))(x:Vec (K:=K) (n+1))(hx:opened x)(L:K)(hL:GLip v L):
 ∀s t,0≤s→s≤t→t≤1→v (line x t) 0-v (line x s) 0≤L*(t-s):=by
 intro s t hs hst ht
 exact field_slope v x s t L hst hL.1 (hL.2 _ _ (line_closed x hx s hs (by grind)) (line_closed x hx t (by grind) ht))
theorem line_local_slope {n:Nat}(v:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))(x:Vec (K:=K) (n+1))(hx:opened x)
 (ε:K)(he:0<ε)(h:∀y,opened y→LocalLE v y 1):
 ∀t,0<t→t<1→∃δ:K,0<δ∧∀s,t≤s→s<1→s<t+δ→v (line x s) 0-v (line x t) 0≤(1+ε)*(s-t):=by
 intro t ht0 ht1
 obtain ⟨hc,r,hr,hlocal⟩:=h (line x t) (line_open x hx t ht0 ht1) ε he
 refine ⟨r,hr,?_⟩
 intro s hts hs1 hsδ
 have htsSq:distSq (line x t) (line x s)<r*r:=by
   rw[line_dist]
   have hh:=sq_lt_of_between (s-t) r (by grind) (by grind)
   grind
 have htt:distSq (line x t) (line x t)<r*r:=by
   rw[distSq_same]
   exact OrderedRing.mul_pos hr hr
 have hh:=hlocal (line x t) (line x s) (line_open x hx t ht0 ht1) (line_open x hx s (by grind) hs1) htt htsSq
 exact field_slope v x t s _ hts hc hh
theorem line_left_exact [CompleteOrder K] {n:Nat}(v:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))(x:Vec (K:=K) (n+1))(hx:opened x)(L:K)(hL:GLip v L)
 (h:∀y,opened y→LocalLE v y 1)(b:K)(hb:0<b)(hb1:b<1):
 v (line x b) 0-v (line x 0) 0≤b:=by
 let f:=fun t=>v (line x t) 0
 by_cases hh:f b-f 0≤b
 · exact hh
 · let gap:=f b-f 0-b
   have hg:0<gap:=by unfold gap;grind
   let ε:=gap/(b+1)
   have hp:0<b+1:=by grind
   have he:0<ε:=positive_div gap _ hg hp
   have hh':=local_to_left f (1+ε) L (by grind) hL.1 (line_global_slope v x hx L hL) (line_local_slope v x hx ε he h) b hb hb1
   have heq:(b+1)*ε=gap:=by unfold ε;grind
   have hcontr:False:=by grind
   exact False.elim hcontr
theorem line_right_exact [CompleteOrder K] {n:Nat}(v:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))(x:Vec (K:=K) (n+1))(hx:opened x)(L:K)(hL:GLip v L)
 (h:∀y,opened y→LocalLE v y 1)(a:K)(ha:0<a)(ha1:a<1):
 v (line x 1) 0-v (line x a) 0≤1-a:=by
 let f:=fun t=>v (line x t) 0
 by_cases hh:f 1-f a≤1-a
 · exact hh
 · let gap:=f 1-f a-(1-a)
   have hg:0<gap:=by unfold gap;grind
   let ε:=gap/(2-a)
   have hp:0<2-a:=by grind
   have he:0<ε:=positive_div gap _ hg hp
   have hh':=local_to_right f (1+ε) L (by grind) hL.1 (line_global_slope v x hx L hL) (line_local_slope v x hx ε he h) a ha ha1
   have heq:(2-a)*ε=gap:=by unfold ε;grind
   have hcontr:False:=by grind
   exact False.elim hcontr
theorem no_local_drop [CompleteOrder K] {n:Nat}(v:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))(L:K)(hL:GLip v L)
 (hB:∀x,boundary x→v x 0=x 0)(h:∀x,opened x→LocalLE v x 1):
 ∀x,opened x→∀c:K,0≤c→c<1→¬LocalBound v x c:=by
 intro x hx c hc0 hc1 hloc
 obtain ⟨_,r,hr,hlocal⟩:=hloc
 have h0:=hx 0
 obtain ⟨d0,hd0,hdr,hdx⟩:=minpos r (x 0) hr h0.1
 obtain ⟨d,hd,hdd0,hd1⟩:=minpos d0 (1-x 0) hd0 (by grind)
 let a:=x 0-d
 let b:=x 0+d
 have ha:0<a:=by unfold a;grind
 have hb:b<1:=by unfold b;grind
 have hab:a<b:=by unfold a b;grind
 have ha1:a<1:=by grind
 have hb0:0<b:=by grind
 have hda:distSq x (line x a)<r*r:=by
   have hh:=line_dist x (x 0) a
   rw [line_self] at hh
   rw[hh]
   have hdd:=sq_lt_of_between d r (by grind) (by grind)
   unfold a;grind
 have hdb:distSq x (line x b)<r*r:=by
   have hh:=line_dist x (x 0) b
   rw[line_self] at hh
   rw[hh]
   have hdd:=sq_lt_of_between d r (by grind) (by grind)
   unfold b;grind
 have hmid:=field_slope v x a b c (by grind) hc0 (hlocal _ _ (line_open x hx a ha ha1) (line_open x hx b hb0 hb) hda hdb)
 have hleft:=line_left_exact v x hx L hL h a ha ha1
 have hright:=line_right_exact v x hx L hL h b hb0 hb
 have hbd0:=hB _ (line_bdry_zero x hx)
 have hbd1:=hB _ (line_bdry_one x hx)
 rw [line_zero] at hbd0 hbd1
 have hp:=OrderedRing.mul_pos (by grind:0<1-c) (by grind:0<b-a)
 grind
noncomputable def clamp (t:K):K:=by classical exact if t≤1/2 then t else 1/2
theorem clamp_contract (s t:K):(clamp s-clamp t)*(clamp s-clamp t)≤(s-t)*(s-t):=by
 unfold clamp
 by_cases h:s≤1/2 <;> by_cases h':t≤1/2 <;> simp [h,h'] <;> try grind
 · have h1:=OrderedRing.mul_nonneg (by grind:0≤t-1/2) (by grind:0≤t+1/2-2*s)
   grind
 · have h1:=OrderedRing.mul_nonneg (by grind:0≤s-1/2) (by grind:0≤s+1/2-2*t)
   grind
 · have hh:=sq_nonneg (s-t);grind
noncomputable def u {n:Nat}(x:Vec (K:=K) (n+1)):Vec (K:=K) (n+1):=fun i=>if i.val=0 then x i else clamp (x i)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem u_zero {n:Nat}(x:Vec (K:=K) (n+1)):u x 0=x 0:=by simp[u]
theorem u_glip {n:Nat}:GLip (u (n:=n) (K:=K)) 1:=by
 constructor
 · grind
 · intro x y _ _
   unfold distSq
   have h:∀i:Fin (n+1),(u x i-u y i)*(u x i-u y i)≤(x i-y i)*(x i-y i):=by
     intro i
     unfold u
     by_cases hi:i.val=0
     · simp[hi]
     · simp[hi];exact clamp_contract _ _
   have hh:=sumV_mono _ _ h
   grind
theorem u_local_le {n:Nat}(x:Vec (K:=K) (n+1)):LocalLE u x 1:=by
 intro ε he
 refine ⟨by grind,1,by grind,?_⟩
 intro a b ha hb h1 h2
 have hac:closed a:=fun i=>by have :=ha i;grind
 have hbc:closed b:=fun i=>by have :=hb i;grind
 have hh:distSq (u a) (u b)≤1*1*distSq a b:=(u_glip (K:=K) (n:=n)).2 a b hac hbc
 have hnn:=distSq_nonneg a b
 have hh':1≤(1+ε)*(1+ε):=by have hs:=OrderedRing.mul_nonneg (by grind:0≤ε) (by grind:0≤ε);grind
 have hh'':=OrderedRing.mul_le_mul_of_nonneg_right hh' hnn
 grind
theorem u_no_drop {n:Nat}(x:Vec (K:=K) (n+1))(hx:opened x)(c:K)(hc0:0≤c)(hc1:c<1):¬LocalBound u x c:=by
 intro hloc
 obtain ⟨_,r,hr,hlocal⟩:=hloc
 have h0:=hx 0
 obtain ⟨d,hd,hd1,hd2⟩:=minpos r (1-x 0) hr (by grind)
 let t:=x 0+d
 have ht0:0<t:=by unfold t;grind
 have ht1:t<1:=by unfold t;grind
 have hh:=line_dist x (x 0) t
 rw[line_self] at hh
 have hdist:distSq x (line x t)<r*r:=by
   rw[hh];have hdd:=sq_lt_of_between d r (by grind) hd1;unfold t;grind
 have hh0:distSq x x<r*r:=by rw[distSq_same];exact OrderedRing.mul_pos hr hr
 have hbound:=hlocal x (line x t) hx (line_open x hx t ht0 ht1) hh0 hdist
 have hcoord:=coord_sq_le (u x) (u (line x t)) 0
 rw[u_zero,u_zero,line_zero] at hcoord
 have hp:=OrderedRing.mul_pos (by grind:0<1-c) (by grind:0<1+c)
 have hpc:0<1-c*c:=by grind
 have hpd:=OrderedRing.mul_pos hd hd
 have hbad:=OrderedRing.mul_pos hpc hpd
 rw [hh] at hbound
 unfold t at hcoord hbound
 grind
theorem u_exact_local {n:Nat}(x:Vec (K:=K) (n+1))(hx:opened x):ExactLocal u x 1:=
 ⟨by grind,u_local_le x,fun c hc hc'=>u_no_drop x hx c hc hc'⟩
def TightConstant {n:Nat}(w:Vec (K:=K) (n+1)→Vec (K:=K) (n+1)):Prop:=
 GLip w 1∧(∀x,opened x→ExactLocal w x 1)∧
 ∀v,LipFinite v→(∀x,boundary x→v x=w x)→(∀x,opened x→LocalLE v x 1)→∀x,opened x→∀c:K,0≤c→c<1→¬LocalBound v x c
where LipFinite v:=∃L:K,GLip v L
theorem u_tight [CompleteOrder K] {n:Nat}:TightConstant (u (n:=n) (K:=K)):=by
 refine ⟨u_glip,u_exact_local,?_⟩
 intro v hL hsame hloc
 obtain ⟨L,hL⟩:=hL
 apply no_local_drop v L hL _ hloc
 intro x hx
 rw [hsame x hx,u_zero]
noncomputable def diagMap (φ:K→K){n:Nat}(x:Vec (K:=K) (n+1)):Vec (K:=K) (n+1):=fun i=>if i.val=0 then x i else φ (x i)
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diag_zero (φ:K→K){n:Nat}(x:Vec (K:=K) (n+1)):diagMap φ x 0=x 0:=by simp[diagMap]
theorem diag_glip (φ:K→K)(hφ:∀s t,(φ s-φ t)*(φ s-φ t)≤(s-t)*(s-t)){n:Nat}:GLip (diagMap φ (n:=n)) 1:=by
 constructor
 · grind
 · intro x y _ _
   unfold distSq
   have h:∀i:Fin (n+1),(diagMap φ x i-diagMap φ y i)*(diagMap φ x i-diagMap φ y i)≤(x i-y i)*(x i-y i):=by
     intro i;unfold diagMap
     by_cases hi:i.val=0
     · simp[hi]
     · simp[hi];exact hφ _ _
   have hh:=sumV_mono _ _ h
   grind
theorem diag_local_le (φ:K→K)(hφ:∀s t,(φ s-φ t)*(φ s-φ t)≤(s-t)*(s-t)){n:Nat}(x:Vec (K:=K) (n+1)):LocalLE (diagMap φ) x 1:=by
 intro ε he
 refine ⟨by grind,1,by grind,?_⟩
 intro a b ha hb h1 h2
 have hac:closed a:=fun i=>by have :=ha i;grind
 have hbc:closed b:=fun i=>by have :=hb i;grind
 have hh:distSq (diagMap φ a) (diagMap φ b)≤1*1*distSq a b:=(diag_glip φ hφ (n:=n)).2 a b hac hbc
 have hnn:=distSq_nonneg a b
 have hh':1≤(1+ε)*(1+ε):=by have hs:=OrderedRing.mul_nonneg (by grind:0≤ε) (by grind:0≤ε);grind
 have hh'':=OrderedRing.mul_le_mul_of_nonneg_right hh' hnn
 grind
theorem diag_no_drop (φ:K→K){n:Nat}(x:Vec (K:=K) (n+1))(hx:opened x)(c:K)(hc0:0≤c)(hc1:c<1):¬LocalBound (diagMap φ) x c:=by
 intro hloc
 obtain ⟨_,r,hr,hlocal⟩:=hloc
 have h0:=hx 0
 obtain ⟨d,hd,hd1,hd2⟩:=minpos r (1-x 0) hr (by grind)
 let t:=x 0+d
 have ht0:0<t:=by unfold t;grind
 have ht1:t<1:=by unfold t;grind
 have hh:=line_dist x (x 0) t
 rw[line_self] at hh
 have hdist:distSq x (line x t)<r*r:=by
   rw[hh];have hdd:=sq_lt_of_between d r (by grind) hd1;unfold t;grind
 have hh0:distSq x x<r*r:=by rw[distSq_same];exact OrderedRing.mul_pos hr hr
 have hbound:=hlocal x (line x t) hx (line_open x hx t ht0 ht1) hh0 hdist
 have hcoord:=coord_sq_le (diagMap φ x) (diagMap φ (line x t)) 0
 rw[diag_zero,diag_zero,line_zero] at hcoord
 have hp:=OrderedRing.mul_pos (by grind:0<1-c) (by grind:0<1+c)
 have hpc:0<1-c*c:=by grind
 have hpd:=OrderedRing.mul_pos hd hd
 have hbad:=OrderedRing.mul_pos hpc hpd
 rw [hh] at hbound
 unfold t at hcoord hbound
 grind
theorem diag_tight [CompleteOrder K](φ:K→K)(hφ:∀s t,(φ s-φ t)*(φ s-φ t)≤(s-t)*(s-t)){n:Nat}:TightConstant (diagMap φ (n:=n)):=by
 refine ⟨diag_glip φ hφ,fun x hx=>⟨by grind,diag_local_le φ hφ x,fun c h0 h1=>diag_no_drop φ x hx c h0 h1⟩,?_⟩
 intro v hL hsame hloc
 obtain ⟨L,hL⟩:=hL
 apply no_local_drop v L hL _ hloc
 intro x hx
 rw [hsame x hx,diag_zero]
def diagOp {n:Nat}(k:Nat)(v:Vec (K:=K) n):Vec (K:=K) n:=fun i=>if i.val<k then v i else 0
def dot {n:Nat}(v w:Vec (K:=K) n):K:=sumV (fun i=>v i*w i)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diagonal_gram {n:Nat}(k:Nat)(v w:Vec (K:=K) n):dot (diagOp k v) (diagOp k w)=dot v (diagOp k w):=by
 unfold dot
 congr
 funext i
 unfold diagOp
 split <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diag_idempotent {n:Nat}(k:Nat)(v:Vec (K:=K) n):diagOp k (diagOp k v)=diagOp k v:=by
 funext i;unfold diagOp;split <;> simp_all
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eigenspace_one {n:Nat}(k:Nat)(v:Vec (K:=K) n):diagOp k v=v↔∀i:Fin n,k≤i.val→v i=0:=by
 constructor
 · intro h i hi
   have hh:=congrFun h i
   simpa[diagOp,Nat.not_lt.mpr hi] using hh.symm
 · intro h
   funext i
   unfold diagOp
   split
   · rfl
   · exact (h i (by omega)).symm
def includeE {n k:Nat}(_hk:k≤n)(v:Vec (K:=K) k):Vec (K:=K) n:=fun i=>if hi:i.val<k then v ⟨i.val,hi⟩ else 0
def restrictE {n k:Nat}(hk:k≤n)(v:Vec (K:=K) n):Vec (K:=K) k:=fun i=>v ⟨i.val,by have:=i.isLt;omega⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem include_eigen {n k:Nat}(hk:k≤n)(v:Vec (K:=K) k):diagOp k (includeE hk v)=includeE hk v:=by
 apply (eigenspace_one k _).mpr
 intro i hi;unfold includeE;rw[dif_neg (by omega)]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem restrict_include {n k:Nat}(hk:k≤n)(v:Vec (K:=K) k):restrictE hk (includeE hk v)=v:=by
 funext i
 simp [restrictE,includeE,i.isLt]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem include_restrict {n k:Nat}(hk:k≤n)(v:Vec (K:=K) n)(h:diagOp k v=v):includeE hk (restrictE hk v)=v:=by
 funext i
 unfold includeE restrictE
 split
 · rfl
 · exact ((eigenspace_one k v).mp h i (by omega)).symm
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eigenvalues {n:Nat}(k:Nat)(v:Vec (K:=K) n)(lam:K)(hn:∃i,v i≠0)(h:∀i,diagOp k v i=lam*v i):lam=0∨lam=1:=by
 obtain ⟨i,hi⟩:=hn
 have hh:=h i
 unfold diagOp at hh
 split at hh
 · right;grind
 · left;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eigen_one_exists {n:Nat}(k:Nat)(hk:0<k)(hn:0<n):
 ∃v:Vec (K:=K) n,(∃i,v i≠0)∧diagOp k v=v:=by
 let i0:Fin n:=⟨0,hn⟩
 let v:Vec (K:=K) n:=fun i=>if i=i0 then 1 else 0
 refine ⟨v,⟨i0,by simp[v];grind⟩,?_⟩
 apply (eigenspace_one k v).mpr
 intro i hi
 have h:i≠i0:=by intro hh;rw[hh] at hi;change k≤0 at hi;omega
 simp[v,h]
theorem radius_coordinate {n:Nat}(x y:Vec (K:=K) n)(r:K)(hr:0<r)(h:distSq x y<r*r)(i:Fin n):-r<y i-x i∧y i-x i<r:=by
 have hcoord:=coord_sq_le x y i
 have hh:(y i-x i)*(y i-x i)<r*r:=by grind
 exact abs_lt_from_square _ _ hr hh
def AffineRegion (φ:K→K){n:Nat}(k:Nat)(x:Vec (K:=K) (n+1))(r:K):Prop:=
 0<r∧opened x∧(∀y,distSq x y<r*r→opened y)∧
 ∀y z,distSq x y<r*r→distSq x z<r*r→∀i,diagMap φ y i-diagMap φ z i=diagOp k (fun i=>y i-z i) i
theorem affine_regions (φ:K→K)(hlow:∀s t,0<s→s<3/8→0<t→t<3/8→φ s-φ t=s-t)
 (hhigh:∀s t,5/8<s→s<1→5/8<t→t<1→φ s=φ t){n:Nat}(k:Nat)(hk:0<k)(_hn:k≤n+1):
 ∃x:Vec (K:=K) (n+1),∃r:K,AffineRegion φ k x r:=by
 let x:Vec (K:=K) (n+1):=fun i=>if i.val<k then 1/4 else 3/4
 let r:K:=1/16
 have hr:0<r:=positive_div 1 16 (by grind) (by grind)
 have hx:opened x:=by
   intro i;unfold x;split <;> grind
 have hreg:∀y,distSq x y<r*r→∀i:Fin (n+1),(i.val<k→0<y i∧y i<3/8)∧(k≤i.val→5/8<y i∧y i<1):=by
   intro y hy i
   have hcoord:=radius_coordinate x y r hr hy i
   unfold x r at hcoord
   constructor
   · intro hi;simp [hi] at hcoord;grind
   · intro hi;simp [Nat.not_lt.mpr hi] at hcoord;grind
 have hopen:∀y,distSq x y<r*r→opened y:=by
   intro y hy i
   obtain ⟨h1,h2⟩:=hreg y hy i
   by_cases hh:i.val<k
   · have :=h1 hh;grind
   · have :=h2 (by omega);grind
 refine ⟨x,r,hr,hx,hopen,?_⟩
 intro y z hy hz i
 unfold diagMap diagOp
 by_cases hi:i.val=0
 · have hh:i.val<k:=by omega
   simp[hi,show k≠0 by omega]
 · simp[hi]
   by_cases hh:i.val<k
   · simp[hh]
     obtain ⟨hy0,hy1⟩:=(hreg y hy i).1 hh
     obtain ⟨hz0,hz1⟩:=(hreg z hz i).1 hh
     exact hlow _ _ hy0 hy1 hz0 hz1
   · simp[hh]
     obtain ⟨hy0,hy1⟩:=(hreg y hy i).2 (by omega)
     obtain ⟨hz0,hz1⟩:=(hreg z hz i).2 (by omega)
     have he:=hhigh _ _ hy0 hy1 hz0 hz1
     grind
theorem clamp_low (s t:K)(_hs0:0<s)(hs:s<3/8)(_ht0:0<t)(ht:t<3/8):clamp s-clamp t=s-t:=by
 unfold clamp
 rw[if_pos (by grind),if_pos (by grind)]
theorem clamp_high (s t:K)(hs:5/8<s)(_hs1:s<1)(ht:5/8<t)(_ht1:t<1):clamp s=clamp t:=by
 unfold clamp
 rw[if_neg (by grind),if_neg (by grind)]
theorem localBound_mono {n:Nat}(v:Vec (K:=K) n→Vec (K:=K) n)(x:Vec (K:=K) n)(c d:K)(h:LocalBound v x c)(hcd:c≤d):LocalBound v x d:=by
 obtain ⟨hc,r,hr,hl⟩:=h
 refine ⟨by grind,r,hr,?_⟩
 intro a b ha hb h1 h2
 have hh:=hl a b ha hb h1 h2
 have hcd2:=OrderedRing.mul_nonneg (by grind:0≤d-c) (by grind:0≤d+c)
 have hs: c*c≤d*d:=by grind
 have hs':=OrderedRing.mul_le_mul_of_nonneg_right hs (distSq_nonneg a b)
 grind
theorem local_exists [CompleteOrder K] {n:Nat}(v:Vec (K:=K) n→Vec (K:=K) n)(L:K)(hL:GLip v L)(x:Vec (K:=K) n):∃c:K,ExactLocal v x c:=by
 have hP:LocalBound v x L:=by
   refine ⟨hL.1,1,by grind,?_⟩
   intro a b ha hb h1 h2
   exact hL.2 a b (fun i=>by have:=ha i;grind) (fun i=>by have:=hb i;grind)
 let P:K→Prop:=fun z=>LocalBound v x (-z)
 have hnonempty:P (-L):=by
   unfold P
   have he:-(-L)=L:=by grind
   rw [he];exact hP
 have hupper:∀z,P z→z≤0:=by
   intro z hz
   have h0:0≤-z:=hz.1
   grind
 obtain ⟨s,hu,hl⟩:=CompleteOrder.supremum P ⟨-L,hnonempty⟩ ⟨0,hupper⟩
 let c:K:= -s
 have h0:0≤c:=by
   have hh:=hl 0 (fun z hz=>by have h0:0≤-z:=hz.1;grind)
   unfold c;grind
 refine ⟨c,h0,?_,?_⟩
 · intro ε he
   have h:∃z,P z∧s-ε<z:=by
     by_cases h:∃z,P z∧s-ε<z
     · exact h
     · have hh:∀z,P z→z≤s-ε:=by
         intro z hz
         by_cases hle:z≤s-ε
         · exact hle
         · exact False.elim (h ⟨z,hz,by grind⟩)
       have hbad:=hl (s-ε) hh
       grind
   obtain ⟨z,hz,hz'⟩:=h
   have hz':LocalBound v x (-z):=hz
   exact localBound_mono v x (-z) (c+ε) hz' (by unfold c;grind)
 · intro d hd hdc h
   have hz:P (-d):=by
     unfold P
     have hh:-(-d)=d:=by grind
     rw[hh];exact h
   have hh:=hu (-d) hz
   unfold c at hdc
   grind
theorem local_unique {n:Nat}(v:Vec (K:=K) n→Vec (K:=K) n)(x:Vec (K:=K) n)(c d:K)(hc:ExactLocal v x c)(hd:ExactLocal v x d):c=d:=by
 by_cases h:c=d
 · exact h
 · by_cases hlt:c<d
   · let ε:K:=(d-c)/2
     have he:0<ε:=positive_div (d-c) 2 (by grind) (by grind)
     have hlt':c+ε<d:=by unfold ε;grind
     have hbad:=hd.2.2 (c+ε) (by have:=hc.1;grind) hlt'
     exact False.elim (hbad (hc.2.1 ε he))
   · let ε:K:=(c-d)/2
     have he:0<ε:=positive_div (c-d) 2 (by grind) (by grind)
     have hlt':d+ε<c:=by unfold ε;grind
     have hbad:=hc.2.2 (d+ε) (by have:=hd.1;grind) hlt'
     exact False.elim (hbad (hd.2.1 ε he))
def NNSup (P:K→Prop)(s:K):Prop:=0≤s∧(∀z,P z→z≤s)∧∀t,0≤t→(∀z,P z→z≤t)→s≤t
/-- The source tighter relation specialized to a reference map with its exact local constant everywhere equal to one. -/
def TighterOne {n:Nat}(w v:Vec (K:=K) n→Vec (K:=K) n):Prop:=
 (∃L:K,GLip v L)∧(∀x,boundary x→v x=w x)∧∃lv:Vec (K:=K) n→K,
 (∀x,opened x→ExactLocal v x (lv x))∧∃A B:K,
 NNSup (fun z=>∃x,opened x∧1<lv x∧z=lv x) A∧
 NNSup (fun z=>∃x,opened x∧lv x<1∧z=1) B∧A<B
theorem tight_not_tighter {n:Nat}(w:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))(h:TightConstant w):
 ∀v,¬TighterOne w v:=by
 intro v hv
 obtain ⟨hL,hB,lv,hlv,A,B,hA,hBsup,hlt⟩:=hv
 have hB1:B≤1:=hBsup.2.2 1 (by grind) (by rintro z ⟨x,hx,hx',rfl⟩;grind)
 have hA1:A<1:=by grind
 have hle:∀x,opened x→lv x≤1:=by
   intro x hx
   by_cases hh:lv x≤1
   · exact hh
   · have hh':lv x≤A:=hA.2.1 _ ⟨x,hx,by grind,rfl⟩
     grind
 have hloc:∀x,opened x→LocalLE v x 1:=by
   intro x hx ε he
   exact localBound_mono v x (lv x+ε) (1+ε) ((hlv x hx).2.1 ε he) (by have:=hle x hx;grind)
 have hdec:∃x,opened x∧lv x<1:=by
   by_cases h:∃x,opened x∧lv x<1
   · exact h
   · have hb:B≤0:=hBsup.2.2 0 (by grind) (by rintro z ⟨x,hx,h',_⟩;exact False.elim (h ⟨x,hx,h'⟩))
     have ha:=hA.1
     grind
 obtain ⟨x,hx,hdec⟩:=hdec
 let ε:K:=(1-lv x)/2
 have he:0<ε:=positive_div (1-lv x) 2 (by grind) (by grind)
 have hbound:= (hlv x hx).2.1 ε he
 have hnonneg:=hbound.1
 have hsmall:lv x+ε<1:=by unfold ε;grind
 exact h.2.2 v hL hB hloc x hx (lv x+ε) hnonneg hsmall hbound
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem include_add {n k:Nat}(hk:k≤n)(v w:Vec (K:=K) k):includeE hk (fun i=>v i+w i)=fun i=>includeE hk v i+includeE hk w i:=by
 funext i;unfold includeE;split <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem include_smul {n k:Nat}(hk:k≤n)(a:K)(v:Vec (K:=K) k):includeE hk (fun i=>a*v i)=fun i=>a*includeE hk v i:=by
 funext i;unfold includeE;split <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem restrict_add {n k:Nat}(hk:k≤n)(v w:Vec (K:=K) n):restrictE hk (fun i=>v i+w i)=fun i=>restrictE hk v i+restrictE hk w i:=rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem restrict_smul {n k:Nat}(hk:k≤n)(a:K)(v:Vec (K:=K) n):restrictE hk (fun i=>a*v i)=fun i=>a*restrictE hk v i:=rfl
theorem full_generic_example [CompleteOrder K](φ:K→K)(hφ:∀s t,(φ s-φ t)*(φ s-φ t)≤(s-t)*(s-t))
 (hlow:∀s t,0<s→s<3/8→0<t→t<3/8→φ s-φ t=s-t)
 (hhigh:∀s t,5/8<s→s<1→5/8<t→t<1→φ s=φ t)(n:Nat):
 (GLip (diagMap φ (n:=n)) 1∧∀v,¬TighterOne (diagMap φ (n:=n)) v)∧
 ∀k:Nat,0<k→k≤n+1→∃x:Vec (K:=K) (n+1),∃r:K,AffineRegion φ k x r:=
 ⟨⟨diag_glip φ hφ,tight_not_tighter _ (diag_tight φ hφ)⟩,fun k hk hn=>affine_regions φ hlow hhigh k hk hn⟩
theorem full_piecewise_example [CompleteOrder K](n:Nat):
 TightConstant (diagMap (clamp (K:=K)) (n:=n))∧
 ∀k:Nat,0<k→k≤n+1→∃x:Vec (K:=K) (n+1),∃r:K,AffineRegion clamp k x r:=
 ⟨diag_tight clamp clamp_contract,fun k hk hn=>affine_regions clamp clamp_low clamp_high k hk hn⟩
#print axioms SmartTight.full_piecewise_example
#print axioms SmartTight.full_generic_example
#print axioms SmartTight.tight_not_tighter
#print axioms SmartTight.local_exists
#print axioms SmartTight.diag_tight
#print axioms SmartTight.affine_regions
#print axioms SmartTight.eigenspace_one
#print axioms SmartTight.include_restrict
end Field
end SmartTight
