import SmartNetworkRigidReverse
namespace SmartNetworkRigidityZero
open Lean.Grind SmartTight SmartNetwork SmartNetworkCompact SmartNetworkCriterion SmartNetworkRigid SmartNetworkRigidReverse
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Closure {n:Nat}(U:Vec (K:=K) n→Prop)(x:Vec (K:=K) n):Prop:=
 ∀r:K,0<r→∃y,U y∧distSq y x<r*r
def Boundary {n:Nat}(U:Vec (K:=K) n→Prop)(x:Vec (K:=K) n):Prop:=Closure U x∧¬U x
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_reparam {n:Nat}(x y:Vec (K:=K) n)(a t:K):
 linePath x (linePath x y a) t=linePath x y (a*t):=by
 funext i;unfold linePath;grind
theorem first_exit [CompleteOrder K] {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (x y:Vec (K:=K) n)(hx:U x)(hy:¬U y):
 ∃b:K,0<b∧b≤1∧Boundary U (linePath x y b)∧∀t,0≤t→t<b→U (linePath x y t):=by
 let P:=fun t:K=>0≤t∧t≤1∧∀s,0≤s→s≤t→U (linePath x y s)
 have h0:P 0:=by
   refine ⟨by grind,by grind,?_⟩
   intro s hs ht
   have he:s=0:=by grind
   rw[he,SmartNetworkRigidReverse.line_zero];exact hx
 obtain ⟨D,hDn,hDD⟩:=complete_square_root (distSq x y) (distSq_nonneg x y)
 obtain ⟨b,hb,hbmin⟩:=CompleteOrder.supremum P ⟨0,h0⟩ ⟨1,fun t ht=>ht.2.1⟩
 have hb0:0≤b:=hb 0 h0
 have hb1:b≤1:=hbmin 1 (fun t ht=>ht.2.1)
 have below:∀e:K,0<e→∃s,P s∧b-e<s:=by
   intro e he
   by_cases h:∃s,P s∧b-e<s
   · exact h
   · have hlow:∀s,P s→s≤b-e:=by
       intro s hs
       by_cases h':s≤b-e
       · exact h'
       · exact False.elim (h ⟨s,hs,by grind⟩)
     have hh:=hbmin _ hlow
     grind
 have hpath:∀t,0≤t→t<b→U (linePath x y t):=by
   intro t ht htb
   obtain ⟨s,hs,hst⟩:=below (b-t) (by grind)
   exact hs.2.2 t ht (by grind)
 have lineNear:∀s t r:K,0<r→Near s t (r/(D+1))→distSq (linePath x y t) (linePath x y s)<r*r:=by
   intro s t r hr h
   let e:=r/(D+1)
   have he:0<e:=positive_div _ _ hr (by grind)
   have heq:e*(D+1)=r:=by unfold e;grind
   have hs: -e<t-s∧t-s<e:=h
   have hsq:(t-s)*(t-s)<e*e:=by
     have hpos:=OrderedRing.mul_pos (by grind:0<e-(t-s)) (by grind:0<e+(t-s))
     grind
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_right (a:=(t-s)*(t-s)) (b:=e*e) (by grind) (sq_nonneg D)
   have hp:=OrderedRing.mul_pos he (by have:=OrderedRing.mul_nonneg (by grind:0≤2*D) (by grind:0≤e);grind:0<2*D*e+e)
   have hEq:e*(2*D*e+e)=r*r-e*e*(D*D):=by
     calc
       _=(e*(D+1))*(e*(D+1))-e*e*(D*D):=by grind
       _=_:=by rw[heq]
   rw[hEq] at hp
   rw[SmartNetworkRigidReverse.line_dist,←hDD]
   grind
 have hbpos:0<b:=by
   obtain ⟨r,hr,hball⟩:=hOpen x hx
   let e:=r/(D+1)
   have he:0<e:=positive_div _ _ hr (by grind)
   obtain ⟨t,ht,ht1,ht2⟩:=minpos 1 e (by grind) he
   have htP:P t:=by
     refine ⟨by grind,by grind,?_⟩
     intro s hs hst
     have hn:Near 0 s e:=by unfold Near;grind
     have hh:=lineNear 0 s r hr hn
     rw[SmartNetworkRigidReverse.line_zero] at hh
     exact hball _ hh
   have hh:=hb t htP
   grind
 have hbnot:¬U (linePath x y b):=by
   intro hU
   by_cases he:b=1
   · rw[he,SmartNetworkRigidReverse.line_one] at hU;exact hy hU
   · obtain ⟨r,hr,hball⟩:=hOpen _ hU
     let e:=r/(D+1)
     have he':0<e:=positive_div _ _ hr (by grind)
     obtain ⟨d,hd,hd1,hd2⟩:=minpos (1-b) e (by grind) he'
     have hp:P (b+d):=by
       refine ⟨by grind,by grind,?_⟩
       intro s hs hst
       by_cases h:s<b
       · exact hpath s hs h
       · have hn:Near b s e:=by unfold Near;grind
         exact hball _ (lineNear b s r hr hn)
     have hcontr:=hb (b+d) hp
     grind
 have hbcl:Closure U (linePath x y b):=by
   intro r hr
   let e:=r/(D+1)
   have he:0<e:=positive_div _ _ hr (by grind)
   obtain ⟨d,hd,hd1,hd2⟩:=minpos b e hbpos he
   let s:=b-d
   have hsn:0≤s:=by unfold s;grind
   have hsb:s<b:=by unfold s;grind
   exact ⟨linePath x y s,hpath s hsn hsb,lineNear b s r hr (by unfold Near s;grind)⟩
 exact ⟨b,hbpos,hb1,⟨hbcl,hbnot⟩,hpath⟩
theorem exists_exit_point {n:Nat}(X U:Vec (K:=K) (n+1)→Prop)(hUX:∀x,U x→X x)
 (x0:Vec (K:=K) (n+1))(D:K)(hD:0≤D)(hbound:∀x,X x→distSq x x0≤D):
 ∃y:Vec (K:=K) (n+1),¬U y:=by
 let y:=shift x0 0 (D+1)
 refine ⟨y,?_⟩
 intro hy
 have hb:=hbound y (hUX y hy)
 unfold y at hb
 rw[shift_dist] at hb
 have hn:=sq_nonneg D
 grind
def differenceMap {n d:Nat}(u v:Vec (K:=K) n→Vec (K:=K) d):Vec (K:=K) n→Vec (K:=K) d:=
 fun x=>subV (u x) (v x)
theorem difference_dist {n d:Nat}(u v:Vec (K:=K) n→Vec (K:=K) d)(x y:Vec (K:=K) n):
 distSq (differenceMap u v x) (differenceMap u v y)≤2*distSq (u x) (u y)+2*distSq (v x) (v y):=by
 unfold distSq differenceMap subV
 rw[←sumV_mul_left,←sumV_mul_left,←sum_add]
 apply sumV_mono
 intro i
 have h:=sq_nonneg (u x i-u y i+v x i-v y i)
 grind
theorem difference_global {n d:Nat}(X:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (C:K)(hu:GlobalLip X u C)(hv:GlobalLip X v C):GlobalLip X (differenceMap u v) (2*C):=by
 intro x y hx hy
 have hh:=difference_dist u v x y
 have h1:=hu x y hx hy
 have h2:=hv x y hx hy
 grind
theorem difference_local {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (x:Vec (K:=K) n)(c:K)(hu:LocalLip U u x c)(hv:LocalLip U v x c):LocalLip U (differenceMap u v) x (2*c):=by
 obtain ⟨r,hr,hu'⟩:=hu
 obtain ⟨s,hs,hv'⟩:=hv
 obtain ⟨t,ht,htr,hts⟩:=minpos r s hr hs
 have htr':t*t≤r*r:=square_mono _ _ (by grind) (by grind)
 have hts':t*t≤s*s:=square_mono _ _ (by grind) (by grind)
 refine ⟨t,ht,?_⟩
 intro y z hy hz hyt hzt
 have h1:=hu' y z hy hz (by grind) (by grind)
 have h2:=hv' y z hy hz (by grind) (by grind)
 have hd:=difference_dist u v y z
 grind
theorem local_zero_diff {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)(x:Vec (K:=K) n)
 (Lu Lv Ld:K)(hu:ExactLip U u x Lu)(hv:ExactLip U v x Lv)(hd:ExactLip U (differenceMap u v) x Ld)
 (h0:Lu=0)(h1:Lv=0):Ld=0:=by
 have hle:Ld≤0:=by
   apply exact_upper U _ x Ld 0 hd (by grind)
   intro c hc
   have hc':0<c/2:=positive_div _ _ hc (by grind)
   have hl:=difference_local U u v x (c/2) (hu.2.1 _ (by grind)) (hv.2.1 _ (by grind))
   have he:2*(c/2)=c:=by grind
   rw[he] at hl
   exact hl
 have:=hd.1
 grind
#print axioms SmartNetworkRigidityZero.first_exit
theorem arbitrary_small_bound_zero (A B:K)(hA:0≤A)(hB:0≤B)(h:∀c:K,0<c→A≤c*c*B):A=0:=by
 by_cases he:A=0
 · exact he
 · have hAp:0<A:=by grind
   let den:=B+A+1
   have hden:0<den:=by unfold den;grind
   let c:=A/den
   have hc:0<c:=positive_div _ _ hAp hden
   have hceq:c*den=A:=by unfold c;grind
   have hc1:c<1:=by
     by_cases hh:c<1
     · exact hh
     · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (a:=1) (b:=c) (by grind) (by grind:0≤den)
       unfold den at *;grind
   have hcsq:c*c≤c:=by
     have hh:=OrderedRing.mul_le_mul_of_nonneg_left (a:=c) (b:=1) (by grind) (by grind:0≤c)
     grind
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hcsq hB
   have hpos:=OrderedRing.mul_pos hc (by grind:0<A+1)
   have hh:=h c hc
   unfold den at hceq
   grind
theorem rigidity_zero_unique [CompleteOrder K] {n d:Nat}(X U:Vec (K:=K) (n+1)→Prop)
 (hUX:∀x,U x→X x)(hClose:∀x,Closure U x→X x)(hOpen:OpenSet U)
 (u v:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lu Lv:Vec (K:=K) (n+1)→K)
 (C:K)(hC:0≤C)(huG:GlobalLip X u C)(hvG:GlobalLip X v C)
 (hu:∀x,U x→ExactLip U u x (Lu x))(hv:∀x,U x→ExactLip U v x (Lv x))
 (hbd:∀x,Boundary U x→u x=v x)(hR:RigidityMap X U (Boundary U) u Lu)
 (hL:∀x,U x→Lv x≤Lu x)
 (x0:Vec (K:=K) (n+1))(D:K)(hD:0≤D)(hbound:∀x,X x→distSq x x0≤D):
 ∀x,U x→u x=v x:=by
 let zero:Vec (K:=K) d:=fun _=>0
 let w:=differenceMap u v
 have hwG:GlobalLip X w (2*C):=difference_global X u v C huG hvG
 have hwGU:GlobalLip U w (2*C):=fun y z hy hz=>hwG y z (hUX y hy) (hUX z hz)
 let Lw:=fun x=>Classical.choose (exact_lip_exists U w (2*C) (by grind) hwGU x)
 have hw:∀x,ExactLip U w x (Lw x):=fun x=>Classical.choose_spec (exact_lip_exists U w (2*C) (by grind) hwGU x)
 have hcomp:Competitor X U (Boundary U) u v Lv:=⟨⟨C,hC,hvG⟩,hbd,hv⟩
 have hd0:∀x,U x→w x≠zero→Lw x=0:=by
   intro x hx hne
   have huv:u x≠v x:=by
     intro he
     apply hne
     funext i
     unfold w zero differenceMap subV
     rw[he];grind
   have hu0:Lu x=0:=by
     have hn:0≤Lu x:=(hu x hx).1
     by_cases he:Lu x=0
     · exact he
     · let s:=Lu x/2
       have hs:0<s:=positive_div _ _ (by grind) (by grind)
       have hs':s<Lu x:=by unfold s;grind
       exact False.elim (huv (hR s hs v Lv hcomp (fun y hy=>Or.inl (hL y hy)) x hx hs'))
   have hv0:Lv x=0:=by have:=hL x hx;have:=(hv x hx).1;grind
   exact local_zero_diff U u v x _ _ _ (hu x hx) (hv x hx) (hw x) hu0 hv0
 obtain ⟨y,hy⟩:=exists_exit_point X U hUX x0 D hD hbound
 intro x hx
 obtain ⟨b,hb0,hb1,hbdry,hpath⟩:=first_exit U hOpen x y hx hy
 let z:=linePath x y b
 have hzX:X z:=hClose _ hbdry.1
 have hzero:w z=zero:=by
   funext i
   have h:=hbd z hbdry
   unfold w zero differenceMap subV
   rw[h];grind
 have hconst:∀t,0≤t→t<b→w (linePath x y t)=w x:=by
   intro t ht htb
   let y':=linePath x y t
   have hpath':∀s,0≤s→s≤1→U (linePath x y' s):=by
     intro s hs hs1
     unfold y'
     rw[line_reparam]
     have hn:=OrderedRing.mul_nonneg ht hs
     have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hs1 ht
     exact hpath _ hn (by grind)
   have hab:∀c:K,0<c→distSq (w x) (w y')≤c*c*distSq x y':=by
     intro c hc
     apply segment_patch U w (fun _=>zero) Lw (2*C) c (by grind) hc hwGU (fun x _=>hw x) x y' hpath'
     · intro s t hs hs1 ht ht1
       rw[distSq_same]
       exact OrderedRing.mul_nonneg (sq_nonneg c) (distSq_nonneg _ _)
     · intro z hz hne
       have hh:=hd0 z hz hne
       grind
   have he:=arbitrary_small_bound_zero _ _ (distSq_nonneg (w x) (w y')) (distSq_nonneg x y') hab
   exact (distZero _ _ (by grind)).symm
 have heq:distSq (w x) (w z)=0:=by
   apply arbitrary_small_bound_zero _ (4*C*C*distSq x y) (distSq_nonneg _ _) (by
     have hp:=OrderedRing.mul_nonneg (sq_nonneg C) (distSq_nonneg x y)
     have h4:=OrderedRing.mul_nonneg (by grind:0≤(4:K)) hp
     grind)
   intro c hc
   obtain ⟨δ,hδ,hδb,hδc⟩:=minpos b c hb0 hc
   let t:=b-δ
   have ht0:0≤t:=by unfold t;grind
   have htb:t<b:=by unfold t;grind
   have hwx:=hconst t ht0 htb
   have hG:=hwG (linePath x y t) z (hUX _ (hpath t ht0 htb)) hzX
   rw[hwx] at hG
   unfold z at hG
   rw[SmartNetworkRigidReverse.line_dist] at hG
   unfold t at hG
   have hsq:=square_mono δ c (by grind) (by grind)
   have hp:=OrderedRing.mul_nonneg (sq_nonneg C) (distSq_nonneg x y)
   have h4:=OrderedRing.mul_nonneg (by grind:0≤(4:K)) hp
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right hsq (by grind:0≤4*C*C*distSq x y)
   grind
 have hEq:=distZero _ _ (by grind:distSq (w x) (w z)≤0)
 rw[hzero] at hEq
 funext i
 have hh:=congrFun hEq i
 unfold w zero differenceMap subV at hh
 grind
#print axioms SmartNetworkRigidityZero.rigidity_zero_unique
end Field
end SmartNetworkRigidityZero
