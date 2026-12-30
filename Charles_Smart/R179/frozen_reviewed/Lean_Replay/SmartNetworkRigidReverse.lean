import SmartNetworkRigid
namespace SmartNetworkRigidReverse
open Lean.Grind SmartTight SmartNetwork SmartNetworkCompact SmartNetworkCriterion SmartNetworkRigid
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def ScalarLip01 (f:K→K)(L:K):Prop:=∀s t,0≤s→s≤t→t≤1→ -L*(t-s)≤f t-f s∧f t-f s≤L*(t-s)
def EqAt (f g:K→K)(t:K):Prop:=0≤t∧t≤1∧f t=g t
theorem equality_extrema [CompleteOrder K](f g:K→K)(L C:K)(hL:0≤L)(hC:0≤C)
 (hf:ScalarLip01 f L)(hg:ScalarLip01 g C)(hne:∃t,EqAt f g t):
 ∃p q,EqAt f g p∧EqAt f g q∧∀t,EqAt f g t→p≤t∧t≤q:=by
 let P:=EqAt f g
 have hupper:∀t,P t→t≤1:=fun t h=>h.2.1
 obtain ⟨q,hq,hqmin⟩:=CompleteOrder.supremum P hne ⟨1,hupper⟩
 let Q:K→Prop:=fun v=>∃t,P t∧v= -t
 obtain ⟨x,hx⟩:=hne
 have hQ:Q (-x):=⟨x,hx,rfl⟩
 have hQu:∀v,Q v→v≤0:=by rintro v ⟨t,ht,he⟩;have:=ht.1;grind
 obtain ⟨r,hr,hrmin⟩:=CompleteOrder.supremum Q ⟨_,hQ⟩ ⟨0,hQu⟩
 let p:= -r
 have hp:∀t,P t→p≤t:=by intro t ht;have:=hr (-t) ⟨t,ht,rfl⟩;unfold p;grind
 have hpmax:∀a,(∀t,P t→a≤t)→a≤p:=by
   intro a ha
   have h:=hrmin (-a) (by rintro v ⟨t,ht,he⟩;have:=ha t ht;grind)
   unfold p;grind
 have hp0:0≤p:=hpmax 0 (fun t ht=>ht.1)
 have hp1:p≤1:=by have:=hp x hx;have:=hx.2.1;grind
 have hq0:0≤q:=by have:=hq x hx;have:=hx.1;grind
 have hq1:q≤1:=hqmin 1 hupper
 have hleft:∀e:K,0<e→∃t,P t∧t<p+e:=by
   intro e he
   by_cases hh:∃t,P t∧t<p+e
   · exact hh
   · have hl:∀t,P t→p+e≤t:=by
       intro t ht
       by_cases hh':p+e≤t
       · exact hh'
       · exact False.elim (hh ⟨t,ht,by grind⟩)
     have h:=hpmax _ hl;grind
 have hright:∀e:K,0<e→∃t,P t∧q-e<t:=by
   intro e he
   by_cases hh:∃t,P t∧q-e<t
   · exact hh
   · have hl:∀t,P t→t≤q-e:=by
       intro t ht
       by_cases hh':t≤q-e
       · exact hh'
       · exact False.elim (hh ⟨t,ht,by grind⟩)
     have h:=hqmin _ hl;grind
 have hpEq:f p=g p:=by
   by_cases h:f p=g p
   · exact h
   · classical
     let D:=if f p<g p then g p-f p else f p-g p
     have hD:0<D:=by unfold D;split <;> grind
     let e:=D/(L+C+1)
     have he:0<e:=positive_div _ _ hD (by grind)
     obtain ⟨t,ht,htt⟩:=hleft e he
     have hpt:=hp t ht
     have hf':=hf p t hp0 hpt ht.2.1
     have hg':=hg p t hp0 hpt ht.2.1
     have htEq:=ht.2.2
     have hm:=OrderedRing.mul_lt_mul_of_pos_left (a:=t-p) (b:=e) (by grind) (by grind:0<L+C+1)
     have heq:(L+C+1)*e=D:=by unfold e;grind
     rw[heq] at hm
     unfold D at hm
     split at hm <;> grind
 have hqEq:f q=g q:=by
   by_cases h:f q=g q
   · exact h
   · classical
     let D:=if f q<g q then g q-f q else f q-g q
     have hD:0<D:=by unfold D;split <;> grind
     let e:=D/(L+C+1)
     have he:0<e:=positive_div _ _ hD (by grind)
     obtain ⟨t,ht,htt⟩:=hright e he
     have htq:=hq t ht
     have hf':=hf t q ht.1 htq hq1
     have hg':=hg t q ht.1 htq hq1
     have htEq:=ht.2.2
     have hm:=OrderedRing.mul_lt_mul_of_pos_left (a:=q-t) (b:=e) (by grind) (by grind:0<L+C+1)
     have heq:(L+C+1)*e=D:=by unfold e;grind
     rw[heq] at hm
     unfold D at hm
     split at hm <;> grind
 exact ⟨p,q,⟨hp0,hp1,hpEq⟩,⟨hq0,hq1,hqEq⟩,fun t ht=>⟨hp t ht,hq t ht⟩⟩
theorem scalar_patch [CompleteOrder K](f g:K→K)(L C:K)(hL:0≤L)(hC:0≤C)
 (hf:ScalarLip01 f L)(hg:ScalarLip01 g C)
 (hlocal:∀t,0≤t→t<1→f t≠g t→∃r:K,0<r∧∀s,t≤s→s≤1→s<t+r→f s-f t≤C*(s-t)):
 f 1-f 0≤C:=by
 by_cases hne:∃t,EqAt f g t
 · obtain ⟨p,q,hp,hq,hbounds⟩:=equality_extrema f g L C hL hC hf hg hne
   have hpq:p≤q:=(hbounds q hq).1
   have hfirst:f p-f 0≤C*p:=by
     have hh:=interval_local_to_global f 0 p C L hp.1 hC hL
       (fun s t hs hst htp=>(hf s t hs hst (by grind [hp.2.1])).2)
       (fun t ht htp=>by
         have hne:f t≠g t:=by
           intro he
           have hEq:EqAt f g t:=⟨ht,by grind [hp.2.1],he⟩
           have hh:=(hbounds t hEq).1;grind
         obtain ⟨r,hr,h⟩:=hlocal t ht (by grind [hp.2.1]) hne
         exact ⟨r,hr,fun s hts hsp hsr=>h s hts (by grind [hp.2.1]) hsr⟩)
     grind
   have hmiddle:f q-f p≤C*(q-p):=by
     rw[hp.2.2,hq.2.2]
     exact (hg p q hp.1 hpq hq.2.1).2
   have hlast:f 1-f q≤C*(1-q):=by
     by_cases he:q=1
     · rw[he];grind
     · by_cases h:f 1-f q≤C*(1-q)
       · exact h
       · let gap:=f 1-f q-C*(1-q)
         have hgap:0<gap:=by unfold gap;grind
         obtain ⟨δ,hδ,hδ1,hδ2⟩:=minpos (1-q) (gap/(L+C+1)) (by have:=hq.2.1;grind) (positive_div _ _ hgap (by grind))
         let t:=q+δ
         have ht0:0≤t:=by unfold t;have:=hq.1;grind
         have ht1:t≤1:=by unfold t;grind
         have hh:=interval_local_to_global f t 1 C L ht1 hC hL
           (fun s r hs hsr hr=>(hf s r (by grind) hsr hr).2)
           (fun s hs hs1=>by
             have hne:f s≠g s:=by
               intro he
               have hEq:EqAt f g s:=⟨by grind,by grind,he⟩
               have hb':=(hbounds s hEq).2
               unfold t at hs;grind
             exact hlocal s (by grind) hs1 hne)
         have hqt:= (hf q t hq.1 (by unfold t;grind) ht1).2
         have hm:=OrderedRing.mul_lt_mul_of_pos_right hδ2 (by grind:0<L+C+1)
         have heq:(gap/(L+C+1))*(L+C+1)=gap:=by grind
         rw[heq] at hm
         unfold t at hh hqt
         unfold gap at hm
         have hmn:=OrderedRing.mul_nonneg hC (by grind:0≤δ)
         grind
   grind
 · have hh:=interval_local_to_global f 0 1 C L (by grind) hC hL
     (fun s t hs hst h1=>(hf s t hs hst h1).2)
     (fun t ht ht1=>hlocal t ht ht1 (fun he=>hne ⟨t,ht,by grind,he⟩))
   grind
#print axioms SmartNetworkRigidReverse.scalar_patch
def linePath {n:Nat}(x y:Vec (K:=K) n)(t:K):Vec (K:=K) n:=fun i=>x i+t*(y i-x i)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_zero {n:Nat}(x y:Vec (K:=K) n):linePath x y 0=x:=by funext i;unfold linePath;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_one {n:Nat}(x y:Vec (K:=K) n):linePath x y 1=y:=by funext i;unfold linePath;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_dist {n:Nat}(x y:Vec (K:=K) n)(s t:K):distSq (linePath x y s) (linePath x y t)=(s-t)*(s-t)*distSq x y:=by
 unfold distSq
 rw[←sumV_mul_left]
 congr 1;funext i
 unfold linePath
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_dist_convex {n:Nat}(x y c:Vec (K:=K) n)(t:K):
 distSq (linePath x y t) c=(1-t)*distSq x c+t*distSq y c-t*(1-t)*distSq x y:=by
 unfold distSq
 rw[←sumV_mul_left,←sumV_mul_left,←sum_add,←sumV_mul_left,←sum_sub]
 congr 1;funext i;unfold linePath;grind
theorem line_in_ball {n:Nat}(x y z:Vec (K:=K) n)(r t:K)(ht0:0≤t)(ht1:t≤1)
 (hx:distSq x z<r*r)(hy:distSq y z<r*r):distSq (linePath x y t) z<r*r:=by
 have h0:=OrderedRing.mul_nonneg ht0 (by grind:0≤1-t)
 have h1:=OrderedRing.mul_nonneg h0 (distSq_nonneg x y)
 have h2:=OrderedRing.mul_nonneg (by grind:0≤1-t) (by grind:0≤r*r-distSq x z)
 have h3:=OrderedRing.mul_nonneg ht0 (by grind:0≤r*r-distSq y z)
 by_cases he:t=0
 · rw[he,line_zero];exact hx
 · have h4:=OrderedRing.mul_pos (by grind:0<t) (by grind:0<r*r-distSq y z)
   rw[line_dist_convex]
   grind
theorem projection_bound {d:Nat}(e x y:Vec (K:=K) d)(H:K)(he:norm2 e=1)(hH:0≤H)(h:distSq x y≤H*H):
 -H≤dot e y-dot e x∧dot e y-dot e x≤H:=by
 let p:=subV y x
 have hcs:=cauchy_square e p
 have hn:norm2 p=distSq x y:=by rw[←dist_norm,distSymm]
 rw[he,hn] at hcs
 have heq:dot e p=dot e y-dot e x:=by rw[dot_symm,dot_sub,dot_symm y e,dot_symm x e]
 rw[heq] at hcs
 have hsq:(dot e y-dot e x)*(dot e y-dot e x)≤H*H:=by grind
 have h1:=sq_le_sign _ H hH hsq
 have h2:=sq_le_sign (-(dot e y-dot e x)) H hH (by grind)
 grind
theorem segment_patch [CompleteOrder K] {n d:Nat}(U:Vec (K:=K) n→Prop)
 (u v:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K)
 (L c:K)(hL:0≤L)(hc:0<c)(hG:GlobalLip U u L)(hExact:∀x,U x→ExactLip U u x (Lu x))
 (x y:Vec (K:=K) n)(hpath:∀t,0≤t→t≤1→U (linePath x y t))
 (hv:∀s t,0≤s→s≤1→0≤t→t≤1→
  distSq (v (linePath x y s)) (v (linePath x y t))≤c*c*distSq (linePath x y s) (linePath x y t))
 (hdis:∀z,U z→u z≠v z→Lu z<c):
 distSq (u x) (u y)≤c*c*distSq x y:=by
 by_cases hxy:x=y
 · rw[hxy,distSq_same,distSq_same];grind
 · have hD:0<distSq x y:=by
     have hn:=distSq_nonneg x y
     by_cases hh:0<distSq x y
     · exact hh
     · exact False.elim (hxy (distZero x y (by grind)))
   obtain ⟨D,hDn,hDD⟩:=complete_square_root (distSq x y) (distSq_nonneg x y)
   have hDp:0<D:=by grind
   obtain ⟨R,hRn,hRR⟩:=complete_square_root (distSq (u x) (u y)) (distSq_nonneg (u x) (u y))
   by_cases hR:R=0
   · have hd:distSq (u x) (u y)=0:=by grind
     rw[hd]
     exact OrderedRing.mul_nonneg (sq_nonneg c) (distSq_nonneg x y)
   · have hRp:0<R:=by grind
     let e:=scaleV R⁻¹ (subV (u y) (u x))
     have he:norm2 e=1:=by
       unfold e
       rw[norm_scale,←dist_norm,distSymm (u y),←hRR]
       grind
     let f:=fun t=>dot e (u (linePath x y t))
     let g:=fun t=>dot e (v (linePath x y t))
     have hfl:ScalarLip01 f (L*D):=by
       intro s t hs hst ht
       have hu:=hG _ _ (hpath s hs (by grind)) (hpath t (by grind) ht)
       rw[line_dist,←hDD] at hu
       have H:0≤L*D*(t-s):=by
         have hh:=OrderedRing.mul_nonneg hL hDn
         exact OrderedRing.mul_nonneg hh (by grind)
       have hb:distSq (u (linePath x y s)) (u (linePath x y t))≤(L*D*(t-s))*(L*D*(t-s)):=by grind
       have hp:=projection_bound e _ _ _ he H hb
       unfold f
       grind
     have hgl:ScalarLip01 g (c*D):=by
       intro s t hs hst ht
       have hu:=hv s t hs (by grind) (by grind) ht
       rw[line_dist,←hDD] at hu
       have H:0≤c*D*(t-s):=by
         have hh:=OrderedRing.mul_nonneg (by grind:0≤c) hDn
         exact OrderedRing.mul_nonneg hh (by grind)
       have hb:distSq (v (linePath x y s)) (v (linePath x y t))≤(c*D*(t-s))*(c*D*(t-s)):=by grind
       have hp:=projection_bound e _ _ _ he H hb
       unfold g
       grind
     have hloc:∀t,0≤t→t<1→f t≠g t→∃r:K,0<r∧∀s,t≤s→s≤1→s<t+r→f s-f t≤(c*D)*(s-t):=by
       intro t ht ht1 hfg
       have hneq:u (linePath x y t)≠v (linePath x y t):=by
         intro hh
         unfold f g at hfg;rw[hh] at hfg;exact hfg rfl
       have htU:=hpath t ht (by grind)
       have hlt:=hdis _ htU hneq
       obtain ⟨r,hr,h⟩:=(hExact _ htU).2.1 c hlt
       let δ:=r/(D+1)
       have hδ:0<δ:=positive_div _ _ hr (by grind)
       have hδD:δ*(D+1)=r:=by unfold δ;grind
       refine ⟨δ,hδ,?_⟩
       intro s hts hs1 hts'
       have hd:distSq (linePath x y s) (linePath x y t)<r*r:=by
         rw[line_dist,←hDD]
         have h1:=OrderedRing.mul_lt_mul_of_pos_right (a:=s-t) (b:=δ) (by grind) hDp
         have h2:=OrderedRing.mul_nonneg (by grind:0≤s-t) hDn
         have h3:=OrderedRing.mul_pos hδ hDp
         have h4:0≤(s-t)*D:=h2
         have h5:(s-t)*D<r:=by grind
         have hp:=OrderedRing.mul_pos (by grind:0<r-(s-t)*D) (by grind:0<r+(s-t)*D)
         grind
       have hz:distSq (linePath x y t) (linePath x y t)<r*r:=by rw[distSq_same];exact OrderedRing.mul_pos hr hr
       have hu:=h _ _ htU (hpath s (by grind) hs1) hz hd
       rw[line_dist,←hDD] at hu
       have H:0≤c*D*(s-t):=by
         have hh:=OrderedRing.mul_nonneg (by grind:0≤c) hDn
         exact OrderedRing.mul_nonneg hh (by grind)
       have hb:distSq (u (linePath x y t)) (u (linePath x y s))≤(c*D*(s-t))*(c*D*(s-t)):=by grind
       exact (projection_bound e _ _ _ he H hb).2
     have hpatch:=scalar_patch f g (L*D) (c*D) (OrderedRing.mul_nonneg hL hDn) (OrderedRing.mul_nonneg (by grind) hDn) hfl hgl hloc
     have hEq:f 1-f 0=R:=by
       unfold f;rw[line_one,line_zero,dot_symm e (u y),dot_symm e (u x),←dot_sub,dot_symm (subV (u y) (u x)) e]
       unfold e scaleV
       rw[dot_scale]
       change R⁻¹*norm2 (subV (u y) (u x))=R
       rw[←dist_norm,distSymm (u y),←hRR]
       grind
     rw[hEq] at hpatch
     have hsq:=square_mono R (c*D) hRn hpatch
     rw[hRR] at hsq
     rw[←hDD]
     grind
#print axioms SmartNetworkRigidReverse.segment_patch
def OpenSet {n:Nat}(U:Vec (K:=K) n→Prop):Prop:=∀x,U x→∃r:K,0<r∧∀y,distSq y x<r*r→U y
theorem tighter_gives_rigidity_violation [CompleteOrder K] {n d:Nat}
 (U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (u v:Vec (K:=K) n→Vec (K:=K) d)(Lu Lv:Vec (K:=K) n→K)
 (L:K)(hL:0≤L)(huG:GlobalLip U u L)
 (hu:∀x,U x→ExactLip U u x (Lu x))(hv:∀x,U x→ExactLip U v x (Lv x))
 (hT:Tighter U Lv Lu):
 ∃s:K,0<s∧(∀x,U x→Lv x≤Lu x∨Lv x≤s)∧∃x,U x∧s<Lu x∧u x≠v x:=by
 obtain ⟨r,q,hr,hq,hrq⟩:=hT
 let s:K:=(r+q)/2
 have hs1:r<s:=by unfold s;grind [hr.1]
 have hs2:s<q:=by unfold s;grind
 have hs:0<s:=by have:=hr.1;grind
 have hmax:∀x,U x→Lv x≤Lu x∨Lv x≤s:=by
   intro x hx
   by_cases h:Lv x≤Lu x
   · exact Or.inl h
   · have hbound:=hr.2.1 (Lv x) ⟨x,hx,by grind,rfl⟩
     exact Or.inr (by grind)
 refine ⟨s,hs,hmax,?_⟩
 by_cases hbad:∃x,U x∧s<Lu x∧u x≠v x
 · exact hbad
 · exfalso
   have hrigid:∀x,U x→s<Lu x→u x=v x:=by
     intro x hx hsx
     by_cases he:u x=v x
     · exact he
     · exact False.elim (hbad ⟨x,hx,hsx,he⟩)
   have hex:∃x,U x∧Lv x<Lu x∧s<Lu x:=by
     by_cases h:∃x,U x∧Lv x<Lu x∧s<Lu x
     · exact h
     · have hh:∀z,(∃x,U x∧Lv x<Lu x∧z=Lu x)→z≤s:=by
         rintro z ⟨x,hx,hlt,he⟩
         by_cases hl:Lu x≤s
         · grind
         · exact False.elim (h ⟨x,hx,hlt,by grind⟩)
       have hcontr:=hq.2.2 s (by grind) hh
       grind
   obtain ⟨x,hx,hLv,hLus⟩:=hex
   classical
   let m:=if s<Lv x then Lv x else s
   have hm:s≤m∧Lv x≤m∧m<Lu x:=by unfold m;split <;> grind
   let c:K:=(m+Lu x)/2
   have hmc:m<c:=by unfold c;grind
   have hcu:c<Lu x:=by unfold c;grind
   have hc:0<c:=by grind
   have hsc:s<c:=by grind
   have hvc:Lv x<c:=by grind
   obtain ⟨r1,hr1,hpathU⟩:=hOpen x hx
   obtain ⟨r2,hr2,hvB⟩:=(hv x hx).2.1 c hvc
   obtain ⟨r,hr,hr1',hr2'⟩:=minpos r1 r2 hr1 hr2
   have hs1':r*r≤r1*r1:=square_mono _ _ (by grind) (by grind)
   have hs2':r*r≤r2*r2:=square_mono _ _ (by grind) (by grind)
   have hlocal:LocalLip U u x c:=by
     refine ⟨r,hr,?_⟩
     intro y z hy hz hry hrz
     apply segment_patch U u v Lu L c hL hc huG hu y z
     · intro t ht0 ht1
       have hh:=line_in_ball y z x r t ht0 ht1 hry hrz
       exact hpathU _ (by grind)
     · intro t t' ht0 ht1 ht'0 ht'1
       have hh:=line_in_ball y z x r t ht0 ht1 hry hrz
       have hh':=line_in_ball y z x r t' ht'0 ht'1 hry hrz
       exact hvB _ _ (hpathU _ (by grind)) (hpathU _ (by grind)) (by grind) (by grind)
     · intro z hz hne
       by_cases hh:Lu z≤s
       · grind
       · exact False.elim (hne (hrigid z hz (by grind)))
   have hcontr:Lu x≤c:=(hu x hx).2.2 c (by grind) hlocal
   grind
#print axioms SmartNetworkRigidReverse.tighter_gives_rigidity_violation
theorem violation_gives_tighter_on_closure [CompleteOrder K] {n d:Nat}(X U bdry:Vec (K:=K) n→Prop)(hUX:∀y,U y→X y)
 (u v:Vec (K:=K) n→Vec (K:=K) d)(Lu Lv:Vec (K:=K) n→K)(C B s:K)
 (hC:0≤C)(hB:0≤B)(hs:0<s)
 (huGX:GlobalLip X u C)(hvGX:GlobalLip X v C)
 (hu:∀x,U x→ExactLip U u x (Lu x))(hv:∀x,U x→ExactLip U v x (Lv x))
 (hMX:∀x,X x→norm2 (midpoint (u x) (v x))≤B)
 (hbd:∀x,bdry x→u x=v x)
 (hmax:∀x,U x→Lv x≤Lu x∨Lv x≤s)
 (x:Vec (K:=K) n)(hx:U x)(hxs:s<Lu x)(hne:u x≠v x):
 ∃w:Vec (K:=K) n→Vec (K:=K) d,∃Lw:Vec (K:=K) n→K,
 GlobalLip X w C∧(∀y,bdry y→w y=u y)∧(∀y,U y→ExactLip U w y (Lw y))∧Tighter U Lw Lu:=by
 have huG:GlobalLip U u C:=fun y z hy hz=>huGX y z (hUX y hy) (hUX z hz)
 have hvG:GlobalLip U v C:=fun y z hy hz=>hvGX y z (hUX y hy) (hUX z hz)
 have hM:∀y,U y→norm2 (midpoint (u y) (v y))≤B:=fun y hy=>hMX y (hUX y hy)
 let δ:=1/(4*B+1)
 have hden:0<4*B+1:=by grind
 have hδ:0<δ:=positive_div _ _ (by grind) hden
 have heq:δ*(4*B+1)=1:=by unfold δ;grind
 have hsmall:4*δ*B≤1:=by grind
 let w:=combineMap δ u v
 have hwGX:GlobalLip X w C:=combine_global X u v C δ B hδ hB hsmall huGX hvGX hMX
 have hwG:GlobalLip U w C:=fun y z hy hz=>hwGX y z (hUX y hy) (hUX z hz)
 let Lw:=fun y=>Classical.choose (exact_lip_exists U w C hC hwG y)
 have hw:∀y,ExactLip U w y (Lw y):=fun y=>Classical.choose_spec (exact_lip_exists U w C hC hwG y)
 have hwbd:∀y,bdry y→w y=u y:=fun y hy=>combine_agrees u v δ y (hbd y hy)
 have hLmax:∀y,U y→Lw y≤Lu y∨Lw y≤s:=by
   intro y hy
   by_cases h:Lu y≤s
   · right
     have hLv:Lv y≤s:=by obtain hh|hh:=hmax y hy <;> grind
     exact combine_exact_upper U u v y _ _ _ s δ B hδ hB hsmall (hu y hy) (hv y hy) (hw y) h hLv hM
   · left
     have hLv:Lv y≤Lu y:=by obtain hh|hh:=hmax y hy <;> grind
     exact combine_exact_upper U u v y _ _ _ (Lu y) δ B hδ hB hsmall (hu y hy) (hv y hy) (hw y) (by grind) hLv hM
 have hLx:Lv x≤Lu x:=by obtain hh|hh:=hmax x hx <;> grind
 have hdrop:Lw x<Lu x:=combine_strict_exact U u v x hx _ _ _ δ B C (by grind) hLx hδ hB hsmall hC
   (hu x hx) (hv x hx) (hw x) huG hvG hM hne
 have hRise:∀z,(∃y,U y∧Lu y<Lw y∧z=Lw y)→z≤s:=by
   rintro z ⟨y,hy,hh,he⟩;obtain h'|h':=hLmax y hy <;> grind
 have hDrop:∀z,(∃y,U y∧Lw y<Lu y∧z=Lu y)→z≤C:=by
   rintro z ⟨y,hy,hh,he⟩
   have hloc:LocalLip U u y C:=⟨1,by grind,fun a b ha hb _ _=>huG a b ha hb⟩
   have hn:Lu y≤C:=(hu y hy).2.2 C hC hloc
   grind
 obtain ⟨r,hr⟩:=nn_sup_exists (fun z=>∃y,U y∧Lu y<Lw y∧z=Lw y) ⟨s,by grind,hRise⟩
 obtain ⟨q,hq⟩:=nn_sup_exists (fun z=>∃y,U y∧Lw y<Lu y∧z=Lu y) ⟨C,hC,hDrop⟩
 have hrs:r≤s:=hr.2.2 s (by grind) hRise
 have hqLu:Lu x≤q:=hq.2.1 _ ⟨x,hx,hdrop,rfl⟩
 exact ⟨w,Lw,hwGX,hwbd,fun y _=>hw y,r,q,hr,hq,by grind⟩
#print axioms SmartNetworkRigidReverse.violation_gives_tighter_on_closure
theorem global_lip_mono {n d:Nat}(X:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (C D:K)(hC:0≤C)(hCD:C≤D)(h:GlobalLip X f C):GlobalLip X f D:=by
 intro y z hy hz
 have hh:=h y z hy hz
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right (square_mono C D hC hCD) (distSq_nonneg y z)
 grind
theorem midpoint_bound_on_bounded {n d:Nat}(X:Vec (K:=K) n→Prop)
 (u v:Vec (K:=K) n→Vec (K:=K) d)(C:K)(_hC:0≤C)
 (hu:GlobalLip X u C)(hv:GlobalLip X v C)
 (x0:Vec (K:=K) n)(hx0:X x0)(D:K)(hD:0≤D)(hbound:∀x,X x→distSq x x0≤D):
 ∃B:K,0≤B∧∀x,X x→norm2 (midpoint (u x) (v x))≤B:=by
 let B:=2*C*C*D+norm2 (u x0)+norm2 (v x0)
 have hCC:=sq_nonneg C
 have hproduct:=OrderedRing.mul_nonneg hCC hD
 have hB:0≤B:=by unfold B;have:=norm_nonneg (u x0);have:=norm_nonneg (v x0);grind
 refine ⟨B,hB,?_⟩
 intro x hx
 have hux:=hu x x0 hx hx0
 have hvx:=hv x x0 hx hx0
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (hbound x hx) hCC
 have heu:addV (subV (u x) (u x0)) (u x0)=u x:=by funext i;unfold addV subV;grind
 have hev:addV (subV (v x) (v x0)) (v x0)=v x:=by funext i;unfold addV subV;grind
 have hNu:=sum_norm_bound (subV (u x) (u x0)) (u x0)
 rw[heu,←dist_norm] at hNu
 have hNv:=sum_norm_bound (subV (v x) (v x0)) (v x0)
 rw[hev,←dist_norm] at hNv
 have hN:=sum_norm_bound (u x) (v x)
 unfold midpoint
 rw[norm_scale]
 have hhalf:=OrderedRing.mul_le_mul_of_nonneg_left hN (sq_nonneg ((1:K)/2))
 unfold B
 grind
def Competitor {n d:Nat}(X U bdry:Vec (K:=K) n→Prop)
 (u v:Vec (K:=K) n→Vec (K:=K) d)(Lv:Vec (K:=K) n→K):Prop:=
 (∃C:K,0≤C∧GlobalLip X v C)∧(∀x,bdry x→u x=v x)∧∀x,U x→ExactLip U v x (Lv x)
def TightMap {n d:Nat}(X U bdry:Vec (K:=K) n→Prop)(u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K):Prop:=
 ¬∃v Lv,Competitor X U bdry u v Lv∧Tighter U Lv Lu
def RigidityMap {n d:Nat}(X U bdry:Vec (K:=K) n→Prop)(u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K):Prop:=
 ∀s:K,0<s→∀v Lv,Competitor X U bdry u v Lv→(∀x,U x→Lv x≤Lu x∨Lv x≤s)→∀x,U x→s<Lu x→u x=v x
theorem actual_rigidity_equiv [CompleteOrder K] {n d:Nat}(X U bdry:Vec (K:=K) n→Prop)(hUX:∀x,U x→X x)(hOpen:OpenSet U)
 (u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K)(C:K)(hC:0≤C)(huG:GlobalLip X u C)
 (hu:∀x,U x→ExactLip U u x (Lu x))
 (x0:Vec (K:=K) n)(hx0:X x0)(D:K)(hD:0≤D)(hbound:∀x,X x→distSq x x0≤D):
 TightMap X U bdry u Lu↔RigidityMap X U bdry u Lu:=by
 constructor
 · intro hT s hs v Lv hv hmax x hx hsx
   by_cases he:u x=v x
   · exact he
   · exfalso
     obtain ⟨⟨Cv,hCv,hvG⟩,hbd,hvL⟩:=hv
     let L:=C+Cv
     have hLp:0≤L:=by unfold L;grind
     have huG':=global_lip_mono X u C L hC (by unfold L;grind) huG
     have hvG':=global_lip_mono X v Cv L hCv (by unfold L;grind) hvG
     obtain ⟨B,hB,hM⟩:=midpoint_bound_on_bounded X u v L hLp huG' hvG' x0 hx0 D hD hbound
     obtain ⟨w,Lw,hwG,hwbd,hwL,hT'⟩:=violation_gives_tighter_on_closure X U bdry hUX u v Lu Lv L B s hLp hB hs huG' hvG' hu hvL hM hbd hmax x hx hsx he
     exact hT ⟨w,Lw,⟨⟨L,hLp,hwG⟩,(fun y hy=>(hwbd y hy).symm),hwL⟩,hT'⟩
 · intro hR hT
   obtain ⟨v,Lv,hv,hT'⟩:=hT
   have huGU:GlobalLip U u C:=fun y z hy hz=>huG y z (hUX y hy) (hUX z hz)
   obtain ⟨s,hs,hmax,x,hx,hLx,hne⟩:=tighter_gives_rigidity_violation U hOpen u v Lu Lv C hC huGU hu hv.2.2 hT'
   exact hne (hR s hs v Lv hv hmax x hx hLx)
#print axioms SmartNetworkRigidReverse.actual_rigidity_equiv
end Field
end SmartNetworkRigidReverse
