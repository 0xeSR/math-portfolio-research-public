import SmartNetworkUnion
namespace SmartNetworkCompact
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Near (x y:K)(r:K):Prop:=-r<y-x∧y-x<r
def VNear {n:Nat}(x y:Vec (K:=K) n)(r:K):Prop:=∀i,Near (x i) (y i) r
def Cube {n:Nat}(a b:K)(x:Vec (K:=K) n):Prop:=∀i,a≤x i∧x i≤b
def ScalarOpen (P:K→Prop):Prop:=∀x,P x→∃r:K,0<r∧∀y,Near x y r→P y
def VecOpen {n:Nat}(P:Vec (K:=K) n→Prop):Prop:=∀x,P x→∃r:K,0<r∧∀y,VNear x y r→P y
def ScalarCovered {I:Type}(U:I→K→Prop)(l:List I)(a b:K):Prop:=
 ∀x,a≤x→x≤b→∃i,i∈l∧U i x
def VecCovered {I:Type}{n:Nat}(U:I→Vec (K:=K) n→Prop)(l:List I)(a b:K):Prop:=
 ∀x,Cube a b x→∃i,i∈l∧U i x
theorem near_refl (x r:K)(hr:0<r):Near x x r:=by unfold Near;grind
theorem near_mono (x y r s:K)(h:Near x y r)(hrs:r≤s):Near x y s:=by unfold Near at *;grind
theorem near_trans (x y z r s:K)(h1:Near x y r)(h2:Near y z s):Near x z (r+s):=by unfold Near at *;grind
theorem vnear_refl {n:Nat}(x:Vec (K:=K) n)(r:K)(hr:0<r):VNear x x r:=fun i=>near_refl (x i) r hr
theorem vnear_mono {n:Nat}(x y:Vec (K:=K) n)(r s:K)(h:VNear x y r)(hrs:r≤s):VNear x y s:=fun i=>near_mono _ _ _ _ (h i) hrs
theorem vnear_trans {n:Nat}(x y z:Vec (K:=K) n)(r s:K)(h1:VNear x y r)(h2:VNear y z s):VNear x z (r+s):=fun i=>near_trans _ _ _ _ _ (h1 i) (h2 i)
theorem scalar_compact [CompleteOrder K] {I:Type}(U:I→K→Prop)(hopen:∀i,ScalarOpen (U i))
 (a b:K)(hab:a≤b)(hcover:∀x,a≤x→x≤b→∃i,U i x):∃l,ScalarCovered U l a b:=by
 let P:K→Prop:=fun s=>a≤s∧s≤b∧∃l,ScalarCovered U l a s
 obtain ⟨i,hi⟩:=hcover a (by grind) hab
 have ha:P a:=by
   refine ⟨by grind,hab,[i],?_⟩
   intro x hax hxa
   have he:x=a:=by grind
   rw[he];exact ⟨i,by simp,hi⟩
 obtain ⟨s,hu,hl⟩:=CompleteOrder.supremum P ⟨a,ha⟩ ⟨b,fun s h=>h.2.1⟩
 have has:a≤s:=hu a ha
 have hsb:s≤b:=hl b (fun t ht=>ht.2.1)
 have below:∀r,r<s→∃t,P t∧r<t:=by
   intro r hr
   by_cases hh:∃t,P t∧r<t
   · exact hh
   · have hlow:∀t,P t→t≤r:=by
       intro t ht
       by_cases h:t≤r
       · exact h
       · exact False.elim (hh ⟨t,ht,by grind⟩)
     have hh':=hl r hlow
     grind
 obtain ⟨j,hj⟩:=hcover s has hsb
 obtain ⟨r,hr,hjr⟩:=hopen j s hj
 obtain ⟨t,ht,htt⟩:=below (s-r) (by grind)
 have hts:=hu t ht
 obtain ⟨l,hl'⟩:=ht.2.2
 let l':List I:=j::l
 have he:ScalarCovered U l' a s:=by
   intro x hax hxs
   by_cases hxt:x≤t
   · obtain ⟨k,hk,hU⟩:=hl' x hax hxt
     exact ⟨k,by simp[l',hk],hU⟩
   · have hn:Near s x r:=by unfold Near;grind
     exact ⟨j,by simp[l'],hjr x hn⟩
 have hsP:P s:=⟨has,hsb,l',he⟩
 by_cases hs:s=b
 · rw[←hs];exact ⟨l',he⟩
 · obtain ⟨d,hd,hd1,hd2⟩:=minpos r (b-s) hr (by grind)
   have hnext:P (s+d):=by
     refine ⟨by grind,by grind,l',?_⟩
     intro x hax hxd
     by_cases h:x≤s
     · exact he x hax h
     · exact ⟨j,by simp[l'],hjr x (by unfold Near;grind)⟩
   have hcontr:=hu _ hnext
   grind
def pair {n:Nat}(t:K)(y:Vec (K:=K) n):Vec (K:=K) (n+1):=Fin.cases t y
def first {n:Nat}(x:Vec (K:=K) (n+1)):K:=x 0
def rest {n:Nat}(x:Vec (K:=K) (n+1)):Vec (K:=K) n:=fun i=>x i.succ
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pair_first {n:Nat}(t:K)(y:Vec (K:=K) n):first (pair t y)=t:=by simp[first,pair]
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pair_rest {n:Nat}(t:K)(y:Vec (K:=K) n):rest (pair t y)=y:=by funext i;simp[rest,pair]
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pair_eta {n:Nat}(x:Vec (K:=K) (n+1)):pair (first x) (rest x)=x:=by
 funext i
 refine Fin.cases ?_ (fun j=>?_) i
 · simp[pair,first]
 · simp[pair,rest]
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pair_cube {n:Nat}(a b t:K)(y:Vec (K:=K) n)(ht1:a≤t)(ht2:t≤b)(hy:Cube a b y):Cube a b (pair t y):=by
 intro i
 refine Fin.cases ?_ (fun j=>?_) i
 · simpa[pair] using And.intro ht1 ht2
 · simpa[pair] using hy j
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cube_first {n:Nat}(a b:K)(x:Vec (K:=K) (n+1))(h:Cube a b x):a≤first x∧first x≤b:=h 0
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cube_rest {n:Nat}(a b:K)(x:Vec (K:=K) (n+1))(h:Cube a b x):Cube a b (rest x):=fun i=>h i.succ
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pair_near {n:Nat}(t s:K)(y z:Vec (K:=K) n)(r:K)(ht:Near t s r)(hy:VNear y z r):VNear (pair t y) (pair s z) r:=by
 intro i
 refine Fin.cases ?_ (fun j=>?_) i
 · simpa[pair] using ht
 · simpa[pair] using hy j
theorem near_open {n:Nat}(x:Vec (K:=K) n)(r:K)(_hr:0<r):VecOpen (fun y=>VNear x y r):=by
 intro y hy
 have hlocal:∀i:Fin n,∃d:K,0<d∧∀z:K,Near (y i) z d→Near (x i) z r:=by
   intro i
   have hh:=hy i
   unfold Near at hh
   obtain ⟨d,hd,hd1,hd2⟩:=minpos (r-(y i-x i)) (r+(y i-x i)) (by grind) (by grind)
   refine ⟨d,hd,?_⟩
   intro z hz
   unfold Near at hz ⊢
   grind
 -- choose one finite common positive radius
 obtain ⟨d,hd,hP⟩:=SmartNetworkMinimax.finite_common_positive (fun i d=>∀z,Near (y i) z d→Near (x i) z r) (fun i=>by
   obtain ⟨d,hd,h⟩:=hlocal i
   exact ⟨d,hd,fun e he he' z hz=>h z (near_mono _ _ _ _ hz (by grind))⟩)
 let e:=d/2
 have he:0<e:=positive_div _ _ hd (by grind)
 have hed:e<d:=by unfold e;grind
 exact ⟨e,he,fun z hz i=>hP e he hed i (z i) (hz i)⟩
theorem scalar_near_open (x r:K):ScalarOpen (fun y=>Near x y r):=by
 intro y hy
 unfold Near at hy
 obtain ⟨d,hd,hd1,hd2⟩:=minpos (r-(y-x)) (r+(y-x)) (by grind) (by grind)
 refine ⟨d,hd,?_⟩
 intro z hz
 unfold Near at hz ⊢
 grind
theorem list_positive_bound {I:Type}(r:I→K)(hr:∀i,0<r i)(l:List I):∃d:K,0<d∧∀i,i∈l→d≤r i:=by
 induction l with
 | nil=>exact ⟨1,by grind,fun i hi=>False.elim (by simp at hi)⟩
 | cons i l ih=>
   obtain ⟨d,hd,h⟩:=ih
   obtain ⟨e,he,hed,her⟩:=minpos d (r i) hd (hr i)
   refine ⟨e,he,?_⟩
   intro j hj
   obtain hj|hj:=List.mem_cons.mp hj
   · subst j;grind
   · have hh:=h j hj;grind
theorem cube_compact [CompleteOrder K] (n:Nat):
 ∀{I:Type}(U:I→Vec (K:=K) n→Prop),(∀i,VecOpen (U i))→
 ∀a b:K,a≤b→(∀x,Cube a b x→∃i,U i x)→∃l,VecCovered U l a b:=by
 classical
 induction n with
 | zero=>
   intro I U _ a b _ hcover
   let x:Vec (K:=K) 0:=fun _=>0
   have hx:Cube a b x:=fun i=>Fin.elim0 i
   obtain ⟨i,hi⟩:=hcover x hx
   refine ⟨[i],?_⟩
   intro z _
   have he:z=x:=by funext k;exact Fin.elim0 k
   rw[he];exact ⟨i,by simp,hi⟩
 | succ n ih=>
   intro I U hopen a b hab hcover
   let J:Type:={t:K // a≤t∧t≤b}
   let Y:Type:={y:Vec (K:=K) n // Cube a b y}
   have hTube:∀t:J,∃r:K,∃l:List I,0<r∧∀s:K,Near t.val s r→∀y,Cube a b y→∃i,i∈l∧U i (pair s y):=by
     intro t
     have hloc:∀y:Y,∃i: I,∃r:K,0<r∧∀x,VNear (pair t.val y.val) x r→U i x:=by
       intro y
       obtain ⟨i,hi⟩:=hcover (pair t.val y.val) (pair_cube a b _ _ t.property.1 t.property.2 y.property)
       obtain ⟨r,hr,h⟩:=hopen i _ hi
       exact ⟨i,r,hr,h⟩
     let idx:=fun y=>Classical.choose (hloc y)
     let rad:=fun y=>Classical.choose (Classical.choose_spec (hloc y))
     have hs:∀y:Y,0<rad y∧∀x,VNear (pair t.val y.val) x (rad y)→U (idx y) x:=
       fun y=>Classical.choose_spec (Classical.choose_spec (hloc y))
     let W:=fun (y:Y) (z:Vec (K:=K) n)=>VNear y.val z (rad y)
     have hWopen:∀y,VecOpen (W y):=fun y=>near_open _ _ (hs y).1
     have hWcover:∀z,Cube a b z→∃y,W y z:=by
       intro z hz
       exact ⟨⟨z,hz⟩,vnear_refl z (rad ⟨z,hz⟩) (hs ⟨z,hz⟩).1⟩
     obtain ⟨ly,hly⟩:=ih W hWopen a b hab hWcover
     obtain ⟨r,hr,hrb⟩:=list_positive_bound rad (fun y=>(hs y).1) ly
     refine ⟨r,ly.map idx,hr,?_⟩
     intro s hts z hz
     obtain ⟨y,hy,hW⟩:=hly z hz
     have hts':Near t.val s (rad y):=near_mono _ _ _ _ hts (hrb y hy)
     have hv:=pair_near t.val s y.val z (rad y) hts' hW
     exact ⟨idx y,List.mem_map.mpr ⟨y,hy,rfl⟩,(hs y).2 _ hv⟩
   let rad:=fun t=>Classical.choose (hTube t)
   let ls:=fun t=>Classical.choose (Classical.choose_spec (hTube t))
   have htube:∀t:J,0<rad t∧∀s:K,Near t.val s (rad t)→∀y,Cube a b y→∃i,i∈ls t∧U i (pair s y):=
     fun t=>Classical.choose_spec (Classical.choose_spec (hTube t))
   let W:=fun (t:J) (s:K)=>Near t.val s (rad t)
   have hWopen:∀t,ScalarOpen (W t):=fun t=>scalar_near_open _ _
   have hWcover:∀s,a≤s→s≤b→∃t,W t s:=by
     intro s hs1 hs2
     exact ⟨⟨s,hs1,hs2⟩,near_refl s _ (htube ⟨s,hs1,hs2⟩).1⟩
   obtain ⟨lt,hlt⟩:=scalar_compact W hWopen a b hab hWcover
   refine ⟨(lt.map ls).flatten,?_⟩
   intro x hx
   have ht:=cube_first a b x hx
   obtain ⟨t,htmem,hW⟩:=hlt (first x) ht.1 ht.2
   obtain ⟨i,hi,hUi⟩:=(htube t).2 (first x) hW (rest x) (cube_rest a b x hx)
   rw[pair_eta] at hUi
   exact ⟨i,List.mem_flatten.mpr ⟨ls t,List.mem_map.mpr ⟨t,htmem,rfl⟩,hi⟩,hUi⟩
#print axioms SmartNetworkCompact.cube_compact
theorem square_perturbation (x t r:K)(hr0:0<r)(hr1:r≤1)(ht:Near 0 t r):
 -r*(x*x+2)≤(x+t)*(x+t)-x*x∧(x+t)*(x+t)-x*x≤r*(x*x+2):=by
 have hn:=sq_nonneg x
 have h1:=sq_nonneg (x-1)
 have h2:=sq_nonneg (x+1)
 have htr: -r<t∧t<r:=by unfold Near at ht;grind
 have htpos:0≤t*t:=sq_nonneg t
 have htt:t*t≤r:=by
   by_cases hh:0≤t
   · have hp:=OrderedRing.mul_le_mul_of_nonneg_left (a:=t) (b:=1) (by grind) hh
     grind
   · have hh':0≤ -t:=by grind
     have hp:=OrderedRing.mul_le_mul_of_nonneg_left (a:= -t) (b:=1) (by grind) hh'
     grind
 have hcross: -r*(x*x+1)≤2*x*t∧2*x*t≤r*(x*x+1):=by
   by_cases hh:0≤t
   · have hp:=OrderedRing.mul_le_mul_of_nonneg_right (a:= -(x*x+1)) (b:=2*x) (by grind) hh
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right (a:=2*x) (b:=x*x+1) (by grind) hh
     have ht':=OrderedRing.mul_le_mul_of_nonneg_left (a:=t) (b:=r) (by grind) (by grind:0≤x*x+1)
     grind
   · have ht0:0≤ -t:=by grind
     have hp:=OrderedRing.mul_le_mul_of_nonneg_right (a:= -(x*x+1)) (b:=2*x) (by grind) ht0
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right (a:=2*x) (b:=x*x+1) (by grind) ht0
     have ht':=OrderedRing.mul_le_mul_of_nonneg_left (a:= -t) (b:=r) (by grind) (by grind:0≤x*x+1)
     grind
 grind
theorem dist_near_bounds {d:Nat}(x y c:Vec (K:=K) d)(r:K)(hr:0<r)(hr1:r≤1)(hy:VNear x y r):
 let C:=sumV (fun k=>(x k-c k)*(x k-c k)+2); -r*C≤distSq y c-distSq x c∧distSq y c-distSq x c≤r*C:=by
 let f:=fun k=>(x k-c k)*(x k-c k)+2
 let g:=fun k=>(y k-c k)*(y k-c k)-(x k-c k)*(x k-c k)
 have h:∀k,-r*f k≤g k∧g k≤r*f k:=by
   intro k
   have hz:Near 0 (y k-x k) r:=by have hh:=hy k;unfold Near at *;grind
   have hh:=square_perturbation (x k-c k) (y k-x k) r hr hr1 hz
   unfold f g
   grind
 have hlow:=sumV_mono (fun k=>-r*f k) g (fun k=>(h k).1)
 have hhigh:=sumV_mono g (fun k=>r*f k) (fun k=>(h k).2)
 rw[sumV_mul_left] at hlow hhigh
 have he:sumV g=distSq y c-distSq x c:=by unfold g distSq;rw[sum_sub]
 rw[he] at hlow hhigh
 exact ⟨hlow,hhigh⟩
theorem distance_continuous {d:Nat}(x c:Vec (K:=K) d)(e:K)(he:0<e):
 ∃r:K,0<r∧∀y,VNear x y r→Near (distSq x c) (distSq y c) e:=by
 let f:=fun k=>(x k-c k)*(x k-c k)+2
 let C:=sumV f
 have hC:0≤C:=sumV_nonneg f (fun k=>by unfold f;have:=sq_nonneg (x k-c k);grind)
 have hCp:0<C+1:=by grind
 obtain ⟨r,hr,hr1,hr2⟩:=minpos 1 (e/(C+1)) (by grind) (positive_div _ _ he hCp)
 refine ⟨r,hr,?_⟩
 intro y hy
 have h:=dist_near_bounds x y c r hr (by grind) hy
 change -r*C≤distSq y c-distSq x c∧distSq y c-distSq x c≤r*C at h
 have hmul:=OrderedRing.mul_lt_mul_of_pos_right hr2 hCp
 have hEq:(e/(C+1))*(C+1)=e:=by grind
 rw[hEq] at hmul
 unfold Near
 grind
theorem ball_complement_open {d:Nat}(c:Vec (K:=K) d)(r2:K):VecOpen (fun x=>¬Ball c r2 x):=by
 intro x hx
 unfold Ball at hx
 have he:0<distSq x c-r2:=by grind
 obtain ⟨r,hr,h⟩:=distance_continuous x c (distSq x c-r2) he
 refine ⟨r,hr,?_⟩
 intro y hy
 have hh:=h y hy
 unfold Near at hh
 unfold Ball
 grind
theorem strict_ball_open {d:Nat}(c:Vec (K:=K) d)(r2:K):VecOpen (fun x=>distSq x c<r2):=by
 intro x hx
 have he:0<r2-distSq x c:=by grind
 obtain ⟨r,hr,h⟩:=distance_continuous x c (r2-distSq x c) he
 refine ⟨r,hr,?_⟩
 intro y hy
 have hh:=h y hy
 unfold Near at hh
 grind
#print axioms SmartNetworkCompact.distance_continuous
theorem ball_bounded_cube {d:Nat}(c:Vec (K:=K) d)(r2:K)(hr:0≤r2):
 ∃M:K,0<M∧∀y,Ball c r2 y→Cube (-M) M y:=by
 let S:=sumV (fun i=>c i*c i)
 have hS:0≤S:=sumV_nonneg _ (fun i=>sq_nonneg (c i))
 let M:=r2+S+2
 have hM:0<M:=by unfold M;grind
 refine ⟨M,hM,?_⟩
 intro y hy i
 have hd:=coord_sq_le y c i
 have hc:=sumV_coord_le (fun i=>c i*c i) (fun i=>sq_nonneg (c i)) i
 unfold Ball at hy
 have hq: (y i-c i)*(y i-c i)≤(r2+1)*(r2+1):=by have:=sq_nonneg r2;grind
 have hqc: c i*c i≤(S+1)*(S+1):=by have:=sq_nonneg S;grind
 have h1:=sq_le_sign (y i-c i) (r2+1) (by grind) hq
 have h2:=sq_le_sign (-(y i-c i)) (r2+1) (by grind) (by grind)
 have h3:=sq_le_sign (c i) (S+1) (by grind) hqc
 have h4:=sq_le_sign (-c i) (S+1) (by grind) (by grind)
 unfold M
 grind
theorem singleton_compact_extraction [CompleteOrder K] {N:Type} [Nonempty N] {d:Nat}
 (c:N→Vec (K:=K) d)(r2:N→K)(x:Vec (K:=K) d)
 (hx:∀G,Ball (c G) (r2 G) x)
 (hsingle:∀z,(∀G,Ball (c G) (r2 G) z)→z=x)
 (eps:K)(heps:0<eps):
 ∃(n:Nat)(F:Fin n→N),∀z,(∀j,Ball (c (F j)) (r2 (F j)) z)→distSq z x<eps*eps:=by
 classical
 let G0:N:=Classical.choice inferInstance
 have hr0:0≤r2 G0:=by have hh:=hx G0;unfold Ball at hh;have:=distSq_nonneg x (c G0);grind
 obtain ⟨M,hM,hbound⟩:=ball_bounded_cube (c G0) (r2 G0) hr0
 let U:Option N→Vec (K:=K) d→Prop:=fun i z=>match i with
   | none=>distSq z x<eps*eps
   | some G=>¬Ball (c G) (r2 G) z
 have ho:∀i,VecOpen (U i):=by
   intro i
   cases i with
   | none=>exact strict_ball_open x (eps*eps)
   | some G=>exact ball_complement_open (c G) (r2 G)
 have hco:∀z,Cube (-M) M z→∃i,U i z:=by
   intro z _
   by_cases he:distSq z x<eps*eps
   · exact ⟨none,he⟩
   · have hne:z≠x:=by
       intro hz
       rw[hz,distSq_same] at he
       have hsq:=OrderedRing.mul_pos heps heps
       grind
     by_cases hh:∀G,Ball (c G) (r2 G) z
     · exact False.elim (hne (hsingle z hh))
     · obtain ⟨G,hG⟩:∃G,¬Ball (c G) (r2 G) z:=by
         by_cases h:∃G,¬Ball (c G) (r2 G) z
         · exact h
         · exfalso;apply hh;intro G
           by_cases hG:Ball (c G) (r2 G) z
           · exact hG
           · exact False.elim (h ⟨G,hG⟩)
       exact ⟨some G,hG⟩
 obtain ⟨l,hl⟩:=cube_compact d U ho (-M) M (by grind) hco
 let L:=G0::l.filterMap id
 refine ⟨L.length,fun j=>L.get j,?_⟩
 intro z hz
 have hG0:Ball (c G0) (r2 G0) z:=by
   have hh:=hz ⟨0,by simp[L]⟩
   exact hh
 have hzCube:=hbound z hG0
 obtain ⟨i,hi,hUi⟩:=hl z hzCube
 cases i with
 | none=>exact hUi
 | some G=>
   have hmem:G∈L:=by
     unfold L
     right
     exact List.mem_filterMap.mpr ⟨some G,hi,rfl⟩
   obtain ⟨j,hj⟩:=List.get_of_mem hmem
   have hh:=hz j
   change Ball (c (L.get j)) (r2 (L.get j)) z at hh
   rw[hj] at hh
   exact False.elim (hUi hh)
#print axioms SmartNetworkCompact.singleton_compact_extraction
def Cont {d:Nat}(f:Vec (K:=K) d→K):Prop:=∀x e,0<e→∃r:K,0<r∧∀y,VNear x y r→Near (f x) (f y) e
theorem cont_dist {d:Nat}(c:Vec (K:=K) d):Cont (fun x=>distSq x c):=fun x e he=>distance_continuous x c e he
theorem cont_const {d:Nat}(a:K):Cont (fun _:Vec (K:=K) d=>a):=by
 intro x e he
 exact ⟨1,by grind,fun y _=>near_refl a e he⟩
theorem cont_add {d:Nat}(f g:Vec (K:=K) d→K)(hf:Cont f)(hg:Cont g):Cont (fun x=>f x+g x):=by
 intro x e he
 have hhalf:0<e/2:=positive_div e 2 he (by grind)
 obtain ⟨rf,hrf,hf'⟩:=hf x (e/2) hhalf
 obtain ⟨rg,hrg,hg'⟩:=hg x (e/2) hhalf
 obtain ⟨r,hr,h1,h2⟩:=minpos rf rg hrf hrg
 refine ⟨r,hr,?_⟩
 intro y hy
 have hfl:=hf' y (vnear_mono x y r rf hy (by grind))
 have hgl:=hg' y (vnear_mono x y r rg hy (by grind))
 unfold Near at *;grind
theorem cont_sub {d:Nat}(f g:Vec (K:=K) d→K)(hf:Cont f)(hg:Cont g):Cont (fun x=>f x-g x):=by
 intro x e he
 have hhalf:0<e/2:=positive_div e 2 he (by grind)
 obtain ⟨rf,hrf,hf'⟩:=hf x (e/2) hhalf
 obtain ⟨rg,hrg,hg'⟩:=hg x (e/2) hhalf
 obtain ⟨r,hr,h1,h2⟩:=minpos rf rg hrf hrg
 refine ⟨r,hr,?_⟩
 intro y hy
 have hfl:=hf' y (vnear_mono x y r rf hy (by grind))
 have hgl:=hg' y (vnear_mono x y r rg hy (by grind))
 unfold Near at *;grind
theorem cont_scale {d:Nat}(a:K)(f:Vec (K:=K) d→K)(hf:Cont f):Cont (fun x=>a*f x):=by
 classical
 intro x e he
 let A:=if 0≤a then a+1 else 1-a
 have hA:0<A∧a≤A∧-a≤A:=by unfold A;split <;> grind
 let δ:=e/A
 have hδ:0<δ:=positive_div _ _ he hA.1
 obtain ⟨r,hr,hf'⟩:=hf x δ hδ
 refine ⟨r,hr,?_⟩
 intro y hy
 have h:=hf' y hy
 unfold Near at h ⊢
 have hc:A*δ=e:=by unfold δ;grind
 by_cases hp:0≤a
 · by_cases hz:0≤f y-f x
   · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (a:=a) (b:=A) hA.2.1 hz
     have hh:=OrderedRing.mul_lt_mul_of_pos_left h.2 hA.1
     have hn:=OrderedRing.mul_nonneg hp hz
     grind
   · have hz':0≤ -(f y-f x):=by grind
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right (a:=a) (b:=A) hA.2.1 hz'
     have hh:=OrderedRing.mul_lt_mul_of_pos_left (a:= -(f y-f x)) (b:=δ) (by grind) hA.1
     have hn:=OrderedRing.mul_nonneg hp hz'
     grind
 · have hp':0≤ -a:=by grind
   by_cases hz:0≤f y-f x
   · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (a:= -a) (b:=A) hA.2.2 hz
     have hh:=OrderedRing.mul_lt_mul_of_pos_left h.2 hA.1
     have hn:=OrderedRing.mul_nonneg hp' hz
     grind
   · have hz':0≤ -(f y-f x):=by grind
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right (a:= -a) (b:=A) hA.2.2 hz'
     have hh:=OrderedRing.mul_lt_mul_of_pos_left (a:= -(f y-f x)) (b:=δ) (by grind) hA.1
     have hn:=OrderedRing.mul_nonneg hp' hz'
     grind
theorem cont_gt_open {d:Nat}(f:Vec (K:=K) d→K)(hf:Cont f)(b:K):VecOpen (fun x=>b<f x):=by
 intro x hx
 obtain ⟨r,hr,h⟩:=hf x (f x-b) (by grind)
 refine ⟨r,hr,?_⟩
 intro y hy
 have hh:=h y hy
 unfold Near at hh
 grind
theorem cont_lt_open {d:Nat}(f:Vec (K:=K) d→K)(hf:Cont f)(b:K):VecOpen (fun x=>f x<b):=by
 intro x hx
 obtain ⟨r,hr,h⟩:=hf x (b-f x) (by grind)
 refine ⟨r,hr,?_⟩
 intro y hy
 have hh:=h y hy
 unfold Near at hh
 grind
theorem compact_minimum [CompleteOrder K] {d:Nat}(P:Vec (K:=K) d→Prop)(hclosed:VecOpen (fun x=>¬P x))
 (a b:K)(hab:a≤b)(hbound:∀x,P x→Cube a b x)(hne:∃x,P x)
 (f:Vec (K:=K) d→K)(hf:Cont f)(hlow:∃m:K,∀x,P x→m≤f x):
 ∃x,P x∧∀y,P y→f x≤f y:=by
 classical
 let Q:K→Prop:=fun v=>∃x,P x∧v= -f x
 obtain ⟨x0,hx0⟩:=hne
 obtain ⟨m,hm⟩:=hlow
 have hQ:Q (-f x0):=⟨x0,hx0,rfl⟩
 have hQu:∀v,Q v→v≤ -m:=by rintro v ⟨x,hx,he⟩;have:=hm x hx;grind
 obtain ⟨s,hs,hsmin⟩:=CompleteOrder.supremum Q ⟨_,hQ⟩ ⟨-m,hQu⟩
 let z:= -s
 have hl:∀x,P x→z≤f x:=by intro x hx;have:=hs (-f x) ⟨x,hx,rfl⟩;unfold z;grind
 have hg:∀t,(∀x,P x→t≤f x)→t≤z:=by
   intro t ht
   have hh:=hsmin (-t) (by rintro v ⟨x,hx,he⟩;have:=ht x hx;grind)
   unfold z;grind
 by_cases he:∃x,P x∧f x=z
 · obtain ⟨x,hx,hfx⟩:=he
   exact ⟨x,hx,fun y hy=>by rw[hfx];exact hl y hy⟩
 · let I:Type:=Option {e:K // 0<e}
   let U:I→Vec (K:=K) d→Prop:=fun i x=>match i with
     | none=>¬P x
     | some e=>z+e.val<f x
   have hUopen:∀i,VecOpen (U i):=by
     intro i
     cases i with
     | none=>exact hclosed
     | some e=>exact cont_gt_open f hf (z+e.val)
   have hUc:∀x,Cube a b x→∃i,U i x:=by
     intro x _
     by_cases hx:P x
     · have hfx:=hl x hx
       have hn:f x≠z:=fun hh=>he ⟨x,hx,hh⟩
       have hp:0<f x-z:=by grind
       let e:K:=(f x-z)/2
       have he':0<e:=positive_div _ _ hp (by grind)
       exact ⟨some ⟨e,he'⟩,by change z+e<f x;unfold e;grind⟩
     · exact ⟨none,hx⟩
   obtain ⟨l,hlc⟩:=cube_compact d U hUopen a b hab hUc
   let L:=l.filterMap id
   obtain ⟨e,hep,hebound⟩:=list_positive_bound (fun (x:{e:K // 0<e})=>x.val) (fun x=>x.property) L
   have hnew:∀x,P x→z+e≤f x:=by
     intro x hx
     obtain ⟨i,hi,hUi⟩:=hlc x (hbound x hx)
     cases i with
     | none=>exact False.elim (hUi hx)
     | some r=>
       have hmem:r∈L:=List.mem_filterMap.mpr ⟨some r,hi,rfl⟩
       have hh:=hebound r hmem
       change z+r.val<f x at hUi
       grind
   have hcontr:=hg (z+e) hnew
   grind
#print axioms SmartNetworkCompact.compact_minimum
theorem singleton_compact_nonempty [CompleteOrder K] {N:Type} [Nonempty N] {d:Nat}
 (c:N→Vec (K:=K) d)(r2:N→K)(x:Vec (K:=K) d)
 (hx:∀G,Ball (c G) (r2 G) x)
 (hsingle:∀z,(∀G,Ball (c G) (r2 G) z)→z=x)
 (eps:K)(heps:0<eps):
 ∃(n:Nat)(F:Fin (n+1)→N),∀z,(∀j,Ball (c (F j)) (r2 (F j)) z)→distSq z x<eps*eps:=by
 obtain ⟨n,F,hF⟩:=singleton_compact_extraction c r2 x hx hsingle eps heps
 let G0:N:=Classical.choice inferInstance
 refine ⟨n,Fin.cases G0 F,?_⟩
 intro z hz
 apply hF z
 intro j
 have hh:=hz j.succ
 simpa using hh
theorem finite_max {n:Nat}(f:Fin (n+1)→K):∃i,∀j,f j≤f i:=by
 induction n with
 | zero=>exact ⟨0,fun j=>by have he:j=0:=Fin.ext (by have:=j.isLt;omega);rw[he];grind⟩
 | succ n ih=>
   obtain ⟨i,hi⟩:=ih (fun j=>f j.succ)
   by_cases h:f 0≤f i.succ
   · refine ⟨i.succ,?_⟩
     intro j
     exact Fin.cases h (fun k=>hi k) j
   · refine ⟨0,?_⟩
     intro j
     exact Fin.cases (by grind) (fun k=>by have:=hi k;grind) j
noncomputable def maxVal {n:Nat}(f:Fin (n+1)→K):K:=f (Classical.choose (finite_max f))
theorem maxVal_ge {n:Nat}(f:Fin (n+1)→K)(j:Fin (n+1)):f j≤maxVal f:=Classical.choose_spec (finite_max f) j
theorem maxVal_attain {n:Nat}(f:Fin (n+1)→K):∃j,f j=maxVal f:=⟨Classical.choose (finite_max f),rfl⟩
theorem cont_max {d n:Nat}(f:Fin (n+1)→Vec (K:=K) d→K)(hf:∀i,Cont (f i)):
 Cont (fun x=>maxVal (fun i=>f i x)):=by
 intro x e he
 obtain ⟨r,hr,h⟩:=SmartNetworkMinimax.finite_common_positive (fun i r=>∀y,VNear x y r→Near (f i x) (f i y) e)
   (fun i=>by
     obtain ⟨r,hr,h'⟩:=hf i x e he
     exact ⟨r,hr,fun s hs hsr y hy=>h' y (vnear_mono _ _ _ _ hy (by grind))⟩)
 let t:=r/2
 have ht:0<t:=positive_div _ _ hr (by grind)
 have htr:t<r:=by unfold t;grind
 refine ⟨t,ht,?_⟩
 intro y hy
 obtain ⟨ix,hix⟩:=maxVal_attain (fun i=>f i x)
 obtain ⟨iy,hiy⟩:=maxVal_attain (fun i=>f i y)
 have hx:=maxVal_ge (fun i=>f i x) iy
 have hy':=maxVal_ge (fun i=>f i y) ix
 have h1:=h t ht htr ix y hy
 have h2:=h t ht htr iy y hy
 unfold Near at *
 grind
theorem finite_minimax_exists [CompleteOrder K] {d n:Nat}(c:Fin (n+1)→Vec (K:=K) d)(r2:Fin (n+1)→K)
 (x0:Vec (K:=K) d)(hx:∀i,Ball (c i) (r2 i) x0):
 ∃z q,(∀i,fball (c i) (r2 i) z≤q)∧∀w,∃i,q≤fball (c i) (r2 i) w:=by
 let f:=fun x=>maxVal (fun i=>fball (c i) (r2 i) x)
 have hf:Cont f:=cont_max _ (fun i=>cont_sub _ _ (cont_dist (c i)) (cont_const (r2 i)))
 have hB:0≤r2 0:=by have h:=hx 0;unfold Ball at h;have:=distSq_nonneg x0 (c 0);grind
 obtain ⟨M,hM,hbound⟩:=ball_bounded_cube (c 0) (r2 0) hB
 have hlow:∀x,Ball (c 0) (r2 0) x→ -(r2 0)≤f x:=by
   intro x _
   have hh:=maxVal_ge (fun i=>fball (c i) (r2 i) x) 0
   have hn:=distSq_nonneg x (c 0)
   change fball (c 0) (r2 0) x≤f x at hh
   unfold fball at hh
   grind
 obtain ⟨z,hz,hmin⟩:=compact_minimum (Ball (c 0) (r2 0)) (ball_complement_open _ _) (-M) M (by grind) hbound ⟨x0,hx 0⟩ f hf ⟨-(r2 0),hlow⟩
 have hzx:=hmin x0 (hx 0)
 obtain ⟨j,hj⟩:=maxVal_attain (fun i=>fball (c i) (r2 i) x0)
 have hxj:=hx j
 unfold Ball at hxj
 have hx0: f x0≤0:=by
   change fball (c j) (r2 j) x0=f x0 at hj
   unfold fball at hj
   grind
 refine ⟨z,f z,(fun i=>maxVal_ge (fun j=>fball (c j) (r2 j) z) i),?_⟩
 intro w
 by_cases hw:Ball (c 0) (r2 0) w
 · obtain ⟨i,hi⟩:=maxVal_attain (fun i=>fball (c i) (r2 i) w)
   have hh:=hmin w hw
   change fball (c i) (r2 i) w=f w at hi
   exact ⟨i,by grind⟩
 · exact ⟨0,by unfold Ball at hw;unfold fball;grind⟩
#print axioms SmartNetworkCompact.finite_minimax_exists
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cont_coord {d:Nat}(k:Fin d):Cont (fun (x:Vec (K:=K) d)=>x k):=by
 intro x e he
 exact ⟨e,he,fun y hy=>hy k⟩
theorem cont_finsum {d n:Nat}(f:Fin n→Vec (K:=K) d→K)(hf:∀i,Cont (f i)):
 Cont (fun x=>sumV (fun i=>f i x)):=by
 induction n with
 | zero=>exact cont_const 0
 | succ n ih=>
   have ht:=ih (fun i=>f i.succ) (fun i=>hf i.succ)
   exact cont_add _ _ (hf 0) ht
theorem cont_composition {d m:Nat}(f:Vec (K:=K) d→Vec (K:=K) m)(hf:∀i,Cont (fun x=>f x i))
 (g:Vec (K:=K) m→K)(hg:Cont g):Cont (fun x=>g (f x)):=by
 intro x e he
 obtain ⟨r,hr,hh⟩:=hg (f x) e he
 obtain ⟨δ,hδ,hF⟩:=SmartNetworkMinimax.finite_common_positive (fun i δ=>∀y,VNear x y δ→Near (f x i) (f y i) r)
   (fun i=>by
     obtain ⟨s,hs,h⟩:=hf i x r hr
     exact ⟨s,hs,fun t ht hts y hy=>h y (vnear_mono _ _ _ _ hy (by grind))⟩)
 let t:=δ/2
 have ht:0<t:=positive_div _ _ hδ (by grind)
 have htd:t<δ:=by unfold t;grind
 exact ⟨t,ht,fun y hy=>hh (f y) (fun i=>hF t ht htd i y hy)⟩
theorem sum_weights_cont {n:Nat}:Cont (fun (a:Vec (K:=K) n)=>sumV a):=
 cont_finsum (fun i a=>a i) (fun i=>cont_coord i)
theorem active_weights_closed {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)(z:Vec (K:=K) d)(q:K):
 VecOpen (fun a=>¬SmartNetworkMinimax.ActiveWeights c r2 z q a):=by
 classical
 intro a ha
 by_cases hp:∀i,0≤a i
 · by_cases hs:sumV a=1
   · have he:∃i,a i≠0∧fball (c i) (r2 i) z≠q:=by
       by_cases h:∃i,a i≠0∧fball (c i) (r2 i) z≠q
       · exact h
       · exfalso;apply ha;refine ⟨hp,hs,?_⟩
         intro i hi
         by_cases hq:fball (c i) (r2 i) z=q
         · exact hq
         · exact False.elim (h ⟨i,hi,hq⟩)
     obtain ⟨i,hi,hqi⟩:=he
     have hpos:0<a i:=by have:=hp i;grind
     obtain ⟨δ,hδ,h⟩:=cont_gt_open (fun a=>a i) (cont_coord i) 0 a hpos
     refine ⟨δ,hδ,?_⟩
     intro b hb hactive
     have hpos':0<b i:=h b hb
     exact hqi (hactive.2.2 i (by grind))
   · by_cases hlt:sumV a<1
     · obtain ⟨δ,hδ,h⟩:=cont_lt_open _ sum_weights_cont 1 a hlt
       exact ⟨δ,hδ,fun b hb hactive=>by have:=h b hb;have:=hactive.2.1;grind⟩
     · have hgt:1<sumV a:=by grind
       obtain ⟨δ,hδ,h⟩:=cont_gt_open _ sum_weights_cont 1 a hgt
       exact ⟨δ,hδ,fun b hb hactive=>by have:=h b hb;have:=hactive.2.1;grind⟩
 · have he:∃i,a i<0:=by
     by_cases h:∃i,a i<0
     · exact h
     · exfalso;apply hp;intro i
       by_cases hi:0≤a i
       · exact hi
       · exact False.elim (h ⟨i,by grind⟩)
   obtain ⟨i,hi⟩:=he
   obtain ⟨δ,hδ,h⟩:=cont_lt_open (fun a=>a i) (cont_coord i) 0 a hi
   exact ⟨δ,hδ,fun b hb hactive=>by have:=h b hb;have:=hactive.1 i;grind⟩
theorem active_weights_bounded {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)(z:Vec (K:=K) d)(q:K)
 (a:Vec (K:=K) n)(ha:SmartNetworkMinimax.ActiveWeights c r2 z q a):Cube 0 1 a:=by
 intro i
 have hh:=sumV_coord_le a ha.1 i
 rw[ha.2.1] at hh
 exact ⟨ha.1 i,hh⟩
theorem center_cont {d n:Nat}(c:Fin n→Vec (K:=K) d)(k:Fin d):
 Cont (fun a=>SmartNetworkMinimax.center c a k):=by
 unfold SmartNetworkMinimax.center
 apply cont_finsum
 intro i
 have h:=cont_scale (c i k) (fun a:Vec (K:=K) n=>a i) (cont_coord i)
 have he:(fun a:Vec (K:=K) n=>a i*c i k)=(fun a=>c i k*a i):=by funext a;grind
 rw[he]
 exact h
theorem active_projection_exists [CompleteOrder K] {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)
 (z:Vec (K:=K) d)(q:K)(hne:∃a,SmartNetworkMinimax.ActiveWeights c r2 z q a):
 ∃a,SmartNetworkMinimax.ActiveWeights c r2 z q a∧∀b,SmartNetworkMinimax.ActiveWeights c r2 z q b→
  distSq z (SmartNetworkMinimax.center c a)≤distSq z (SmartNetworkMinimax.center c b):=by
 let P:=SmartNetworkMinimax.ActiveWeights c r2 z q
 let f:=fun a=>distSq (SmartNetworkMinimax.center c a) z
 have hf:Cont f:=cont_composition (SmartNetworkMinimax.center c) (center_cont c) (fun x=>distSq x z) (cont_dist z)
 obtain ⟨a,ha,hmin⟩:=compact_minimum P (active_weights_closed c r2 z q) 0 1 (by grind) (active_weights_bounded c r2 z q) hne f hf ⟨0,fun a _=>distSq_nonneg _ _⟩
 refine ⟨a,ha,?_⟩
 intro b hb
 rw[distSymm z (SmartNetworkMinimax.center c a),distSymm z (SmartNetworkMinimax.center c b)]
 exact hmin b hb
theorem actual_minimax_certificate [CompleteOrder K] {d n:Nat}(c:Fin (n+1)→Vec (K:=K) d)(r2:Fin (n+1)→K)
 (x0:Vec (K:=K) d)(hx:∀i,Ball (c i) (r2 i) x0):
 ∃(z:Vec (K:=K) d)(eta:K)(a:Fin (n+1)→K),0≤eta∧(∀j,0≤a j)∧sumV a=1∧
      (∀k,sumV (fun j=>a j*c j k)=z k)∧
      (∀j,fball (c j) (r2 j) z≤ -eta)∧
      sumV (fun j=>a j*fball (c j) (r2 j) z)= -eta:=by
 obtain ⟨z,q,hmax,hmin⟩:=finite_minimax_exists c r2 x0 hx
 obtain ⟨eta,a,hη,ha,hs,hb,hm,hw⟩:=SmartNetworkMinimax.minimax_certificate c r2 x0 z q hx hmax hmin (active_projection_exists c r2 z q)
 exact ⟨z,eta,a,hη,ha,hs,hb,hm,hw⟩
#print axioms SmartNetworkCompact.actual_minimax_certificate
theorem complete_square_root [CompleteOrder K](x:K)(hx:0≤x):∃t:K,0≤t∧t*t=x:=by
 by_cases h:x=0
 · exact ⟨0,by grind,by grind⟩
 · let P:K→Prop:=fun t=>0≤t∧t*t≤x
   have h0:P 0:=⟨by grind,by grind⟩
   have hUpper:∀t,P t→t≤x+1:=by
     intro t ht
     have hsq: t*t≤(x+1)*(x+1):=by have:=sq_nonneg x;have:=ht.2;grind
     exact sq_le_sign t (x+1) (by grind) hsq
   obtain ⟨s,hs,hsmin⟩:=CompleteOrder.supremum P ⟨0,h0⟩ ⟨x+1,hUpper⟩
   have hsn:0≤s:=hs 0 h0
   have hspos:0<s:=by
     let t:=x/(x+1)
     have ht:0<t:=positive_div _ _ (by grind) (by grind)
     have hteq:t*(x+1)=x:=by unfold t;grind
     have hxh:0<x+1:=by grind
     have ht1:t<1:=by
       by_cases hh:t<1
       · exact hh
       · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (a:=1) (b:=t) (by grind) (by grind:0≤x+1)
         grind
     have htx:t≤x:=by
       have hm:=OrderedRing.mul_nonneg (by grind:0≤t) hx
       grind
     have htsq:t*t≤x:=by
       have hm:=OrderedRing.mul_le_mul_of_nonneg_left (a:=t) (b:=1) (by grind) (by grind:0≤t)
       grind
     have hh:=hs t ⟨by grind,htsq⟩
     grind
   by_cases he:s*s=x
   · exact ⟨s,hsn,he⟩
   · by_cases hl:s*s<x
     · let gap:=x-s*s
       let C:=2*s+2
       obtain ⟨d,hd,hd1,hd2⟩:=minpos 1 (gap/C) (by grind) (positive_div _ _ (by unfold gap;grind) (by unfold C;grind))
       have hmul:=OrderedRing.mul_lt_mul_of_pos_right hd2 (by unfold C;grind:0<C)
       have heq:(gap/C)*C=gap:=by unfold C;grind
       rw[heq] at hmul
       have hdSq:d*d≤d:=by
         have hm:=OrderedRing.mul_le_mul_of_nonneg_left (a:=d) (b:=1) (by grind) (by grind:0≤d)
         grind
       have hp:P (s+d):=by
         refine ⟨by grind,?_⟩
         unfold gap C at hmul
         grind
       have hh:=hs _ hp
       grind
     · let gap:=s*s-x
       let C:=2*s+1
       obtain ⟨d,hd,hds,hd2⟩:=minpos s (gap/C) hspos (positive_div _ _ (by unfold gap;grind) (by unfold C;grind))
       have hmul:=OrderedRing.mul_lt_mul_of_pos_right hd2 (by unfold C;grind:0<C)
       have heq:(gap/C)*C=gap:=by unfold C;grind
       rw[heq] at hmul
       have hsq:=sq_nonneg d
       have hUpper':∀t,P t→t≤s-d:=by
         intro t ht
         by_cases hle:t≤s-d
         · exact hle
         · have h1:0<t-(s-d):=by grind
           have h2:0<t+(s-d):=by have:=ht.1;grind
           have hp:=OrderedRing.mul_pos h1 h2
           have htsq:=ht.2
           unfold gap C at hmul
           grind
       have hh:=hsmin (s-d) hUpper'
       grind
#print axioms SmartNetworkCompact.complete_square_root
theorem tiny_from_singleton_complete [CompleteOrder K] {N:Type} [Nonempty N] {d:Nat}(c:N→Vec (K:=K) d)(r2:N→K)(x0:Vec (K:=K) d)(i0:Fin d)
 (hx:∀G,Ball (c G) (r2 G) x0)
 (hsingle:∀z,(∀G,Ball (c G) (r2 G) z)→z=x0)
 (C:K)(hC:0≤C)(hcenter:∀G,x0 i0-c G i0≤C)
 (hcombine:∀(n:Nat)(F:Fin (n+1)→N)(a:Fin (n+1)→K),(∀j,0≤a j)→sumV a=1→
   ∃G,∀z,Ball (c G) (r2 G) z→sumV (fun j=>a j*fball (c (F j)) (r2 (F j)) z)≤0)
:
 ∀δ:K,0<δ→∃G,r2 G<δ:=by
 intro δ hδ
 let D:=6*C+15
 have hD:0<D:=by unfold D;grind
 obtain ⟨eps,heps,heps1,heps2⟩:=minpos 1 (δ/D) (by grind) (positive_div _ _ hδ hD)
 obtain ⟨n,F,hF⟩:=singleton_compact_nonempty c r2 x0 hx hsingle eps heps
 obtain ⟨z,eta,a,hη,ha,has,hbary,hmax,hw⟩:=actual_minimax_certificate (fun j=>c (F j)) (fun j=>r2 (F j)) x0 (fun j=>hx (F j))
 have hz:∀j,Ball (c (F j)) (r2 (F j)) z:=by
   intro j
   have hh:=hmax j
   unfold Ball;unfold fball at hh
   grind
 have hdist:=hF z hz
 have hcoord:=coord_sq_le z x0 i0
 have hcoord':z i0-x0 i0<eps:=by
   have hh:=abs_lt_from_square (z i0-x0 i0) eps heps (by grind)
   exact hh.2
 have hout:¬∀j,Ball (c (F j)) (r2 (F j)) (shift z i0 (3*eps)):=by
   intro h
   have hd:=hF _ h
   have hq:=coord_sq_le (shift z i0 (3*eps)) x0 i0
   have hb:=abs_lt_from_square (shift z i0 (3*eps) i0-x0 i0) eps heps (by grind)
   have hzz:=abs_lt_from_square (z i0-x0 i0) eps heps (by grind)
   have hs:shift z i0 (3*eps) i0=z i0+3*eps:=by simp[shift]
   grind
 have hex:∃j,¬Ball (c (F j)) (r2 (F j)) (shift z i0 (3*eps)):=by
   by_cases hh:∃j,¬Ball (c (F j)) (r2 (F j)) (shift z i0 (3*eps))
   · exact hh
   · exfalso;apply hout;intro j
     by_cases h:Ball (c (F j)) (r2 (F j)) (shift z i0 (3*eps))
     · exact h
     · exact False.elim (hh ⟨j,h⟩)
 obtain ⟨j,hj⟩:=hex
 have hpos:0<fball (c (F j)) (r2 (F j)) (shift z i0 (3*eps)):=by unfold Ball at hj;unfold fball;grind
 have hcen:=hcenter (F j)
 have hgap:=minimax_gap z (c (F j)) (r2 (F j)) eta eps (C+eps) i0 heps (hmax j) hpos (by grind)
 have hepssq:eps*eps≤eps:=by
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left (a:=eps) (b:=1) (by grind) (by grind:0≤eps)
   grind
 have hbound:eta≤eps*D:=by unfold D;grind
 have hmul:=OrderedRing.mul_lt_mul_of_pos_right heps2 hD
 have he:(δ/D)*D=δ:=by grind
 rw[he] at hmul
 obtain ⟨G,hG⟩:=hcombine n F a ha has
 have hcontain:∀v,Ball (c G) (r2 G) v→Ball z eta v:=by
   intro v hv
   exact weighted_ball_contain a (fun j=>c (F j)) (fun j=>r2 (F j)) z v eta has hbary hw (hG v hv)
 have hnon:0≤r2 G:=by have hh:=hx G;unfold Ball at hh;have:=distSq_nonneg x0 (c G);grind
 obtain ⟨t,_,ht⟩:=complete_square_root (r2 G) hnon
 have hrad:=radius_containment (c G) z (r2 G) eta t i0 ht hcontain
 exact ⟨G,by grind⟩
theorem singleton_iff_tiny_complete [CompleteOrder K] {N:Type} [Nonempty N] {d:Nat}(c:N→Vec (K:=K) d)(r2:N→K)(x0:Vec (K:=K) d)(i0:Fin d)
 (hx:∀G,Ball (c G) (r2 G) x0)
 (C:K)(hC:0≤C)(hcenter:∀G,x0 i0-c G i0≤C)
 (hcombine:∀(n:Nat)(F:Fin (n+1)→N)(a:Fin (n+1)→K),(∀j,0≤a j)→sumV a=1→
   ∃G,∀z,Ball (c G) (r2 G) z→sumV (fun j=>a j*fball (c (F j)) (r2 (F j)) z)≤0)
:
 (∀z,(∀G,Ball (c G) (r2 G) z)→z=x0)↔(∀δ:K,0<δ→∃G,r2 G<δ):=by
 constructor
 · intro hs;exact tiny_from_singleton_complete c r2 x0 i0 hx hs C hC hcenter hcombine
 · intro hs z hz;exact balls_small_unique c r2 z x0 hz hx hs
#print axioms SmartNetworkCompact.singleton_iff_tiny_complete
end Field
end SmartNetworkCompact
