import SmartNetwork
namespace SmartNetworkCriterion
open Lean.Grind SmartTight SmartNetwork
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Ball {d:Nat}(c:Vec (K:=K) d)(r2:K)(z:Vec (K:=K) d):Prop:=distSq z c≤r2
def fball {d:Nat}(c:Vec (K:=K) d)(r2:K)(z:Vec (K:=K) d):K:=distSq z c-r2
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem distSymm {d:Nat}(a b:Vec (K:=K) d):distSq a b=distSq b a:=by
 unfold distSq;congr 1;funext i;grind
theorem distZero {d:Nat}(a b:Vec (K:=K) d)(h:distSq a b≤0):a=b:=by
 funext i
 have hh:=coord_sq_le a b i
 by_cases hlt:a i<b i
 · have hp:0<b i-a i:=by grind
   have hs:=OrderedRing.mul_pos hp hp
   grind
 · by_cases hgt:b i<a i
   · have hp:0<a i-b i:=by grind
     have hs:=OrderedRing.mul_pos hp hp
     grind
   · grind
theorem dist_triangle_sq {d:Nat}(a b c:Vec (K:=K) d):distSq a b≤2*distSq a c+2*distSq b c:=by
 unfold distSq
 rw[←sumV_mul_left,←sumV_mul_left,←sum_add]
 apply sumV_mono
 intro i
 have hh:=sq_nonneg (a i+b i-2*c i)
 grind
theorem balls_small_unique {N:Type}{d:Nat}(c:N→Vec (K:=K) d)(r2:N→K)(x y:Vec (K:=K) d)
 (hx:∀G,Ball (c G) (r2 G) x)(hy:∀G,Ball (c G) (r2 G) y)
 (hsmall:∀e:K,0<e→∃G,r2 G<e):x=y:=by
 have hn:=distSq_nonneg x y
 by_cases he:x=y
 · exact he
 · have hp:0<distSq x y:=by
     by_cases hp:0<distSq x y
     · exact hp
     · exact False.elim (he (distZero x y (by grind)))
   obtain ⟨G,hG⟩:=hsmall (distSq x y/4) (positive_div _ _ hp (by grind))
   have h1:=hx G;have h2:=hy G
   unfold Ball at h1 h2
   have ht:=dist_triangle_sq x y (c G)
   grind
theorem weighted_square_center {d n:Nat}(a:Fin n→K)(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)
 (zstar z:Vec (K:=K) d)(eta:K)
 (ha:sumV a=1)(hc:∀k,sumV (fun i=>a i*c i k)=zstar k)
 (hstar:sumV (fun i=>a i*fball (c i) (r2 i) zstar)= -eta):
 sumV (fun i=>a i*fball (c i) (r2 i) z)=distSq z zstar-eta:=by
 have hdiff:∀i,fball (c i) (r2 i) z-fball (c i) (r2 i) zstar=
   sumV (fun k=>(z k-zstar k)*(z k+zstar k-2*c i k)):=by
   intro i;unfold fball distSq
   have he:sumV (fun k=>(z k-c i k)*(z k-c i k))-sumV (fun k=>(zstar k-c i k)*(zstar k-c i k))=sumV (fun k=>(z k-zstar k)*(z k+zstar k-2*c i k)):=by
     rw[←sum_sub];congr 1;funext k;grind
   grind
 have hsum:sumV (fun i=>a i*fball (c i) (r2 i) z)-sumV (fun i=>a i*fball (c i) (r2 i) zstar)=distSq z zstar:=by
   rw[←sum_sub]
   have he:(fun i=>a i*fball (c i) (r2 i) z-a i*fball (c i) (r2 i) zstar)=
     (fun i=>sumV (fun k=>a i*((z k-zstar k)*(z k+zstar k-2*c i k)))):=by
     funext i
     rw[sumV_mul_left,←hdiff]
     grind
   rw[he,sum_comm]
   unfold distSq
   congr 1
   funext k
   have he2:(fun i=>a i*((z k-zstar k)*(z k+zstar k-2*c i k)))=
     (fun i=>(z k-zstar k)*(z k+zstar k)*a i-(2*(z k-zstar k))*(a i*c i k)):=by funext i;grind
   rw[he2,sum_sub,sumV_mul_left,sumV_mul_left,ha,hc];grind
 grind
theorem weighted_ball_contain {d n:Nat}(a:Fin n→K)(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)
 (zstar z:Vec (K:=K) d)(eta:K)
 (ha:sumV a=1)(hc:∀k,sumV (fun i=>a i*c i k)=zstar k)
 (hstar:sumV (fun i=>a i*fball (c i) (r2 i) zstar)= -eta)
 (hcomb:sumV (fun i=>a i*fball (c i) (r2 i) z)≤0):Ball zstar eta z:=by
 have he:=weighted_square_center a c r2 zstar z eta ha hc hstar
 unfold Ball
 grind
def shift {d:Nat}(z:Vec (K:=K) d)(i:Fin d)(t:K):Vec (K:=K) d:=fun k=>if k=i then z k+t else z k
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_single {d:Nat}(i:Fin d)(a:K):sumV (fun j=>if j=i then a else 0)=a:=by
 induction d with
 | zero=>exact Fin.elim0 i
 | succ d ih=>
   simp only[sumV]
   by_cases h:i.val=0
   · have hi:i=0:=Fin.ext h
     subst i
     have hz:(fun j:Fin d=>if (⟨j.val+1,by omega⟩:Fin (d+1))=0 then a else 0)=(fun _=>0):=by
       funext j
       have hne:(⟨j.val+1,by omega⟩:Fin (d+1))≠0:=by intro h;have hh:=congrArg Fin.val h;change j.val+1=0 at hh;omega
       simp[hne]
     rw[hz,sumV_zero];simp;grind
   · let j:Fin d:=⟨i.val-1,by omega⟩
     have h0:(0:Fin (d+1))≠i:=by intro he;apply h;exact (congrArg Fin.val he).symm
     have h1:(fun k:Fin d=>if (⟨k.val+1,by omega⟩:Fin (d+1))=i then a else 0)=
       (fun k:Fin d=>if k=j then a else 0):=by
       funext k
       have he:(⟨k.val+1,by omega⟩:Fin (d+1))=i↔k=j:=by
         constructor
         · intro hh;apply Fin.ext;have hval:=congrArg Fin.val hh;change k.val+1=i.val at hval;dsimp[j];omega
         · intro hh;apply Fin.ext;have hval:=congrArg Fin.val hh;change k.val=i.val-1 at hval;change k.val+1=i.val;omega
       by_cases hk:k=j
       · rw[if_pos (he.mpr hk),if_pos hk]
       · rw[if_neg (fun hh=>hk (he.mp hh)),if_neg hk]
     rw[h1,ih j];simp[h0];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shift_dist {d:Nat}(z:Vec (K:=K) d)(i:Fin d)(t:K):distSq (shift z i t) z=t*t:=by
 unfold distSq
 have he:(fun k=>(shift z i t k-z k)*(shift z i t k-z k))=(fun k=>if k=i then t*t else 0):=by
   funext k
   by_cases h:k=i <;> simp[shift,h] <;> grind
 rw[he,sum_single]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shift_ball_diff {d:Nat}(z c:Vec (K:=K) d)(i:Fin d)(t r2:K):
 fball c r2 (shift z i t)-fball c r2 z=t*t+2*t*(z i-c i):=by
 unfold fball distSq
 have hcancel:(sumV (fun k=>(shift z i t k-c k)*(shift z i t k-c k)))-r2-(sumV (fun k=>(z k-c k)*(z k-c k))-r2)=sumV (fun k=>(shift z i t k-c k)*(shift z i t k-c k)-(z k-c k)*(z k-c k)):=by rw[sum_sub];grind
 rw[hcancel]
 have he:(fun k=>(shift z i t k-c k)*(shift z i t k-c k)-(z k-c k)*(z k-c k))=
   (fun k=>if k=i then t*t+2*t*(z i-c i) else 0):=by
   funext k
   by_cases h:k=i
   · subst k;simp[shift];grind
   · simp[shift,h];grind
 rw[he,sum_single]
theorem radius_containment {d:Nat}(c zstar:Vec (K:=K) d)(r2 eta t:K)(i:Fin d)
 (ht:t*t=r2)(h:∀z,Ball c r2 z→Ball zstar eta z):r2≤eta:=by
 have h1:=h (shift c i t) (by unfold Ball;rw[shift_dist,ht];grind)
 have h2:=h (shift c i (-t)) (by unfold Ball;rw[shift_dist];grind)
 have hplus:=shift_ball_diff c zstar i t 0
 have hminus:=shift_ball_diff c zstar i (-t) 0
 unfold fball at hplus hminus
 unfold Ball at h1 h2
 have hnn:=distSq_nonneg c zstar
 grind
theorem minimax_gap {d:Nat}(zstar c:Vec (K:=K) d)(r2 eta eps C:K)(i:Fin d)
 (he:0<eps)(hstar:fball c r2 zstar≤ -eta)
 (hout:0<fball c r2 (shift zstar i (3*eps)))
 (hbound:zstar i-c i≤C):eta≤6*eps*C+9*eps*eps:=by
 have hh:=shift_ball_diff zstar c i (3*eps) r2
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hbound (by grind:0≤6*eps)
 grind
#print axioms SmartNetworkCriterion.weighted_square_center
#print axioms SmartNetworkCriterion.radius_containment
theorem tiny_from_singleton {N:Type}{d:Nat}(c:N→Vec (K:=K) d)(r2:N→K)(x0:Vec (K:=K) d)(i0:Fin d)
 (hx:∀G,Ball (c G) (r2 G) x0)
 (hsingle:∀z,(∀G,Ball (c G) (r2 G) z)→z=x0)
 (C:K)(hC:0≤C)(hcenter:∀G,x0 i0-c G i0≤C)
 (hcompact:∀(x:Vec (K:=K) d), (∀G,Ball (c G) (r2 G) x)→(∀z,(∀G,Ball (c G) (r2 G) z)→z=x)→
   ∀eps:K,0<eps→∃(n:Nat)(F:Fin n→N),∀z,(∀j,Ball (c (F j)) (r2 (F j)) z)→distSq z x<eps*eps)
 (hminimax:∀(n:Nat)(F:Fin n→N),(∀j,Ball (c (F j)) (r2 (F j)) x0)→
   ∃(z:Vec (K:=K) d)(eta:K)(a:Fin n→K),0≤eta∧(∀j,0≤a j)∧sumV a=1∧
      (∀k,sumV (fun j=>a j*c (F j) k)=z k)∧
      (∀j,fball (c (F j)) (r2 (F j)) z≤ -eta)∧
      sumV (fun j=>a j*fball (c (F j)) (r2 (F j)) z)= -eta)
 (hcombine:∀(n:Nat)(F:Fin n→N)(a:Fin n→K),(∀j,0≤a j)→sumV a=1→
   ∃G,∀z,Ball (c G) (r2 G) z→sumV (fun j=>a j*fball (c (F j)) (r2 (F j)) z)≤0)
 (hroot:∀G,∃t:K,t*t=r2 G):
 ∀δ:K,0<δ→∃G,r2 G<δ:=by
 intro δ hδ
 let D:=6*C+15
 have hD:0<D:=by unfold D;grind
 obtain ⟨eps,heps,heps1,heps2⟩:=minpos 1 (δ/D) (by grind) (positive_div _ _ hδ hD)
 obtain ⟨n,F,hF⟩:=hcompact x0 hx hsingle eps heps
 obtain ⟨z,eta,a,hη,ha,has,hbary,hmax,hw⟩:=hminimax n F (fun j=>hx (F j))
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
 obtain ⟨t,ht⟩:=hroot G
 have hrad:=radius_containment (c G) z (r2 G) eta t i0 ht hcontain
 exact ⟨G,by grind⟩
theorem singleton_iff_tiny_conditional {N:Type}{d:Nat}(c:N→Vec (K:=K) d)(r2:N→K)(x0:Vec (K:=K) d)(i0:Fin d)
 (hx:∀G,Ball (c G) (r2 G) x0)
 (C:K)(hC:0≤C)(hcenter:∀G,x0 i0-c G i0≤C)
 (hcompact:∀(x:Vec (K:=K) d), (∀G,Ball (c G) (r2 G) x)→(∀z,(∀G,Ball (c G) (r2 G) z)→z=x)→
   ∀eps:K,0<eps→∃(n:Nat)(F:Fin n→N),∀z,(∀j,Ball (c (F j)) (r2 (F j)) z)→distSq z x<eps*eps)
 (hminimax:∀(n:Nat)(F:Fin n→N),(∀j,Ball (c (F j)) (r2 (F j)) x0)→
   ∃(z:Vec (K:=K) d)(eta:K)(a:Fin n→K),0≤eta∧(∀j,0≤a j)∧sumV a=1∧
      (∀k,sumV (fun j=>a j*c (F j) k)=z k)∧
      (∀j,fball (c (F j)) (r2 (F j)) z≤ -eta)∧
      sumV (fun j=>a j*fball (c (F j)) (r2 (F j)) z)= -eta)
 (hcombine:∀(n:Nat)(F:Fin n→N)(a:Fin n→K),(∀j,0≤a j)→sumV a=1→
   ∃G,∀z,Ball (c G) (r2 G) z→sumV (fun j=>a j*fball (c (F j)) (r2 (F j)) z)≤0)
 (hroot:∀G,∃t:K,t*t=r2 G):
 (∀z,(∀G,Ball (c G) (r2 G) z)→z=x0)↔(∀δ:K,0<δ→∃G,r2 G<δ):=by
 constructor
 · intro hs;exact tiny_from_singleton c r2 x0 i0 hx hs C hC hcenter hcompact hminimax hcombine hroot
 · intro hs z hz;exact balls_small_unique c r2 z x0 hz hx hs
#print axioms SmartNetworkCriterion.singleton_iff_tiny_conditional
def BoundedBy {D:Type}{d:Nat}(L:(D→Vec (K:=K) d)→D→K)(l:D→K)(s:K)(v:D→Vec (K:=K) d):Prop:=
 ∀p,L v p≤l p∨L v p≤s
def Rigidity {D:Type}{d:Nat}(L:(D→Vec (K:=K) d)→D→K)(valid:(D→Vec (K:=K) d)→Prop)(u:D→Vec (K:=K) d):Prop:=
 ∀s:K,0<s→∀v,valid v→BoundedBy L (L u) s v→∀p,s<L u p→v p=u p
theorem data_give_rigidity {D N:Type}{d:Nat}(L:(D→Vec (K:=K) d)→D→K)(valid:(D→Vec (K:=K) d)→Prop)
 (l:D→K)(c:D→K→N→Vec (K:=K) d)(r2:D→K→N→K)
 (hF:∃u,valid u∧∀p,L u p≤l p)
 (hN:∀p s z, (∃v,valid v∧BoundedBy L l s v∧v p=z)↔∀G,Ball (c p s G) (r2 p s G) z)
 (hP:∀p s, (s=0∨(0<s∧s<l p))→∀δ:K,0<δ→∃G,r2 p s G<δ):
 ∃u,valid u∧(∀p,L u p≤l p)∧Rigidity L valid u∧
 (∀p z,(∀G,Ball (c p 0 G) (r2 p 0 G) z)→z=u p):=by
 obtain ⟨u,hu,hul⟩:=hF
 have hbu:∀s,BoundedBy L l s u:=fun _ p=>Or.inl (hul p)
 refine ⟨u,hu,hul,?_,?_⟩
 · intro s hs v hv hvB p hp
   have hvl:BoundedBy L l s v:=by
     intro q
     obtain hh|hh:=hvB q
     · left;have h:=hul q;grind
     · right;exact hh
   have hp':s<l p:=by have:=hul p;grind
   have h1:∀G,Ball (c p s G) (r2 p s G) (v p):=(hN p s _).mp ⟨v,hv,hvl,rfl⟩
   have h2:∀G,Ball (c p s G) (r2 p s G) (u p):=(hN p s _).mp ⟨u,hu,hbu s,rfl⟩
   exact balls_small_unique _ _ _ _ h1 h2 (hP p s (Or.inr ⟨hs,hp'⟩))
 · intro p z hz
   have h2:∀G,Ball (c p 0 G) (r2 p 0 G) (u p):=(hN p 0 _).mp ⟨u,hu,hbu 0,rfl⟩
   exact balls_small_unique _ _ _ _ hz h2 (hP p 0 (Or.inl rfl))
theorem rigidity_gives_data {D N:Type}{d:Nat}(L:(D→Vec (K:=K) d)→D→K)(valid:(D→Vec (K:=K) d)→Prop)
 (u:D→Vec (K:=K) d)(hu:valid u)(hR:Rigidity L valid u)
 (hR0:∀v,valid v→BoundedBy L (L u) 0 v→v=u)
 (c:D→K→N→Vec (K:=K) d)(r2:D→K→N→K)
 (hN:∀p s z,(∃v,valid v∧BoundedBy L (L u) s v∧v p=z)↔∀G,Ball (c p s G) (r2 p s G) z)
 (hsmall:∀p s,(∀G,Ball (c p s G) (r2 p s G) (u p))→
      (∀z,(∀G,Ball (c p s G) (r2 p s G) z)→z=u p)→∀δ:K,0<δ→∃G,r2 p s G<δ):
 (∃v,valid v∧∀p,L v p≤L u p)∧
 ∀p s,(s=0∨(0<s∧s<L u p))→∀δ:K,0<δ→∃G,r2 p s G<δ:=by
 have hbu:∀s,BoundedBy L (L u) s u:=fun _ p=>Or.inl (by grind)
 refine ⟨⟨u,hu,by intro;grind⟩,?_⟩
 intro p s hs
 apply hsmall p s ((hN p s _).mp ⟨u,hu,hbu s,rfl⟩)
 intro z hz
 obtain ⟨v,hv,hb,he⟩:=(hN p s z).mpr hz
 rw[←he]
 obtain h0|hpos:=hs
 · subst s
   rw[hR0 v hv hb]
 · exact hR s hpos.1 v hv hb p hpos.2
#print axioms SmartNetworkCriterion.data_give_rigidity
#print axioms SmartNetworkCriterion.rigidity_gives_data
end Field
end SmartNetworkCriterion
