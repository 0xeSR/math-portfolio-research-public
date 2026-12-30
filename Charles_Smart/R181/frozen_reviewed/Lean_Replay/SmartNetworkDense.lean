import SmartNetworkRigidityZero
namespace SmartNetworkDense
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkSequential SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def DenseSeq {n:Nat}(X:Vec (K:=K) n→Prop)(a:Nat→Vec (K:=K) n):Prop:=
 (∀i,X (a i))∧∀x,X x→∀r:K,0<r→∃i,distSq (a i) x<r*r
theorem finite_metric_net [CompleteOrder K] {n:Nat}(X:Vec (K:=K) n→Prop)
 (A B:K)(hAB:A≤B)(hX:∀x,X x→Cube A B x)(x0:Vec (K:=K) n)(hx0:X x0)(r:K)(hr:0<r):
 ∃l:List (Vec (K:=K) n),(∀x,x∈l→X x)∧∀x,X x→∃y,y∈l∧distSq y x<r*r:=by
 classical
 let Z:Type:={x:Vec (K:=K) n // Cube A B x}
 let δ:=r/3
 have hδ:0<δ:=positive_div _ _ hr (by grind)
 let U:=fun (z:Z) (x:Vec (K:=K) n)=>distSq x z.val<δ*δ
 have hUopen:∀z,VecOpen (U z):=fun z=>strict_ball_open _ _
 have hUcover:∀x,Cube A B x→∃z,U z x:=by
   intro x hx
   exact ⟨⟨x,hx⟩,by unfold U;rw[distSq_same];exact OrderedRing.mul_pos hδ hδ⟩
 obtain ⟨l,hl⟩:=cube_compact n U hUopen A B hAB hUcover
 let choosePoint:=fun z:Z=>if h:∃x,X x∧U z x then Classical.choose h else x0
 have hchoose:∀z,X (choosePoint z):=by
   intro z
   unfold choosePoint
   split
   · rename_i h
     exact (Classical.choose_spec h).1
   · exact hx0
 refine ⟨l.map choosePoint,?_,?_⟩
 · intro x hx
   obtain ⟨z,hz,he⟩:=List.mem_map.mp hx
   rw[←he];exact hchoose z
 · intro x hx
   obtain ⟨z,hz,hU⟩:=hl x (hX x hx)
   have hne:∃x,X x∧U z x:=⟨x,hx,hU⟩
   refine ⟨choosePoint z,List.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
   have h':= (Classical.choose_spec hne).2
   have hc:U z (choosePoint z):=by unfold choosePoint;rw[dif_pos hne];exact h'
   have hh:=dist_triangle_sq (choosePoint z) x z.val
   change distSq (choosePoint z) z.val<δ*δ at hc
   change distSq x z.val<δ*δ at hU
   have hR:4*δ*δ<r*r:=by unfold δ;have:=OrderedRing.mul_pos hr hr;grind
   grind only
def pairCode (i j:Nat):Nat:=(i+j)*(i+j)+i
theorem pairCode_injective (i j k l:Nat)(h:pairCode i j=pairCode k l):i=k∧j=l:=by
 let s:=i+j
 let t:=k+l
 have hi:i≤s:=by unfold s;omega
 have hk:k≤t:=by unfold t;omega
 have he:s*s+i=t*t+k:=h
 by_cases hh:s<t
 · have hs:s+1≤t:=by omega
   have hmul:=Nat.mul_le_mul hs hs
   have hlt:s*s+i<(s+1)*(s+1):=by
     simp only[Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
   omega
 · by_cases hh':t<s
   · have ht:t+1≤s:=by omega
     have hmul:=Nat.mul_le_mul ht ht
     have hlt:t*t+k<(t+1)*(t+1):=by
       simp only[Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
     omega
   · have heq:s=t:=by omega
     rw[heq] at he
     have hi':i=k:=by omega
     unfold s t at heq;omega
noncomputable def pairDecode (n:Nat):Nat×Nat:=by
 classical
 exact if h:∃p:Nat×Nat,pairCode p.1 p.2=n then Classical.choose h else (0,0)
theorem pairDecode_code (i j:Nat):pairDecode (pairCode i j)=(i,j):=by
 classical
 have h:∃p:Nat×Nat,pairCode p.1 p.2=pairCode i j:=⟨(i,j),rfl⟩
 rw[pairDecode,dif_pos h]
 have hh:=Classical.choose_spec h
 have he:=pairCode_injective _ _ _ _ hh
 exact Prod.ext he.1 he.2
theorem countable_dense_subset [CompleteOrder K] {n:Nat}(X:Vec (K:=K) n→Prop)
 (A B:K)(hAB:A≤B)(hX:∀x,X x→Cube A B x)(x0:Vec (K:=K) n)(hx0:X x0):
 ∃a:Nat→Vec (K:=K) n,DenseSeq X a:=by
 classical
 let l:=fun n=>Classical.choose (finite_metric_net X A B hAB hX x0 hx0 (rad n) (rad_pos n))
 have hl:∀n,(∀x,x∈l n→X x)∧∀x,X x→∃y,y∈l n∧distSq y x<rad n*rad n:=
   fun n=>Classical.choose_spec (finite_metric_net X A B hAB hX x0 hx0 (rad n) (rad_pos n))
 let a:=fun k=>let p:=pairDecode k; (l p.1)[p.2]?.getD x0
 refine ⟨a,?_,?_⟩
 · intro k
   unfold a
   by_cases hh:(pairDecode k).2<(l (pairDecode k).1).length
   · have he: (l (pairDecode k).1)[(pairDecode k).2]?=some ((l (pairDecode k).1)[(pairDecode k).2]) := List.getElem?_eq_getElem hh
     simp only[he,Option.getD_some]
     exact (hl _).1 _ (List.getElem_mem hh)
   · have he:(l (pairDecode k).1)[(pairDecode k).2]?=none:=List.getElem?_eq_none (by omega)
     simp only[he,Option.getD_none]
     exact hx0
 · intro x hx r hr
   obtain ⟨n,hn⟩:=rad_tiny r hr
   obtain ⟨y,hy,hdy⟩:=(hl n).2 x hx
   obtain ⟨j,hj⟩:=List.get_of_mem hy
   refine ⟨pairCode n j.val,?_⟩
   unfold a
   rw[pairDecode_code]
   have he:(l n)[j.val]?=some ((l n)[j.val]) := List.getElem?_eq_getElem j.isLt
   simp only[he,Option.getD_some]
   change distSq ((l n).get j) x<r*r
   rw[hj]
   have hrad:=rad_pos (K:=K) n
   have hm:=square_mono (rad n) r (by grind) (by grind)
   grind
#print axioms SmartNetworkDense.countable_dense_subset
def Cauchy {d:Nat}(v:Nat→Vec (K:=K) d):Prop:=∀r:K,0<r→∃N:Nat,∀i j,N≤i→N≤j→VNear (v i) (v j) r
theorem cluster_cauchy_converges {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d)(hc:Cauchy v)(hx:Cluster v x):Converges v x:=by
 intro e he
 have hh:=positive_div e (2:K) he (by grind)
 obtain ⟨N,hN⟩:=hc (e/2) hh
 obtain ⟨m,hm,hxm⟩:=hx (e/2) hh N
 refine ⟨N,?_⟩
 intro n hn
 have hy:=hN m n hm hn
 have hz:=vnear_trans x (v m) (v n) (e/2) (e/2) hxm hy
 have heq:e/2+e/2=e:=by grind
 rw[heq] at hz
 exact hz
noncomputable def approxIndex {n:Nat}(X:Vec (K:=K) n→Prop)(a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)
 (x:Vec (K:=K) n)(hx:X x)(k:Nat):Nat:=Classical.choose (ha.2 x hx (rad k) (rad_pos k))
theorem approxIndex_bound {n:Nat}(X:Vec (K:=K) n→Prop)(a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)
 (x:Vec (K:=K) n)(hx:X x)(k:Nat):distSq (a (approxIndex X a ha x hx k)) x<rad k*rad k:=
 Classical.choose_spec (ha.2 x hx (rad k) (rad_pos k))
theorem input_approx_converges [CompleteOrder K] {n:Nat}(X:Vec (K:=K) n→Prop)(a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)
 (x:Vec (K:=K) n)(hx:X x):Converges (fun k=>a (approxIndex X a ha x hx k)) x:=by
 intro e he
 obtain ⟨N,hN⟩:=rad_tiny e he
 refine ⟨N,?_⟩
 intro k hk i
 have hh:=rad_mono (K:=K) hk
 have hrad:=rad_pos (K:=K) k
 have hsq:=square_mono (rad k) e (by grind) (by grind)
 have hlt:rad (K:=K) k<e:=by grind
 have hprod:=OrderedRing.mul_pos (by grind:0<e-rad k) (by grind:0<e+rad k)
 have hD:=approxIndex_bound X a ha x hx k
 have hc:=coord_sq_le (a (approxIndex X a ha x hx k)) x i
 exact abs_lt_from_square _ _ he (by grind)
theorem approx_labels_cauchy [CompleteOrder K] {n d:Nat}(X:Vec (K:=K) n→Prop)
 (a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)(v:Nat→Vec (K:=K) d)(L:K)(hL:0≤L)
 (hLip:∀i j,distSq (v i) (v j)≤L*L*distSq (a i) (a j))
 (x:Vec (K:=K) n)(hx:X x):
 Cauchy (fun k=>v (approxIndex X a ha x hx k)):=by
 intro e he
 let δ:=e/(3*(L+1))
 have hδ:0<δ:=positive_div _ _ he (by grind)
 obtain ⟨N,hN⟩:=rad_tiny δ hδ
 refine ⟨N,?_⟩
 intro i j hi hj k
 let p:=approxIndex X a ha x hx i
 let q:=approxIndex X a ha x hx j
 have hi':distSq (a p) x<rad (K:=K) i*rad i:=approxIndex_bound X a ha x hx i
 have hj':distSq (a q) x<rad (K:=K) j*rad j:=approxIndex_bound X a ha x hx j
 have hri:=rad_mono (K:=K) hi
 have hrj:=rad_mono (K:=K) hj
 have hsi:=square_mono (rad i) δ (by have:=rad_pos (K:=K) i;grind) (by grind)
 have hsj:=square_mono (rad j) δ (by have:=rad_pos (K:=K) j;grind) (by grind)
 have hh:=dist_triangle_sq (a p) (a q) x
 have hD:distSq (a p) (a q)≤4*δ*δ:=by grind only
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hD (sq_nonneg L)
 have hLip':=hLip p q
 have hc:=coord_sq_le (v q) (v p) k
 rw[distSymm (v q)] at hc
 have hδeq:δ*(3*(L+1))=e:=by unfold δ;grind
 have hLδ:=OrderedRing.mul_nonneg hL (by grind:0≤δ)
 have hpd:0<e-2*L*δ:=by grind
 have hsum:0<e+2*L*δ:=by grind
 have hprod:=OrderedRing.mul_pos hpd hsum
 exact abs_lt_from_square _ _ he (by grind)
theorem approx_labels_limit [CompleteOrder K] {n d:Nat}(X:Vec (K:=K) n→Prop)
 (a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)(v:Nat→Vec (K:=K) d)(L A B:K)(hL:0≤L)(hAB:A≤B)
 (hV:∀i,Cube A B (v i))(hLip:∀i j,distSq (v i) (v j)≤L*L*distSq (a i) (a j))
 (x:Vec (K:=K) n)(hx:X x):
 ∃y,Cube A B y∧Converges (fun k=>v (approxIndex X a ha x hx k)) y:=by
 obtain ⟨y,hy,hc⟩:=cluster_exists (fun k=>v (approxIndex X a ha x hx k)) A B hAB (fun k=>hV _)
 exact ⟨y,hy,cluster_cauchy_converges _ _ (approx_labels_cauchy X a ha v L hL hLip x hx) hc⟩
theorem constant_convergence {d:Nat}(x:Vec (K:=K) d):Converges (fun _=>x) x:=by
 intro e he;exact ⟨0,fun _ _=>vnear_refl x e he⟩
theorem limit_distance_bound {n d:Nat}(a b:Nat→Vec (K:=K) n)(v w:Nat→Vec (K:=K) d)
 (x y:Vec (K:=K) n)(p q:Vec (K:=K) d)(ha:Converges a x)(hb:Converges b y)(hv:Converges v p)(hw:Converges w q)
 (L:K)(_hL:0≤L)(h:∃N:Nat,∀k,N≤k→distSq (v k) (w k)≤L*L*distSq (a k) (b k)):
 distSq p q≤L*L*distSq x y:=by
 by_cases hh:distSq p q≤L*L*distSq x y
 · exact hh
 · let gap:=distSq p q-L*L*distSq x y
   have hg:0<gap:=by unfold gap;grind
   let e:=gap/(L*L+2)
   have he:0<e:=positive_div _ _ hg (by have:=sq_nonneg L;grind)
   obtain ⟨N,hN⟩:=h
   obtain ⟨M,hM⟩:=converges_distance a b x y ha hb e he
   obtain ⟨J,hJ⟩:=converges_distance v w p q hv hw e he
   let k:=N+M+J
   have h1:=hN k (by unfold k;omega)
   have h2:=hM k (by unfold k;omega)
   have h3:=hJ k (by unfold k;omega)
   unfold Near at h2 h3
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left (a:=distSq (a k) (b k)) (b:=distSq x y+e) (by grind) (sq_nonneg L)
   have heq:e*(L*L+2)=gap:=by unfold e;grind
   unfold gap at heq
   grind
noncomputable def denseExtension [CompleteOrder K] {n d:Nat}(X:Vec (K:=K) n→Prop)
 (a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)(v:Nat→Vec (K:=K) d)(L A B:K)(hL:0≤L)(hAB:A≤B)
 (hV:∀i,Cube A B (v i))(hLip:∀i j,distSq (v i) (v j)≤L*L*distSq (a i) (a j))(x:Vec (K:=K) n):Vec (K:=K) d:=by
 classical
 exact if hx:X x then Classical.choose (approx_labels_limit X a ha v L A B hL hAB hV hLip x hx) else fun _=>0
theorem denseExtension_spec [CompleteOrder K] {n d:Nat}(X:Vec (K:=K) n→Prop)
 (a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)(v:Nat→Vec (K:=K) d)(L A B:K)(hL:0≤L)(hAB:A≤B)
 (hV:∀i,Cube A B (v i))(hLip:∀i j,distSq (v i) (v j)≤L*L*distSq (a i) (a j))(x:Vec (K:=K) n)(hx:X x):
 Cube A B (denseExtension X a ha v L A B hL hAB hV hLip x)∧
 Converges (fun k=>v (approxIndex X a ha x hx k)) (denseExtension X a ha v L A B hL hAB hV hLip x):=by
 classical
 rw[denseExtension,dif_pos hx]
 exact Classical.choose_spec (approx_labels_limit X a ha v L A B hL hAB hV hLip x hx)
theorem dense_extension_lipschitz [CompleteOrder K] {n d:Nat}(X:Vec (K:=K) n→Prop)
 (a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)(v:Nat→Vec (K:=K) d)(L A B:K)(hL:0≤L)(hAB:A≤B)
 (hV:∀i,Cube A B (v i))(hLip:∀i j,distSq (v i) (v j)≤L*L*distSq (a i) (a j)):
 ∃f:Vec (K:=K) n→Vec (K:=K) d,GlobalLip X f L∧(∀i,f (a i)=v i)∧(∀x,X x→Cube A B (f x))∧
 (∀x,X x→∀r:K,0<r→∃i,distSq (a i) x<r*r∧distSq (v i) (f x)<r*r):=by
 let f:=denseExtension X a ha v L A B hL hAB hV hLip
 have hspec:∀x (hx:X x),Cube A B (f x)∧Converges (fun k=>v (approxIndex X a ha x hx k)) (f x):=
   fun x hx=>denseExtension_spec X a ha v L A B hL hAB hV hLip x hx
 refine ⟨f,?_,?_,(fun x hx=>(hspec x hx).1),?_⟩
 · intro x y hx hy
   exact limit_distance_bound (fun k=>a (approxIndex X a ha x hx k)) (fun k=>a (approxIndex X a ha y hy k))
      (fun k=>v (approxIndex X a ha x hx k)) (fun k=>v (approxIndex X a ha y hy k))
      x y (f x) (f y) (input_approx_converges X a ha x hx) (input_approx_converges X a ha y hy)
      (hspec x hx).2 (hspec y hy).2 L hL ⟨0,fun k _=>hLip _ _⟩
 · intro i
   have hx:=ha.1 i
   have h:=limit_distance_bound (fun k=>a (approxIndex X a ha (a i) hx k)) (fun _=>a i)
      (fun k=>v (approxIndex X a ha (a i) hx k)) (fun _=>v i)
      (a i) (a i) (f (a i)) (v i) (input_approx_converges X a ha _ hx) (constant_convergence _)
      (hspec _ hx).2 (constant_convergence _) L hL ⟨0,fun k _=>hLip _ _⟩
   rw[distSq_same] at h
   exact distZero _ _ (by grind)
 · intro x hx r hr
   let S:=sumV (fun _:Fin d=>(1:K))
   have hS:0≤S:=sumV_nonneg _ (fun _=>by grind)
   let e:=r/(S+1)
   have he:0<e:=positive_div _ _ hr (by grind)
   obtain ⟨N,hN⟩:=(hspec x hx).2 e he
   obtain ⟨M,hM⟩:=rad_tiny r hr
   let k:=N+M
   let i:=approxIndex X a ha x hx k
   have hi:=approxIndex_bound X a ha x hx k
   have hrad:=rad_mono (K:=K) (show M≤k by unfold k;omega)
   have hrad2:=square_mono (rad k) r (by have:=rad_pos (K:=K) k;grind) (by grind)
   refine ⟨i,by unfold i;grind,?_⟩
   have hnear:=hN k (by unfold k;omega)
   have hq:∀j,(v i j-f x j)*(v i j-f x j)≤e*e:=by
     intro j
     have h:=hnear j
     unfold Near at h
     have hp:=OrderedRing.mul_pos (by grind:0<e-(v i j-f x j)) (by grind:0<e+(v i j-f x j))
     grind
   have hdist:=sumV_mono (fun j=>(v i j-f x j)*(v i j-f x j)) (fun j:Fin d=>e*e*(1:K)) (fun j=>by have:=hq j;grind)
   rw[sumV_mul_left] at hdist
   change distSq (v i) (f x)≤e*e*S at hdist
   have heq:e*(S+1)=r:=by unfold e;grind
   have hE:=sq_nonneg S
   have hp:=OrderedRing.mul_pos (OrderedRing.mul_pos he he) (by grind:0<(S+1)*(S+1)-S)
   have he':r*r=e*e*((S+1)*(S+1)):=by rw[←heq];grind
   grind
#print axioms SmartNetworkDense.dense_extension_lipschitz
theorem dense_extension_local [CompleteOrder K] {n d:Nat}(X U:Vec (K:=K) n→Prop)(hUX:∀x,U x→X x)
 (a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)(v:Nat→Vec (K:=K) d)(L A B:K)(hL:0≤L)(hAB:A≤B)
 (hV:∀i,Cube A B (v i))(hLip:∀i j,distSq (v i) (v j)≤L*L*distSq (a i) (a j))
 (x:Vec (K:=K) n)(r c:K)(hr:0<r)(hc:0≤c)
 (hLocal:∀i j,distSq (a i) x<r*r→distSq (a j) x<r*r→distSq (v i) (v j)≤c*c*distSq (a i) (a j)):
 LocalLip U (denseExtension X a ha v L A B hL hAB hV hLip) x c:=by
 let f:=denseExtension X a ha v L A B hL hAB hV hLip
 let t:=r/2
 have ht:0<t:=positive_div _ _ hr (by grind)
 refine ⟨t,ht,?_⟩
 intro y z hy hz hry hrz
 let p:=fun k=>approxIndex X a ha y (hUX y hy) k
 let q:=fun k=>approxIndex X a ha z (hUX z hz) k
 obtain ⟨N,hN⟩:=rad_tiny t ht
 have hb:∀k,N≤k→distSq (v (p k)) (v (q k))≤c*c*distSq (a (p k)) (a (q k)):=by
   intro k hk
   have hrad:=rad_mono (K:=K) hk
   have hsq:=square_mono (rad k) t (by have:=rad_pos (K:=K) k;grind) (by grind)
   have hp:distSq (a (p k)) y<rad (K:=K) k*rad k:=approxIndex_bound X a ha y (hUX y hy) k
   have hq:distSq (a (q k)) z<rad (K:=K) k*rad k:=approxIndex_bound X a ha z (hUX z hz) k
   have h1:=dist_triangle_sq (a (p k)) x y
   rw[distSymm x y] at h1
   have h2:=dist_triangle_sq (a (q k)) x z
   rw[distSymm x z] at h2
   apply hLocal (p k) (q k)
   · unfold t at *;grind
   · unfold t at *;grind
 exact limit_distance_bound (fun k=>a (p k)) (fun k=>a (q k)) (fun k=>v (p k)) (fun k=>v (q k)) y z (f y) (f z)
   (input_approx_converges X a ha y (hUX y hy)) (input_approx_converges X a ha z (hUX z hz))
   (denseExtension_spec X a ha v L A B hL hAB hV hLip y (hUX y hy)).2
   (denseExtension_spec X a ha v L A B hL hAB hV hLip z (hUX z hz)).2 c hc ⟨N,hb⟩
theorem dense_boundary_match {n d:Nat}(X bdry:Vec (K:=K) n→Prop)(hBX:∀x,bdry x→X x)
 (a:Nat→Vec (K:=K) n)(ha:∀i,X (a i))(v f:Vec (K:=K) n→Vec (K:=K) d)(L C:K)(_hL:0≤L)(_hC:0≤C)
 (hv:GlobalLip X v L)(hf:GlobalLip bdry f C)
 (hDense:∀x,bdry x→∀r:K,0<r→∃i,bdry (a i)∧distSq (a i) x<r*r)
 (hFix:∀i,bdry (a i)→v (a i)=f (a i)):
 ∀x,bdry x→v x=f x:=by
 intro x hx
 have hz:distSq (v x) (f x)=0:=by
   apply arbitrary_small_bound_zero _ (2*L*L+2*C*C) (distSq_nonneg _ _) (by have:=sq_nonneg L;have:=sq_nonneg C;grind)
   intro r hr
   obtain ⟨i,hi,hnear⟩:=hDense x hx r hr
   have h1:=hv x (a i) (hBX x hx) (ha i)
   rw[distSymm x (a i)] at h1
   have h2:=hf x (a i) hx hi
   rw[distSymm x (a i)] at h2
   have h3:=dist_triangle_sq (v x) (f x) (v (a i))
   rw[hFix i hi] at h3
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left (a:=distSq (a i) x) (b:=r*r) (by grind) (sq_nonneg L)
   have h5:=OrderedRing.mul_le_mul_of_nonneg_left (a:=distSq (a i) x) (b:=r*r) (by grind) (sq_nonneg C)
   grind
 exact distZero _ _ (by grind)
def prefixBound (src dst:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>prefixBound src dst n+src n+dst n+1
theorem prefixBound_gt (src dst:Nat→Nat)(N e:Nat)(he:e<N):src e<prefixBound src dst N∧dst e<prefixBound src dst N:=by
 induction N with
 | zero=>omega
 | succ N ih=>
   by_cases h:e=N
   · subst e
     simp only[prefixBound]
     omega
   · have hh:=ih (by omega)
     simp only[prefixBound]
     omega
theorem countable_pair_feasible [CompleteOrder K] {d:Nat}(A B:K)(hAB:A≤B)
 (fixed:Nat→Prop)(f:Nat→Vec (K:=K) d)(b:Nat→Nat→K)
 (hfinite:∀N:Nat,∃v:Nat→Vec (K:=K) d,(∀i,Cube A B (v i))∧(∀i,fixed i→v i=f i)∧
  ∀i j:Nat,i<N→j<N→distSq (v i) (v j)≤b i j):
 ∃v:Nat→Vec (K:=K) d,(∀i,Cube A B (v i))∧(∀i,fixed i→v i=f i)∧∀i j,distSq (v i) (v j)≤b i j:=by
 let src:=fun e=>(pairDecode e).1
 let dst:=fun e=>(pairDecode e).2
 let bound:=fun e=>b (src e) (dst e)
 have hF:∀N:Nat,∃v:Nat→Vec (K:=K) d,(∀i,Cube A B (v i))∧(∀i,fixed i→v i=f i)∧
    ∀e:Nat,e<N→distSq (v (src e)) (v (dst e))≤bound e:=by
   intro N
   obtain ⟨v,hv,hfix,hlim⟩:=hfinite (prefixBound src dst N)
   refine ⟨v,hv,hfix,?_⟩
   intro e he
   have hh:=prefixBound_gt src dst N e he
   exact hlim _ _ hh.1 hh.2
 obtain ⟨v,hv,hfix,hlim⟩:=countable_finite_edge_compactness A B hAB fixed f src dst bound hF
 refine ⟨v,hv,hfix,?_⟩
 intro i j
 have hh:=hlim (pairCode i j)
 unfold bound src dst at hh
 rw[pairDecode_code] at hh
 exact hh
theorem dense_continuum_feasibility [CompleteOrder K] {n d:Nat}
 (X U bdry:Vec (K:=K) n→Prop)(hUX:∀x,U x→X x)(hBX:∀x,bdry x→X x)
 (a:Nat→Vec (K:=K) n)(ha:DenseSeq X a)(hBdense:∀x,bdry x→∀r:K,0<r→∃i,bdry (a i)∧distSq (a i) x<r*r)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(C:K)(hC:0≤C)(hphi:GlobalLip bdry phi C)
 (p:Nat)(z:Vec (K:=K) d)(rho:Vec (K:=K) n→K)(hrho:∀x,U x→0≤rho x)
 (L A B:K)(hL:0≤L)(hAB:A≤B)(b:Nat→Nat→K)
 (hGlobal:∀i j,b i j≤L*L*distSq (a i) (a j))
 (hLocal:∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀i j,distSq (a i) x<r*r→distSq (a j) x<r*r→b i j≤c*c*distSq (a i) (a j))
 (hfinite:∀N:Nat,∃v:Nat→Vec (K:=K) d,(∀i,Cube A B (v i))∧(∀i,bdry (a i)→v i=phi (a i))∧v p=z∧
  ∀i j:Nat,i<N→j<N→distSq (v i) (v j)≤b i j):
 ∃f:Vec (K:=K) n→Vec (K:=K) d,∃Lf:Vec (K:=K) n→K,
 GlobalLip X f L∧(∀x,bdry x→f x=phi x)∧f (a p)=z∧∀x,U x→ExactLip U f x (Lf x)∧Lf x≤rho x:=by
 classical
 let fixed:=fun i=>bdry (a i)∨i=p
 let fdata:=fun i=>if i=p then z else phi (a i)
 have hfixed:∀v:Nat→Vec (K:=K) d,(∀i,bdry (a i)→v i=phi (a i))∧v p=z→∀i,fixed i→v i=fdata i:=by
   rintro v ⟨hv,hvp⟩ i hi
   by_cases he:i=p
   · subst i;unfold fdata;rw[if_pos rfl];exact hvp
   · unfold fdata;rw[if_neg he];exact hv i (hi.resolve_right he)
 have hpdata:bdry (a p)→z=phi (a p):=by
   intro hp
   obtain ⟨v,_,hv,hvp,_⟩:=hfinite 0
   rw[←hvp];exact hv p hp
 have hF:∀N:Nat,∃v:Nat→Vec (K:=K) d,(∀i,Cube A B (v i))∧(∀i,fixed i→v i=fdata i)∧
   ∀i j:Nat,i<N→j<N→distSq (v i) (v j)≤b i j:=by
   intro N
   obtain ⟨v,hv,hb,hp,hlim⟩:=hfinite N
   exact ⟨v,hv,hfixed v ⟨hb,hp⟩,hlim⟩
 obtain ⟨v,hv,hfix,hlim⟩:=countable_pair_feasible A B hAB fixed fdata b hF
 have hLip:∀i j,distSq (v i) (v j)≤L*L*distSq (a i) (a j):=by
   intro i j;have:=hlim i j;have:=hGlobal i j;grind
 let f:=denseExtension X a ha v L A B hL hAB hv hLip
 have hspec:∀x (hx:X x),Cube A B (f x)∧Converges (fun k=>v (approxIndex X a ha x hx k)) (f x):=
   fun x hx=>denseExtension_spec X a ha v L A B hL hAB hv hLip x hx
 have hfG:GlobalLip X f L:=by
   intro x y hx hy
   exact limit_distance_bound (fun k=>a (approxIndex X a ha x hx k)) (fun k=>a (approxIndex X a ha y hy k))
     (fun k=>v (approxIndex X a ha x hx k)) (fun k=>v (approxIndex X a ha y hy k))
     x y (f x) (f y) (input_approx_converges X a ha x hx) (input_approx_converges X a ha y hy)
     (hspec x hx).2 (hspec y hy).2 L hL ⟨0,fun k _=>hLip _ _⟩
 have hmatch:∀i,f (a i)=v i:=by
   intro i
   have hx:=ha.1 i
   have hh:=limit_distance_bound (fun k=>a (approxIndex X a ha (a i) hx k)) (fun _=>a i)
     (fun k=>v (approxIndex X a ha (a i) hx k)) (fun _=>v i)
     (a i) (a i) (f (a i)) (v i) (input_approx_converges X a ha _ hx) (constant_convergence _)
     (hspec _ hx).2 (constant_convergence _) L hL ⟨0,fun k _=>hLip _ _⟩
   rw[distSq_same] at hh
   exact distZero _ _ (by grind)
 have hBoundary:∀i,bdry (a i)→f (a i)=phi (a i):=by
   intro i hi
   rw[hmatch,hfix i (Or.inl hi)]
   unfold fdata
   by_cases he:i=p
   · subst i;rw[if_pos rfl];exact hpdata hi
   · rw[if_neg he]
 have hfp:f (a p)=z:=by
   rw[hmatch,hfix p (Or.inr rfl)]
   unfold fdata;rw[if_pos rfl]
 have hfGU:GlobalLip U f L:=fun x y hx hy=>hfG x y (hUX x hx) (hUX y hy)
 let Lf:=fun x=>Classical.choose (exact_lip_exists U f L hL hfGU x)
 have hLf:∀x,ExactLip U f x (Lf x):=fun x=>Classical.choose_spec (exact_lip_exists U f L hL hfGU x)
 refine ⟨f,Lf,hfG,dense_boundary_match X bdry hBX a ha.1 f phi L C hL hC hfG hphi hBdense hBoundary,hfp,?_⟩
 intro x hx
 refine ⟨hLf x,?_⟩
 apply exact_upper U f x (Lf x) (rho x) (hLf x) (hrho x hx)
 intro c hc
 obtain ⟨r,hr,hlocal⟩:=hLocal x hx c hc
 exact dense_extension_local X U hUX a ha v L A B hL hAB hv hLip x r c hr (by have:=hrho x hx;grind)
   (fun i j hi hj=>by have:=hlim i j;have:=hlocal i j hi hj;grind)
#print axioms SmartNetworkDense.dense_continuum_feasibility
theorem dense_domain_boundary_seq [CompleteOrder K] {n:Nat}
 (X U bdry:Vec (K:=K) n→Prop)(hUX:∀x,U x→X x)(hBX:∀x,bdry x→X x)
 (hcover:∀x,X x→U x∨bdry x)
 (A B:K)(hAB:A≤B)(hX:∀x,X x→Cube A B x)
 (p b0:Vec (K:=K) n)(hp:U p)(hb0:bdry b0):
 ∃a:Nat→Vec (K:=K) n,∃k:Nat,DenseSeq X a∧a k=p∧
 (∀x,bdry x→∀r:K,0<r→∃i,bdry (a i)∧distSq (a i) x<r*r):=by
 obtain ⟨u,hu⟩:=countable_dense_subset U A B hAB (fun x hx=>hX x (hUX x hx)) p hp
 obtain ⟨v,hv⟩:=countable_dense_subset bdry A B hAB (fun x hx=>hX x (hBX x hx)) b0 hb0
 let a:=fun k=>if (pairDecode k).1=0 then u (pairDecode k).2 else if (pairDecode k).1=1 then v (pairDecode k).2 else p
 have ha0:∀j,a (pairCode 0 j)=u j:=by intro j;unfold a;rw[pairDecode_code];simp
 have ha1:∀j,a (pairCode 1 j)=v j:=by intro j;unfold a;rw[pairDecode_code];simp
 have ha2:a (pairCode 2 0)=p:=by unfold a;rw[pairDecode_code];simp
 refine ⟨a,pairCode 2 0,⟨?_,?_⟩,ha2,?_⟩
 · intro k
   unfold a
   split
   · exact hUX _ (hu.1 _)
   · split
     · exact hBX _ (hv.1 _)
     · exact hUX p hp
 · intro x hx r hr
   obtain hu'|hv':=hcover x hx
   · obtain ⟨j,hj⟩:=hu.2 x hu' r hr
     exact ⟨pairCode 0 j,by rw[ha0];exact hj⟩
   · obtain ⟨j,hj⟩:=hv.2 x hv' r hr
     exact ⟨pairCode 1 j,by rw[ha1];exact hj⟩
 · intro x hx r hr
   obtain ⟨j,hj⟩:=hv.2 x hx r hr
   exact ⟨pairCode 1 j,by rw[ha1];exact hv.1 j,by rw[ha1];exact hj⟩
#print axioms SmartNetworkDense.dense_domain_boundary_seq
end Field
end SmartNetworkDense
