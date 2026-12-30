import SmartNetworkFeasible
namespace SmartNetworkSequential
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def rad : Nat→K
 | 0=>1
 | n+1=>rad n/2
theorem rad_pos (n:Nat):0<rad (K:=K) n:=by
 induction n with
 | zero=>simp[rad];grind
 | succ n ih=>exact positive_div _ _ ih (by grind)
theorem rad_decrease (n:Nat):rad (K:=K) (n+1)≤rad n:=by
 have h:=rad_pos (K:=K) n
 change rad n/2≤rad n
 grind
theorem rad_mono {n m:Nat}(h:n≤m):rad (K:=K) m≤rad n:=by
 induction m with
 | zero=>
   have he:n=0:=by omega
   subst n
   grind
 | succ m ih=>
   by_cases he:n=m+1
   · subst n;grind
   · have hh:=ih (by omega)
     have hstep:=rad_decrease (K:=K) m;grind
theorem rad_tiny [CompleteOrder K](e:K)(he:0<e):∃n,rad (K:=K) n<e:=by
 let P:K→Prop:=fun t=>∃n:Nat,t= -rad (K:=K) n
 have hne:P (-1):=⟨0,rfl⟩
 have hb:∀t,P t→t≤0:=by rintro t ⟨n,he⟩;have:=rad_pos (K:=K) n;grind
 obtain ⟨s,hs,hmin⟩:=CompleteOrder.supremum P ⟨-1,hne⟩ ⟨0,hb⟩
 have hsn:s≤0:=hmin 0 hb
 have hzero:s=0:=by
   by_cases h:s=0
   · exact h
   · have hneg:s<0:=by grind
     let r:= -s
     have hr:0<r:=by unfold r;grind
     have hn:∃n,rad (K:=K) n<2*r:=by
       by_cases h:∃n,rad (K:=K) n<2*r
       · exact h
       · have hh:∀t,P t→t≤ -2*r:=by
           rintro t ⟨n,ht⟩
           by_cases hh:2*r≤rad (K:=K) n
           · grind
           · exact False.elim (h ⟨n,by grind⟩)
         have hh':=hmin (-2*r) hh
         unfold r at hh'
         grind
     obtain ⟨n,hn⟩:=hn
     have hh:=hs (-rad (K:=K) (n+1)) ⟨n+1,rfl⟩
     change -(rad n/2)≤s at hh
     unfold r at hn
     grind
 by_cases h:∃n,rad (K:=K) n<e
 · exact h
 · have hh:∀t,P t→t≤ -e:=by
     rintro t ⟨n,ht⟩
     by_cases hh:e≤rad (K:=K) n
     · grind
     · exact False.elim (h ⟨n,by grind⟩)
   have hh':=hmin (-e) hh
   grind
def Converges {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d):Prop:=
 ∀e:K,0<e→∃N:Nat,∀n,N≤n→VNear x (v n) e
def Cluster {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d):Prop:=
 ∀e:K,0<e→∀N:Nat,∃n,N≤n∧VNear x (v n) e
theorem cluster_exists [CompleteOrder K] {d:Nat}(v:Nat→Vec (K:=K) d)(a b:K)(hab:a≤b)
 (hv:∀n,Cube a b (v n)):∃x,Cube a b x∧Cluster v x:=by
 classical
 by_cases h:∃x,Cube a b x∧Cluster v x
 · exact h
 · exfalso
   let X:Type:={x:Vec (K:=K) d // Cube a b x}
   have hloc:∀x:X,∃r:K,∃N:Nat,0<r∧∀n,N≤n→¬VNear x.val (v n) r:=by
     intro x
     have hh:¬Cluster v x.val:=fun h'=>h ⟨x.val,x.property,h'⟩
     unfold Cluster at hh
     by_cases hExists:∃e:K,0<e∧∃N:Nat,∀n,N≤n→¬VNear x.val (v n) e
     · obtain ⟨e,hp,N,hN⟩:=hExists;exact ⟨e,N,hp,hN⟩
     · exfalso;apply hh
       intro e he N
       by_cases h':∃n,N≤n∧VNear x.val (v n) e
       · exact h'
       · exfalso;apply hExists
         refine ⟨e,he,N,?_⟩
         intro n hn hnear
         exact h' ⟨n,hn,hnear⟩
   let r:=fun x=>Classical.choose (hloc x)
   let N:=fun x=>Classical.choose (Classical.choose_spec (hloc x))
   have hspec:∀x:X,0<r x∧∀n,N x≤n→¬VNear x.val (v n) (r x):=
     fun x=>Classical.choose_spec (Classical.choose_spec (hloc x))
   let U:=fun (x:X) (z:Vec (K:=K) d)=>VNear x.val z (r x)
   have hUopen:∀x,VecOpen (U x):=fun x=>near_open x.val (r x) (hspec x).1
   have hUcover:∀z,Cube a b z→∃x,U x z:=by
     intro z hz
     exact ⟨⟨z,hz⟩,vnear_refl z _ (hspec ⟨z,hz⟩).1⟩
   obtain ⟨l,hl⟩:=cube_compact d U hUopen a b hab hUcover
   let L:=l.map N
   have mem_sum:∀(l:List Nat)(n:Nat),n∈l→n≤l.sum:=by
     intro l
     induction l with
     | nil=>intro n hn; simp at hn
     | cons a l ih=>
       intro n hn
       obtain he|hm:=List.mem_cons.mp hn
       · subst n;simp
       · have:=ih n hm;simp;omega
   have hN:∀x,x∈l→N x≤L.sum:=fun x hx=>mem_sum L (N x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
   obtain ⟨x,hx,hU⟩:=hl (v L.sum) (hv _)
   exact (hspec x).2 _ (hN x hx) hU
def Increasing (g:Nat→Nat):Prop:=∀n,g n<g (n+1)
theorem increasing_ge (g:Nat→Nat)(hg:Increasing g):∀n,n≤g n:=by
 intro n
 induction n with
 | zero=>omega
 | succ n ih=>have:=hg n;omega
theorem increasing_mono (g:Nat→Nat)(hg:Increasing g)(n m:Nat)(h:n≤m):g n≤g m:=by
 induction m with
 | zero=>
   have he:n=0:=by omega
   subst n
   omega
 | succ m ih=>
   by_cases he:n=m+1
   · subst n;omega
   · have hh:=ih (by omega);have:=hg m;omega
theorem increasing_strict (g:Nat→Nat)(hg:Increasing g)(n m:Nat)(h:n<m):g n<g m:=by
 have hle:=increasing_mono g hg (n+1) m (by omega)
 have:=hg n
 omega
noncomputable def nearIndex {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d)(hx:Cluster v x)(k N:Nat):Nat:=
 Classical.choose (hx (rad k) (rad_pos k) N)
theorem nearIndex_spec {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d)(hx:Cluster v x)(k N:Nat):
 N≤nearIndex v x hx k N∧VNear x (v (nearIndex v x hx k N)) (rad k):=
 Classical.choose_spec (hx (rad k) (rad_pos k) N)
noncomputable def extracted {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d)(hx:Cluster v x):Nat→Nat
 | 0=>nearIndex v x hx 0 0
 | n+1=>nearIndex v x hx (n+1) (extracted v x hx n+1)
theorem extracted_inc {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d)(hx:Cluster v x):Increasing (extracted v x hx):=by
 intro n
 have h:=(nearIndex_spec v x hx (n+1) (extracted v x hx n+1)).1
 change extracted v x hx n<nearIndex v x hx (n+1) (extracted v x hx n+1)
 omega
theorem extracted_near {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d)(hx:Cluster v x)(n:Nat):
 VNear x (v (extracted v x hx n)) (rad n):=by
 cases n with
 | zero=>exact (nearIndex_spec v x hx 0 0).2
 | succ n=>exact (nearIndex_spec v x hx (n+1) (extracted v x hx n+1)).2
theorem extracted_converges [CompleteOrder K] {d:Nat}(v:Nat→Vec (K:=K) d)(x:Vec (K:=K) d)(hx:Cluster v x):
 Converges (fun n=>v (extracted v x hx n)) x:=by
 intro e he
 obtain ⟨N,hN⟩:=rad_tiny e he
 refine ⟨N,?_⟩
 intro n hn
 have hh:=rad_mono (K:=K) hn
 exact vnear_mono _ _ (rad n) e (extracted_near v x hx n) (by grind)
structure Extraction {d:Nat}(v:Nat→Vec (K:=K) d)(a b:K) where
 sub:Nat→Nat
 limit:Vec (K:=K) d
 inc:Increasing sub
 bounded:Cube a b limit
 converges:Converges (fun n=>v (sub n)) limit
noncomputable def chooseExtract [CompleteOrder K] {d:Nat}(v:Nat→Vec (K:=K) d)(a b:K)(hab:a≤b)(hv:∀n,Cube a b (v n)):Extraction v a b:=
 let x:=Classical.choose (cluster_exists v a b hab hv)
 let h:=Classical.choose_spec (cluster_exists v a b hab hv)
 ⟨extracted v x h.2,x,extracted_inc v x h.2,h.1,extracted_converges v x h.2⟩
noncomputable def stages [CompleteOrder K] {d:Nat}(v:Nat→Nat→Vec (K:=K) d)(a b:K)(hab:a≤b)(hv:∀i j,Cube a b (v i j)):Nat→Nat→Nat
 | 0=>id
 | k+1=>
   let prior:=stages v a b hab hv k
   let E:=chooseExtract (fun j=>v (prior j) k) a b hab (fun j=>hv (prior j) k)
   fun j=>prior (E.sub j)
noncomputable def stageExtract [CompleteOrder K] {d:Nat}(v:Nat→Nat→Vec (K:=K) d)(a b:K)(hab:a≤b)(hv:∀i j,Cube a b (v i j))(k:Nat):
 Extraction (fun j=>v (stages v a b hab hv k j) k) a b:=
 chooseExtract _ a b hab (fun j=>hv (stages v a b hab hv k j) k)
theorem stage_succ [CompleteOrder K] {d:Nat}(v:Nat→Nat→Vec (K:=K) d)(a b:K)(hab:a≤b)(hv:∀i j,Cube a b (v i j))(k j:Nat):
 stages v a b hab hv (k+1) j=stages v a b hab hv k ((stageExtract v a b hab hv k).sub j):=rfl
theorem stage_inc [CompleteOrder K] {d:Nat}(v:Nat→Nat→Vec (K:=K) d)(a b:K)(hab:a≤b)(hv:∀i j,Cube a b (v i j))(k:Nat):
 Increasing (stages v a b hab hv k):=by
 induction k with
 | zero=>intro n;change n<n+1;omega
 | succ k ih=>
   intro n
   rw[stage_succ,stage_succ]
   exact increasing_strict _ ih _ _ ((stageExtract v a b hab hv k).inc n)
theorem stage_factor [CompleteOrder K] {d:Nat}(v:Nat→Nat→Vec (K:=K) d)(a b:K)(hab:a≤b)(hv:∀i j,Cube a b (v i j))
 (k n:Nat)(hkn:k≤n)(j:Nat):∃l,j≤l∧stages v a b hab hv n j=stages v a b hab hv k l:=by
 induction n generalizing j with
 | zero=>
   have he:k=0:=by omega
   subst k;exact ⟨j,by omega,rfl⟩
 | succ n ih=>
   by_cases he:k=n+1
   · subst k;exact ⟨j,by omega,rfl⟩
   · rw[stage_succ]
     let z:=(stageExtract v a b hab hv n).sub j
     have hz:j≤z:=increasing_ge _ (stageExtract v a b hab hv n).inc j
     obtain ⟨l,hl,heq⟩:=ih (by omega) z
     exact ⟨l,by omega,heq⟩
theorem diagonal_compact [CompleteOrder K] {d:Nat}(v:Nat→Nat→Vec (K:=K) d)(a b:K)(hab:a≤b)(hv:∀i j,Cube a b (v i j)):
 ∃g:Nat→Nat,∃x:Nat→Vec (K:=K) d,(∀n,n≤g n)∧
   (∀k,Cube a b (x k))∧∀k,Converges (fun n=>v (g n) k) (x k):=by
 let g:=fun n=>stages v a b hab hv (n+1) n
 let x:=fun k=>(stageExtract v a b hab hv k).limit
 refine ⟨g,x,?_,?_,?_⟩
 · intro n;exact increasing_ge _ (stage_inc v a b hab hv (n+1)) n
 · intro k;exact (stageExtract v a b hab hv k).bounded
 · intro k e he
   obtain ⟨N,hN⟩:=(stageExtract v a b hab hv k).converges e he
   refine ⟨N+k,?_⟩
   intro n hn
   obtain ⟨l,hl,heq⟩:=stage_factor v a b hab hv (k+1) (n+1) (by omega) n
   have hh:=hN l (by omega)
   change VNear (x k) (v (stages v a b hab hv k ((stageExtract v a b hab hv k).sub l)) k) e at hh
   rw[←stage_succ,←heq] at hh
   exact hh
#print axioms SmartNetworkSequential.diagonal_compact
theorem converges_difference {d:Nat}(v w:Nat→Vec (K:=K) d)(x y:Vec (K:=K) d)
 (hv:Converges v x)(hw:Converges w y):
 Converges (fun n i=>v n i-w n i) (fun i=>x i-y i):=by
 intro e he
 have hhalf:=positive_div e (2:K) he (by grind)
 obtain ⟨M,hM⟩:=hv (e/2) hhalf
 obtain ⟨N,hN⟩:=hw (e/2) hhalf
 refine ⟨M+N,?_⟩
 intro n hn i
 have h1:=hM n (by omega) i
 have h2:=hN n (by omega) i
 unfold Near at *
 grind
theorem converges_distance {d:Nat}(v w:Nat→Vec (K:=K) d)(x y:Vec (K:=K) d)
 (hv:Converges v x)(hw:Converges w y):
 ∀e:K,0<e→∃N:Nat,∀n,N≤n→Near (distSq x y) (distSq (v n) (w n)) e:=by
 intro e he
 let c:Vec (K:=K) d:=fun i=>x i-y i
 let zero:Vec (K:=K) d:=fun _=>0
 obtain ⟨r,hr,h⟩:=distance_continuous c zero e he
 obtain ⟨N,hN⟩:=converges_difference v w x y hv hw r hr
 refine ⟨N,?_⟩
 intro n hn
 have hh:=h (fun i=>v n i-w n i) (hN n hn)
 have he1:distSq c zero=distSq x y:=by
   unfold c zero distSq;congr 1;funext i;grind
 have he2:distSq (fun i=>v n i-w n i) zero=distSq (v n) (w n):=by
   unfold zero distSq;congr 1;funext i;grind
 rw[he1,he2] at hh
 exact hh
theorem constant_limit {d:Nat}(v:Nat→Vec (K:=K) d)(x y:Vec (K:=K) d)(h:Converges v x)(hy:∀n,v n=y):x=y:=by
 funext i
 by_cases h1:x i=y i
 · exact h1
 · by_cases h2:x i<y i
   · have e:0<y i-x i:=by grind
     obtain ⟨N,hN⟩:=h (y i-x i) e
     have hh:=hN N (by omega) i
     rw[hy N] at hh;unfold Near at hh;grind
   · have e:0<x i-y i:=by grind
     obtain ⟨N,hN⟩:=h (x i-y i) e
     have hh:=hN N (by omega) i
     rw[hy N] at hh;unfold Near at hh;grind
theorem countable_finite_edge_compactness [CompleteOrder K] {d:Nat}
 (a b:K)(hab:a≤b)(fixed:Nat→Prop)(f:Nat→Vec (K:=K) d)
 (src dst:Nat→Nat)(bound:Nat→K)
 (hfinite:∀N:Nat,∃v:Nat→Vec (K:=K) d,(∀i,Cube a b (v i))∧
  (∀i,fixed i→v i=f i)∧∀e:Nat,e<N→distSq (v (src e)) (v (dst e))≤bound e):
 ∃v:Nat→Vec (K:=K) d,(∀i,Cube a b (v i))∧(∀i,fixed i→v i=f i)∧∀e,distSq (v (src e)) (v (dst e))≤bound e:=by
 let v:=fun N=>Classical.choose (hfinite N)
 have hv:∀N,(∀i,Cube a b (v N i))∧(∀i,fixed i→v N i=f i)∧∀e:Nat,e<N→distSq (v N (src e)) (v N (dst e))≤bound e:=
   fun N=>Classical.choose_spec (hfinite N)
 obtain ⟨g,x,hg,hxb,hconv⟩:=diagonal_compact v a b hab (fun i j=>(hv i).1 j)
 refine ⟨x,hxb,?_,?_⟩
 · intro i hi
   exact constant_limit (fun n=>v (g n) i) (x i) (f i) (hconv i) (fun n=>(hv (g n)).2.1 i hi)
 · intro e
   by_cases hh:distSq (x (src e)) (x (dst e))≤bound e
   · exact hh
   · let gap:=distSq (x (src e)) (x (dst e))-bound e
     have hg':0<gap:=by unfold gap;grind
     obtain ⟨N,hN⟩:=converges_distance (fun n=>v (g n) (src e)) (fun n=>v (g n) (dst e)) (x (src e)) (x (dst e))
       (hconv (src e)) (hconv (dst e)) gap hg'
     let n:=N+e+1
     have hnear:=hN n (by unfold n;omega)
     have hge:=hg n
     have hlt:e<g n:=by
       have hn:e<n:=by unfold n;omega
       omega
     have hbnd:=(hv (g n)).2.2 e hlt
     unfold Near at hnear
     unfold gap at hnear
     grind
#print axioms SmartNetworkSequential.countable_finite_edge_compactness
end Field
end SmartNetworkSequential
