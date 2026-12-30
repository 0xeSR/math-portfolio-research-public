import SmartNetworkGlue
namespace SmartNetworkUnion
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkGlue
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure Edge (V:Nat) where
 src:Fin V
 dst:Fin V
 weight:K
def lsum : List K→K
 | []=>0
 | a::t=>a+lsum t
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lsum_append (l r:List K):lsum (l++r)=lsum l+lsum r:=by
 induction l with
 | nil=>simp[lsum];grind
 | cons a t ih=>simp only[List.cons_append,lsum,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lsum_ofFn {n:Nat}(f:Fin n→K):lsum (List.ofFn f)=sumV f:=by
 induction n with
 | zero=>simp[List.ofFn_zero,lsum,sumV]
 | succ n ih=>
   rw[List.ofFn_succ]
   simp only[lsum,sumV,ih]
   rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lsum_flatten (L:List (List K)):lsum L.flatten=lsum (L.map lsum):=by
 induction L with
 | nil=>rfl
 | cons a t ih=>simp[List.flatten,lsum,lsum_append,ih]
def edgeCost {V d:Nat}(v:Fin V→Vec (K:=K) d)(e:Edge (K:=K) V):K:=e.weight*distSq (v e.src) (v e.dst)
def graphFromList {V:Nat}(E:List (Edge (K:=K) V))(bdry:Fin V→Prop):Network (K:=K) V E.length where
 src i:=(E.get i).src
 dst i:=(E.get i).dst
 weight i:=(E.get i).weight
 bdry:=bdry
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem list_energy {V d:Nat}(E:List (Edge (K:=K) V))(bdry:Fin V→Prop)(v:Fin V→Vec (K:=K) d):
 vectorEnergy (graphFromList E bdry) v=lsum (E.map (edgeCost v)):=by
 have he:E.map (edgeCost v)=List.ofFn (fun i:Fin E.length=>edgeCost v (E.get i)):=by
   calc
     _=(List.ofFn (fun i:Fin E.length=>E.get i)).map (edgeCost v):=congrArg (List.map (edgeCost v)) (List.ofFn_getElem (xs:=E)).symm
     _=_:=List.map_ofFn
 rw[he,lsum_ofFn]
 rfl
def componentEdges {V d:Nat}(A:Embedded (K:=K) V d)(a:K):List (Edge (K:=K) V):=
 List.ofFn (fun e:Fin A.m=>⟨A.emb (A.G.src e),A.emb (A.G.dst e),a*A.R*A.G.weight e⟩)
noncomputable def usedEdges {V d:Nat}(A:Embedded (K:=K) V d)(a:K):List (Edge (K:=K) V):=by
 classical
 exact if 0<a then componentEdges A a else []
noncomputable def unionEdges {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K):List (Edge (K:=K) V):=
 (List.ofFn (fun j=>usedEdges (A j) (a j))).flatten
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem component_energy {V d:Nat}(A:Embedded (K:=K) V d)(a:K)(v:Fin V→Vec (K:=K) d):
 lsum ((componentEdges A a).map (edgeCost v))=a*A.R*vectorEnergy A.G (restrictMap A v):=by
 unfold componentEdges
 rw[List.map_ofFn,lsum_ofFn]
 unfold edgeCost Function.comp vectorEnergy restrictMap
 rw[←sumV_mul_left]
 congr 1;funext i;grind
theorem used_energy {V d:Nat}(A:Embedded (K:=K) V d)(a:K)(ha:0≤a)(v:Fin V→Vec (K:=K) d):
 lsum ((usedEdges A a).map (edgeCost v))=a*A.R*vectorEnergy A.G (restrictMap A v):=by
 classical
 by_cases h:0<a
 · rw[usedEdges,if_pos h,component_energy]
 · have he:a=0:=by grind
   rw[usedEdges,if_neg h,he];simp[lsum];grind
theorem union_energy {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)(ha:∀j,0≤a j)
 (bdry:Fin V→Prop)(v:Fin V→Vec (K:=K) d):
 vectorEnergy (graphFromList (unionEdges A a) bdry) v=familyEnergy A a v:=by
 rw[list_energy]
 unfold unionEdges
 rw[List.map_flatten,lsum_flatten,List.map_ofFn,List.map_ofFn,lsum_ofFn]
 unfold familyEnergy Function.comp
 congr 1
 funext j
 exact used_energy (A j) (a j) (ha j) v
omit [Std.LawfulOrderLT K] in
theorem union_edge_positive {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)
 (hR:∀j,0<(A j).R)(hw:∀j e,0<(A j).G.weight e)(bdry:Fin V→Prop):
 ∀e,0<(graphFromList (unionEdges A a) bdry).weight e:=by
 classical
 intro e
 let E:=unionEdges A a
 have hm:E.get e∈E:=List.getElem_mem e.isLt
 unfold E unionEdges at hm
 obtain ⟨l,hl,hel⟩:=List.mem_flatten.mp hm
 obtain ⟨j,hj⟩:=List.mem_ofFn.mp hl
 rw[←hj] at hel
 unfold usedEdges at hel
 split at hel
 · rename_i ha
   unfold componentEdges at hel
   obtain ⟨i,hi⟩:=List.mem_ofFn.mp hel
   have h1:=OrderedRing.mul_pos ha (hR j)
   have h2:=OrderedRing.mul_pos h1 (hw j i)
   change 0<(E.get e).weight
   have hh:=congrArg Edge.weight hi
   change a j*(A j).R*(A j).G.weight i=(E.get e).weight at hh
   rw[←hh];exact h2
 · simp at hel
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem component_edge_in_union {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)
 (bdry:Fin V→Prop)(j:Fin n)(ha:0<a j)(e:Fin (A j).m):
 ∃e', (graphFromList (unionEdges A a) bdry).src e'=(A j).emb ((A j).G.src e)∧
      (graphFromList (unionEdges A a) bdry).dst e'=(A j).emb ((A j).G.dst e):=by
 classical
 let f:Edge (K:=K) V:=⟨(A j).emb ((A j).G.src e),(A j).emb ((A j).G.dst e),a j*(A j).R*(A j).G.weight e⟩
 have hm:f∈componentEdges (A j) (a j):=List.mem_ofFn.mpr ⟨e,rfl⟩
 have hu:f∈usedEdges (A j) (a j):=by rw[usedEdges,if_pos ha];exact hm
 have hu2:f∈unionEdges A a:=by
   unfold unionEdges
   exact List.mem_flatten.mpr ⟨usedEdges (A j) (a j),List.mem_ofFn.mpr ⟨j,rfl⟩,hu⟩
 obtain ⟨e',he⟩:=List.get_of_mem hu2
 refine ⟨e',?_,?_⟩
 · change ((unionEdges A a).get e').src=_;rw[he]
 · change ((unionEdges A a).get e').dst=_;rw[he]
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem union_reach {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)
 (bdry:Fin V→Prop)(j:Fin n)(ha:0<a j)(i k:Fin (A j).n)(hr:Reach (A j).G i k):
 Reach (graphFromList (unionEdges A a) bdry) ((A j).emb i) ((A j).emb k):=by
 induction hr with
 | refl=>exact Reach.refl _
 | forward l k e hs ht _ ih=>
   obtain ⟨e',hs',ht'⟩:=component_edge_in_union A a bdry j ha e
   rw[hs] at hs';rw[ht] at ht'
   exact Reach.forward _ _ _ e' hs' ht' ih
 | backward l k e hs ht _ ih=>
   obtain ⟨e',hs',ht'⟩:=component_edge_in_union A a bdry j ha e
   rw[hs] at ht';rw[ht] at hs'
   exact Reach.backward _ _ _ e' ht' hs' ih
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem union_connected {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)
 (bdry:Fin V→Prop)(hbd:∀j i,(A j).G.bdry i→bdry ((A j).emb i))
 (hcover:∀v,∃j,0<a j∧∃i,(A j).emb i=v)
 (hc:∀j i,∃k,(A j).G.bdry k∧Reach (A j).G i k):
 ∀v,∃k,bdry k∧Reach (graphFromList (unionEdges A a) bdry) v k:=by
 intro v
 obtain ⟨j,hj,i,hi⟩:=hcover v
 obtain ⟨k,hk,hr⟩:=hc j i
 refine ⟨(A j).emb k,hbd j k hk,?_⟩
 rw[←hi]
 exact union_reach A a bdry j hj i k hr
#print axioms SmartNetworkUnion.union_energy
#print axioms SmartNetworkUnion.union_connected
theorem full_actual_union_ball {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)
 (ha:∀j,0≤a j)(hR:∀j,0<(A j).R)(hw:∀j e,0<(A j).G.weight e)
 (hL:∀j,localBound (A j))
 (bdry:Fin V→Prop)(f:Fin V→Vec (K:=K) d)
 (hbd:∀j i,(A j).G.bdry i→bdry ((A j).emb i)∧f ((A j).emb i)=(A j).f i)
 (hcover:∀v,∃j,0<a j∧∃i,(A j).emb i=v)
 (hc:∀j i,∃k,(A j).G.bdry k∧Reach (A j).G i k)
 (p:Fin V)(hp:¬bdry p)(hpp:∀j,(A j).emb (A j).p=p):
 ∃h R,0<R∧(∀i,bdry i→h i=f i)∧
 (∀v,(∀i,bdry i→v i=f i)→familyEnergy A a h≤familyEnergy A a v)∧
 (∀z,Ball (h p) ((familyBudget A a-familyEnergy A a h)*R) z→
   sumV (fun j=>a j*fball (A j).center (((A j).B-(A j).E)*(A j).R) z)≤0):=by
 let G:=graphFromList (unionEdges A a) bdry
 have hpw:∀e,0<G.weight e:=union_edge_positive A a hR hw bdry
 have hpc:∀v,∃k,G.bdry k∧Reach G v k:=union_connected A a bdry (fun j i hi=>(hbd j i hi).1) hcover hc
 obtain ⟨h,R,hRp,hb,hmin,hcost⟩:=network_ball_membership G hpw hpc p hp f
 have hu:∀v,vectorEnergy G v=familyEnergy A a v:=union_energy A a ha bdry
 refine ⟨h,R,hRp,hb,?_,?_⟩
 · intro v hv
   rw[←hu h,←hu v]
   exact hmin v hv
 · intro z hz
   unfold Ball at hz
   have hz':distSq z (h p)≤(familyBudget A a-vectorEnergy G h)*R:=by rw[hu];exact hz
   obtain ⟨v,hvb,hvp,hve⟩:=(hcost z (familyBudget A a)).mpr hz'
   rw[hu] at hve
   have hc':∀j,compatible (A j) v:=by
     intro j i hi
     have hb':=hbd j i hi
     unfold restrictMap
     rw[hvb _ hb'.1,hb'.2]
   exact combined_network_ball A a ha hR hL p hpp z ⟨v,hc',hvp,hve⟩
#print axioms SmartNetworkUnion.full_actual_union_ball
end Field
end SmartNetworkUnion
