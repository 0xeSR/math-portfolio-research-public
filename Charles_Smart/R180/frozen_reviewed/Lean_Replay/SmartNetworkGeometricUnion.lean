import SmartNetworkGeometry
namespace SmartNetworkGeometricUnion
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
omit [CompleteOrder K] in
theorem positive_weight_exists {q:Nat}(a:Fin q→K)(ha:∀i,0≤a i)(hs:sumV a=1):∃i,0<a i:=by
 classical
 by_cases h:∃i,0<a i
 · exact h
 · exfalso
   have he:a=fun _=>0:=by funext i;have:=ha i;have hn:¬0<a i:=fun hi=>h ⟨i,hi⟩;grind
   rw[he,sumV_zero] at hs;grind
noncomputable def selectedVertices {n q:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}
 (F:Fin q→PointNetwork U p)(a:Fin q→K):List (Vec (K:=K) n):=by
 classical
 exact uniqueList ((List.ofFn (fun j=>if 0<a j then List.ofFn (F j).label else [])).flatten)
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem selected_mem {n q:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(F:Fin q→PointNetwork U p)(a:Fin q→K)(x:Vec (K:=K) n):
 x∈selectedVertices F a↔∃j,0<a j∧∃i,(F j).label i=x:=by
 classical
 unfold selectedVertices;rw[uniqueList_mem,List.mem_flatten]
 constructor
 · rintro ⟨l,hl,hx⟩
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hl
   split at hx
   · rename_i h;obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx;exact ⟨j,h,i,hi⟩
   · simp at hx
 · rintro ⟨j,hj,i,hi⟩
   refine ⟨if 0<a j then List.ofFn (F j).label else [],List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
   rw[if_pos hj];exact List.mem_ofFn.mpr ⟨i,hi⟩
omit [CompleteOrder K] in
theorem family_budget_lower_positive {V d q:Nat}(A:Fin q→Embedded (K:=K) V d)(a:Fin q→K)
 (ha:∀j,0≤a j)(hR:∀j,0<(A j).R)(hL:∀j,localBound (A j))
 (p:Fin V)(hp:∀j,0<a j→(A j).emb (A j).p=p)
 (v:Fin V→Vec (K:=K) d)(hv:∀j,0<a j→compatible (A j) v):
 sumV (fun j=>a j*fball (A j).center (((A j).B-(A j).E)*(A j).R) (v p))≤familyEnergy A a v-familyBudget A a:=by
 unfold familyEnergy familyBudget
 rw[←sum_sub]
 apply sumV_mono
 intro j
 by_cases hj:0<a j
 · have hh:=hL j (restrictMap (A j) v) (hv j hj)
   have he:restrictMap (A j) v (A j).p=v p:=by unfold restrictMap;rw[hp j hj]
   rw[he] at hh
   have hcoef:=OrderedRing.mul_pos hj (hR j)
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hh (by grind:0≤a j*(A j).R)
   have hdiv:distSq (v p) (A j).center/(A j).R*(A j).R=distSq (v p) (A j).center:=by have:=hR j;grind
   unfold fball
   have hEq:a j*(A j).R*((A j).E+distSq (v p) (A j).center/(A j).R)=a j*(A j).R*(A j).E+a j*distSq (v p) (A j).center:=by
     calc
       _=a j*(A j).R*(A j).E+a j*(distSq (v p) (A j).center/(A j).R*(A j).R):=by grind
       _=_:=by rw[hdiv]
   rw[hEq] at hm
   grind
 · have h0:a j=0:=by have:=ha j;grind
   rw[h0];grind
def budgetEdge {n V:Nat}(ell:Vec (K:=K) n→Vec (K:=K) n→K)(lab:Fin V→Vec (K:=K) n)(e:SmartNetworkUnion.Edge (K:=K) V):K:=
 e.weight*(ell (lab e.src) (lab e.dst)*ell (lab e.src) (lab e.dst))
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem list_budget_eq {n V:Nat}(ell:Vec (K:=K) n→Vec (K:=K) n→K)(lab:Fin V→Vec (K:=K) n)
 (E:List (SmartNetworkUnion.Edge (K:=K) V))(bdry:Fin V→Prop):
 sumV (fun e=> (graphFromList E bdry).weight e*(ell (lab ((graphFromList E bdry).src e)) (lab ((graphFromList E bdry).dst e))*
 ell (lab ((graphFromList E bdry).src e)) (lab ((graphFromList E bdry).dst e))))=lsum (E.map (budgetEdge ell lab)):=by
 have he:E.map (budgetEdge ell lab)=List.ofFn (fun i:Fin E.length=>budgetEdge ell lab (E.get i)):=by
   calc
     _=(List.ofFn (fun i:Fin E.length=>E.get i)).map (budgetEdge ell lab):=congrArg (List.map (budgetEdge ell lab)) (List.ofFn_getElem (xs:=E)).symm
     _=_:=List.map_ofFn
 rw[he,lsum_ofFn]
 rfl
omit [CompleteOrder K] in
theorem actual_geometric_union {n d q:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)
 (F:Fin q→PointNetwork U p)(a:Fin q→K)(ha:∀i,0≤a i)(hs:sumV a=1)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(ell:Vec (K:=K) n→Vec (K:=K) n→K):
 ∃G:PointNetwork U p,∀z,Ball (center hp G phi) (radiusSq hp G phi ell) z→
 sumV (fun j=>a j*fball (center hp (F j) phi) (radiusSq hp (F j) phi ell) z)≤0:=by
 classical
 let L:=selectedVertices F a
 let lab:=L.get
 obtain ⟨j0,hj0⟩:=positive_weight_exists a ha hs
 have hpm:p∈L:=(selected_mem F a p).mpr ⟨j0,hj0,(F j0).point,(F j0).pointLabel⟩
 let k:=indexOf L p hpm
 have hkp:lab k=p:=label_index _ _ _
 have hnd:L.Nodup:=uniqueList_nodup _
 let emb:=fun j (i:Fin (F j).V)=>if h:0<a j then indexOf L ((F j).label i) ((selected_mem F a _).mpr ⟨j,h,i,rfl⟩) else k
 have hEmb:∀j,0<a j→∀i,lab (emb j i)=(F j).label i:=by
   intro j h i;unfold emb;rw[dif_pos h];exact label_index _ _ _
 have hCover:∀v:Fin L.length,∃j,0<a j∧∃i,emb j i=v:=by
   intro v
   obtain ⟨j,hj,i,hi⟩:=(selected_mem F a _).mp (List.get_mem L v)
   refine ⟨j,hj,i,?_⟩
   have he:lab (emb j i)=lab v:=by rw[hEmb j hj i];exact hi
   have hh:indexOf L (lab (emb j i)) (List.get_mem L (emb j i))=indexOf L (lab v) (List.get_mem L v):=by congr
   rw[index_label L hnd,index_label L hnd] at hh;exact hh
 have hPoint:∀j,0<a j→emb j (F j).point=k:=by
   intro j hj
   have he:lab (emb j (F j).point)=lab k:=by rw[hEmb j hj,(F j).pointLabel,hkp]
   have hh:indexOf L (lab (emb j (F j).point)) (List.get_mem L (emb j (F j).point))=indexOf L (lab k) (List.get_mem L k):=by congr
   rw[index_label L hnd,index_label L hnd] at hh;exact hh
 let A:Fin q→Embedded (K:=K) L.length d:=fun j=>
   ⟨(F j).V,(F j).m,(F j).G,emb j,(F j).point,(fun i=>phi ((F j).label i)),
   center hp (F j) phi,networkE hp (F j) phi,networkR hp (F j) phi,edgeBudget ell (F j)⟩
 let bdry:=fun i=>Boundary U (lab i)
 let edges:=unionEdges A a
 let G:=graphFromList edges bdry
 have hR:∀j,0<(A j).R:=fun j=>(network_data_spec hp (F j) phi).1
 have hw:∀j e,0<(A j).G.weight e:=fun j e=>(F j).positive e
 have hgw:∀e,0<G.weight e:=union_edge_positive A a hR hw bdry
 have hL:∀j,localBound (A j):=by
   intro j v hv
   exact (network_data_spec hp (F j) phi).2.2.2 (v (F j).point) |>.2 v hv rfl
 have hgeo:GeoNetwork U G lab:=by
   refine ⟨?_,?_,fun _=>Iff.rfl,?_,?_,?_⟩
   · intro i j hij
     have hh:indexOf L (lab i) (List.get_mem L i)=indexOf L (lab j) (List.get_mem L j):=by congr
     rw[index_label L hnd,index_label L hnd] at hh;exact hh
   · intro i;obtain ⟨j,hj,v,hv⟩:=hCover i;rw[←hv,hEmb j hj];exact (F j).geometry.vertices v
   · intro e
     have hm:(edges.get e)∈edges:=List.get_mem _ _
     unfold edges unionEdges at hm
     obtain ⟨l,hl,hm⟩:=List.mem_flatten.mp hm
     obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hl
     unfold usedEdges at hm
     split at hm
     · rename_i hj
       unfold componentEdges at hm
       obtain ⟨i,hi⟩:=List.mem_ofFn.mp hm
       have hsrc:=congrArg SmartNetworkUnion.Edge.src hi
       have hdst:=congrArg SmartNetworkUnion.Edge.dst hi
       change emb j ((F j).G.src i)=G.src e at hsrc
       change emb j ((F j).G.dst i)=G.dst e at hdst
       rw[←hsrc,←hdst,hEmb j hj,hEmb j hj]
       exact (F j).geometry.proper i
     · simp at hm
   · intro i
     obtain ⟨j,hj,v,hv⟩:=hCover i
     obtain ⟨w,hw,hr⟩:=(F j).geometry.reachBoundary v
     refine ⟨emb j w,?_,?_⟩
     · change Boundary U (lab (emb j w));rw[hEmb j hj];exact ((F j).geometry.bdry w).mp hw
     · rw[←hv];exact union_reach A a bdry j hj v w hr
   · intro i
     obtain ⟨j,hj,v,hv⟩:=hCover i
     obtain ⟨w,hw,hr⟩:=(F j).geometry.reachInterior v
     refine ⟨emb j w,?_,?_⟩
     · rw[hEmb j hj];exact hw
     · rw[←hv];exact union_reach A a bdry j hj v w hr
 let GC:PointNetwork U p:=⟨_,_,G,lab,k,hgeo,hgw,hkp⟩
 have hB:edgeBudget ell GC=familyBudget A a:=by
   unfold edgeBudget
   change sumV (fun e=>G.weight e*(ell (lab (G.src e)) (lab (G.dst e))*ell (lab (G.src e)) (lab (G.dst e))))=_
   rw[list_budget_eq]
   unfold edges unionEdges
   rw[List.map_flatten,lsum_flatten,List.map_map,List.map_ofFn,lsum_ofFn]
   unfold familyBudget
   congr 1;funext j
   change lsum ((usedEdges (A j) (a j)).map (budgetEdge ell lab))=a j*(A j).R*(A j).B
   by_cases hj:0<a j
   · rw[usedEdges,if_pos hj]
     unfold componentEdges
     rw[List.map_ofFn,lsum_ofFn]
     change _=a j*networkR hp (F j) phi*edgeBudget ell (F j)
     unfold edgeBudget
     rw[←sumV_mul_left]
     congr 1;funext i
     unfold budgetEdge
     change a j*networkR hp (F j) phi*(F j).G.weight i*(ell (lab (emb j ((F j).G.src i))) (lab (emb j ((F j).G.dst i)))*ell (lab (emb j ((F j).G.src i))) (lab (emb j ((F j).G.dst i))))=
       a j*networkR hp (F j) phi*((F j).G.weight i*(ell ((F j).label ((F j).G.src i)) ((F j).label ((F j).G.dst i))*ell ((F j).label ((F j).G.src i)) ((F j).label ((F j).G.dst i))))
     rw[hEmb j hj,hEmb j hj];grind
   · rw[usedEdges,if_neg hj];simp only[List.map_nil,lsum]
     have h0:a j=0:=by have:=ha j;grind
     rw[h0];grind
 refine ⟨GC,?_⟩
 intro z hz
 obtain ⟨v,hvb,hvp,hve⟩:=(network_ball_iff hp GC phi ell z).mp hz
 have hcompat:∀j,0<a j→compatible (A j) v:=by
   intro j hj i hi
   have hb:GC.G.bdry (emb j i):=by
     change Boundary U (lab (emb j i));rw[hEmb j hj];exact ((F j).geometry.bdry i).mp hi
   unfold restrictMap
   change v (emb j i)=phi ((F j).label i)
   rw[hvb _ hb]
   change phi (lab (emb j i))=phi ((F j).label i)
   rw[hEmb j hj]
 have hE:vectorEnergy GC.G v=familyEnergy A a v:=union_energy A a ha bdry v
 rw[hE,hB] at hve
 have hh:=family_budget_lower_positive A a ha hR hL k hPoint v hcompat
 change sumV (fun j=>a j*fball (center hp (F j) phi) (radiusSq hp (F j) phi ell) (v k))≤familyEnergy A a v-familyBudget A a at hh
 change v k=z at hvp
 rw[hvp] at hh;grind
#print axioms SmartNetworkGeometricUnion.actual_geometric_union
omit [CompleteOrder K] in
theorem point_test_iff_balls {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(ell:Vec (K:=K) n→Vec (K:=K) n→K)(z:Vec (K:=K) d):
 NetworkEnergyTest U ell phi p z↔∀G:PointNetwork U p,Ball (center hp G phi) (radiusSq hp G phi ell) z:=by
 constructor
 · intro h G
   apply (network_ball_iff hp G phi ell z).mpr
   exact h G.V G.m G.G G.label G.geometry G.positive G.point G.pointLabel
 · intro h V m G lab hg hw k hk
   let G':PointNetwork U p:=⟨V,m,G,lab,k,hg,hw,hk⟩
   exact (network_ball_iff hp G' phi ell z).mp (h G')
theorem geometric_singleton_iff_tiny {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)
 (nonempty:PointNetwork U p)
 (phi:Vec (K:=K) n→Vec (K:=K) (d+1))(ell:Vec (K:=K) n→Vec (K:=K) n→K)(z:Vec (K:=K) (d+1))
 (hz:∀G:PointNetwork U p,Ball (center hp G phi) (radiusSq hp G phi ell) z)
 (A B:K)(hAB:A≤B)(hphi:∀x,Boundary U x→Cube A B (phi x)):
 (∀w,(∀G:PointNetwork U p,Ball (center hp G phi) (radiusSq hp G phi ell) w)→w=z)↔
 (∀δ:K,0<δ→∃G:PointNetwork U p,radiusSq hp G phi ell<δ):=by
 letI:Nonempty (PointNetwork U p):=⟨nonempty⟩
 let c:=fun G:PointNetwork U p=>center hp G phi
 let r:=fun G:PointNetwork U p=>radiusSq hp G phi ell
 classical
 let C:=if 0≤z 0-A then z 0-A else 0
 have hC:0≤C:=by unfold C;split <;> grind
 have hcenter:∀G:PointNetwork U p,z 0-c G 0≤C:=by
   intro G
   have h:Cube A B (c G):=point_network_center_cube hp G phi A B hAB hphi
   have hc:=h 0
   unfold C;split <;> grind
 exact singleton_iff_tiny_complete c r z 0 hz C hC hcenter
   (fun q F a ha hs=>actual_geometric_union hp F a ha hs phi ell)
#print axioms SmartNetworkGeometricUnion.geometric_singleton_iff_tiny
end Field
end SmartNetworkGeometricUnion
