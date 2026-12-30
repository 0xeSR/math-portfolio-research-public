import SmartNetworkSegmentFamily
namespace SmartNetworkAugment
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
abbrev Edge (n:Nat):=Vec (K:=K) n×Vec (K:=K) n
def ProperLegal {n:Nat}(U:Vec (K:=K) n→Prop)(e:Edge (K:=K) n):Prop:=Legal U e∧e.1≠e.2
omit [CompleteOrder K] in
theorem line_distinct {n:Nat}(x y:Vec (K:=K) n)(a b:K)(hxy:x≠y)(hab:a≠b):linePath x y a≠linePath x y b:=by
 intro h
 have h1:=SmartNetworkRigidReverse.line_dist x y a b
 rw[h,distSq_same] at h1
 have h2:0<distSq x y:=by
   have hn:=distSq_nonneg x y
   by_cases hz:distSq x y=0
   · exact False.elim (hxy (distZero _ _ (by grind)))
   · grind
 have h3:0<(a-b)*(a-b):=by
   by_cases h:a-b>0
   · exact OrderedRing.mul_pos h h
   · have hh:0< -(a-b):=by grind
     have hp:=OrderedRing.mul_pos hh hh;grind
 have h4:=OrderedRing.mul_pos h3 h2
 grind
omit [CompleteOrder K] in
theorem half_point_interior {n:Nat}(U:Vec (K:=K) n→Prop)(x y:Vec (K:=K) n)(hs:SegmentInterior U x y):
 U (linePath x y (1/2)):=hs _ (by grind) (by grind)
omit [CompleteOrder K] in
theorem half_segments {n:Nat}(U:Vec (K:=K) n→Prop)(x y:Vec (K:=K) n)(h:ProperLegal U (x,y)):
 let m:=linePath x y (1/2)
 U m∧ProperLegal U (x,m)∧ProperLegal U (m,y):=by
 dsimp only
 let m:=linePath x y (1/2)
 have hm:=half_point_interior U x y h.1.2.2
 have hmx:Closure U m:=closure_inside _ _ hm
 have hl:SegmentInterior U x m:=by
   intro t ht0 ht1;unfold m;rw[line_reparam];exact h.1.2.2 _ (by grind) (by grind)
 have hr:SegmentInterior U m y:=by
   intro t ht0 ht1
   have he:linePath m y t=linePath x y ((1+t)/2):=by funext i;unfold m linePath;grind
   rw[he];exact h.1.2.2 _ (by grind) (by grind)
 refine ⟨hm,⟨⟨h.1.1,hmx,hl⟩,?_⟩,⟨⟨hmx,h.1.2.1,hr⟩,?_⟩⟩
 · have hneq:=line_distinct x y 0 (1/2) h.2 (by grind)
   rw[SmartNetworkRigidReverse.line_zero] at hneq;exact hneq
 · have hneq:=line_distinct x y (1/2) 1 h.2 (by grind)
   rw[SmartNetworkRigidReverse.line_one] at hneq;exact hneq
theorem interior_anchor {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (outside x:Vec (K:=K) n)(hout:¬U outside)(hx:U x):
 ∃q,Boundary U q∧ProperLegal U (x,q):=by
 obtain ⟨b,hb0,hb1,hbd,hseg⟩:=first_exit U hOpen x outside hx hout
 refine ⟨linePath x outside b,hbd,⟨⟨closure_inside _ _ hx,hbd.1,?_⟩,?_⟩⟩
 · intro t ht0 ht1
   rw[line_reparam]
   apply hseg
   · exact OrderedRing.mul_nonneg (by grind) (by grind)
   · have hh:=OrderedRing.mul_lt_mul_of_pos_left ht1 hb0;grind
 · intro he
   apply hbd.2
   change x=linePath x outside b at he
   rw[←he];exact hx
inductive Walk {n:Nat}(E:List (Edge (K:=K) n)):Vec (K:=K) n→Vec (K:=K) n→Prop
 | refl (x):Walk E x x
 | forward (i j k)(he:(j,k)∈E)(h:Walk E i j):Walk E i k
 | backward (i j k)(he:(k,j)∈E)(h:Walk E i j):Walk E i k
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem walk_trans {n:Nat}(E:List (Edge (K:=K) n))(x y z:Vec (K:=K) n)(h:Walk E x y)(h':Walk E y z):Walk E x z:=by
 induction h' with
 | refl=>exact h
 | forward j k he _ ih=>exact Walk.forward _ _ _ he ih
 | backward j k he _ ih=>exact Walk.backward _ _ _ he ih
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem walk_mono {n:Nat}(E F:List (Edge (K:=K) n))(hEF:∀e,e∈E→e∈F)(x y:Vec (K:=K) n)(h:Walk E x y):Walk F x y:=by
 induction h with
 | refl=>exact Walk.refl _
 | forward j k he _ ih=>exact Walk.forward _ _ _ (hEF _ he) ih
 | backward j k he _ ih=>exact Walk.backward _ _ _ (hEF _ he) ih
theorem finite_legal_augmentation {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (p outside:Vec (K:=K) n)(hp:U p)(hout:¬U outside)
 (E:List (Edge (K:=K) n))(hE:∀e,e∈E→ProperLegal U e):
 ∃F:List (Edge (K:=K) n), (∀e,e∈E→e∈F)∧F≠[]∧
 (∀e,e∈F→ProperLegal U e)∧(∃e,e∈F∧(p=e.1∨p=e.2))∧
 (∀x,(∃e,e∈F∧(x=e.1∨x=e.2))→(∃q,Boundary U q∧Walk F x q)∧(∃q,U q∧Walk F x q)):=by
 classical
 obtain ⟨q0,hq0,hq0e⟩:=interior_anchor U hOpen outside p hout hp
 let block:=fun e:Edge (K:=K) n=>let m:=linePath e.1 e.2 (1/2); if h:ProperLegal U e then
   let q:=Classical.choose (interior_anchor U hOpen outside m hout (half_segments U e.1 e.2 h).1)
   [e,(e.1,m),(m,e.2),(m,q)] else []
 let F:List (Edge (K:=K) n):=(p,q0)::E.flatMap block
 have hblock:∀e,ProperLegal U e→∃q,Boundary U q∧ProperLegal U (linePath e.1 e.2 (1/2),q)∧
   block e=[e,(e.1,linePath e.1 e.2 (1/2)),(linePath e.1 e.2 (1/2),e.2),(linePath e.1 e.2 (1/2),q)]:=by
   intro e he
   let m:=linePath e.1 e.2 (1/2)
   let h:=interior_anchor U hOpen outside m hout (half_segments U e.1 e.2 he).1
   refine ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2,?_⟩
   unfold block;rw[dif_pos he]
 have hinc:∀e,e∈E→e∈F:=by
   intro e he
   obtain ⟨q,_,_,hb⟩:=hblock e (hE e he)
   apply List.mem_cons.mpr;right
   exact List.mem_flatMap.mpr ⟨e,he,by rw[hb];simp⟩
 have hpf:(p,q0)∈F:=by unfold F;simp
 refine ⟨F,hinc,by unfold F;simp,?_,⟨(p,q0),hpf,Or.inl rfl⟩,?_⟩
 · intro e he
   unfold F at he
   obtain he|he:=List.mem_cons.mp he
   · rw[he];exact hq0e
   · obtain ⟨j,hj,he⟩:=List.mem_flatMap.mp he
     have hjlaw:=hE j hj
     obtain ⟨q,hq,hqe,hb⟩:=hblock j hjlaw
     have hh:=half_segments U j.1 j.2 hjlaw
     rw[hb] at he
     simp only[List.mem_cons,List.not_mem_nil,or_false] at he
     obtain rfl|rfl|rfl|rfl:=he
     · exact hjlaw
     · exact hh.2.1
     · exact hh.2.2
     · exact hqe
 · intro x hx
   obtain ⟨e,he,hx⟩:=hx
   unfold F at he
   obtain he|he:=List.mem_cons.mp he
   · rw[he] at hx
     change x=p∨x=q0 at hx
     obtain h|h:=hx
     · rw[h];exact ⟨⟨q0,hq0,Walk.forward p p q0 hpf (Walk.refl p)⟩,⟨p,hp,Walk.refl p⟩⟩
     · rw[h];exact ⟨⟨q0,hq0,Walk.refl q0⟩,⟨p,hp,Walk.backward q0 q0 p hpf (Walk.refl q0)⟩⟩
   · obtain ⟨j,hj,he⟩:=List.mem_flatMap.mp he
     have hjlaw:=hE j hj
     obtain ⟨q,hq,hqe,hb⟩:=hblock j hjlaw
     let m:=linePath j.1 j.2 (1/2)
     have hm:U m:=(half_segments U j.1 j.2 hjlaw).1
     have hmem:∀e,e∈block j→e∈F:=fun e he=>List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨j,hj,he⟩))
     have hjm:(j.1,m)∈F:=hmem _ (by rw[hb];simp[m])
     have hmj:(m,j.2)∈F:=hmem _ (by rw[hb];simp[m])
     have hmq:(m,q)∈F:=hmem _ (by rw[hb];simp[m])
     have hxm:Walk F x m:=by
       rw[hb] at he
       simp only[List.mem_cons,List.not_mem_nil,or_false] at he
       have hx':x=j.1∨x=j.2∨x=m∨x=q:=by
         obtain he|he|he|he:=he
         · rw[he] at hx;exact hx.elim Or.inl (fun h=>Or.inr (Or.inl h))
         · rw[he] at hx;exact hx.elim Or.inl (fun h=>Or.inr (Or.inr (Or.inl h)))
         · rw[he] at hx;exact hx.elim (fun h=>Or.inr (Or.inr (Or.inl h))) (fun h=>Or.inr (Or.inl h))
         · rw[he] at hx;exact hx.elim (fun h=>Or.inr (Or.inr (Or.inl h))) (fun h=>Or.inr (Or.inr (Or.inr h)))
       obtain hh|hh|hh|hh:=hx'
       · rw[hh];exact Walk.forward _ _ _ hjm (Walk.refl _)
       · rw[hh];exact Walk.backward _ _ _ hmj (Walk.refl _)
       · rw[hh];exact Walk.refl _
       · rw[hh];exact Walk.backward _ _ _ hmq (Walk.refl _)
     exact ⟨⟨q,hq,Walk.forward _ _ _ hmq hxm⟩,⟨m,hm,hxm⟩⟩
#print axioms SmartNetworkAugment.finite_legal_augmentation
end Field
section Lists
variable {α:Type}
noncomputable def uniqueList (L:List α):List α:=by
 classical
 induction L with
 | nil=>exact []
 | cons a _ r=>exact if a∈r then r else a::r
theorem uniqueList_mem (L:List α)(x:α):x∈uniqueList L↔x∈L:=by
 classical
 induction L generalizing x with
 | nil=>simp[uniqueList]
 | cons a l ih=>
   change x∈(if a∈uniqueList l then uniqueList l else a::uniqueList l)↔x∈a::l
   split
   · rename_i h
     have h':a∈l:=(ih a).mp h
     rw[ih,List.mem_cons]
     exact ⟨Or.inr,fun hh=>hh.elim (fun he=>he ▸ h') id⟩
   · rw[List.mem_cons,List.mem_cons,ih]
theorem uniqueList_nodup (L:List α):(uniqueList L).Nodup:=by
 classical
 induction L with
 | nil=>simp[uniqueList]
 | cons a l ih=>
   change (if a∈uniqueList l then uniqueList l else a::uniqueList l).Nodup
   split
   · exact ih
   · rename_i h;exact List.nodup_cons.mpr ⟨h,ih⟩
noncomputable def indexOf (L:List α)(x:α)(h:x∈L):Fin L.length:=Classical.choose (List.get_of_mem h)
theorem label_index (L:List α)(x:α)(h:x∈L):L.get (indexOf L x h)=x:=Classical.choose_spec (List.get_of_mem h)
theorem index_label (L:List α)(hL:L.Nodup)(i:Fin L.length):indexOf L (L.get i) (List.get_mem L i)=i:=by
 classical
 apply Fin.ext
 apply (List.getElem?_inj (indexOf L (L.get i) (List.get_mem L i)).isLt hL).mp
 rw[List.getElem?_eq_getElem (indexOf L (L.get i) (List.get_mem L i)).isLt,List.getElem?_eq_getElem i.isLt]
 have h:=label_index L (L.get i) (List.get_mem L i)
 exact congrArg some h
end Lists
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
def endpointList {n:Nat}(E:List (Edge (K:=K) n)):List (Vec (K:=K) n):=E.flatMap (fun e=>[e.1,e.2])
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem endpoint_mem {n:Nat}(E:List (Edge (K:=K) n))(x:Vec (K:=K) n):x∈endpointList E↔∃e,e∈E∧(x=e.1∨x=e.2):=by
 unfold endpointList;rw[List.mem_flatMap];simp
noncomputable def vertexList {n:Nat}(E:List (Edge (K:=K) n)):=uniqueList (endpointList E)
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem vertex_mem {n:Nat}(E:List (Edge (K:=K) n))(x:Vec (K:=K) n):x∈vertexList E↔∃e,e∈E∧(x=e.1∨x=e.2):=by
 unfold vertexList;rw[uniqueList_mem,endpoint_mem]
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem src_mem {n:Nat}(E:List (Edge (K:=K) n))(e:Fin E.length):(E.get e).1∈vertexList E:=
 (vertex_mem E _).mpr ⟨E.get e,List.get_mem E e,Or.inl rfl⟩
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem dst_mem {n:Nat}(E:List (Edge (K:=K) n))(e:Fin E.length):(E.get e).2∈vertexList E:=
 (vertex_mem E _).mpr ⟨E.get e,List.get_mem E e,Or.inr rfl⟩
noncomputable def listGraph {n:Nat}(U:Vec (K:=K) n→Prop)(E:List (Edge (K:=K) n)):
 Network (K:=K) (vertexList E).length E.length:=
 {src:=fun e=>indexOf (vertexList E) (E.get e).1 (src_mem E e),
  dst:=fun e=>indexOf (vertexList E) (E.get e).2 (dst_mem E e),
  weight:=fun _=>1,
  bdry:=fun i=>Boundary U ((vertexList E).get i)}
omit [CompleteOrder K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem graph_src_label {n:Nat}(U:Vec (K:=K) n→Prop)(E:List (Edge (K:=K) n))(e:Fin E.length):
 (vertexList E).get ((listGraph U E).src e)=(E.get e).1:=label_index _ _ (src_mem E e)
omit [CompleteOrder K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem graph_dst_label {n:Nat}(U:Vec (K:=K) n→Prop)(E:List (Edge (K:=K) n))(e:Fin E.length):
 (vertexList E).get ((listGraph U E).dst e)=(E.get e).2:=label_index _ _ (dst_mem E e)
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem walk_graph_reach {n:Nat}(U:Vec (K:=K) n→Prop)(E:List (Edge (K:=K) n))(x y:Vec (K:=K) n)(h:Walk E x y)
 (hx:x∈vertexList E)(hy:y∈vertexList E):
 Reach (listGraph U E) (indexOf (vertexList E) x hx) (indexOf (vertexList E) y hy):=by
 induction h with
 | refl=>exact Reach.refl _
 | forward j k he _ ih=>
   obtain ⟨e,heq⟩:=List.get_of_mem he
   have hj:j∈vertexList E:=(vertex_mem E _).mpr ⟨(j,k),he,Or.inl rfl⟩
   have hs:(listGraph U E).src e=indexOf (vertexList E) j hj:=by
     unfold listGraph
     simp only
     have h: (E.get e).1=j:=congrArg Prod.fst heq
     congr
   have ht:(listGraph U E).dst e=indexOf (vertexList E) k hy:=by
     unfold listGraph
     simp only
     have h: (E.get e).2=k:=congrArg Prod.snd heq
     congr
   exact Reach.forward _ _ _ e hs ht (ih hj)
 | backward j k he _ ih=>
   obtain ⟨e,heq⟩:=List.get_of_mem he
   have hj:j∈vertexList E:=(vertex_mem E _).mpr ⟨(k,j),he,Or.inr rfl⟩
   have hs:(listGraph U E).dst e=indexOf (vertexList E) j hj:=by
     unfold listGraph
     simp only
     have h: (E.get e).2=j:=congrArg Prod.snd heq
     congr
   have ht:(listGraph U E).src e=indexOf (vertexList E) k hy:=by
     unfold listGraph
     simp only
     have h: (E.get e).1=k:=congrArg Prod.fst heq
     congr
   exact Reach.backward _ _ _ e hs ht (ih hj)
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem walk_vertex_mem {n:Nat}(E:List (Edge (K:=K) n))(x y:Vec (K:=K) n)(h:Walk E x y)(hx:x∈vertexList E):y∈vertexList E:=by
 induction h with
 | refl=>exact hx
 | forward j k he _ _=>exact (vertex_mem E k).mpr ⟨(j,k),he,Or.inr rfl⟩
 | backward j k he _ _=>exact (vertex_mem E k).mpr ⟨(k,j),he,Or.inl rfl⟩
structure GeoNetwork {n:Nat}(U:Vec (K:=K) n→Prop){V m:Nat}(G:Network (K:=K) V m)(label:Fin V→Vec (K:=K) n):Prop where
 injective:∀i j,label i=label j→i=j
 vertices:∀i,Closure U (label i)
 bdry:∀i,G.bdry i↔Boundary U (label i)
 proper:∀e,ProperLegal U (label (G.src e),label (G.dst e))
 reachBoundary:∀i,∃j,G.bdry j∧Reach G i j
 reachInterior:∀i,∃j,U (label j)∧Reach G i j
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem actual_list_geometric_network {n:Nat}(U:Vec (K:=K) n→Prop)(F:List (Edge (K:=K) n))
 (hlegal:∀e,e∈F→ProperLegal U e)
 (hconn:∀x,(∃e,e∈F∧(x=e.1∨x=e.2))→(∃q,Boundary U q∧Walk F x q)∧(∃q,U q∧Walk F x q)):
 GeoNetwork U (listGraph U F) (vertexList F).get:=by
 have hnd:(vertexList F).Nodup:=uniqueList_nodup _
 refine ⟨?_,?_,fun _=>Iff.rfl,?_,?_,?_⟩
 · intro i j hij
   have h1:=index_label (vertexList F) hnd i
   have h2:=index_label (vertexList F) hnd j
   have h3:indexOf (vertexList F) ((vertexList F).get i) (List.get_mem _ i)=indexOf (vertexList F) ((vertexList F).get j) (List.get_mem _ j):=by congr
   rw[h1,h2] at h3;exact h3
 · intro i
   obtain ⟨e,he,hx⟩:=(vertex_mem F _).mp (List.get_mem _ i)
   obtain h|h:=hx
   · rw[h];exact (hlegal e he).1.1
   · rw[h];exact (hlegal e he).1.2.1
 · intro e
   rw[graph_src_label,graph_dst_label];exact hlegal _ (List.get_mem _ e)
 · intro i
   let x:=(vertexList F).get i
   have hx:x∈vertexList F:=List.get_mem _ i
   obtain ⟨q,hq,hw⟩:=(hconn x ((vertex_mem F x).mp hx)).1
   have hqm:=walk_vertex_mem F x q hw hx
   let j:=indexOf (vertexList F) q hqm
   refine ⟨j,?_,?_⟩
   · change Boundary U ((vertexList F).get j)
     rw[label_index];exact hq
   · have h:=walk_graph_reach U F x q hw hx hqm
     rw[index_label _ hnd i] at h;exact h
 · intro i
   let x:=(vertexList F).get i
   have hx:x∈vertexList F:=List.get_mem _ i
   obtain ⟨q,hq,hw⟩:=(hconn x ((vertex_mem F x).mp hx)).2
   have hqm:=walk_vertex_mem F x q hw hx
   let j:=indexOf (vertexList F) q hqm
   refine ⟨j,?_,?_⟩
   · rw[label_index];exact hq
   · have h:=walk_graph_reach U F x q hw hx hqm
     rw[index_label _ hnd i] at h;exact h
theorem graph_weighted_feasibility_nonempty {V d m:Nat}(G:Network (K:=K) V m)(hm:0<m)
 (fixed:Fin V→Prop)(f:Fin V→Vec (K:=K) d)(b:Fin m→K)(hb:∀e,0≤b e)
 (hW:∀w:Fin m→K,(∀i,0<w i)→∃v:Fin V→Vec (K:=K) d,(∀i,fixed i→v i=f i)∧vectorEnergy (reweight G w) v≤sumV (fun e=>w e*b e)):
 ∃v:Fin V→Vec (K:=K) d,(∀i,fixed i→v i=f i)∧∀e,distSq (v (G.src e)) (v (G.dst e))≤b e:=by
 cases m with
 | zero=>omega
 | succ m=>exact (actual_network_weighted_feasibility G fixed f b hb).mpr hW
def NetworkEnergyTest {n d:Nat}(U:Vec (K:=K) n→Prop)(ell:Vec (K:=K) n→Vec (K:=K) n→K)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(p:Vec (K:=K) n)(z:Vec (K:=K) d):Prop:=
 ∀(V m:Nat)(G:Network (K:=K) V m)(label:Fin V→Vec (K:=K) n),
 GeoNetwork U G label→(∀e,0<G.weight e)→∀k,label k=p→
 ∃v:Fin V→Vec (K:=K) d,(∀i,G.bdry i→v i=phi (label i))∧v k=z∧
 vectorEnergy G v≤sumV (fun e=>G.weight e*(ell (label (G.src e)) (label (G.dst e))*ell (label (G.src e)) (label (G.dst e))))
theorem finite_segment_oracle_from_networks {n d:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (p outside:Vec (K:=K) n)(hp:U p)(hout:¬U outside)
 (ell:Vec (K:=K) n→Vec (K:=K) n→K)(phi:Vec (K:=K) n→Vec (K:=K) d)(z:Vec (K:=K) d)
 (hW:NetworkEnergyTest U ell phi p z)
 (E:List (Edge (K:=K) n))(hE:∀e,e∈E→Legal U e):
 ∃f:Vec (K:=K) n→Vec (K:=K) d,(∀x,Boundary U x→f x=phi x)∧f p=z∧
 ∀e,e∈E→distSq (f e.1) (f e.2)≤ell e.1 e.2*ell e.1 e.2:=by
 classical
 let E':=E.filter (fun e=>decide (e.1≠e.2))
 have hproper:∀e,e∈E'→ProperLegal U e:=by
   intro e he
   obtain ⟨he,hn⟩:=List.mem_filter.mp he
   exact ⟨hE e he,of_decide_eq_true hn⟩
 obtain ⟨F,hinc,hne,hleg,hpF,hconn⟩:=finite_legal_augmentation U hOpen p outside hp hout E' hproper
 let L:=vertexList F
 let G:=listGraph U F
 let lab:=L.get
 have hgeo:GeoNetwork U G lab:=actual_list_geometric_network U F hleg hconn
 have hpL:p∈L:=(vertex_mem F p).mpr hpF
 let k:=indexOf L p hpL
 have hkp:lab k=p:=label_index L p hpL
 let fixed:=fun i=>G.bdry i∨i=k
 let fdata:=fun i=>if i=k then z else phi (lab i)
 let b:=fun e=>ell (lab (G.src e)) (lab (G.dst e))*ell (lab (G.src e)) (lab (G.dst e))
 have hnk:¬G.bdry k:=by
   intro h
   have hh:Boundary U (lab k):=(hgeo.bdry k).mp h
   rw[hkp] at hh;exact hh.2 hp
 have hweights:∀w:Fin F.length→K,(∀e,0<w e)→∃v:Fin L.length→Vec (K:=K) d,(∀i,fixed i→v i=fdata i)∧vectorEnergy (reweight G w) v≤sumV (fun e=>w e*b e):=by
   intro w hw
   have hgeo':GeoNetwork U (reweight G w) lab:=by
     refine ⟨hgeo.injective,hgeo.vertices,hgeo.bdry,hgeo.proper,?_,?_⟩
     · intro i;obtain ⟨j,hj,hr⟩:=hgeo.reachBoundary i
       refine ⟨j,hj,?_⟩
       clear hj
       induction hr with
       | refl=>exact Reach.refl _
       | forward j k e hs ht _ ih=>exact Reach.forward _ _ _ e hs ht ih
       | backward j k e hs ht _ ih=>exact Reach.backward _ _ _ e hs ht ih
     · intro i;obtain ⟨j,hj,hr⟩:=hgeo.reachInterior i
       refine ⟨j,hj,?_⟩
       clear hj
       induction hr with
       | refl=>exact Reach.refl _
       | forward j k e hs ht _ ih=>exact Reach.forward _ _ _ e hs ht ih
       | backward j k e hs ht _ ih=>exact Reach.backward _ _ _ e hs ht ih
   obtain ⟨v,hv,hvk,he⟩:=hW L.length F.length (reweight G w) lab hgeo' hw k hkp
   refine ⟨v,?_,he⟩
   intro i hi;unfold fdata
   by_cases h:i=k
   · rw[if_pos h,h];exact hvk
   · rw[if_neg h];exact hv i (hi.resolve_right h)
 obtain ⟨v,hv,he⟩:=graph_weighted_feasibility_nonempty G (List.length_pos_iff.mpr hne) fixed fdata b (fun e=>sq_nonneg _) hweights
 let f:=fun x=>if h:x∈L then v (indexOf L x h) else if Boundary U x then phi x else z
 have hlabel:∀i:Fin L.length,f (lab i)=v i:=by
   intro i
   unfold f
   rw[dif_pos (List.get_mem _ i),index_label L (uniqueList_nodup _) i]
 have hboundary:∀x,Boundary U x→f x=phi x:=by
   intro x hx
   unfold f
   by_cases h:x∈L
   · rw[dif_pos h]
     let i:=indexOf L x h
     have hix:lab i=x:=label_index L x h
     have hbd:G.bdry i:=(hgeo.bdry i).mpr (by rw[hix];exact hx)
     have hh:=hv i (Or.inl hbd)
     unfold fdata at hh
     have hik:i≠k:=fun he=>hnk (he ▸ hbd)
     rw[if_neg hik,hix] at hh;exact hh
   · rw[dif_neg h,if_pos hx]
 have hfp:f p=z:=by
   rw[←hkp,hlabel]
   have h:=hv k (Or.inr rfl)
   unfold fdata at h;rw[if_pos rfl] at h;exact h
 refine ⟨f,hboundary,hfp,?_⟩
 intro e hei
 by_cases h:e.1=e.2
 · rw[h,distSq_same];exact sq_nonneg _
 · have he':e∈E':=List.mem_filter.mpr ⟨hei,decide_eq_true h⟩
   obtain ⟨i,hi⟩:=List.get_of_mem (hinc e he')
   have hs:lab (G.src i)=e.1:=by unfold lab G L;rw[graph_src_label,hi]
   have ht:lab (G.dst i)=e.2:=by unfold lab G L;rw[graph_dst_label,hi]
   have hf:=he i
   unfold b at hf
   rw[hs,ht] at hf
   rw[←hs,←ht,hlabel,hlabel,hs,ht]
   exact hf
#print axioms SmartNetworkAugment.finite_segment_oracle_from_networks
def SegmentBudget {n:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)(ell:Vec (K:=K) n→Vec (K:=K) n→K):Prop:=
 ∀x y,Legal U (x,y)→0≤ell x y∧∀c:K,0≤c→(∀t:K,0<t→t<1→rho (linePath x y t)≤c)→ell x y≤c*distance x y
theorem segment_budget_local {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (rho:Vec (K:=K) n→K)(hrho:∀x,U x→0≤rho x)
 (hell:Vec (K:=K) n→Vec (K:=K) n→K)(hBudget:SegmentBudget U rho hell)
 (husc:∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀y,U y→distSq y x<r*r→rho y≤c):
 ∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀y z,distSq y x<r*r→distSq z x<r*r→SegmentInterior U y z∧hell y z≤c*distance y z:=by
 intro x hx c hc
 obtain ⟨r,hr,hU⟩:=hOpen x hx
 obtain ⟨s,hs,hUSC⟩:=husc x hx c hc
 classical
 let q:=if r≤s then r else s
 have hq:0<q∧q≤r∧q≤s:=by unfold q;split <;> grind
 have hqr:=square_mono q r (by grind) hq.2.1
 have hqs:=square_mono q s (by grind) hq.2.2
 refine ⟨q,hq.1,?_⟩
 intro y z hy hz
 have hY:U y:=hU y (by grind)
 have hZ:U z:=hU z (by grind)
 have hline:∀t:K,0<t→t<1→distSq (linePath y z t) x<q*q:=fun t ht0 ht1=>line_in_ball y z x q t (by grind) (by grind) hy hz
 have hseg:SegmentInterior U y z:=fun t ht0 ht1=>hU _ (by have:=hline t ht0 ht1;grind)
 refine ⟨hseg,(hBudget y z ⟨closure_inside U y hY,closure_inside U z hZ,hseg⟩).2 c (by have:=hrho x hx;grind) ?_⟩
 intro t ht0 ht1
 apply hUSC _ (hseg t ht0 ht1)
 have:=hline t ht0 ht1;grind
theorem network_continuum_N_reverse {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p:Vec (K:=K) (n+1))(hp:U p)
 (rho:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
 (hrho:∀x,U x→0≤rho x∧rho x≤L)
 (husc:∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀y,U y→distSq y x<r*r→rho y≤c)
 (ell:Vec (K:=K) (n+1)→Vec (K:=K) (n+1)→K)(hBudget:SegmentBudget U rho ell)
 (phi:Vec (K:=K) (n+1)→Vec (K:=K) d)(hphi:GlobalLip (Boundary U) phi L)
 (A B C D:K)(hAB:A≤B)(hCD:C≤D)(hX:∀x,Closure U x→Cube A B x)(hPhi:∀x,Boundary U x→Cube C D (phi x))
 (z:Vec (K:=K) d)(hz:Cube C D z)(hW:NetworkEnergyTest U ell phi p z):
 ∃f:Vec (K:=K) (n+1)→Vec (K:=K) d,∃Lf:Vec (K:=K) (n+1)→K,
 GlobalLip (Closure U) f L∧(∀x,Boundary U x→f x=phi x)∧f p=z∧∀x,U x→ExactLip U f x (Lf x)∧Lf x≤rho x:=by
 let outside:Vec (K:=K) (n+1):=fun _=>B+1
 have hout:¬U outside:=by
   intro h
   have hB:=(hX outside (closure_inside U outside h)) 0
   unfold outside at hB;grind
 obtain ⟨b0,hb0,_⟩:=interior_anchor U hOpen outside p hout hp
 have hell:∀x y,Closure U x→Closure U y→SegmentInterior U x y→0≤ell x y∧ell x y≤L*distance x y:=by
   intro x y hx hy hs
   have h:=hBudget x y ⟨hx,hy,hs⟩
   exact ⟨h.1,h.2 L hL (fun t ht0 ht1=>(hrho _ (hs t ht0 ht1)).2)⟩
 exact finite_segments_continuum U hOpen p b0 hp hb0 ell L hL hell phi hphi rho (fun x hx=>(hrho x hx).1)
   (segment_budget_local U hOpen rho (fun x hx=>(hrho x hx).1) ell hBudget husc) A B C D hAB hCD hX hPhi z hz
   (finite_segment_oracle_from_networks U hOpen p outside hp hout ell phi z hW)
#print axioms SmartNetworkAugment.network_continuum_N_reverse
end Field
end SmartNetworkAugment
