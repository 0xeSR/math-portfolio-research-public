
import R04Finite
namespace R04Rank
open SyncPauli R04CSS R04Finite
set_option maxHeartbeats 1000000
noncomputable def pickLift {n:Nat}(L:Label n→Prop)(A F S:Mask n)
 (hSA:Submask S A)(hAF:Disjoint A F)(u:Label n):Label n:=
 open Classical in
 if h:On (Projected L A F) S u then Classical.choose ((projection_submask_image L A F S hSA hAF u).mpr h)
 else zero
theorem pickLift_spec {n:Nat}(L:Label n→Prop)(A F S:Mask n)(hSA:Submask S A)(hAF:Disjoint A F)
 (u:Label n)(hu:On (Projected L A F) S u):
 On L (unionMask S F) (pickLift L A F S hSA hAF u) ∧ restrict A (pickLift L A F S hSA hAF u)=u:=by
 classical
 unfold pickLift
 rw[dif_pos hu]
 exact Classical.choose_spec ((projection_submask_image L A F S hSA hAF u).mpr hu)
theorem projection_cardinality {n:Nat}(L:Label n→Prop)(A F S:Mask n)
 (hSA:Submask S A)(hAF:Disjoint A F)(hL:Subspace L):
 card (On L (unionMask S F))=card (On (Projected L A F) S)*card (On L F):=by
 symm
 apply product_to_label_card _ _ _ (fun p=>add p.2 (pickLift L A F S hSA hAF p.1))
 · intro a b ha hk hb hl he
   have hxa:=pickLift_spec L A F S hSA hAF a.1 ha
   have hxb:=pickLift_spec L A F S hSA hAF b.1 hb
   have hpa:=fiber_from_kernel L A F S hSA hAF hL _ _ hxa.1 hxa.2 a.2 hk
   have hpb:=fiber_from_kernel L A F S hSA hAF hL _ _ hxb.1 hxb.2 b.2 hl
   have hu:a.1=b.1:=by rw[←hpa.2,←hpb.2,he]
   have heq:add a.2 (pickLift L A F S hSA hAF a.1)=add b.2 (pickLift L A F S hSA hAF a.1):=by rwa[←hu] at he
   have hk':a.2=b.2:=by
     have hh:=congrArg (fun z=>add z (pickLift L A F S hSA hAF a.1)) heq
     rw[add_cancel,add_cancel] at hh;exact hh
   exact Prod.ext hu hk'
 · intro z
   constructor
   · intro hz
     let u:=restrict A z
     have hu:On (Projected L A F) S u:=(projection_submask_image L A F S hSA hAF u).mp ⟨z,hz,rfl⟩
     let x:=pickLift L A F S hSA hAF u
     have hxs:=pickLift_spec L A F S hSA hAF u hu
     let k:=add z x
     have hk:On L F k:=(projection_fiber_translation L A F S hSA hAF hL x u hxs.1 hxs.2 z).mp ⟨hz,rfl⟩
     exact ⟨u,k,hu,hk,add_cancel z x⟩
   · rintro ⟨u,k,hu,hk,rfl⟩
     have hxs:=pickLift_spec L A F S hSA hAF u hu
     exact (fiber_from_kernel L A F S hSA hAF hL _ _ hxs.1 hxs.2 k hk).1
theorem filter_partition_length {α:Type}(p:α→Bool)(l:List α):
 (l.filter (fun x=> ! p x)).length+(l.filter p).length=l.length:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>
   simp only [List.filter_cons,List.length_cons]
   cases h:p x <;> simp_all <;> omega
theorem card_partition_bool {n:Nat}(P:Label n→Prop)(f:Label n→Bool):
 card (fun u=>P u∧f u=false)+card (fun u=>P u∧f u=true)=card P:=by
 have h0:card (fun u=>P u∧f u=false)=((elems P).filter (fun u=> !f u)).length:=by
   unfold card
   apply enum_length_eq _ _ (elems_nodup _) (List.Pairwise.filter _ (elems_nodup P))
   intro u;rw[mem_elems,List.mem_filter,mem_elems];simp
 have h1:card (fun u=>P u∧f u=true)=((elems P).filter f).length:=by
   unfold card
   apply enum_length_eq _ _ (elems_nodup _) (List.Pairwise.filter _ (elems_nodup P))
   intro u;rw[mem_elems,List.mem_filter,mem_elems]
 rw[h0,h1,filter_partition_length]
 rfl
def LinearBit {n:Nat}(f:Label n→Bool):Prop:=f zero=false∧∀x y,f (add x y)=(f x != f y)
theorem bit_kernel_subspace {n:Nat}(P:Label n→Prop)(hP:Subspace P)(f:Label n→Bool)(hf:LinearBit f):
 Subspace (fun x=>P x∧f x=false):=by
 refine ⟨⟨hP.1,hf.1⟩,?_⟩
 intro x y hx hy
 refine ⟨hP.2 x y hx.1 hy.1,?_⟩
 rw[hf.2,hx.2,hy.2];rfl
theorem bit_fibers_equal {n:Nat}(P:Label n→Prop)(hP:Subspace P)(f:Label n→Bool)(hf:LinearBit f)
 (v:Label n)(hv:P v)(hfv:f v=true):
 card (fun x=>P x∧f x=false)=card (fun x=>P x∧f x=true):=by
 apply card_bijection _ _ (fun x=>add x v)
 · intro a b _ _ he
   have h:=congrArg (fun x=>add x v) he
   rw[add_cancel,add_cancel] at h;exact h
 · intro b;constructor
   · intro hb
     refine ⟨add b v,⟨hP.2 b v hb.1 hv,?_⟩,add_cancel b v⟩
     rw[hf.2,hb.2,hfv];rfl
   · rintro ⟨a,ha,rfl⟩
     refine ⟨hP.2 a v ha.1 hv,?_⟩
     rw[hf.2,ha.2,hfv];rfl
theorem bit_halving {n:Nat}(P:Label n→Prop)(hP:Subspace P)(f:Label n→Bool)(hf:LinearBit f)
 (v:Label n)(hv:P v)(hfv:f v=true):
 card P=2*card (fun x=>P x∧f x=false):=by
 have h:=card_partition_bool P f
 have he:=bit_fibers_equal P hP f hf v hv hfv
 rw[←he] at h
 omega
theorem nonzero_linear_bit {n:Nat}(v:Label n)(hv:v≠zero):∃f:Label n→Bool,LinearBit f∧f v=true:=by
 classical
 by_cases h1:∃i,v.1 i=true
 · obtain ⟨i,hi⟩:=h1
   exact ⟨fun x=>x.1 i,⟨rfl,fun _ _=>rfl⟩,hi⟩
 · by_cases h2:∃i,v.2 i=true
   · obtain ⟨i,hi⟩:=h2
     exact ⟨fun x=>x.2 i,⟨rfl,fun _ _=>rfl⟩,hi⟩
   · exfalso
     apply hv
     apply label_ext <;> intro i
     · change v.1 i=false
       cases hi:v.1 i
       · rfl
       · exact False.elim (h1 ⟨i,hi⟩)
     · change v.2 i=false
       cases hi:v.2 i
       · rfl
       · exact False.elim (h2 ⟨i,hi⟩)
theorem subspace_cardinality_power {n:Nat}(P:Label n→Prop)(hP:Subspace P):
 ∃r:Nat,card P=2^r:=by
 classical
 have aux:∀m:Nat,∀P:Label n→Prop,Subspace P→card P=m→∃r:Nat,card P=2^r:=by
   intro m
   induction m using Nat.strongRecOn with
   | ind m ih =>
     intro W hW hcard
     by_cases h:∀x,W x→x=zero
     · have he:card W=card (fun x=>x=(zero:Label n)):=card_eq _ _ (fun x=>⟨h x,fun hx=>hx.symm ▸ hW.1⟩)
       rw[card_singleton] at he
       exact ⟨0,he⟩
     · have hNZ:∃x,W x∧x≠zero:=by
         by_cases hh:∃x,W x∧x≠zero
         · exact hh
         · exfalso;apply h;intro x hx
           by_cases he:x=zero
           · exact he
           · exact False.elim (hh ⟨x,hx,he⟩)
       obtain ⟨v,hv,hv0⟩:=hNZ
       obtain ⟨f,hf,hfv⟩:=nonzero_linear_bit v hv0
       let K:=fun x=>W x∧f x=false
       have hK:Subspace K:=bit_kernel_subspace W hW f hf
       have hHalf:card W=2*card K:=bit_halving W hW f hf v hv hfv
       have hKpos:0<card K:=card_positive K zero hK.1
       have hKsmall:card K<m:=by omega
       obtain ⟨r,hr⟩:=ih (card K) hKsmall K hK rfl
       refine ⟨r+1,?_⟩
       rw[hHalf,hr,Nat.pow_succ];omega
 exact aux (card P) P hP rfl
noncomputable def rank {n:Nat}(P:Label n→Prop):Nat:=(card P).log2
theorem card_eq_pow_rank {n:Nat}(P:Label n→Prop)(hP:Subspace P):card P=2^(rank P):=by
 obtain ⟨r,hr⟩:=subspace_cardinality_power P hP
 unfold rank
 rw[hr,Nat.log2_two_pow]
theorem rank_mul {n m k:Nat}(P:Label n→Prop)(Q:Label m→Prop)(R:Label k→Prop)
 (hP:Subspace P)(hQ:Subspace Q)(_hR:Subspace R)(h:card R=card P*card Q):
 rank R=rank P+rank Q:=by
 have hp:=card_eq_pow_rank P hP
 have hq:=card_eq_pow_rank Q hQ
 unfold rank at *
 rw[h,hp,hq,←Nat.pow_add,Nat.log2_two_pow,Nat.log2_two_pow,Nat.log2_two_pow]
theorem rank_projection {n:Nat}(L:Label n→Prop)(A F S:Mask n)(hSA:Submask S A)(hAF:Disjoint A F)(hL:Subspace L):
 rank (On L (unionMask S F))=rank (On (Projected L A F) S)+rank (On L F):=by
 apply rank_mul
 · exact on_subspace _ _ (projected_subspace L A F hL)
 · exact on_subspace _ _ hL
 · exact on_subspace _ _ hL
 · exact projection_cardinality L A F S hSA hAF hL
theorem rank_on_projection_difference {n:Nat}(L:Label n→Prop)(A F S:Mask n)(hSA:Submask S A)(hAF:Disjoint A F)(hL:Subspace L):
 rank (On L (unionMask S F))-rank (On L F)=rank (On (Projected L A F) S):=by
 have h:=rank_projection L A F S hSA hAF hL
 omega
#print axioms projection_cardinality
#print axioms subspace_cardinality_power
#print axioms rank_projection
end R04Rank

