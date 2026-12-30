
import R04Rank
namespace R04SupportRank
open SyncPauli R04CSS R04Finite R04Rank
def supportedVec {n:Nat}(S:Mask n)(u:Vec n):Prop:=∀i,S i=false→u i=false
def maskCount {n:Nat}(S:Mask n):Nat:=((List.finRange n).filter S).length
def listSupportedVec : {n:Nat}→Mask n→List (Vec n)
 | 0,_=>[fun i=>Fin.elim0 i]
 | _n+1,S=>let tail:=listSupportedVec (fun i=>S i.succ)
   if S 0 then tail.map (consVec false)++tail.map (consVec true) else tail.map (consVec false)
theorem maskCount_succ {n:Nat}(S:Mask (n+1)):maskCount S=(if S 0 then 1 else 0)+maskCount (fun i=>S i.succ):=by
 unfold maskCount
 rw[List.finRange_succ]
 simp only [List.filter_cons,List.filter_map]
 cases h:S 0 <;> simp [Function.comp_def] <;> omega
theorem supportedVec_cons {n:Nat}(S:Mask (n+1))(b:Bool)(v:Vec n):
 supportedVec S (consVec b v)↔(S 0=false→b=false)∧supportedVec (fun i=>S i.succ) v:=by
 constructor
 · intro h
   exact ⟨h 0,fun i hi=>h i.succ hi⟩
 · intro h i hi
   refine Fin.cases ?_ ?_ i hi
   · exact h.1
   · intro j hj;exact h.2 j hj
theorem listSupportedVec_mem {n:Nat}(S:Mask n)(u:Vec n):u∈listSupportedVec S↔supportedVec S u:=by
 induction n with
 | zero=>
   have he:u=(fun i=>Fin.elim0 i):=by funext i;exact Fin.elim0 i
   constructor
   · intro _ i _;exact Fin.elim0 i
   · intro _;rw[he];simp[listSupportedVec]
 | succ n ih=>
   let T:Mask n:=fun i=>S i.succ
   have hT:∀v:Vec n,v∈listSupportedVec T↔supportedVec T v:=ih T
   constructor
   · intro hu
     rw[listSupportedVec] at hu
     change u∈(if S 0 then (listSupportedVec T).map (consVec false)++(listSupportedVec T).map (consVec true) else (listSupportedVec T).map (consVec false)) at hu
     cases hS:S 0
     · simp only [hS,if_false,Bool.false_eq_true] at hu
       obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hu
       exact (supportedVec_cons S false v).mpr ⟨fun _=>rfl,(hT v).mp hv⟩
     · simp only [hS,if_true] at hu
       cases List.mem_append.mp hu with
       | inl hu =>
         obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hu
         exact (supportedVec_cons S false v).mpr ⟨fun _=>rfl,(hT v).mp hv⟩
       | inr hu =>
         obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hu
         exact (supportedVec_cons S true v).mpr ⟨fun he=>Bool.noConfusion (hS.symm.trans he),(hT v).mp hv⟩
   · intro hu
     rw[←consVec_reconstruct u] at hu
     have hh:=(supportedVec_cons S (u 0) (fun i=>u i.succ)).mp hu
     have htail: (fun i=>u i.succ)∈listSupportedVec T:=(hT _).mpr hh.2
     rw[listSupportedVec]
     change u∈(if S 0 then (listSupportedVec T).map (consVec false)++(listSupportedVec T).map (consVec true) else (listSupportedVec T).map (consVec false))
     cases hS:S 0
     · simp only [if_false,Bool.false_eq_true]
       apply List.mem_map.mpr
       refine ⟨fun i=>u i.succ,htail,?_⟩
       rw[←hh.1 hS];exact consVec_reconstruct u
     · simp only [if_true]
       cases hu0:u 0
       · apply List.mem_append.mpr;left;apply List.mem_map.mpr
         refine ⟨fun i=>u i.succ,htail,?_⟩
         rw[←hu0];exact consVec_reconstruct u
       · apply List.mem_append.mpr;right;apply List.mem_map.mpr
         refine ⟨fun i=>u i.succ,htail,?_⟩
         rw[←hu0];exact consVec_reconstruct u
theorem listSupportedVec_nodup {n:Nat}(S:Mask n):(listSupportedVec S).Nodup:=by
 induction n with
 | zero=>simp[listSupportedVec]
 | succ n ih=>
   let T:Mask n:=fun i=>S i.succ
   have ht:(listSupportedVec T).Nodup:=ih T
   rw[listSupportedVec]
   change (if S 0 then (listSupportedVec T).map (consVec false)++(listSupportedVec T).map (consVec true) else (listSupportedVec T).map (consVec false)).Nodup
   have h0:((listSupportedVec T).map (consVec false)).Nodup:=nodup_map_of_injective _ _ ht (fun u v _ _ h=>(consVec_injective false false u v h).2)
   have h1:((listSupportedVec T).map (consVec true)).Nodup:=nodup_map_of_injective _ _ ht (fun u v _ _ h=>(consVec_injective true true u v h).2)
   cases hS:S 0
   · simp only [if_false,Bool.false_eq_true];exact h0
   · simp only [if_true,List.nodup_append]
     refine ⟨h0,h1,?_⟩
     intro u hu v hv h
     obtain ⟨a,_,ha⟩:=List.mem_map.mp hu
     obtain ⟨b,_,hb⟩:=List.mem_map.mp hv
     have he:=ha.trans (h.trans hb.symm)
     exact Bool.noConfusion ((consVec_injective false true a b he).1)
theorem listSupportedVec_length {n:Nat}(S:Mask n):(listSupportedVec S).length=2^maskCount S:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   let T:Mask n:=fun i=>S i.succ
   have hT: (listSupportedVec T).length=2^maskCount T:=ih T
   rw[listSupportedVec,maskCount_succ]
   change (if S 0 then (listSupportedVec T).map (consVec false)++(listSupportedVec T).map (consVec true) else (listSupportedVec T).map (consVec false)).length=2^((if S 0 then 1 else 0)+maskCount T)
   cases hS:S 0
   · simp only [if_false,Bool.false_eq_true,List.length_map,Nat.zero_add,hT]
   · simp only [if_true,List.length_append,List.length_map,hT,Nat.pow_add]
     omega
theorem supported_label_components {n:Nat}(S:Mask n)(u:Label n):Supported S u↔supportedVec S u.1∧supportedVec S u.2:=by
 constructor
 · intro h;exact ⟨fun i hi=>(h i hi).1,fun i hi=>(h i hi).2⟩
 · intro h i hi;exact ⟨h.1 i hi,h.2 i hi⟩
theorem supported_cardinality {n:Nat}(S:Mask n):card (Supported S)=2^(2*maskCount S):=by
 have hh:card (Supported S)=(cross (listSupportedVec S) (listSupportedVec S)).length:=by
   unfold card
   apply enum_length_eq _ _ (elems_nodup _) (cross_nodup _ _ (listSupportedVec_nodup S) (listSupportedVec_nodup S))
   intro u
   rw[mem_elems,cross_mem,listSupportedVec_mem,listSupportedVec_mem,supported_label_components]
 rw[hh,cross_length,listSupportedVec_length,←Nat.pow_add]
 have he:maskCount S+maskCount S=2*maskCount S:=by omega
 rw[he]
theorem supported_rank {n:Nat}(S:Mask n):rank (Supported S)=2*maskCount S:=by
 unfold rank;rw[supported_cardinality,Nat.log2_two_pow]
theorem rank_mono {n:Nat}(P Q:Label n→Prop)(hP:Subspace P)(hQ:Subspace Q)(h:∀x,P x→Q x):rank P≤rank Q:=by
 have hc:=card_mono P Q h
 rw[card_eq_pow_rank P hP,card_eq_pow_rank Q hQ] at hc
 by_cases hh:rank P≤rank Q
 · exact hh
 · have hp:2^rank Q<2^rank P:=Nat.pow_lt_pow_right (by decide) (by omega)
   omega
theorem on_rank_bound {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L):rank (On L S)≤2*maskCount S:=by
 rw[←supported_rank S]
 apply rank_mono _ _ (on_subspace L S hL) ⟨supported_zero S,fun u v hu hv=>supported_add S u v hu hv⟩
 exact fun u h=>h.2
#print axioms supported_cardinality
#print axioms on_rank_bound
end R04SupportRank

