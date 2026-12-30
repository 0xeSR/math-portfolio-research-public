
import R04ClassicalSecret
namespace R04KingPawn
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret
set_option maxHeartbeats 1500000
def kingPawn (i:Fin 5):Mask 6:=fun j=>decide (j=0∨j=i.succ)
def kingTwo (i k:Fin 5):Mask 6:=fun j=>decide (j=0∨j=i.succ∨j=k.succ)
def fourPawns (i:Fin 5):Mask 6:=compMask (kingPawn i)
def goodPatterns : List (Mask 6):=
 (List.finRange 5).flatMap (fun i=>((List.finRange 5).filter (fun j=>i<j)).map (kingTwo i)) ++
 (List.finRange 5).map fourPawns
theorem good_patterns_count:goodPatterns.length=15:=by decide
theorem kingTwo_comm (i j:Fin 5):kingTwo i j=kingTwo j i:=by
 funext k;unfold kingTwo;grind
theorem kingTwo_mem (i j:Fin 5)(h:i≠j):kingTwo i j∈goodPatterns:=by
 unfold goodPatterns
 apply List.mem_append.mpr
 left
 by_cases hlt:i<j
 · exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,of_decide_eq_true (by simp[hlt])⟩,rfl⟩⟩
 · have hlt':j<i:=by omega
   rw[kingTwo_comm i j]
   exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,of_decide_eq_true (by simp[hlt'])⟩,rfl⟩⟩
theorem fourPawns_mem (i:Fin 5):fourPawns i∈goodPatterns:=by
 unfold goodPatterns
 exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
theorem fourPawns_comp (i:Fin 5):compMask (fourPawns i)=kingPawn i:=comp_comp _
def AtEq {n:Nat}(x y:Label n)(i:Fin n):Prop:=x.1 i=y.1 i∧x.2 i=y.2 i
theorem restricted_eq_at {n:Nat}(S:Mask n)(x y:Label n)(i:Fin n)(hi:S i=true)(h:restrict S x=restrict S y):AtEq x y i:=by
 have h1:=congrArg (fun z:Label n=>z.1 i) h
 have h2:=congrArg (fun z:Label n=>z.2 i) h
 change (S i && x.1 i)=(S i && y.1 i) at h1
 change (S i && x.2 i)=(S i && y.2 i) at h2
 rw[hi] at h1 h2;exact ⟨h1,h2⟩
theorem restrict_eq_from_at {n:Nat}(S:Mask n)(x y:Label n)(h:∀i,S i=true→AtEq x y i):restrict S x=restrict S y:=by
 apply label_ext
 · intro i
   change (S i && x.1 i)=(S i && y.1 i)
   cases hi:S i
   · rfl
   · rw[(h i hi).1]
 · intro i
   change (S i && x.2 i)=(S i && y.2 i)
   cases hi:S i
   · rfl
   · rw[(h i hi).2]
theorem kingPawn_at_iff (x y:Label 6)(i:Fin 5):
 restrict (kingPawn i) x=restrict (kingPawn i) y ↔ AtEq x y 0∧AtEq x y i.succ:=by
 constructor
 · intro h
   exact ⟨restricted_eq_at _ x y 0 (by simp[kingPawn]) h,restricted_eq_at _ x y i.succ (by simp[kingPawn]) h⟩
 · intro h
   apply restrict_eq_from_at
   intro j hj
   unfold kingPawn at hj
   have he:j=0∨j=i.succ:=of_decide_eq_true hj
   cases he with
   | inl he=>rw[he];exact h.1
   | inr he=>rw[he];exact h.2
theorem kingTwo_at_iff (x y:Label 6)(i j:Fin 5):
 restrict (kingTwo i j) x=restrict (kingTwo i j) y ↔ AtEq x y 0∧AtEq x y i.succ∧AtEq x y j.succ:=by
 constructor
 · intro h
   exact ⟨restricted_eq_at _ x y 0 (by simp[kingTwo]) h,restricted_eq_at _ x y i.succ (by simp[kingTwo]) h,
    restricted_eq_at _ x y j.succ (by simp[kingTwo]) h⟩
 · intro h
   apply restrict_eq_from_at
   intro k hk
   unfold kingTwo at hk
   have he:k=0∨k=i.succ∨k=j.succ:=of_decide_eq_true hk
   rcases he with he|he|he <;> rw[he]
   · exact h.1
   · exact h.2.1
   · exact h.2.2
def triple {n:Nat}(x q p:Label n):Label n:=add (add x q) p
theorem triple_involutive {n:Nat}(x q p:Label n):triple (triple x q p) q p=x:=by
 unfold triple
 rw[add_assoc (add x q) p q,add_comm p q,←add_assoc (add x q) q p,add_cancel,add_cancel]
theorem triple_outcome {n:Nat}(x q p:Label n)(i:Fin n)(h:AtEq x q i):AtEq (triple x q p) p i:=by
 unfold triple AtEq at *
 constructor
 · change ((x.1 i != q.1 i) != p.1 i)=p.1 i;rw[h.1]
   cases q.1 i <;> cases p.1 i <;> rfl
 · change ((x.2 i != q.2 i) != p.2 i)=p.2 i;rw[h.2]
   cases q.2 i <;> cases p.2 i <;> rfl
theorem atEq_trans {n:Nat}(x y z:Label n)(i:Fin n)(h1:AtEq x y i)(h2:AtEq y z i):AtEq x z i:=⟨h1.1.trans h2.1,h1.2.trans h2.2⟩
theorem atEq_symm {n:Nat}(x y:Label n)(i:Fin n)(h:AtEq x y i):AtEq y x i:=⟨h.1.symm,h.2.symm⟩
theorem triple_affine {n:Nat}(K:Label n→Prop)(hK:Subspace K)(c x q p:Label n)(i:Fin n)
 (hx:K x∧AtEq x c i)(hq:K q∧AtEq q c i)(hp:K p∧AtEq p c i):
 K (triple x q p)∧AtEq (triple x q p) c i:=by
 exact ⟨hK.2 _ _ (hK.2 _ _ hx.1 hq.1) hp.1,atEq_trans _ _ _ i (triple_outcome x q p i (atEq_trans x c q i hx.2 (atEq_symm q c i hq.2))) hp.2⟩
def KingFiber (K:Label 6→Prop)(c:Label 6)(x:Label 6):Prop:=K x∧AtEq x c 0
def PawnFiber (K:Label 6→Prop)(c:Label 6)(i:Fin 5)(x:Label 6):Prop:=KingFiber K c x∧AtEq x c i.succ
def LocalFiber (K:Label 6→Prop)(c:Label 6)(i:Fin 5)(a b:Bool)(x:Label 6):Prop:=
 KingFiber K c x∧x.1 i.succ=a∧x.2 i.succ=b
theorem pawn_gets_match (K:Label 6→Prop)(c:Label 6)(i:Fin 5)(h:Image K (kingPawn i) (restrict (kingPawn i) c)):
 ∃x,PawnFiber K c i x:=by
 obtain ⟨x,hx,he⟩:=h
 have hh:=(kingPawn_at_iff x c i).mp he
 exact ⟨x,⟨⟨hx,hh.1⟩,hh.2⟩⟩
theorem local_fiber_card_bound (K:Label 6→Prop)(hK:Subspace K)(c:Label 6)(i:Fin 5)
 (p:Label 6)(hp:PawnFiber K c i p)(a b:Bool):card (LocalFiber K c i a b)≤card (PawnFiber K c i):=by
 classical
 by_cases h:∃q,LocalFiber K c i a b q
 · obtain ⟨q,hq⟩:=h
   have he:card (LocalFiber K c i a b)=card (PawnFiber K c i):=by
     apply card_bijection _ _ (fun x=>triple x q p)
     · intro x y _ _ h
       have hh:=congrArg (fun z=>triple z q p) h
       rw[triple_involutive,triple_involutive] at hh;exact hh
     · intro x;constructor
       · intro hx
         refine ⟨triple x q p,?_ ,triple_involutive x q p⟩
         refine ⟨triple_affine K hK c x q p 0 hx.1 hq.1 hp.1,?_⟩
         have hh:AtEq x p i.succ:=atEq_trans _ _ _ _ hx.2 (atEq_symm _ _ _ hp.2)
         have hAt:=triple_outcome x p q i.succ hh
         have hswap:triple x q p=triple x p q:=by unfold triple;rw[add_assoc,add_assoc,add_comm q p]
         rw[hswap]
         exact ⟨hAt.1.trans hq.2.1,hAt.2.trans hq.2.2⟩
       · rintro ⟨y,hy,rfl⟩
         refine ⟨triple_affine K hK c y q p 0 hy.1 hq.1 hp.1,?_⟩
         have he:AtEq y q i.succ:=⟨hy.2.1.trans hq.2.1.symm,hy.2.2.trans hq.2.2.symm⟩
         exact atEq_trans _ _ _ _ (triple_outcome y q p i.succ he) hp.2
   omega
 · have hh:card (LocalFiber K c i a b)=0:=by
     unfold card
     have he:elems (LocalFiber K c i a b)=[]:=by
       cases hl:elems (LocalFiber K c i a b) with
       | nil=>rfl
       | cons v vs =>
         exfalso
         apply h
         exact ⟨v,(mem_elems _ _).mp (by rw[hl];simp)⟩
     rw[he];rfl
   omega
theorem king_fiber_four_partition (K:Label 6→Prop)(c:Label 6)(i:Fin 5):
 card (KingFiber K c)=card (LocalFiber K c i false false)+card (LocalFiber K c i false true)+
 card (LocalFiber K c i true false)+card (LocalFiber K c i true true):=by
 have h:=card_partition_bool (KingFiber K c) (fun x=>x.1 i.succ)
 have h0:=card_partition_bool (fun x=>KingFiber K c x∧x.1 i.succ=false) (fun x=>x.2 i.succ)
 have h1:=card_partition_bool (fun x=>KingFiber K c x∧x.1 i.succ=true) (fun x=>x.2 i.succ)
 have e00:card (fun x=>(KingFiber K c x∧x.1 i.succ=false)∧x.2 i.succ=false)=card (LocalFiber K c i false false):=by apply card_eq;intro x;unfold LocalFiber;grind
 have e01:card (fun x=>(KingFiber K c x∧x.1 i.succ=false)∧x.2 i.succ=true)=card (LocalFiber K c i false true):=by apply card_eq;intro x;unfold LocalFiber;grind
 have e10:card (fun x=>(KingFiber K c x∧x.1 i.succ=true)∧x.2 i.succ=false)=card (LocalFiber K c i true false):=by apply card_eq;intro x;unfold LocalFiber;grind
 have e11:card (fun x=>(KingFiber K c x∧x.1 i.succ=true)∧x.2 i.succ=true)=card (LocalFiber K c i true true):=by apply card_eq;intro x;unfold LocalFiber;grind
 rw[e00,e01] at h0
 rw[e10,e11] at h1
 omega
theorem one_pawn_quarter (K:Label 6→Prop)(hK:Subspace K)(c:Label 6)(i:Fin 5)
 (h:Image K (kingPawn i) (restrict (kingPawn i) c)):
 card (KingFiber K c)≤4*card (PawnFiber K c i):=by
 obtain ⟨p,hp⟩:=pawn_gets_match K c i h
 have h0:=local_fiber_card_bound K hK c i p hp false false
 have h1:=local_fiber_card_bound K hK c i p hp false true
 have h2:=local_fiber_card_bound K hK c i p hp true false
 have h3:=local_fiber_card_bound K hK c i p hp true true
 have hpart:=king_fiber_four_partition K c i
 omega
theorem pair_fibers_disjoint (K:Label 6→Prop)(c:Label 6)(i j:Fin 5)
 (h:¬Image K (kingTwo i j) (restrict (kingTwo i j) c)):
 ∀x,PawnFiber K c i x→¬PawnFiber K c j x:=by
 intro x hi hj
 apply h
 exact ⟨x,hi.1.1,(kingTwo_at_iff x c i j).mpr ⟨hi.1.2,hi.2,hj.2⟩⟩
theorem five_pawn_collision_impossible (K:Label 6→Prop)(hK:Subspace K)(c:Label 6)
 (hSingles:∀i:Fin 5,Image K (kingPawn i) (restrict (kingPawn i) c))
 (hPairs:∀i j:Fin 5,i≠j→¬Image K (kingTwo i j) (restrict (kingTwo i j) c)):False:=by
 obtain ⟨p,hp⟩:=pawn_gets_match K c 0 (hSingles 0)
 have hDpos:0<card (KingFiber K c):=card_positive _ p hp.1
 let ls:List (Label 6):=(List.finRange 5).flatMap fun i=>elems (PawnFiber K c i)
 have hN:ls.Nodup:=by
   unfold ls
   apply nodup_flatMap_of_disjoint _ _ (List.nodup_finRange 5)
   · intro i _;exact elems_nodup _
   · intro i j _ _ hij x hx hj
     exact pair_fibers_disjoint K c i j (hPairs i j hij) x ((mem_elems _ _).mp hx) ((mem_elems _ _).mp hj)
 have hBound:ls.length≤card (KingFiber K c):=by
   apply List.Nodup.length_le_of_subset hN
   intro x hx
   obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hx
   exact (mem_elems _ _).mpr ((mem_elems _ _).mp hi).1
 have hlen:ls.length=card (PawnFiber K c 0)+card (PawnFiber K c 1)+card (PawnFiber K c 2)+card (PawnFiber K c 3)+card (PawnFiber K c 4):=by
   unfold ls
   rw[List.length_flatMap]
   have hlist:List.finRange 5=[0,1,2,3,4]:=by decide
   rw[hlist]
   simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,card]
   omega
 have h0:=one_pawn_quarter K hK c 0 (hSingles 0)
 have h1:=one_pawn_quarter K hK c 1 (hSingles 1)
 have h2:=one_pawn_quarter K hK c 2 (hSingles 2)
 have h3:=one_pawn_quarter K hK c 3 (hSingles 3)
 have h4:=one_pawn_quarter K hK c 4 (hSingles 4)
 omega
theorem sum_bound_by_length {α:Type}(l:List α)(f:α→Int)(h:∀x,x∈l→f x≤1):
 (l.map f).sum≤(l.length:Int):=by
 induction l with
 | nil=>simp
 | cons x xs ih=>
   have hx:=h x (by simp)
   have hs:=ih (fun y hy=>h y (List.mem_cons.mpr (Or.inr hy)))
   simp only[List.map_cons,List.sum_cons,List.length_cons]
   omega
theorem sum_defect {α:Type}(l:List α)(f:α→Int)(h:∀x,x∈l→f x≤1)(x:α)(hx:x∈l)(hDef:f x≤0):
 (l.map f).sum≤(l.length:Int)-1:=by
 induction l with
 | nil=>simp at hx
 | cons y l ih=>
   simp only[List.map_cons,List.sum_cons,List.length_cons]
   have hy:=h y (by simp)
   have ht:∀z,z∈l→f z≤1:=fun z hz=>h z (List.mem_cons.mpr (Or.inr hz))
   cases List.mem_cons.mp hx with
   | inl he=>
     subst y
     have hh:=sum_bound_by_length l f ht
     omega
   | inr hx=>
     have hh:=ih ht hx
     omega
theorem bit_score_king_pawn (K:Label 6→Prop)(hK:Subspace K)(c:Label 6):
 bitScore K c goodPatterns≤14:=by
 classical
 unfold bitScore
 let f:=fun S:Mask 6=>learnedBit K c S-learnedBit K c (compMask S)
 change (goodPatterns.map f).sum≤14
 have hle:∀S,S∈goodPatterns→f S≤1:=fun S _=>by
   have h1:=learnedBit_le_one K c S
   have h2:=learnedBit_nonnegative K c (compMask S)
   unfold f;omega
 by_cases hb:(goodPatterns.map f).sum≤14
 · exact hb
 · exfalso
   have hEq:∀S,S∈goodPatterns→f S=1:=by
     intro S hS
     by_cases h:f S=1
     · exact h
     · have hd:f S≤0:=by have hh:=hle S hS;omega
       have hm:=sum_defect goodPatterns f hle S hS hd
       rw[good_patterns_count] at hm;omega
   have hLea:∀S,S∈goodPatterns→learnedBit K c S=1∧learnedBit K c (compMask S)=0:=by
     intro S hS
     have h:=hEq S hS
     have h0:=learnedBit_nonnegative K c S
     have h1:=learnedBit_le_one K c S
     have h2:=learnedBit_nonnegative K c (compMask S)
     unfold f at h
     omega
   apply five_pawn_collision_impossible K hK c
   · intro i
     have h:learnedBit K c (compMask (fourPawns i))=0:=(hLea _ (fourPawns_mem i)).2
     rw[fourPawns_comp] at h
     exact (learnedBit_zero K c (kingPawn i)).mp h
   · intro i j hij
     exact (learnedBit_one K c (kingTwo i j)).mp (hLea _ (kingTwo_mem i j hij)).1
theorem css_king_pawn_rank_bound (U V:Label 6→Prop)(hU:Subspace U)(hV:Subspace V)
 (hOrth:∀u v,U u→V v→pairing u v=false):
 (goodPatterns.map (fun S=>cssEntropyRank U V S-cssEntropyRank U V (compMask S))).sum
 ≤14*(2*6-(rank U:Int)-(rank V:Int)):=by
 have h:=access_score_bound (orth V) U (orth_subspace V) hU (css_orth_contains_U U V hOrth) goodPatterns 14
   (fun K hK c _=>bit_score_king_pawn K hK c)
 unfold accessScore at h
 have hm:goodPatterns.map (fun S=>cssEntropyRank U V S-cssEntropyRank U V (compMask S))=
   goodPatterns.map (fun S=>infoRank (orth V) U S-infoRank (orth V) U (compMask S)):=by
   apply List.map_congr_left
   intro S _;exact css_entropy_to_classical_access U V S hU hV
 rw[hm]
 have hr:=orth_rank V hV
 omega
#print axioms five_pawn_collision_impossible
#print axioms bit_score_king_pawn
#print axioms css_king_pawn_rank_bound

def emptyMask {n:Nat}:Mask n:=fun _=>false
theorem empty_support_zero {n:Nat}(u:Label n):Supported emptyMask u↔u=zero:=by
 constructor
 · intro h;apply label_ext <;> intro i
   · exact (h i rfl).1
   · exact (h i rfl).2
 · rintro rfl;exact supported_zero _
theorem mask_count_empty (n:Nat):maskCount (emptyMask (n:=n))=0:=by
 unfold maskCount emptyMask
 have he:((List.finRange n).filter (fun _=>false))=[]:=by
   apply List.eq_nil_iff_forall_not_mem.mpr
   intro x hx;exact Bool.noConfusion ((List.mem_filter.mp hx).2)
 rw[he];rfl
theorem on_empty_rank {n:Nat}(P:Label n→Prop)(hP:Subspace P):rank (On P emptyMask)=0:=by
 have he:card (On P emptyMask)=card (fun x:Label n=>x=zero):=card_eq _ _ (fun x=>by
   constructor
   · intro h;exact (empty_support_zero x).mp h.2
   · rintro rfl;exact ⟨hP.1,supported_zero _⟩)
 unfold rank
 rw[he,card_singleton]
 decide
theorem comp_empty_full (n:Nat):compMask (emptyMask (n:=n))=fullMask:=rfl
theorem css_empty_entropy {n:Nat}(U V:Label n→Prop)(hU:Subspace U)(hV:Subspace V):
 cssEntropyRank U V emptyMask=0:=by
 unfold cssEntropyRank
 rw[mask_count_empty,cssOn_rank U V emptyMask hU hV,on_empty_rank U hU,on_empty_rank V hV]
 omega
theorem css_full_entropy {n:Nat}(U V:Label n→Prop)(hU:Subspace U)(hV:Subspace V):
 cssEntropyRank U V fullMask=2*(n:Int)-(rank U:Int)-(rank V:Int):=by
 unfold cssEntropyRank
 rw[mask_count_full,cssOn_rank U V fullMask hU hV,rank_on_full U,rank_on_full V]
 omega
noncomputable def routerRankNumerator (U V:Label 6→Prop):Int:=
 (goodPatterns.map (fun S=>cssEntropyRank U V S-cssEntropyRank U V (compMask S))).sum+
 14*(cssEntropyRank U V emptyMask-cssEntropyRank U V (compMask emptyMask))
theorem css_router_rank_nonpositive (U V:Label 6→Prop)(hU:Subspace U)(hV:Subspace V)
 (hOrth:∀u v,U u→V v→pairing u v=false):
 routerRankNumerator U V≤0:=by
 have h:=css_king_pawn_rank_bound U V hU hV hOrth
 unfold routerRankNumerator
 rw[css_empty_entropy U V hU hV,comp_empty_full,css_full_entropy U V hU hV]
 omega
#print axioms css_router_rank_nonpositive
end R04KingPawn

