import R04ErasureRank
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04AverageErasure
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04Multiblock R04Reindex R04ErasureRank R04KingPawn
noncomputable def blockUnion {n:Nat}:List (Block n)→Mask n
 |[]=>emptyMask
 |b::bs=>unionMask (blockRange b) (blockUnion bs)
theorem choices_cover {n:Nat}(bs:List (Block n))(rs:List (Mask n×Mask n))(hR:rs∈allChoices bs):
 unionMask (Bunion rs) (Eunion rs)=blockUnion bs:=by
 induction bs generalizing rs with
 |nil=>
   have h:rs=[]:=by simpa[allChoices] using hR
   subst rs
   simp[Bunion,Eunion,blockUnion,empty_union]
 |cons b bs ih=>
   obtain ⟨S,hS,tail,ht,rfl⟩:=(allChoices_cons_mem b bs rs).mp hR
   have h:=ih tail ht
   have hPair:unionMask (choosePair b S).1 (choosePair b S).2=blockRange b:=(liftMask_comp_partition b.e b.injective S).1
   funext i
   have h1:=congrFun h i
   have h2:=congrFun hPair i
   simp only[blockUnion,Bunion,Eunion,unionMask] at * 
   rw[←h1,←h2]
   cases (choosePair b S).1 i <;> cases (choosePair b S).2 i <;>
     cases Bunion tail i <;> cases Eunion tail i <;> rfl
theorem choices_complement {n:Nat}(bs:List (Block n))(hD:BlocksDisjoint bs)
 (hCover:blockUnion bs=fullMask)(rs:List (Mask n×Mask n))(hR:rs∈allChoices bs):
 compMask (Eunion rs)=Bunion rs:=by
 have hC:=choices_cover bs rs hR
 rw[hCover] at hC
 have hD':=choices_disjoint_aggregates bs hD rs hR
 funext i
 have h:=congrFun hC i
 change (Bunion rs i || Eunion rs i)=true at h
 have hD'' : Bunion rs i=true→Eunion rs i=false:=hD' i
 unfold compMask
 cases hb:Bunion rs i <;> cases he:Eunion rs i <;> simp_all
theorem sum_map_nat_int {α:Type}(l:List α)(f:α→Nat):
 (((l.map f).sum:Nat):Int)=(l.map (fun x=>(f x:Int))).sum:=by
 induction l with
 |nil=>rfl
 |cons a l ih=>simp only[List.map_cons,List.sum_cons,Int.natCast_add,ih]
theorem sum_constant_contrast {α:Type}(l:List α)(f g:α→Int)(r:Int)
 (h:∀x∈l,f x=r-g x): (l.map f).sum=(l.length:Int)*r-(l.map g).sum:=by
 induction l with
 |nil=>simp
 |cons a l ih=>
   have h1:=h a (by simp)
   have h2:=ih (fun x hx=>h x (by simp[hx]))
   simp only[List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
   rw[h1,h2,Int.add_mul,Int.one_mul]
   omega
theorem all_block_mean_logical_rank {n:Nat}(G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)
 (bs:List (Block n))(hD:BlocksDisjoint bs)(hCover:blockUnion bs=fullMask):
 (allChoices bs).length*(n-rank G)≤
 ((allChoices bs).map (fun rs=>erasedLogicalRank G (Eunion rs))).sum:=by
 have hRank:=rank_on_isotropic_bound G fullMask hG hIso
 rw[rank_on_full,mask_count_full] at hRank
 have h:=all_block_router_rank_nonpositive G hG hIso bs hD
 unfold globalRankNumerator at h
 have hSum:=sum_constant_contrast (allChoices bs)
  (fun rs=>(erasedLogicalRank G (Eunion rs):Int))
  (fun rs=>entropyRank G (Bunion rs)-entropyRank G (Eunion rs)) (n-rank G) (by
    intro rs hrs
    rw[erasedLogicalRank_formula G _ hG hIso,choices_complement bs hD hCover rs hrs]
    omega)
 rw[←sum_map_nat_int,←Int.ofNat_sub hRank] at hSum
 have he:((allChoices bs).length:Int)*((n-rank G:Nat):Int)=
   (((allChoices bs).length*(n-rank G):Nat):Int):=by simp
 rw[he] at hSum
 omega
theorem choices_length {n:Nat}(bs:List (Block n)):(allChoices bs).length=29^bs.length:=by
 induction bs with
 |nil=>rfl
 |cons b bs ih=>
   unfold allChoices
   rw[List.length_flatMap]
   simp only[List.length_map]
   have hLen:∀l:List (Mask 6),(l.map (fun _=>(allChoices bs).length)).sum=l.length*(allChoices bs).length:=by
     intro l
     induction l with
     |nil=>simp
     |cons a l ih=>simp only[List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul];omega
   rw[hLen,patterns29_length,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]
#print axioms choices_cover
#print axioms choices_complement
#print axioms sum_map_nat_int
#print axioms sum_constant_contrast
#print axioms all_block_mean_logical_rank
#print axioms choices_length
end R04AverageErasure
