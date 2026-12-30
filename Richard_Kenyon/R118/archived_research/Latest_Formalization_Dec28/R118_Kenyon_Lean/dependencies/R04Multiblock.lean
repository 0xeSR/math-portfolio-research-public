
import R04Reindex
namespace R04Multiblock
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04KingPawn R04Reindex
set_option maxHeartbeats 2000000
theorem union_assoc {n:Nat}(A B C:Mask n):unionMask (unionMask A B) C=unionMask A (unionMask B C):=by
 funext i;unfold unionMask;cases A i <;> cases B i <;> cases C i <;> rfl
theorem union_comm {n:Nat}(A B:Mask n):unionMask A B=unionMask B A:=by
 funext i;unfold unionMask;cases A i <;> cases B i <;> rfl
theorem union_empty {n:Nat}(A:Mask n):unionMask A emptyMask=A:=by
 funext i;unfold unionMask emptyMask;cases A i <;> rfl
theorem empty_union {n:Nat}(A:Mask n):unionMask emptyMask A=A:=by rw[union_comm,union_empty]
theorem disjoint_symm {n:Nat}(A B:Mask n)(h:Disjoint A B):Disjoint B A:=by
 intro i hi
 cases he:A i
 · rfl
 · have hh:=h i he;rw[hi] at hh;contradiction
theorem disjoint_union_right {n:Nat}(A B C:Mask n)(hB:Disjoint A B)(hC:Disjoint A C):Disjoint A (unionMask B C):=by
 intro i hi;unfold unionMask;rw[hB i hi,hC i hi];rfl
theorem disjoint_union_left {n:Nat}(A B C:Mask n)(hA:Disjoint A C)(hB:Disjoint B C):Disjoint (unionMask A B) C:=
 disjoint_symm C _ (disjoint_union_right C A B (disjoint_symm A C hA) (disjoint_symm B C hB))
theorem disjoint_mono_right {n:Nat}(A B C:Mask n)(h:Disjoint A C)(hBC:Submask B C):Disjoint A B:=by
 intro i hi
 have hh:=h i hi
 cases hb:B i
 · rfl
 · have hc:=hBC i hb;rw[hh] at hc;contradiction
theorem disjoint_mono_left {n:Nat}(A B C:Mask n)(h:Disjoint C B)(hAC:Submask A C):Disjoint A B:=
 disjoint_symm B A (disjoint_mono_right B A C (disjoint_symm C B h) hAC)
theorem disjoint_empty_right {n:Nat}(A:Mask n):Disjoint A emptyMask:=fun _ _=>rfl
theorem disjoint_empty_left {n:Nat}(A:Mask n):Disjoint emptyMask A:=disjoint_symm A _ (disjoint_empty_right A)
structure Block (n:Nat) where
 e:Fin 6→Fin n
 injective:Injective e
noncomputable def blockRange {n:Nat}(b:Block n):Mask n:=indexRange b.e
def BlocksDisjoint {n:Nat}(bs:List (Block n)):Prop:=bs.Pairwise (fun a b=>Disjoint (blockRange a) (blockRange b))
def patterns29:List (Mask 6):=goodPatterns++List.replicate 14 emptyMask
theorem patterns29_length:patterns29.length=29:=by unfold patterns29;rw[List.length_append,good_patterns_count,List.length_replicate]
noncomputable def choosePair {n:Nat}(b:Block n)(S:Mask 6):Mask n×Mask n:=(liftMask b.e S,liftMask b.e (compMask S))
noncomputable def allChoices {n:Nat}:List (Block n)→List (List (Mask n×Mask n))
 | []=>[[]]
 | b::bs=>patterns29.flatMap fun S=>(allChoices bs).map fun rs=>choosePair b S::rs
def Bunion {n:Nat}:List (Mask n×Mask n)→Mask n
 | []=>emptyMask
 | r::rs=>unionMask r.1 (Bunion rs)
def Eunion {n:Nat}:List (Mask n×Mask n)→Mask n
 | []=>emptyMask
 | r::rs=>unionMask r.2 (Eunion rs)
theorem pair_first_submask {n:Nat}(b:Block n)(S:Mask 6):Submask (choosePair b S).1 (blockRange b):=liftMask_subrange b.e S
theorem pair_second_submask {n:Nat}(b:Block n)(S:Mask 6):Submask (choosePair b S).2 (blockRange b):=liftMask_subrange b.e (compMask S)
theorem pair_disjoint {n:Nat}(b:Block n)(S:Mask 6):Disjoint (choosePair b S).1 (choosePair b S).2:=(liftMask_comp_partition b.e b.injective S).2
theorem allChoices_cons_mem {n:Nat}(b:Block n)(bs:List (Block n))(rs:List (Mask n×Mask n)):
 rs∈allChoices (b::bs)↔∃S∈patterns29,∃tail∈allChoices bs,rs=choosePair b S::tail:=by
 rw[allChoices]
 simp only[List.mem_flatMap,List.mem_map,eq_comm]
theorem outside_disjoint_choices {n:Nat}(A:Mask n)(bs:List (Block n))(rs:List (Mask n×Mask n))
 (hOut:∀b,b∈bs→Disjoint A (blockRange b))(hR:rs∈allChoices bs):
 Disjoint A (Bunion rs)∧Disjoint A (Eunion rs):=by
 induction bs generalizing rs with
 | nil=>
   have he:rs=[]:=by simpa[allChoices] using hR
   subst rs
   exact ⟨disjoint_empty_right A,disjoint_empty_right A⟩
 | cons b bs ih=>
   obtain ⟨S,_,tail,htail,rfl⟩:=(allChoices_cons_mem b bs rs).mp hR
   have hA:=hOut b (by simp)
   obtain ⟨hb,he⟩:=ih tail (fun a ha=>hOut a (List.mem_cons.mpr (Or.inr ha))) htail
   exact ⟨disjoint_union_right A _ _ (disjoint_mono_right A _ _ hA (pair_first_submask b S)) hb,
    disjoint_union_right A _ _ (disjoint_mono_right A _ _ hA (pair_second_submask b S)) he⟩
theorem choices_disjoint_aggregates {n:Nat}(bs:List (Block n))(hD:BlocksDisjoint bs)
 (rs:List (Mask n×Mask n))(hR:rs∈allChoices bs):Disjoint (Bunion rs) (Eunion rs):=by
 induction bs generalizing rs with
 | nil=>
   have he:rs=[]:=by simpa[allChoices] using hR
   subst rs;exact disjoint_empty_right _
 | cons b bs ih=>
   obtain ⟨hHead,hTail⟩:=List.pairwise_cons.mp hD
   obtain ⟨S,_,tail,htail,rfl⟩:=(allChoices_cons_mem b bs rs).mp hR
   obtain ⟨hA,hB⟩:=outside_disjoint_choices (blockRange b) bs tail hHead htail
   have hT:=ih hTail tail htail
   have h1:=disjoint_mono_left _ _ _ hB (pair_first_submask b S)
   have h2:=disjoint_mono_left _ _ _ hA (pair_second_submask b S)
   exact disjoint_union_left _ _ _
    (disjoint_union_right _ _ _ (pair_disjoint b S) h1)
    (disjoint_union_right _ _ _ (disjoint_symm _ _ h2) hT)
noncomputable def pairScore {n:Nat}(L:Label n→Prop)(preB preE:Mask n):List (Mask n×Mask n)→Int
 | []=>0
 | r::rs=>conditionalPairContrast L (unionMask preB (Eunion rs)) (unionMask preE (Bunion rs)) r.1 r.2+
   pairScore L (unionMask preB r.1) (unionMask preE r.2) rs
theorem cond_contrast_eq {n:Nat}(L:Label n→Prop)(F S T:Mask n):
 conditionalRankEntropy L S F-conditionalRankEntropy L T F=
 entropyRank L (unionMask F S)-entropyRank L (unionMask F T):=by
 unfold conditionalRankEntropy
 rw[union_comm S F,union_comm T F];omega
theorem pair_contrast_eq {n:Nat}(L:Label n→Prop)(F G S T:Mask n):
 conditionalPairContrast L F G S T=
 entropyRank L (unionMask F S)-entropyRank L (unionMask F T)+
 (entropyRank L (unionMask G S)-entropyRank L (unionMask G T)):=by
 unfold conditionalPairContrast
 rw[cond_contrast_eq,cond_contrast_eq]
theorem union_middle_swap {n:Nat}(A B C:Mask n):unionMask (unionMask A B) C=unionMask (unionMask A C) B:=by
 rw[union_assoc,union_assoc,union_comm B C]
theorem pairScore_telescope {n:Nat}(L:Label n→Prop)(preB preE:Mask n)(rs:List (Mask n×Mask n)):
 pairScore L preB preE rs=
 (entropyRank L (unionMask preB (Bunion rs))-entropyRank L (unionMask preB (Eunion rs)))+
 (entropyRank L (unionMask preE (Bunion rs))-entropyRank L (unionMask preE (Eunion rs))):=by
 induction rs generalizing preB preE with
 | nil=>simp[pairScore,Bunion,Eunion]
 | cons r rs ih=>
   rw[pairScore,ih,pair_contrast_eq]
   rw[union_middle_swap preB (Eunion rs) r.1,union_middle_swap preB (Eunion rs) r.2,
      union_middle_swap preE (Bunion rs) r.1,union_middle_swap preE (Bunion rs) r.2]
   simp only [Bunion,Eunion]
   rw[←union_assoc preB r.1 (Bunion rs),←union_assoc preB r.2 (Eunion rs),←union_assoc preE r.1 (Bunion rs),←union_assoc preE r.2 (Eunion rs)]
   omega
theorem sum_map_flatMap {α β:Type}(l:List α)(f:α→List β)(g:β→Int):
 ((l.flatMap f).map g).sum=(l.map (fun a=>((f a).map g).sum)).sum:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   rw[List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
theorem sum_nonpositive {α:Type}(l:List α)(f:α→Int)(h:∀x,x∈l→f x≤0):(l.map f).sum≤0:=by
 induction l with
 | nil=>simp
 | cons x l ih=>
   have hx:=h x (by simp)
   have ht:=ih (fun y hy=>h y (List.mem_cons.mpr (Or.inr hy)))
   simp only[List.map_cons,List.sum_cons]
   omega
theorem sum_replicate_int {α:Type}(n:Nat)(x:α)(f:α→Int):
 ((List.replicate n x).map f).sum=(n:Int)*f x:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[List.replicate_succ,List.map_cons,List.sum_cons,ih];grind
theorem local_options_sum {n:Nat}(L:Label n→Prop)(b:Block n)(F G:Mask n)
 (hL:Subspace L)(hIso:Isotropic L)(hAF:Disjoint (blockRange b) F)(hAG:Disjoint (blockRange b) G)(hFG:Disjoint F G):
 (patterns29.map (fun S=>conditionalPairContrast L F G (choosePair b S).1 (choosePair b S).2)).sum≤0:=by
 unfold patterns29 choosePair
 rw[List.map_append,List.sum_append,sum_replicate_int]
 exact local_rank_numerator_nonpositive L b.e b.injective F G hL hIso hAF hAG hFG
theorem pairScore_sum_nonpositive {n:Nat}(L:Label n→Prop)(hL:Subspace L)(hIso:Isotropic L)
 (bs:List (Block n))(hD:BlocksDisjoint bs)(preB preE:Mask n)(hPre:Disjoint preB preE)
 (hB:∀b,b∈bs→Disjoint preB (blockRange b))(hE:∀b,b∈bs→Disjoint preE (blockRange b)):
 ((allChoices bs).map (pairScore L preB preE)).sum≤0:=by
 induction bs generalizing preB preE with
 | nil=>simp[allChoices,pairScore]
 | cons b bs ih=>
   obtain ⟨hHead,hTail⟩:=List.pairwise_cons.mp hD
   have hpreB:=hB b (by simp)
   have hpreE:=hE b (by simp)
   have hTailB:∀a,a∈bs→Disjoint preB (blockRange a):=fun a ha=>hB a (List.mem_cons.mpr (Or.inr ha))
   have hTailE:∀a,a∈bs→Disjoint preE (blockRange a):=fun a ha=>hE a (List.mem_cons.mpr (Or.inr ha))
   rw[allChoices,sum_map_flatMap]
   simp only[List.map_map]
   change (patterns29.map (fun S=>((allChoices bs).map (fun rs=>pairScore L preB preE (choosePair b S::rs))).sum)).sum≤0
   let f:=fun (S:Mask 6)(rs:List (Mask n×Mask n))=>conditionalPairContrast L (unionMask preB (Eunion rs)) (unionMask preE (Bunion rs)) (choosePair b S).1 (choosePair b S).2
   let g:=fun (S:Mask 6)(rs:List (Mask n×Mask n))=>pairScore L (unionMask preB (choosePair b S).1) (unionMask preE (choosePair b S).2) rs
   have hm:patterns29.map (fun S=>((allChoices bs).map (fun rs=>pairScore L preB preE (choosePair b S::rs))).sum)=
     patterns29.map (fun S=>((allChoices bs).map (f S)).sum+((allChoices bs).map (g S)).sum):=by
     apply List.map_congr_left
     intro S _
     unfold f g
     rw[←sumInt_map_add]
     apply congrArg List.sum
     apply List.map_congr_left
     intro rs _
     rfl
   rw[hm,sumInt_map_add]
   have hFsum: (patterns29.map (fun S=>((allChoices bs).map (f S)).sum)).sum≤0:=by
     rw[sumInt_swap]
     apply sum_nonpositive
     intro rs hrs
     obtain ⟨hA_B,hA_E⟩:=outside_disjoint_choices (blockRange b) bs rs hHead hrs
     obtain ⟨hB_B,hB_E⟩:=outside_disjoint_choices preB bs rs hTailB hrs
     obtain ⟨hE_B,hE_E⟩:=outside_disjoint_choices preE bs rs hTailE hrs
     have hBE:=choices_disjoint_aggregates bs hTail rs hrs
     have hAF:Disjoint (blockRange b) (unionMask preB (Eunion rs)):=disjoint_union_right _ _ _ (disjoint_symm _ _ hpreB) hA_E
     have hAG:Disjoint (blockRange b) (unionMask preE (Bunion rs)):=disjoint_union_right _ _ _ (disjoint_symm _ _ hpreE) hA_B
     have hFG:Disjoint (unionMask preB (Eunion rs)) (unionMask preE (Bunion rs)):=
       disjoint_union_left _ _ _ (disjoint_union_right _ _ _ hPre hB_B)
         (disjoint_union_right _ _ _ (disjoint_symm _ _ hE_E) (disjoint_symm _ _ hBE))
     exact local_options_sum L b _ _ hL hIso hAF hAG hFG
   have hGsum:(patterns29.map (fun S=>((allChoices bs).map (g S)).sum)).sum≤0:=by
     apply sum_nonpositive
     intro S _
     have hb:=pair_first_submask b S
     have he:=pair_second_submask b S
     have hnew:Disjoint (unionMask preB (choosePair b S).1) (unionMask preE (choosePair b S).2):=
       disjoint_union_left _ _ _ (disjoint_union_right _ _ _ hPre (disjoint_mono_right _ _ _ hpreB he))
         (disjoint_union_right _ _ _ (disjoint_symm _ _ (disjoint_mono_right _ _ _ hpreE hb)) (pair_disjoint b S))
     have hnewB:∀a,a∈bs→Disjoint (unionMask preB (choosePair b S).1) (blockRange a):=
       fun a ha=>disjoint_union_left _ _ _ (hTailB a ha) (disjoint_mono_left _ _ _ (hHead a ha) hb)
     have hnewE:∀a,a∈bs→Disjoint (unionMask preE (choosePair b S).2) (blockRange a):=
       fun a ha=>disjoint_union_left _ _ _ (hTailE a ha) (disjoint_mono_left _ _ _ (hHead a ha) he)
     exact ih hTail _ _ hnew hnewB hnewE
   omega
noncomputable def globalRankNumerator {n:Nat}(L:Label n→Prop)(bs:List (Block n)):Int:=
 ((allChoices bs).map (fun rs=>entropyRank L (Bunion rs)-entropyRank L (Eunion rs))).sum
theorem all_block_router_rank_nonpositive {n:Nat}(L:Label n→Prop)(hL:Subspace L)(hIso:Isotropic L)(bs:List (Block n))(hD:BlocksDisjoint bs):
 globalRankNumerator L bs≤0:=by
 have hh:=pairScore_sum_nonpositive L hL hIso bs hD emptyMask emptyMask (disjoint_empty_left _)
   (fun b _=>disjoint_empty_left (blockRange b)) (fun b _=>disjoint_empty_left (blockRange b))
 have hm:((allChoices bs).map (pairScore L emptyMask emptyMask))=
   (allChoices bs).map (fun rs=>(entropyRank L (Bunion rs)-entropyRank L (Eunion rs))+
    (entropyRank L (Bunion rs)-entropyRank L (Eunion rs))):=by
   apply List.map_congr_left
   intro rs _
   rw[pairScore_telescope,empty_union,empty_union]
 rw[hm,sumInt_map_add] at hh
 unfold globalRankNumerator
 omega
#print axioms all_block_router_rank_nonpositive
end R04Multiblock

