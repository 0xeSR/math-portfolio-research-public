import VuDetSimilarity
namespace VuDetRank
open VuDetWords VuDetRows VuDetAlt VuDetUnique VuDetNormalize VuDetMultiply VuDetTriangular VuDetSimilarity Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
theorem finRange_sorted (n:Nat):(List.finRange n).Pairwise (fun a b=>a.val<b.val):=by
 induction n with
 |zero=>simp
 |succ n ih=>
   rw[List.finRange_succ,List.pairwise_cons,List.pairwise_map]
   refine ⟨?_,?_⟩
   · intro j hj
     obtain ⟨i,_,rfl⟩:=List.mem_map.mp hj
     change 0<i.val+1
     omega
   · exact ih.imp (fun h=>by change _+1<_+1;omega)
noncomputable def unrank {X:Type}(rank:X→Nat)(n:Nat)(hs:∀j:Nat,j<n→∃i:X,rank i=j)(j:Fin n):X:=
 Classical.choose (hs j.val j.isLt)
theorem rank_unrank {X:Type}(rank:X→Nat)(n:Nat)(hs:∀j:Nat,j<n→∃i:X,rank i=j)(j:Fin n):
 rank (unrank rank n hs j)=j.val:=Classical.choose_spec (hs j.val j.isLt)
noncomputable def rankCols {X:Type}(rank:X→Nat)(n:Nat)(hs:∀j:Nat,j<n→∃i:X,rank i=j):List X:=
 (List.finRange n).map (unrank rank n hs)
theorem rankCols_nodup {X:Type}(rank:X→Nat)(n:Nat)(hs:∀j:Nat,j<n→∃i:X,rank i=j):
 (rankCols rank n hs).Nodup:=by
 unfold rankCols
 apply map_nodup_inj _ _ _ (List.nodup_finRange n)
 intro i j he
 apply Fin.ext
 rw[←rank_unrank rank n hs i,←rank_unrank rank n hs j,he]
theorem rankCols_sorted {X:Type}(rank:X→Nat)(n:Nat)(hs:∀j:Nat,j<n→∃i:X,rank i=j):
 (rankCols rank n hs).Pairwise (fun a b=>rank a<rank b):=by
 unfold rankCols
 apply List.Pairwise.map _ _ (finRange_sorted n)
 intro i j h
 rw[rank_unrank rank n hs i,rank_unrank rank n hs j]
 exact h
theorem rankCols_complete {X:Type}(rank:X→Nat)(n:Nat)(hs:∀j:Nat,j<n→∃i:X,rank i=j)
 (hi:Function.Injective rank)(hb:∀i,rank i<n)(i:X):i∈rankCols rank n hs:=by
 unfold rankCols
 refine List.mem_map.mpr ⟨⟨rank i,hb i⟩,List.mem_finRange _,?_⟩
 apply hi
 exact rank_unrank rank n hs _
theorem rankCols_length {X:Type}(rank:X→Nat)(n:Nat)(hs:∀j:Nat,j<n→∃i:X,rank i=j):
 (rankCols rank n hs).length=n:=by unfold rankCols;rw[List.length_map,List.length_finRange]
variable {K:Type} [Field K]
theorem sum_append {X:Type}(xs ys:List X)(f:X→K):
 ((xs++ys).map f).sum=(xs.map f).sum+(ys.map f).sum:=by
 induction xs with
 |nil=>simp;grind
 |cons x xs ih=>simp only[List.cons_append,List.map_cons,List.sum_cons,ih];grind
theorem prod_append {X:Type}(xs ys:List X)(f:X→K):
 ((xs++ys).map f).prod=(xs.map f).prod*(ys.map f).prod:=by
 induction xs with
 |nil=>simp;grind
 |cons x xs ih=>simp only[List.cons_append,List.map_cons,List.prod_cons,ih];grind
theorem shift_upper {X:Type}[DecidableEq X](rank:X→Nat)(M:X→X→K)(hU:∀i j,rank j<rank i→M i j=0)(lam:K):
 ∀i j,rank j<rank i→shift M lam i j=0:=by
 intro i j h
 have hn:i≠j:=by intro he;subst j;omega
 unfold shift identity basis
 rw[if_neg hn,hU i j h]
 grind
theorem shift_diag {X:Type}[DecidableEq X](M:X→X→K)(lam:K)(i:X):shift M lam i i=lam-M i i:=by
 unfold shift identity basis
 simp
 grind
theorem rank_det_shift {X:Type}[DecidableEq X](rank:X→Nat)(hi:Function.Injective rank)
 (cols:List X)(hc:cols.Nodup)(hs:cols.Pairwise (fun a b=>rank a<rank b))(hAll:∀i:X,i∈cols)(hchar:(1:K)≠ -1)
 (M T:X→X→K)(P Q:(X→K)→(X→K))
 (hPA:∀r s,P (fun i=>r i+s i)=(fun i=>P r i+P s i))
 (hPS:∀a r,P (fun i=>a*r i)=(fun i=>a*P r i))
 (hQA:∀r s,Q (fun i=>r i+s i)=(fun i=>Q r i+Q s i))
 (hQS:∀a r,Q (fun i=>a*r i)=(fun i=>a*Q r i))
 (hInv:∀v,P (Q v)=v)(hConj:∀v,act cols M (P v)=P (act cols T v))
 (hU:∀i j,rank j<rank i→T i j=0)(lam:K):
 det rank cols (shift M lam)=(cols.map (fun i=>lam-T i i)).prod:=by
 rw[det_similarity_shift rank cols hc hs hAll hchar M T P Q hPA hPS hQA hQS hInv hConj]
 rw[determinant_upper rank hi cols hc hs _ (shift_upper rank T hU lam)]
 apply congrArg List.prod
 apply List.map_congr_left
 intro i _
 exact shift_diag T lam i
end VuDetRank
#print axioms VuDetRank.rank_det_shift

