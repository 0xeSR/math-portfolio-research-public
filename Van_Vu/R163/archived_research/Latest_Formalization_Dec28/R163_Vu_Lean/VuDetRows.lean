import VuDetWords
namespace VuDetRows
open VuDetWords Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
def osign {X:Type}(rank:X→Nat)(a b:X):K:=if rank a<rank b then 1 else if rank b<rank a then -1 else 0
theorem osign_flip {X:Type}(rank:X→Nat)(a b:X):osign (K:=K) rank b a= -osign rank a b:=by
 unfold osign
 by_cases h:rank a<rank b
 · have hn:¬rank b<rank a:=by omega
   simp[h,hn]
 · by_cases he:rank b<rank a
   · simp[h,he];grind
   · simp[h,he];grind
theorem osign_self {X:Type}(rank:X→Nat)(a:X):osign (K:=K) rank a a=0:=by simp[osign]
def orient {X:Type}(rank:X→Nat):List X→K
 |[]=>1
 |a::xs=>(xs.map (osign rank a)).prod*orient rank xs
theorem prod_perm {xs ys:List K}(h:xs.Perm ys):xs.prod=ys.prod:=by
 induction h with
 |nil=>rfl
 |cons a h ih=>simp only[List.prod_cons,ih]
 |swap a b l=>simp only[List.prod_cons];grind
 |trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem sum_perm {xs ys:List K}(h:xs.Perm ys):xs.sum=ys.sum:=by
 induction h with
 |nil=>rfl
 |cons a h ih=>simp only[List.sum_cons,ih]
 |swap a b l=>simp only[List.sum_cons];grind
 |trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem orient_swap {X:Type}(rank:X→Nat)(k:Nat)(xs:List X)(h:k+1<xs.length):
 orient (K:=K) rank (swapAdj k xs)= -orient rank xs:=by
 induction k generalizing xs with
 |zero=>
   cases xs with
   |nil=>simp at h
   |cons a xs=>
     cases xs with
     |nil=>simp at h
     |cons b xs=>
       simp only[swapAdj,orient,List.map_cons,List.prod_cons]
       rw[osign_flip rank a b]
       grind
 |succ k ih=>
   cases xs with
   |nil=>simp at h
   |cons a xs=>
     have hL:k+1<xs.length:=by simp only[List.length_cons] at h;omega
     simp only[swapAdj,orient]
     rw[prod_perm ((swap_perm k xs).map (osign rank a)),ih xs hL]
     grind
def rowProd {X:Type}:List (X→K)→List X→K
 |[],[]=>1
 |r::rs,x::xs=>r x*rowProd rs xs
 |_,_=>0
theorem rowProd_swap {X:Type}(k:Nat)(rs:List (X→K))(xs:List X)(hl:rs.length=xs.length):
 rowProd (swapAdj k rs) (swapAdj k xs)=rowProd rs xs:=by
 induction k generalizing rs xs with
 |zero=>
   cases rs with
   |nil=>cases xs with |nil=>rfl |cons x xs=>simp at hl
   |cons r rs=>
     cases xs with
     |nil=>simp at hl
     |cons x xs=>
       cases rs with
       |nil=>cases xs with |nil=>rfl |cons y xs=>simp at hl
       |cons s rs=>
         cases xs with
         |nil=>simp at hl
         |cons y xs=>simp only[swapAdj,rowProd];grind
 |succ k ih=>
   cases rs with
   |nil=>cases xs with |nil=>rfl |cons x xs=>simp at hl
   |cons r rs=>
     cases xs with
     |nil=>simp at hl
     |cons x xs=>
       have h:rs.length=xs.length:=by simp only[List.length_cons] at hl;omega
       simp only[swapAdj,rowProd,ih rs xs h]
def detRows {X:Type}(rank:X→Nat)(cols:List X)(rs:List (X→K)):K:=
 ((words cols rs.length).map (fun w=>orient rank w*rowProd rs w)).sum
theorem list_sum_scale {X:Type}(xs:List X)(a:K)(f:X→K):
 (xs.map (fun x=>a*f x)).sum=a*(xs.map f).sum:=by
 induction xs with
 |nil=>simp;grind
 |cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];grind
theorem detRows_swap {X:Type}(rank:X→Nat)(cols:List X)(hc:cols.Nodup)(rs:List (X→K))(k:Nat)(hk:k+1<rs.length):
 detRows rank cols (swapAdj k rs)= -detRows rank cols rs:=by
 unfold detRows
 rw[(swap_perm k rs).length_eq]
 have hP:=sum_perm ((swap_words_perm cols hc rs.length k).map (fun w=>orient (K:=K) rank w*rowProd (swapAdj k rs) w))
 rw[List.map_map] at hP
 rw[←hP]
 have he:(words cols rs.length).map (fun w=>orient rank (swapAdj k w)*rowProd (swapAdj k rs) (swapAdj k w))=
  (words cols rs.length).map (fun w=>(-1:K)*(orient rank w*rowProd rs w)):=by
   apply List.map_congr_left
   intro w hw
   have hL:=((mem_words cols rs.length w).mp hw).1
   rw[orient_swap rank k w (by omega),rowProd_swap k rs w hL.symm]
   grind
 change ((words cols rs.length).map (fun w=>orient rank (swapAdj k w)*rowProd (swapAdj k rs) (swapAdj k w))).sum=_
 rw[he,list_sum_scale]
 grind
end VuDetRows
#print axioms VuDetRows.orient_swap
#print axioms VuDetRows.detRows_swap

