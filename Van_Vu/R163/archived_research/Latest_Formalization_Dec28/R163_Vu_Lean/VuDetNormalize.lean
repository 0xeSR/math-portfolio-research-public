import VuDetUnique
namespace VuDetNormalize
open VuDetWords VuDetRows VuDetAlt VuDetUnique Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
theorem prod_const_one {X:Type}(xs:List X)(f:X→K)(h:∀x,x∈xs→f x=1):(xs.map f).prod=1:=by
 induction xs with
 |nil=>rfl
 |cons x xs ih=>
   rw[List.map_cons,List.prod_cons,h x List.mem_cons_self,ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))]
   grind
theorem orient_sorted {X:Type}(rank:X→Nat)(xs:List X)(h:xs.Pairwise (fun a b=>rank a<rank b)):
 orient (K:=K) rank xs=1:=by
 induction xs with
 |nil=>rfl
 |cons x xs ih=>
   have hh:=List.pairwise_cons.mp h
   unfold orient
   rw[prod_const_one xs (osign rank x) (fun y hy=>by unfold osign;rw[if_pos (hh.1 y hy)]),ih hh.2]
   grind
theorem rowProd_basis {X:Type}[DecidableEq X](xs w:List X):
 rowProd (K:=K) (xs.map basis) w=(if w=xs then 1 else 0):=by
 induction xs generalizing w with
 |nil=>cases w <;> simp[rowProd]
 |cons x xs ih=>
   cases w with
   |nil=>simp[rowProd]
   |cons y w=>
     simp only[List.map_cons,rowProd,ih,basis,List.cons.injEq]
     by_cases h:x=y
     · subst y
       simp
       split <;> grind
     · have hh:y≠x:=Ne.symm h
       simp[h,hh]
       grind
theorem list_sum_single_zero {X:Type}[DecidableEq X](xs:List X)(a:X)(f:X→K)(h:a∉xs):
 (xs.map (fun x=>if x=a then f x else 0)).sum=0:=by
 induction xs with
 |nil=>rfl
 |cons x xs ih=>
   have h1:x≠a:=fun he=>h (he ▸ List.mem_cons_self)
   have h2:a∉xs:=fun he=>h (List.mem_cons_of_mem _ he)
   simp only[List.map_cons,List.sum_cons,if_neg h1,ih h2]
   grind
theorem list_sum_single {X:Type}[DecidableEq X](xs:List X)(a:X)(f:X→K)(hn:xs.Nodup)(ha:a∈xs):
 (xs.map (fun x=>if x=a then f x else 0)).sum=f a:=by
 induction xs with
 |nil=>simp at ha
 |cons x xs ih=>
   have hN:=List.nodup_cons.mp hn
   rw[List.mem_cons] at ha
   rcases ha with he|he
   · subst x
     simp only[List.map_cons,List.sum_cons,list_sum_single_zero xs a f hN.1]
     simp
     grind
   · have h1:x≠a:=fun he'=>hN.1 (he' ▸ he)
     simp only[List.map_cons,List.sum_cons,if_neg h1,ih hN.2 he]
     grind
theorem detRows_basis {X:Type}[DecidableEq X](rank:X→Nat)(cols:List X)(hc:cols.Nodup)
 (hs:cols.Pairwise (fun a b=>rank a<rank b)):
 detRows (K:=K) rank cols (cols.map basis)=1:=by
 unfold detRows
 rw[List.length_map]
 have he:(words cols cols.length).map (fun w=>orient rank w*rowProd (cols.map basis) w)=
   (words cols cols.length).map (fun w=>if w=cols then orient (K:=K) rank w else 0):=by
   apply List.map_congr_left
   intro w _
   rw[rowProd_basis]
   by_cases h:w=cols <;> simp[h] <;> grind
 rw[he,list_sum_single (words cols cols.length) cols (orient rank) (words_nodup cols hc _) ((mem_words cols _ cols).mpr ⟨rfl,fun x h=>h⟩)]
 exact orient_sorted rank cols hs
end VuDetNormalize
#print axioms VuDetNormalize.detRows_basis

