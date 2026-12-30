import VuDetRows
namespace VuDetAlt
open VuDetWords VuDetRows Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
theorem list_sum_add {X:Type}(xs:List X)(f g:X→K):
 (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum:=by
 induction xs with
 |nil=>simp;grind
 |cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];grind
theorem rowProd_add {X:Type}(pre post:List (X→K))(r s:X→K)(w:List X):
 rowProd (pre++(fun x=>r x+s x)::post) w=
    rowProd (pre++r::post) w+rowProd (pre++s::post) w:=by
 induction pre generalizing w with
 |nil=>
   cases w with
   |nil=>simp[rowProd];grind
   |cons x w=>simp only[List.nil_append,rowProd];grind
 |cons a pre ih=>
   cases w with
   |nil=>simp[rowProd];grind
   |cons x w=>simp only[List.cons_append,rowProd,ih];grind
theorem rowProd_scale {X:Type}(pre post:List (X→K))(a:K)(r:X→K)(w:List X):
 rowProd (pre++(fun x=>a*r x)::post) w=a*rowProd (pre++r::post) w:=by
 induction pre generalizing w with
 |nil=>
   cases w with
   |nil=>simp[rowProd];grind
   |cons x w=>simp only[List.nil_append,rowProd];grind
 |cons b pre ih=>
   cases w with
   |nil=>simp[rowProd];grind
   |cons x w=>simp only[List.cons_append,rowProd,ih];grind
theorem detRows_add {X:Type}(rank:X→Nat)(cols:List X)(pre post:List (X→K))(r s:X→K):
 detRows rank cols (pre++(fun x=>r x+s x)::post)=
   detRows rank cols (pre++r::post)+detRows rank cols (pre++s::post):=by
 unfold detRows
 simp only[List.length_append,List.length_cons]
 have he:(words cols (pre.length+(post.length+1))).map (fun w=>orient rank w*rowProd (pre++(fun x=>r x+s x)::post) w)=
   (words cols (pre.length+(post.length+1))).map (fun w=>orient rank w*rowProd (pre++r::post) w+orient rank w*rowProd (pre++s::post) w):=by
   apply List.map_congr_left
   intro w _
   rw[rowProd_add]
   grind
 rw[he,list_sum_add]
theorem detRows_scale {X:Type}(rank:X→Nat)(cols:List X)(pre post:List (X→K))(a:K)(r:X→K):
 detRows rank cols (pre++(fun x=>a*r x)::post)=a*detRows rank cols (pre++r::post):=by
 unfold detRows
 simp only[List.length_append,List.length_cons]
 have he:(words cols (pre.length+(post.length+1))).map (fun w=>orient rank w*rowProd (pre++(fun x=>a*r x)::post) w)=
   (words cols (pre.length+(post.length+1))).map (fun w=>a*(orient rank w*rowProd (pre++r::post) w)):=by
   apply List.map_congr_left
   intro w _
   rw[rowProd_scale]
   grind
 rw[he,list_sum_scale]
theorem detRows_zero_row {X:Type}(rank:X→Nat)(cols:List X)(pre post:List (X→K)):
 detRows rank cols (pre++(fun _=>(0:K))::post)=0:=by
 have he:(fun _:X=>(0:K))=(fun _=>0*(0:K)):=by funext x;grind
 rw[he,detRows_scale]
 grind
theorem detRows_duplicate {X:Type}(rank:X→Nat)(cols:List X)(hc:cols.Nodup)(hchar:(1:K)≠ -1)
 (pre mid post:List (X→K))(r:X→K):
 detRows rank cols (pre++r::(mid++r::post))=0:=by
 induction mid generalizing pre with
 |nil=>
   let rs:=pre++r::r::post
   have hs:swapAdj pre.length rs=rs:=by unfold rs;rw[swap_append];rfl
   have hL:pre.length+1<rs.length:=by unfold rs;simp
   have hh:=detRows_swap rank cols hc rs pre.length hL
   rw[hs] at hh
   have hz:detRows rank cols rs=0:=by grind
   exact hz
 |cons a mid ih=>
   let rs:=pre++r::(a::mid++r::post)
   have hL:pre.length+1<rs.length:=by unfold rs;simp
   have hs:swapAdj pre.length rs=(pre++[a])++r::(mid++r::post):=by
     unfold rs
     rw[swap_append]
     simp only[List.cons_append,swapAdj,List.append_assoc,List.nil_append]
   have hh:=detRows_swap rank cols hc rs pre.length hL
   rw[hs,ih (pre++[a])] at hh
   change detRows rank cols rs=0
   grind
theorem detRows_repeat {X:Type}(rank:X→Nat)(cols:List X)(hc:cols.Nodup)(hchar:(1:K)≠ -1)
 (rs:List (X→K))(hn:¬rs.Nodup):detRows rank cols rs=0:=by
 have H:∀pre:List (X→K),detRows rank cols (pre++rs)=0:=by
   intro pre
   induction rs generalizing pre with
   |nil=>simp at hn
   |cons r rs ih=>
     by_cases h:r∈rs
     · obtain ⟨mid,post,he⟩:=List.append_of_mem h
       rw[he]
       exact detRows_duplicate rank cols hc hchar pre mid post r
     · have hN:¬rs.Nodup:=fun hnd=>hn (List.nodup_cons.mpr ⟨h,hnd⟩)
       have H:=ih hN (pre++[r])
       simpa only[List.append_assoc,List.singleton_append] using H
 exact H []
end VuDetAlt
#print axioms VuDetAlt.detRows_add
#print axioms VuDetAlt.detRows_scale
#print axioms VuDetAlt.detRows_repeat

