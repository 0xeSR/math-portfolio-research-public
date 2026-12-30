import VuDetMultiply
namespace VuDetTriangular
open VuDetWords VuDetRows VuDetAlt VuDetUnique VuDetNormalize VuDetMultiply Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
theorem prod_zero_member {X:Type}(xs:List X)(f:X→K)(a:X)(ha:a∈xs)(h:f a=0):
 (xs.map f).prod=0:=by
 induction xs with
 |nil=>simp at ha
 |cons x xs ih=>
   rw[List.mem_cons] at ha
   rcases ha with rfl|ha
   · simp only[List.map_cons,List.prod_cons,h]
     grind
   · simp only[List.map_cons,List.prod_cons,ih ha]
     grind
theorem orient_repeat {X:Type}(rank:X→Nat)(xs:List X)(hn:¬xs.Nodup):orient (K:=K) rank xs=0:=by
 classical
 induction xs with
 |nil=>simp at hn
 |cons x xs ih=>
   by_cases h:x∈xs
   · have hz:=prod_zero_member xs (osign (K:=K) rank x) x h (osign_self rank x)
     simp only[orient,hz]
     grind
   · have hn':¬xs.Nodup:=fun he=>hn (List.nodup_cons.mpr ⟨h,he⟩)
     simp only[orient,ih hn']
     grind
def rankSum {X:Type}(rank:X→Nat)(xs:List X):Nat:=(xs.map rank).sum
theorem rankSum_perm {X:Type}(rank:X→Nat)(xs ys:List X)(h:xs.Perm ys):rankSum rank xs=rankSum rank ys:=by
 induction h with
 |nil=>rfl
 |cons x h ih=>simp only[rankSum,List.map_cons,List.sum_cons] at *;omega
 |swap x y xs=>simp only[rankSum,List.map_cons,List.sum_cons];omega
 |trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem nonzero_rowProd_rank {X:Type}(rank:X→Nat)(M:X→X→K)
 (hU:∀i j,rank j<rank i→M i j=0)(rs w:List X)(h:rowProd (rs.map M) w≠0):
 rankSum rank rs≤rankSum rank w:=by
 induction rs generalizing w with
 |nil=>cases w <;> simp[rowProd,rankSum] at * 
 |cons i rs ih=>
   cases w with
   |nil=>simp[rowProd] at h
   |cons j w=>
     simp only[List.map_cons,rowProd] at h
     have h1:M i j≠0:=by intro he;rw[he] at h;apply h;grind
     have h2:rowProd (rs.map M) w≠0:=by intro he;rw[he] at h;apply h;grind
     have hR:rank i≤rank j:=by
       by_cases hn:rank i≤rank j
       · exact hn
       · exfalso
         exact h1 (hU i j (by omega))
     have hT:=ih w h2
     simp only[rankSum,List.map_cons,List.sum_cons] at *
     omega
theorem nonzero_rowProd_equal {X:Type}(rank:X→Nat)(hi:Function.Injective rank)(M:X→X→K)
 (hU:∀i j,rank j<rank i→M i j=0)(rs w:List X)(h:rowProd (rs.map M) w≠0)
 (he:rankSum rank rs=rankSum rank w):rs=w:=by
 induction rs generalizing w with
 |nil=>cases w with |nil=>rfl |cons j w=>simp[rowProd] at h
 |cons i rs ih=>
   cases w with
   |nil=>simp[rowProd] at h
   |cons j w=>
     simp only[List.map_cons,rowProd] at h
     have h1:M i j≠0:=by intro h';rw[h'] at h;apply h;grind
     have h2:rowProd (rs.map M) w≠0:=by intro h';rw[h'] at h;apply h;grind
     have hR:rank i≤rank j:=by
       by_cases hn:rank i≤rank j
       · exact hn
       · exfalso
         exact h1 (hU i j (by omega))
     have hT:=nonzero_rowProd_rank rank M hU rs w h2
     have hEq:rank i=rank j:=by simp only[rankSum,List.map_cons,List.sum_cons] at he;change (rs.map rank).sum≤(w.map rank).sum at hT;omega
     have ht:rankSum rank rs=rankSum rank w:=by simp only[rankSum,List.map_cons,List.sum_cons] at he;unfold rankSum;omega
     rw[hi hEq,ih w h2 ht]
theorem rowProd_diagonal {X:Type}(M:X→X→K)(xs:List X):
 rowProd (xs.map M) xs=(xs.map (fun i=>M i i)).prod:=by
 induction xs with
 |nil=>rfl
 |cons i xs ih=>simp only[List.map_cons,rowProd,List.prod_cons,ih]
theorem determinant_upper {X:Type}[DecidableEq X](rank:X→Nat)(hi:Function.Injective rank)(cols:List X)
 (hc:cols.Nodup)(hs:cols.Pairwise (fun a b=>rank a<rank b))(M:X→X→K)
 (hU:∀i j,rank j<rank i→M i j=0):
 det rank cols M=(cols.map (fun i=>M i i)).prod:=by
 unfold det detRows
 rw[List.length_map]
 have he:(words cols cols.length).map (fun w=>orient rank w*rowProd (cols.map M) w)=
  (words cols cols.length).map (fun w=>if w=cols then (cols.map (fun i=>M i i)).prod else 0):=by
   apply List.map_congr_left
   intro w hw
   by_cases h:w=cols
   · subst w
     rw[if_pos rfl,orient_sorted rank cols hs,rowProd_diagonal]
     grind
   · rw[if_neg h]
     by_cases hO:orient (K:=K) rank w=0
     · rw[hO];grind
     · by_cases hP:rowProd (cols.map M) w=0
       · rw[hP];grind
       · exfalso
         have hN:w.Nodup:=by
           classical
           by_cases hn:w.Nodup
           · exact hn
           · exact False.elim (hO (orient_repeat rank w hn))
         obtain ⟨hL,hM⟩:=(mem_words cols cols.length w).mp hw
         have hp:=perm_of_full cols w hc hN hL hM
         have hR:=rankSum_perm rank w cols hp
         exact h (nonzero_rowProd_equal rank hi M hU cols w hP hR.symm).symm
 rw[he,list_sum_single (words cols cols.length) cols _ (words_nodup cols hc _) ((mem_words cols _ cols).mpr ⟨rfl,fun x h=>h⟩)]
end VuDetTriangular
#print axioms VuDetTriangular.determinant_upper

