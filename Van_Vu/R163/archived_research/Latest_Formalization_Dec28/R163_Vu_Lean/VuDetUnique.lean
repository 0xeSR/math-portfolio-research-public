import VuDetAlt
namespace VuDetUnique
open VuDetWords VuDetRows VuDetAlt Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
structure AltLinear (X:Type)(K:Type)[Field K] (F:List (X→K)→K):Prop where
 add_row : ∀(pre post:List (X→K))(r s:X→K),F (pre++(fun x=>r x+s x)::post)=F (pre++r::post)+F (pre++s::post)
 scale_row : ∀(pre post:List (X→K))(a:K)(r:X→K),F (pre++(fun x=>a*r x)::post)=a*F (pre++r::post)
 swap_row : ∀rs k,k+1<rs.length→F (swapAdj k rs)= -F rs
 repeat_row : ∀rs,¬rs.Nodup→F rs=0
theorem det_alt_linear {X:Type}(rank:X→Nat)(cols:List X)(hc:cols.Nodup)(hchar:(1:K)≠ -1):
 AltLinear X K (detRows rank cols):=
 ⟨detRows_add rank cols,detRows_scale rank cols,fun rs k h=>detRows_swap rank cols hc rs k h,
    detRows_repeat rank cols hc hchar⟩
def basis {X:Type}[DecidableEq X](i:X):X→K:=fun j=>if i=j then 1 else 0
def rowSum {X:Type}[DecidableEq X](xs:List X)(r:X→K):X→K:=
 fun j=>(xs.map (fun i=>r i*basis i j)).sum
theorem rowSum_absent {X:Type}[DecidableEq X](xs:List X)(r:X→K)(j:X)(h:j∉xs):rowSum xs r j=0:=by
 induction xs with
 |nil=>rfl
 |cons i xs ih=>
   have h1:i≠j:=fun he=>h (he ▸ List.mem_cons_self)
   have h2:j∉xs:=fun he=>h (List.mem_cons_of_mem _ he)
   unfold rowSum basis at *
   simp only[List.map_cons,List.sum_cons,if_neg h1,ih h2]
   grind
theorem rowSum_at {X:Type}[DecidableEq X](xs:List X)(r:X→K)(j:X)(hn:xs.Nodup)(hj:j∈xs):
 rowSum xs r j=r j:=by
 induction xs with
 |nil=>simp at hj
 |cons i xs ih=>
   have hN:=List.nodup_cons.mp hn
   rw[List.mem_cons] at hj
   rcases hj with he|he
   · subst i
     have h0:=rowSum_absent xs r j hN.1
     unfold rowSum basis at *
     simp only[List.map_cons,List.sum_cons,h0]
     simp
     grind
   · have h1:i≠j:=fun he'=>hN.1 (he' ▸ he)
     have h2:=ih hN.2 he
     unfold rowSum basis at *
     simp only[List.map_cons,List.sum_cons,if_neg h1,h2]
     grind
theorem rowSum_full {X:Type}[DecidableEq X](xs:List X)(r:X→K)(hn:xs.Nodup)(hc:∀j:X,j∈xs):
 rowSum xs r=r:=funext (fun j=>rowSum_at xs r j hn (hc j))
theorem form_expand {X:Type}[DecidableEq X](F:List (X→K)→K)(hF:AltLinear X K F)
 (pre post:List (X→K))(xs:List X)(r:X→K):
 F (pre++rowSum xs r::post)=(xs.map (fun i=>r i*F (pre++basis i::post))).sum:=by
 induction xs with
 |nil=>
   have h0:rowSum [] r=(fun x=>0*r x):=by funext x;unfold rowSum;simp;grind
   rw[h0,hF.scale_row]
   simp
   grind
 |cons i xs ih=>
   have he:rowSum (i::xs) r=(fun j=>r i*basis i j+rowSum xs r j):=rfl
   rw[he,hF.add_row,hF.scale_row,ih]
   rfl
theorem agreement_perm {X:Type}(F G:List (X→K)→K)(hF:AltLinear X K F)(hG:AltLinear X K G)
 (xs ys:List (X→K))(h:xs.Perm ys):
 ∀pre:List (X→K),F (pre++xs)=G (pre++xs)↔F (pre++ys)=G (pre++ys):=by
 induction h with
 |nil=>intro pre;rfl
 |cons a h ih=>
   intro pre
   have H:=ih (pre++[a])
   simpa only[List.append_assoc,List.singleton_append] using H
 |swap a b r=>
   intro pre
   have hL:pre.length+1<(pre++a::b::r).length:=by simp
   have h1:=hF.swap_row (pre++a::b::r) pre.length hL
   have h2:=hG.swap_row (pre++a::b::r) pre.length hL
   rw[swap_append] at h1 h2
   simp only[swapAdj] at h1 h2
   constructor <;> intro he <;> grind
 |trans h1 h2 ih1 ih2=>intro pre;exact (ih1 pre).trans (ih2 pre)
theorem nodup_of_map {X Y:Type}(f:X→Y)(xs:List X)(h:(xs.map f).Nodup):xs.Nodup:=by
 induction xs with
 |nil=>simp
 |cons x xs ih=>
   rw[List.map_cons,List.nodup_cons] at h
   exact List.nodup_cons.mpr ⟨fun hx=>h.1 (List.mem_map.mpr ⟨x,hx,rfl⟩),ih h.2⟩
theorem perm_of_full {X:Type}(cols w:List X)(hc:cols.Nodup)(hw:w.Nodup)(hl:w.length=cols.length)
 (hm:∀i,i∈w→i∈cols):w.Perm cols:=by
 classical
 apply (List.perm_ext_iff_of_nodup hw hc).mpr
 intro i
 constructor
 · exact hm i
 · intro hi
   by_cases h:i∈w
   · exact h
   · exfalso
     have hN:(i::w).Nodup:=List.nodup_cons.mpr ⟨h,hw⟩
     have hS:i::w⊆cols:=by
       intro j hj
       rw[List.mem_cons] at hj
       rcases hj with rfl|hj
       · exact hi
       · exact hm j hj
     have hB:=List.Nodup.length_le_of_subset hN hS
     rw[List.length_cons,hl] at hB
     omega
theorem agreement_basis {X:Type}[DecidableEq X](F G:List (X→K)→K)(hF:AltLinear X K F)(hG:AltLinear X K G)
 (cols w:List X)(hc:cols.Nodup)(hbase:F (cols.map basis)=G (cols.map basis))
 (hl:w.length=cols.length)(hm:∀i,i∈w→i∈cols):
 F (w.map basis)=G (w.map basis):=by
 classical
 by_cases hn:w.Nodup
 · have hp:=perm_of_full cols w hc hn hl hm
   have H:=agreement_perm F G hF hG _ _ (hp.map basis) []
   exact H.mpr hbase
 · have hN:¬(w.map (basis (K:=K))).Nodup:=fun he=>hn (nodup_of_map basis w he)
   rw[hF.repeat_row _ hN,hG.repeat_row _ hN]
theorem agreement_full {X:Type}[DecidableEq X](F G:List (X→K)→K)(hF:AltLinear X K F)(hG:AltLinear X K G)
 (cols:List X)(hc:cols.Nodup)(hAll:∀i:X,i∈cols)
 (hbase:F (cols.map basis)=G (cols.map basis))(rs:List (X→K))(hl:rs.length=cols.length):F rs=G rs:=by
 have H:∀pre:List X,pre.length+rs.length=cols.length→F (pre.map basis++rs)=G (pre.map basis++rs):=by
   clear hl
   intro pre hp
   induction rs generalizing pre with
   |nil=>
     simp only[List.append_nil]
     apply agreement_basis F G hF hG cols pre hc hbase
     · simp at hp
       exact hp
     · intro i _
       exact hAll i
   |cons r rs ih=>
     have he:=rowSum_full cols r hc hAll
     rw[←he,form_expand F hF,form_expand G hG]
     apply congrArg List.sum
     apply List.map_congr_left
     intro i hi
     have hp':(pre++[i]).length+rs.length=cols.length:=by simp at hp ⊢;omega
     have h:=ih (pre++[i]) hp'
     simp only[List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] at h
     rw[h]
 exact H [] (by simpa using hl)
end VuDetUnique

#print axioms VuDetUnique.agreement_full

