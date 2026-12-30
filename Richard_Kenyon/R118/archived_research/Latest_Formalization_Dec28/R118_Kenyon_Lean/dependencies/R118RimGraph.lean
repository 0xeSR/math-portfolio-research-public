import R118Degree
namespace R118RimGraph
open Lean.Grind R04PauliOperator R118Elimination
def indicator (b:Bool):Int:=if b then 1 else 0
def pointInd (i s:Nat):Int:=if s=i then 1 else 0
def bEdge (i j s:Nat):Bool:=if i≤j then decide (i≤s∧s<j) else decide (i≤s∨s<j)
def aEdge (i j s:Nat):Bool:=s != j && !(bEdge i j s)
def prev (m s:Nat):Nat:=if s=0 then m-1 else s-1
def RimMatching (m i j:Nat)(a b:Nat→Bool):Prop:=i<m∧j<m∧
 ∀s,s<m→indicator (a s)+indicator (b s)+pointInd j s=1∧indicator (a s)+indicator (b (prev m s))+pointInd i s=1
theorem b_at_j_false (i j:Nat):bEdge i j j=false:=by unfold bEdge;split <;> simp_all <;> omega
theorem b_indicator_formula (i j s:Nat):
 indicator (bEdge i j s)=(if j<i then 1 else 0)+(if s<j then 1 else 0)-(if s<i then 1 else 0):=by
 by_cases h:i≤j <;> by_cases hsi:s<i <;> by_cases hsj:s<j <;>
  have hji:(j<i)↔¬i≤j:=by omega
 all_goals simp only[bEdge,indicator,if_pos,if_neg,decide_eq_true_eq,h,hsi,hsj,hji,not_true_eq_false,not_false_eq_true]
 all_goals grind
theorem b_last_iff (m i j:Nat)(hi:i<m)(hj:j<m):
 bEdge i j (m-1)=true↔j<i:=by
 unfold bEdge
 by_cases h:i≤j
 · rw[if_pos h]
   simp
   omega
 · rw[if_neg h]
   simp
   omega
theorem a_plus_b (i j s:Nat):
 indicator (aEdge i j s)+indicator (bEdge i j s)+pointInd j s=1:=by
 unfold aEdge pointInd indicator
 by_cases h:s=j
 · subst s;rw[b_at_j_false i j];simp
 · cases hh:bEdge i j s <;> simp[h]
theorem b_prev_difference (m i j s:Nat)(hi:i<m)(hj:j<m)(hs:s<m):
 indicator (bEdge i j s)-indicator (bEdge i j (prev m s))=pointInd i s-pointInd j s:=by
 rw[b_indicator_formula,b_indicator_formula]
 unfold pointInd prev
 by_cases h0:s=0
 · subst s;rw[if_pos rfl]
   have hI:¬m-1<i:=by omega
   have hJ:¬m-1<j:=by omega
   rw[if_neg hI,if_neg hJ]
   by_cases hi0:i=0 <;> by_cases hj0:j=0 <;> simp[hi0,hj0,Eq.comm] <;> omega
 · rw[if_neg h0]
   by_cases hi1:s=i <;> by_cases hj1:s=j <;> by_cases hsi:s<i <;> by_cases hsj:s<j <;>
      by_cases hpi:s-1<i <;> by_cases hpj:s-1<j <;> simp[hi1,hj1,hsi,hsj,hpi,hpj] <;> omega
theorem constructed_rim_matching (m i j:Nat)(hi:i<m)(hj:j<m):RimMatching m i j (aEdge i j) (bEdge i j):=by
 refine ⟨hi,hj,?_⟩
 intro s hs
 have h1:=a_plus_b i j s
 have h2:=b_prev_difference m i j s hi hj hs
 exact ⟨h1,by omega⟩
theorem matching_b_at_j_zero (m i j:Nat)(a b:Nat→Bool)(h:RimMatching m i j a b):b j=false:=by
 have hr:=(h.2.2 j h.2.1).1
 unfold pointInd at hr
 rw[if_pos rfl] at hr
 unfold indicator at hr
 cases ha:a j <;> cases hb:b j <;> simp_all <;> omega
theorem matching_b_difference (m i j:Nat)(a b:Nat→Bool)(h:RimMatching m i j a b)(s:Nat)(hs:s<m):
 indicator (b s)-indicator (b (prev m s))=pointInd i s-pointInd j s:=by
 obtain ⟨h1,h2⟩:=h.2.2 s hs
 omega
theorem indicator_injective (a b:Bool)(h:indicator a=indicator b):a=b:=by cases a <;> cases b <;> simp_all[indicator]
theorem b_difference_constant (m i j:Nat)(a b:Nat→Bool)(h:RimMatching m i j a b)(s:Nat)(hs:s<m):
 indicator (b s)-indicator (bEdge i j s)=indicator (b 0)-indicator (bEdge i j 0):=by
 induction s with
 | zero=>rfl
 | succ s ih=>
   have h1:=matching_b_difference m i j a b h (s+1) hs
   have h2:=b_prev_difference m i j (s+1) h.1 h.2.1 hs
   have he:prev m (s+1)=s:=by unfold prev;simp
   rw[he] at h1 h2
   have hh:=ih (by omega)
   omega
theorem rim_matching_unique (m i j:Nat)(a b:Nat→Bool)(h:RimMatching m i j a b):
 ∀s,s<m→a s=aEdge i j s∧b s=bEdge i j s:=by
 have hj:=b_difference_constant m i j a b h j h.2.1
 rw[matching_b_at_j_zero m i j a b h,b_at_j_false] at hj
 intro s hs
 have hh:=b_difference_constant m i j a b h s hs
 have hb:b s=bEdge i j s:=by apply indicator_injective;omega
 have h1:=(h.2.2 s hs).1
 have h2:=a_plus_b i j s
 rw[hb] at h1
 exact ⟨indicator_injective _ _ (by omega),hb⟩
section Field
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
def rimFactor (m:Nat)(t:F)(b:Nat→Bool)(s:Nat):F:=if s=m-1∧b s=true then t else 1
theorem prefix_rim_factor_zero (m p:Nat)(t:F)(b:Nat→Bool)(hp:p≤m-1):
 productPrefix (rimFactor m t b) p=1:=by
 induction p with
 | zero=>rfl
 | succ p ih=>
   rw[productPrefix,ih (by omega)]
   unfold rimFactor
   rw[if_neg (fun h=>by omega)]
   grind
theorem normalized_rim_product (m i j:Nat)(hi:i<m)(hj:j<m)(t:F):
 productPrefix (rimFactor m t (bEdge i j)) m=(if j<i then t else 1):=by
 have hm:m=(m-1)+1:=by omega
 calc
  productPrefix (rimFactor m t (bEdge i j)) m=productPrefix (rimFactor m t (bEdge i j)) ((m-1)+1):=congrArg (productPrefix (rimFactor m t (bEdge i j))) hm
  _= _ :=by
    rw[productPrefix,prefix_rim_factor_zero m (m-1) t (bEdge i j) (by omega)]
    unfold rimFactor
    have he:bEdge i j (m-1)=true↔j<i:=b_last_iff m i j hi hj
    simp only[true_and,he]
    grind
theorem matching_weight_table (r c:Nat→F)(t:F)(m i j:Nat)(hi:i<m)(hj:j<m):
 r i*c j*productPrefix (rimFactor m t (bEdge i j)) m=table r c t i j:=by
 rw[normalized_rim_product m i j hi hj t]
 rfl
def fieldIndicator (b:Bool):F:=if b then 1 else 0
theorem b_field_formula (i j s:Nat):
 fieldIndicator (F:=F) (bEdge i j s)=(if j<i then 1 else 0)+(if s<j then 1 else 0)-(if s<i then 1 else 0):=by
 by_cases h:i≤j <;> by_cases hsi:s<i <;> by_cases hsj:s<j <;>
  have hji:(j<i)↔¬i≤j:=by omega
 all_goals simp only[bEdge,fieldIndicator,if_pos,if_neg,decide_eq_true_eq,h,hsi,hsj,hji,not_true_eq_false,not_false_eq_true]
 all_goals grind
def bMarginal (r c:Nat→F)(t:F)(m s:Nat):F:=sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>table r c t i j*fieldIndicator (bEdge i j s)))
def aMarginal (r c:Nat→F)(t:F)(m s:Nat):F:=sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>table r c t i j*fieldIndicator (aEdge i j s)))
def suffixSum (a:Nat→F)(m s:Nat):F:=sumOn (List.range m) (fun j=>if s<j then a j else 0)
theorem sum_sub {α:Type}(l:List α)(f g:α→F):sumOn l (fun x=>f x-g x)=sumOn l f-sumOn l g:=by
 induction l with
 | nil=>simp[sumOn];grind
 | cons a as ih=>rw[sumOn,sumOn,sumOn,ih];grind
theorem b_marginal_affine (r c:Nat→F)(t:F)(m s:Nat):
 bMarginal r c t m s=triangular r c t m+suffixSum (colSum r c t m) m s-suffixSum (rowSum r c t m) m s:=by
 unfold bMarginal triangular suffixSum colSum rowSum
 have he:(fun i=>sumOn (List.range m) (fun j=>table r c t i j*fieldIndicator (bEdge i j s)))=
  (fun i=>sumOn (List.range m) (fun j=> (if j<i then table r c t i j else 0)+(if s<j then table r c t i j else 0)-(if s<i then table r c t i j else 0))):=by
   funext i;apply sumOn_congr;intro j _
   rw[b_field_formula]
   by_cases h1:j<i <;> by_cases h2:s<j <;> by_cases h3:s<i <;> simp[h1,h2,h3] <;> grind
 rw[he]
 have hf:(fun i=>sumOn (List.range m) (fun j=>(if j<i then table r c t i j else 0)+(if s<j then table r c t i j else 0)-(if s<i then table r c t i j else 0)))=
  (fun i=>sumOn (List.range m) (fun j=>if j<i then table r c t i j else 0)+sumOn (List.range m) (fun j=>if s<j then table r c t i j else 0)-
    sumOn (List.range m) (fun j=>if s<i then table r c t i j else 0)):=by
    funext i;rw[sum_sub,sumOn_add]
 rw[hf,sum_sub,sumOn_add]
 have hmid:sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>if s<j then table r c t i j else 0))=
     sumOn (List.range m) (fun j=>if s<j then sumOn (List.range m) (fun i=>table r c t i j) else 0):=by
   rw[sumOn_swap]
   apply sumOn_congr
   intro j _
   by_cases h:s<j <;> simp only[h,if_true,if_false]
   rw[sumOn_zero]
 have hlast:(fun i=>sumOn (List.range m) (fun j=>if s<i then table r c t i j else 0))=
    (fun i=>if s<i then sumOn (List.range m) (fun j=>table r c t i j) else 0):=by
     funext i
     by_cases h:s<i <;> simp only[h,if_true,if_false]
     rw[sumOn_zero]
 rw[hmid,hlast]
theorem a_b_field (i j s:Nat):
 fieldIndicator (F:=F) (aEdge i j s)+fieldIndicator (bEdge i j s)+(if s=j then 1 else 0)=1:=by
 unfold aEdge fieldIndicator
 by_cases h:s=j
 · subst s;rw[b_at_j_false i j];simp;grind
 · cases bEdge i j s <;> simp[h] <;> grind
theorem sum_delta_range (a:Nat→F)(m s:Nat)(hs:s<m):sumOn (List.range m) (fun j=>if s=j then a j else 0)=a s:=by
 have he:(fun j=>if s=j then a j else 0)=(fun j=>if j=s then a j else 0):=by
   funext j;by_cases h:j=s
   · subst j;simp
   · rw[if_neg (Ne.symm h),if_neg h]
 rw[he,sumOn_delta _ List.nodup_range s (List.mem_range.mpr hs)]
theorem a_marginal_affine (r c:Nat→F)(t:F)(m s:Nat)(hs:s<m)
 (hN:sumOn (List.range m) (rowSum r c t m)=1):
 aMarginal r c t m s=1-colSum r c t m s-bMarginal r c t m s:=by
 unfold aMarginal bMarginal
 have he:sumOn (List.range m) (rowSum r c t m)=
   sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>table r c t i j*fieldIndicator (aEdge i j s)))+
   sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>table r c t i j*fieldIndicator (bEdge i j s)))+
   colSum r c t m s:=by
    unfold rowSum colSum
    rw[←sumOn_add]
    have hm:(fun i=>sumOn (List.range m) (fun j=>table r c t i j*fieldIndicator (aEdge i j s))+
       sumOn (List.range m) (fun j=>table r c t i j*fieldIndicator (bEdge i j s)))=
      (fun i=>sumOn (List.range m) (fun j=>table r c t i j*fieldIndicator (aEdge i j s)+table r c t i j*fieldIndicator (bEdge i j s))):=by
      funext i;rw[sumOn_add]
    rw[hm]
    have hC:(fun i=>table r c t i s)=(fun i=>sumOn (List.range m) (fun j=>if s=j then table r c t i j else 0)):=by
      funext i;symm;exact sum_delta_range _ m s hs
    rw[hC,←sumOn_add]
    apply sumOn_congr
    intro i _
    rw[←sumOn_add]
    apply sumOn_congr
    intro j _
    have hh:=a_b_field (F:=F) i j s
    by_cases h:s=j
    · rw[if_pos h];rw[if_pos h] at hh;grind
    · rw[if_neg h];rw[if_neg h] at hh;grind
 rw[hN] at he
 grind
theorem rim_marginals_determine_T (r c:Nat→F)(t:F)(m:Nat)(hm:0<m):
 triangular r c t m=bMarginal r c t m (m-1):=by
 rw[b_marginal_affine]
 have hzero:∀a:Nat→F,suffixSum a m (m-1)=0:=by
   intro a
   unfold suffixSum
   have hz:sumOn (List.range m) (fun j=>if m-1<j then a j else 0)=sumOn (List.range m) (fun _=>0):=by
     apply sumOn_congr;intro j hj;have hl:=List.mem_range.mp hj;rw[if_neg (by omega)]
   rw[hz,sumOn_zero]
 rw[hzero,hzero];grind
theorem table_cross_ratio (r c:Nat→F)(t:F)(hr0:r 0≠0)(hr1:r 1≠0)(hc0:c 0≠0)(hc1:c 1≠0)(ht:t≠0):
 table r c t 0 0*table r c t 1 1/(table r c t 0 1*table r c t 1 0)=1/t:=by
 unfold table
 simp
 have h:r 0*c 1*(r 1*c 0*t)≠0:=by
   intro hz
   have hh:=congrArg (fun x=>x*(r 0)⁻¹*(c 1)⁻¹*(r 1)⁻¹*(c 0)⁻¹*t⁻¹) hz
   grind
 grind
theorem table_same_gauge (r c r' c':Nat→F)(t t':F)(m:Nat)(hm:2≤m)
 (hR:∀i,i<m→r i≠0)(hC:∀j,j<m→c j≠0)(hR':∀i,i<m→r' i≠0)(hC':∀j,j<m→c' j≠0)
 (ht:t≠0)(ht':t'≠0)
 (h:∀i j,i<m→j<m→table r c t i j=table r' c' t' i j):
 t=t'∧∃a:F,a≠0∧(∀i,i<m→r' i=a*r i)∧(∀j,j<m→c' j=c j/a):=by
 have hm0:0<m:=by omega
 have hm1:1<m:=by omega
 have h1:=table_cross_ratio r c t (hR 0 hm0) (hR 1 hm1) (hC 0 hm0) (hC 1 hm1) ht
 have h2:=table_cross_ratio r' c' t' (hR' 0 hm0) (hR' 1 hm1) (hC' 0 hm0) (hC' 1 hm1) ht'
 rw[h 0 0 hm0 hm0,h 1 1 hm1 hm1,h 0 1 hm0 hm1,h 1 0 hm1 hm0,h2] at h1
 have hte:t=t':=by grind
 let a:=r' 0/r 0
 have ha:a≠0:=by have h0:=hR 0 hm0;have h0':=hR' 0 hm0;unfold a;grind
 refine ⟨hte,a,ha,?_,?_⟩
 · intro i hi
   have h00:=h 0 0 hm0 hm0
   have hi0:=h i 0 hi hm0
   unfold table at h00 hi0
   simp at h00
   rw[←hte] at hi0
   have h0:=hR 0 hm0
   have h0':=hR' 0 hm0
   have hc:=hC 0 hm0
   have hc':=hC' 0 hm0
   have hsign:(if 0<i then t else 1)≠0:=by split <;> grind
   unfold a
   grind
 · intro j hj
   have hj0:=h 0 j hm0 hj
   unfold table at hj0
   simp at hj0
   unfold a
   have h0:=hR 0 hm0
   have h0':=hR' 0 hm0
   grind
theorem table_gauge_preserves (r c:Nat→F)(t a:F)(ha:a≠0)(i j:Nat):
 table (fun i=>a*r i) (fun j=>c j/a) t i j=table r c t i j:=by
 unfold table;grind
#print axioms table_same_gauge
#print axioms a_marginal_affine
#print axioms rim_marginals_determine_T
#print axioms b_marginal_affine
#print axioms matching_weight_table
end Field
#print axioms rim_matching_unique
#print axioms constructed_rim_matching
end R118RimGraph

