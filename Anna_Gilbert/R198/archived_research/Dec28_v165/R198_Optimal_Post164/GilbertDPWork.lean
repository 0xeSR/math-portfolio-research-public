import GilbertDPSize
namespace GilbertDPWork
open Lean.Grind GilbertQ3 GilbertCachedDP GilbertDPBacktrack GilbertDPSize
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem mem_le_sum (L:List Nat)(x:Nat)(h:x∈L):x≤L.sum:=by
 induction L with
 |nil=>contradiction
 |cons a L ih=>
   simp only[List.sum_cons]
   rcases List.mem_cons.mp h with rfl|h
   · omega
   · have H:=ih h;omega
theorem sum_le_length_mul (L:List Nat)(B:Nat)(h:∀x∈L,x≤B):L.sum≤L.length*B:=by
 induction L with
 |nil=>simp
 |cons a L ih=>
   simp only[List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
   have H:=h a (by simp)
   have H':=ih (fun x hx=>h x (by simp[hx]))
   omega
theorem flatMap_length_bound {α β:Type}(L:List α)(f:α→List β)(B:Nat)(h:∀a∈L,(f a).length≤B):
 (L.flatMap f).length≤L.length*B:=by
 induction L with
 |nil=>simp
 |cons a L ih=>
   simp only[List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
   have H:=h a (by simp)
   have H':=ih (fun x hx=>h x (by simp[hx]))
   omega
theorem combine_length (ser:Bool)(L R:List Bin):(combine ser L R).length=L.length*R.length:=by
 induction L with
 |nil=>simp[combine]
 |cons a L ih=>
   unfold combine at *
   simp only[List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
   omega
theorem row_length_bound (_field:K)(io:Bool)(p:Plan)(C c:Nat)(hc:c≤C):
 (GilbertQ3.read (table io p C) c).length≤GilbertIntervalConnection.leaves p*(C+1):=by
 let L:List Nat:=(List.range (C+1)).map (fun c=>(GilbertQ3.read (table io p C) c).length)
 have H:(GilbertQ3.read (table io p C) c).length∈L:=List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩
 exact Std.le_trans (mem_le_sum L _ H) (GilbertIntervalConnection.literal_record_bound io p C (0:K))
def rawBound (N C:Nat):Nat:=(C+1)*(N*(C+1))*(N*(C+1))
theorem raw_length_bound (_field:K)(io ser:Bool)(p q:Plan)(N C c:Nat)(hc:c≤C)
 (hp:GilbertIntervalConnection.leaves p≤N)(hq:GilbertIntervalConnection.leaves q≤N):
 (raw ser (table io p C) (table io q C) c).length≤rawBound N C:=by
 unfold raw
 have H:=flatMap_length_bound (List.range (c+1)) (fun i=>combine ser (GilbertQ3.read (table io p C) i) (GilbertQ3.read (table io q C) (c-i))) ((N*(C+1))*(N*(C+1))) (by
   intro i hi
   have hI:i≤c:=by have H:=List.mem_range.mp hi;omega
   rw[combine_length]
   have hL:=Std.le_trans (row_length_bound (0:K) io p C i (by omega)) (Nat.mul_le_mul_right (C+1) hp)
   have hR:=Std.le_trans (row_length_bound (0:K) io q C (c-i) (by omega)) (Nat.mul_le_mul_right (C+1) hq)
   exact Nat.mul_le_mul hL hR)
 rw[List.length_range] at H
 unfold rawBound
 rw[Nat.mul_assoc]
 exact Std.le_trans H (Nat.mul_le_mul_right _ (by omega))
theorem put_length_bound (i:Bin)(L:List Bin):(put i L).length≤L.length+1:=by
 induction L generalizing i with
 |nil=>simp[put]
 |cons j L ih=>
   unfold put
   split
   · have H:=ih (unionBin i j);simp only[List.length_cons];omega
   · have H:=ih i;simp only[List.length_cons];omega
theorem tidy_length_bound (L:List Bin):(tidy L).length≤L.length:=by
 induction L with
 |nil=>simp[tidy]
 |cons i L ih=>
   unfold tidy
   split
   · have H:=put_length_bound i (tidy L);simp only[List.length_cons];omega
   · simp only[List.length_cons];omega
def meteredPut (i:Bin):List Bin→List Bin×Nat
 |[]=>(([i]),1)
 |j::L=>
   if cross i j then
     let r:=meteredPut (unionBin i j) L
     (r.1,r.2+1)
   else
     let r:=meteredPut i L
     (j::r.1,r.2+1)
theorem meteredPut_exact (i:Bin)(L:List Bin):
 (meteredPut i L).1=put i L∧(meteredPut i L).2=L.length+1:=by
 induction L generalizing i with
 |nil=>exact ⟨rfl,rfl⟩
 |cons j L ih=>
   by_cases h:cross i j=true
   · simp only[meteredPut,put,if_pos h,List.length_cons]
     exact ⟨(ih _).1,by rw[(ih _).2]⟩
   · simp only[meteredPut,put,if_neg h,List.length_cons]
     exact ⟨congrArg (List.cons j) (ih _).1,by rw[(ih _).2]⟩
def meteredTidy : List Bin→List Bin×Nat
 |[]=>([],1)
 |i::L=>
   let t:=meteredTidy L
   if valid i then
     let r:=meteredPut i t.1
     (r.1,t.2+r.2+1)
   else (t.1,t.2+1)
theorem meteredTidy_exact (L:List Bin):(meteredTidy L).1=tidy L:=by
 induction L with
 |nil=>rfl
 |cons i L ih=>
   by_cases h:valid i=true
   · simp only[meteredTidy,tidy,if_pos h]
     rw[(meteredPut_exact i _).1,ih]
   · simp only[meteredTidy,tidy,if_neg h,ih]
theorem meteredTidy_bound (L:List Bin):(meteredTidy L).2≤(L.length+1)*(L.length+1):=by
 induction L with
 |nil=>decide
 |cons i L ih=>
   let n:=L.length
   change (meteredTidy L).2≤(n+1)*(n+1) at ih
   have ht:(meteredTidy L).1.length≤n:=by rw[meteredTidy_exact];exact tidy_length_bound L
   have hP:(meteredPut i (meteredTidy L).1).2≤n+1:=by rw[(meteredPut_exact _ _).2];omega
   have hEq:(n+1+1)*(n+1+1)=(n+1)*(n+1)+2*(n+1)+1:=by simp only[Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
   change (meteredTidy (i::L)).2≤(n+1+1)*(n+1+1)
   rw[hEq]
   unfold meteredTidy
   split <;> dsimp <;> omega
def rowNumericCharge (ser:Bool)(L R:List (List Bin))(c:Nat):Nat:=
 let R0:=raw ser L R c
 R0.length+(meteredTidy R0).2
def nodeNumericCharge (ser:Bool)(L R:List (List Bin))(C:Nat):Nat:=
 ((List.range (C+1)).map (rowNumericCharge ser L R)).sum
def cacheNumericCharge (io:Bool)(C:Nat):Plan→Nat
 |.leaf _=>C+1
 |.par p q=>cacheNumericCharge io C p+cacheNumericCharge io C q+nodeNumericCharge false (rows (cache io C p)) (rows (cache io C q)) C
 |.ser p q=>cacheNumericCharge io C p+cacheNumericCharge io C q+nodeNumericCharge true (rows (cache io C p)) (rows (cache io C q)) C
def nodeUpper (N C:Nat):Nat:=(C+1)*(rawBound N C+(rawBound N C+1)*(rawBound N C+1))
theorem node_work_bound (_field:K)(io ser:Bool)(p q:Plan)(N C:Nat)(hp:GilbertIntervalConnection.leaves p≤N)(hq:GilbertIntervalConnection.leaves q≤N):
 nodeNumericCharge ser (rows (cache io C p)) (rows (cache io C q)) C≤nodeUpper N C:=by
 rw[cache_rows,cache_rows]
 unfold nodeNumericCharge nodeUpper
 have H:=sum_le_length_mul ((List.range (C+1)).map (rowNumericCharge ser (table io p C) (table io q C))) (rawBound N C+(rawBound N C+1)*(rawBound N C+1)) (by
   intro x hx
   obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hx
   have hc':c≤C:=by have H:=List.mem_range.mp hc;omega
   have hR:=raw_length_bound (0:K) io ser p q N C c hc' hp hq
   let L:=raw ser (table io p C) (table io q C) c
   have hT:=meteredTidy_bound L
   have hMul:=Nat.mul_le_mul (Nat.add_le_add_right hR 1) (Nat.add_le_add_right hR 1)
   exact Nat.add_le_add hR (Nat.le_trans hT hMul))
 rw[List.length_map,List.length_range] at H
 exact H
theorem leaf_node_work_bound (N C:Nat):C+1≤nodeUpper N C:=by
 unfold nodeUpper
 have H:1≤rawBound N C+(rawBound N C+1)*(rawBound N C+1):=by
   have h:=Nat.mul_le_mul (show 1≤rawBound N C+1 by omega) (show 1≤rawBound N C+1 by omega)
   omega
 have H2:=Nat.mul_le_mul_left (C+1) H
 simpa using H2
theorem cache_work_bound (_field:K)(io:Bool)(p:Plan)(N C:Nat)(h:GilbertIntervalConnection.leaves p≤N):
 cacheNumericCharge io C p≤(2*GilbertIntervalConnection.leaves p-1)*nodeUpper N C:=by
 have pos:∀p:Plan,0<GilbertIntervalConnection.leaves p:=by
   intro p;induction p <;> simp_all[GilbertIntervalConnection.leaves] <;> omega
 induction p with
 |leaf w=>
   change C+1≤(2*1-1)*nodeUpper N C
   simpa using leaf_node_work_bound N C
 |par p q ih iq|ser p q ih iq=>
   have hp:GilbertIntervalConnection.leaves p≤N:=by change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at h;omega
   have hq:GilbertIntervalConnection.leaves q≤N:=by change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at h;omega
   have hL:=ih hp
   have hR:=iq hq
   have hN1:=node_work_bound (0:K) io false p q N C hp hq
   have hN2:=node_work_bound (0:K) io true p q N C hp hq
   have hA:2*GilbertIntervalConnection.leaves p-1+(2*GilbertIntervalConnection.leaves q-1)+1=
      2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1:=by have h1:=pos p;have h2:=pos q;omega
   have hB:((2*GilbertIntervalConnection.leaves p-1)*nodeUpper N C)+((2*GilbertIntervalConnection.leaves q-1)*nodeUpper N C)+nodeUpper N C=
      (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*nodeUpper N C:=by
      rw[←hA,Nat.add_mul,Nat.add_mul,Nat.one_mul]
   simp only[cacheNumericCharge,GilbertIntervalConnection.leaves]
   omega

theorem series_candidate_bound (_field:K)(io:Bool)(p q:Plan)(N C c t:Nat)(hc:c≤C)
 (hp:GilbertIntervalConnection.leaves p≤N)(hq:GilbertIntervalConnection.leaves q≤N):
 (seriesCacheCandidates (rows (cache io C p)) (rows (cache io C q)) c t).length≤rawBound N C:=by
 unfold seriesCacheCandidates
 rw[cache_rows,cache_rows]
 have H:=flatMap_length_bound (List.range (c+1))
    (fun a=>(GilbertQ3.read (table io p C) a).flatMap (fun i=>(GilbertQ3.read (table io q C) (c-a)).map (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2))))
    ((N*(C+1))*(N*(C+1))) (by
      intro a ha
      have hA:a≤c:=by have H:=List.mem_range.mp ha;omega
      have hL:=Std.le_trans (row_length_bound (0:K) io p C a (by omega)) (Nat.mul_le_mul_right (C+1) hp)
      have hR:=Std.le_trans (row_length_bound (0:K) io q C (c-a) (by omega)) (Nat.mul_le_mul_right (C+1) hq)
      have hF:=flatMap_length_bound (GilbertQ3.read (table io p C) a) (fun i=>(GilbertQ3.read (table io q C) (c-a)).map (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2))) (N*(C+1)) (by intro i hi;simpa using hR)
      exact Std.le_trans hF (Nat.mul_le_mul_right _ hL))
 rw[List.length_range] at H
 unfold rawBound
 rw[Nat.mul_assoc]
 exact Std.le_trans H (Nat.mul_le_mul_right _ (by omega))
def choiceCharge (L R:List (List Bin))(c:Nat)(s:ChoiceTriple):Nat:=
 (GilbertQ3.read L s.1).length+(GilbertQ3.read R (c-s.1)).length+2
theorem choice_charge_bound (_field:K)(io:Bool)(p q:Plan)(N C c:Nat)(hc:c≤C)
 (hp:GilbertIntervalConnection.leaves p≤N)(hq:GilbertIntervalConnection.leaves q≤N)(s:ChoiceTriple)(hs:s.1≤c):
 choiceCharge (rows (cache io C p)) (rows (cache io C q)) c s≤2*(N*(C+1))+2:=by
 unfold choiceCharge
 rw[cache_rows,cache_rows]
 have hL:=Std.le_trans (row_length_bound (0:K) io p C s.1 (by omega)) (Nat.mul_le_mul_right (C+1) hp)
 have hR:=Std.le_trans (row_length_bound (0:K) io q C (c-s.1) (by omega)) (Nat.mul_le_mul_right (C+1) hq)
 omega
theorem candidate_budget_bound (L R:List (List Bin))(c t:Nat)(s:ChoiceTriple)(hs:s∈seriesCacheCandidates L R c t):s.1≤c:=by
 unfold seriesCacheCandidates at hs
 obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hs
 obtain ⟨i,hi,h⟩:=List.mem_flatMap.mp h
 obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h
 have H:=List.mem_range.mp ha
 omega
theorem series_scan_charge (_field:K)(io:Bool)(p q:Plan)(N C c t:Nat)(hc:c≤C)
 (hp:GilbertIntervalConnection.leaves p≤N)(hq:GilbertIntervalConnection.leaves q≤N):
 let L:=rows (cache io C p)
 let R:=rows (cache io C q)
 ((seriesCacheCandidates L R c t).map (choiceCharge L R c)).sum≤rawBound N C*(2*(N*(C+1))+2):=by
 let L:=rows (cache io C p)
 let R:=rows (cache io C q)
 let S:=seriesCacheCandidates L R c t
 have hLen:S.length≤rawBound N C:=series_candidate_bound (0:K) io p q N C c t hc hp hq
 have H:=sum_le_length_mul (S.map (choiceCharge L R c)) (2*(N*(C+1))+2) (by
   intro x hx;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hx
   exact choice_charge_bound (0:K) io p q N C c hc hp hq s (candidate_budget_bound L R c t s hs))
 rw[List.length_map] at H
 exact Std.le_trans H (Nat.mul_le_mul_right _ hLen)
def traceNodes : Trace→Nat
 |.leaf _=>1
 |.par _ l r=>traceNodes l+traceNodes r+1
 |.ser _ _ _ l r=>traceNodes l+traceNodes r+1
theorem trace_size (io:Bool)(p:Plan)(c x:Nat)(r:Trace)(h:ValidTrace io p c x r):traceNodes r=2*GilbertIntervalConnection.leaves p-1:=by
 have hPos:∀p:Plan,0<GilbertIntervalConnection.leaves p:=by intro p;induction p <;> simp_all[GilbertIntervalConnection.leaves] <;> omega
 induction p generalizing c x r with
 |leaf w=>cases r <;> simp_all[ValidTrace,traceNodes,GilbertIntervalConnection.leaves]
 |par p q ih iq=>
   cases r with
   |leaf _|ser _ _ _ _ _=>exact False.elim h
   |par a l r=>
     obtain ⟨ha,hl,hr⟩:=h
     have H:=ih a x l hl
     have H':=iq (c-a) x r hr
     have hp:=hPos p
     have hq:=hPos q
     simp only[traceNodes,GilbertIntervalConnection.leaves]
     omega
 |ser p q ih iq=>
   cases r with
   |leaf _|par _ _ _=>exact False.elim h
   |ser a u v l r=>
     obtain ⟨ha,hl,hr,hT⟩:=h
     have H:=ih a u l hl
     have H':=iq (c-a) v r hr
     have hp:=hPos p
     have hq:=hPos q
     simp only[traceNodes,GilbertIntervalConnection.leaves]
     omega
end GilbertDPWork
#print axioms GilbertDPWork.cache_work_bound
#print axioms GilbertDPWork.series_scan_charge
#print axioms GilbertDPWork.trace_size
