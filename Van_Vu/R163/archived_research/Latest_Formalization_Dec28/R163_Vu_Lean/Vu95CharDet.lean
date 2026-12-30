import Vu95Triangular
import VuDetRank
namespace Vu95CharDet
open Vu95Generic Vu95Triangular VuDetWords VuDetRows VuDetUnique VuDetRank VuDetMultiply VuDetSimilarity Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
noncomputable def colsEven (m:Nat):List (EvenIndex m):=rankCols rankEven (m+m) rankEven_surj
noncomputable def colsOdd (m:Nat):List (OddIndex m):=rankCols rankOdd (m+m+1) rankOdd_surj
def ordEven (m:Nat):List (EvenIndex m):=(List.finRange m).map Sum.inl++(List.finRange m).map Sum.inr
def ordOdd (m:Nat):List (OddIndex m):=(ordEven m).map Sum.inl++[Sum.inr ()]
theorem ordEven_nodup (m:Nat):(ordEven m).Nodup:=by
 unfold ordEven
 rw[List.nodup_append]
 refine ⟨map_nodup_inj _ (fun _ _ h=>Sum.inl.inj h) _ (List.nodup_finRange m),
   map_nodup_inj _ (fun _ _ h=>Sum.inr.inj h) _ (List.nodup_finRange m),?_⟩
 intro a ha b hb he
 obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
 obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
 contradiction
theorem ordOdd_nodup (m:Nat):(ordOdd m).Nodup:=by
 unfold ordOdd
 rw[List.nodup_append]
 refine ⟨map_nodup_inj _ (fun _ _ h=>Sum.inl.inj h) _ (ordEven_nodup m),by simp,?_⟩
 intro a ha b hb he
 obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
 simp at hb
 subst b
 contradiction
theorem ordEven_complete (m:Nat)(i:EvenIndex m):i∈ordEven m:=by
 unfold ordEven
 cases i with
 |inl i=>exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
 |inr i=>exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
theorem ordOdd_complete (m:Nat)(i:OddIndex m):i∈ordOdd m:=by
 unfold ordOdd
 cases i with
 |inl i=>exact List.mem_append_left _ (List.mem_map.mpr ⟨i,ordEven_complete m i,rfl⟩)
 |inr i=>cases i;exact List.mem_append_right _ List.mem_cons_self
theorem colsEven_perm (m:Nat):(colsEven m).Perm (ordEven m):=by
 apply (List.perm_ext_iff_of_nodup (rankCols_nodup rankEven (m+m) rankEven_surj) (ordEven_nodup m)).mpr
 intro i
 exact ⟨fun _=>ordEven_complete m i,fun _=>rankCols_complete rankEven (m+m) rankEven_surj rankEven_inj rankEven_bound i⟩
theorem colsOdd_perm (m:Nat):(colsOdd m).Perm (ordOdd m):=by
 apply (List.perm_ext_iff_of_nodup (rankCols_nodup rankOdd (m+m+1) rankOdd_surj) (ordOdd_nodup m)).mpr
 intro i
 exact ⟨fun _=>ordOdd_complete m i,fun _=>rankCols_complete rankOdd (m+m+1) rankOdd_surj rankOdd_inj rankOdd_bound i⟩
theorem ordEven_sum {m:Nat}(f:EvenIndex m→K):((ordEven m).map f).sum=sumEven f:=by
 unfold ordEven sumEven sumFin
 rw[VuDetRank.sum_append,List.map_map,List.map_map]
 rfl
theorem ordOdd_sum {m:Nat}(f:OddIndex m→K):((ordOdd m).map f).sum=sumOdd f:=by
 unfold ordOdd sumOdd
 rw[VuDetRank.sum_append,List.map_map]
 change ((ordEven m).map (fun i=>f (Sum.inl i))).sum+(f (Sum.inr ())+0)=_
 rw[ordEven_sum]
 grind
theorem actEven_eq {m:Nat}(M:EvenIndex m→EvenIndex m→K)(v:EvenIndex m→K):
 act (colsEven m) M v=actEven M v:=by
 funext i
 unfold act actEven
 rw[VuDetRows.sum_perm ((colsEven_perm m).map (fun j=>M i j*v j)),ordEven_sum]
theorem actOdd_eq {m:Nat}(M:OddIndex m→OddIndex m→K)(v:OddIndex m→K):
 act (colsOdd m) M v=actOdd M v:=by
 funext i
 unfold act actOdd
 rw[VuDetRows.sum_perm ((colsOdd_perm m).map (fun j=>M i j*v j)),ordOdd_sum]
def prodFin {n:Nat}(f:Fin n→K):K:=((List.finRange n).map f).prod
def power (x:K):Nat→K
 |0=>1
 |n+1=>x*power x n
theorem prodFin_const (n:Nat)(x:K):prodFin (fun _:Fin n=>x)=power x n:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   unfold prodFin at *
   rw[List.finRange_succ,List.map_cons,List.prod_cons,List.map_map]
   change x*((List.finRange n).map (fun _:Fin n=>x)).prod=x*power x n
   rw[ih]
theorem even_diag_product {m:Nat}(a b:Mask m)(lam:K):
 ((colsEven m).map (fun i=>lam-triEven (K:=K) a b i i)).prod=
 prodFin (fun i=>lam-sign (K:=K) (a i i)-sign (b i i))*power lam m:=by
 rw[prod_perm ((colsEven_perm m).map (fun i=>lam-triEven (K:=K) a b i i))]
 unfold ordEven
 rw[prod_append,List.map_map,List.map_map]
 have he:(List.finRange m).map (fun i=>lam-triEven (K:=K) a b (Sum.inl i) (Sum.inl i))=
    (List.finRange m).map (fun i=>lam-sign (K:=K) (a i i)-sign (b i i)):=by
   apply List.map_congr_left
   intro i _
   rw[triEven_diag_first]
   grind
 have hf:(List.finRange m).map (fun i=>lam-triEven (K:=K) a b (Sum.inr i) (Sum.inr i))=
    (List.finRange m).map (fun _=>lam):=by
   apply List.map_congr_left
   intro i _
   rw[triEven_diag_second]
   grind
 change ((List.finRange m).map (fun i=>lam-triEven (K:=K) a b (Sum.inl i) (Sum.inl i))).prod*
   ((List.finRange m).map (fun i=>lam-triEven (K:=K) a b (Sum.inr i) (Sum.inr i))).prod=_
 rw[he,hf]
 change prodFin (fun i=>lam-sign (K:=K) (a i i)-sign (b i i))*prodFin (fun _:Fin m=>lam)=_
 rw[prodFin_const]
theorem odd_diag_product {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(lam:K):
 ((colsOdd m).map (fun i=>lam-triOdd (K:=K) a b p q z i i)).prod=
 prodFin (fun i=>lam-sign (K:=K) (a i i)-sign (b i i))*power lam m*(lam-sign z):=by
 rw[prod_perm ((colsOdd_perm m).map (fun i=>lam-triOdd (K:=K) a b p q z i i))]
 unfold ordOdd
 rw[prod_append,List.map_map]
 change ((ordEven m).map (fun i=>lam-triEven (K:=K) a b i i)).prod*((lam-sign z)*1)=_
 have hh:=even_diag_product a b lam
 rw[prod_perm ((colsEven_perm m).map (fun i=>lam-triEven (K:=K) a b i i))] at hh
 rw[hh]
 grind
theorem even_characteristic {m:Nat}(a b:Mask m)(hchar:(1:K)≠ -1)(lam:K):
 det rankEven (colsEven m) (shift (evenMat a b) lam)=
 prodFin (fun i=>lam-sign (K:=K) (a i i)-sign (b i i))*power lam m:=by
 have h:=rank_det_shift rankEven (fun i j h=>rankEven_inj i j h) (colsEven m)
   (rankCols_nodup rankEven (m+m) rankEven_surj) (rankCols_sorted rankEven (m+m) rankEven_surj)
   (rankCols_complete rankEven (m+m) rankEven_surj rankEven_inj rankEven_bound) hchar
   (evenMat a b) (triEven a b) PEven QEven
   (fun r s=>by funext i;cases i <;> simp[PEven] <;> grind)
   (fun c r=>by funext i;cases i <;> simp[PEven] <;> grind)
   (fun r s=>by funext i;cases i <;> simp[QEven] <;> grind)
   (fun c r=>by funext i;cases i <;> simp[QEven] <;> grind)
   (fun v=>(PEven_inv v).1)
   (fun v=>by rw[actEven_eq,actEven_eq];exact conjEven a b v)
   (triEven_upper a b) lam
 rw[even_diag_product a b lam] at h
 exact h
theorem odd_characteristic {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(hchar:(1:K)≠ -1)(lam:K):
 det rankOdd (colsOdd m) (shift (oddMat a b p q z) lam)=
 prodFin (fun i=>lam-sign (K:=K) (a i i)-sign (b i i))*power lam m*(lam-sign z):=by
 have h:=rank_det_shift rankOdd (fun i j h=>rankOdd_inj i j h) (colsOdd m)
   (rankCols_nodup rankOdd (m+m+1) rankOdd_surj) (rankCols_sorted rankOdd (m+m+1) rankOdd_surj)
   (rankCols_complete rankOdd (m+m+1) rankOdd_surj rankOdd_inj rankOdd_bound) hchar
   (oddMat a b p q z) (triOdd a b p q z) POdd QOdd
   (fun r s=>by funext i;rcases i with (i|i)|i <;> simp[POdd] <;> grind)
   (fun c r=>by funext i;rcases i with (i|i)|i <;> simp[POdd] <;> grind)
   (fun r s=>by funext i;rcases i with (i|i)|i <;> simp[QOdd] <;> grind)
   (fun c r=>by funext i;rcases i with (i|i)|i <;> simp[QOdd] <;> grind)
   (fun v=>(POdd_inv v).1)
   (fun v=>by rw[actOdd_eq,actOdd_eq];exact conjOdd a b p q z v)
   (triOdd_upper a b p q z) lam
 rw[odd_diag_product a b p q z lam] at h
 exact h
end Vu95CharDet
#print axioms Vu95CharDet.even_characteristic
#print axioms Vu95CharDet.odd_characteristic

