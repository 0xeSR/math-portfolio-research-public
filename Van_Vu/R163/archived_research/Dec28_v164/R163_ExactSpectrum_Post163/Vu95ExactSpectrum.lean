import Vu95Triangular
namespace Vu95ExactSpectrum
open Lean.Grind Vu95Generic Vu95Triangular Vu95Count
variable {K:Type} [Field K]
theorem sumFin_head {n:Nat}(f:Fin (n+1)→K):sumFin f=f 0+sumFin (fun i:Fin n=>f i.succ):=by
 unfold sumFin
 rw[List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
 rfl
theorem upper_diag_eigen (n:Nat)(M:Fin n→Fin n→K)(lam:K)(hU:∀i j,j<i→M i j=0)
 (hDiag:∃i,M i i=lam):∃v,eigen M v lam:=by
 induction n with
 |zero=>obtain ⟨i,_⟩:=hDiag;exact Fin.elim0 i
 |succ n ih=>
   by_cases h0:M 0 0=lam
   · let v:Fin (n+1)→K:=Fin.cases 1 (fun _=>0)
     refine ⟨v,⟨0,by change (1:K)≠0;grind⟩,?_⟩
     intro i
     rw[sumFin_head]
     have hz:(fun j:Fin n=>M i j.succ*v j.succ)=(fun _=>0):=by
       funext j; change M i j.succ*0=0;grind
     rw[hz,sumFin_const]
     induction i using Fin.cases with
     |zero=>change M 0 0*1+0=lam*1;grind
     |succ i=>
       have h:=hU i.succ 0 (by change 0<i.val+1;omega)
       change M i.succ 0*1+0=lam*0
       grind
   · let T:Fin n→Fin n→K:=fun i j=>M i.succ j.succ
     have hT:∀i j,j<i→T i j=0:=fun i j h=>hU i.succ j.succ (by change j.val+1<i.val+1;omega)
     have hD:∃i,T i i=lam:=by
       obtain ⟨i,hi⟩:=hDiag
       induction i using Fin.cases with
       |zero=>exact False.elim (h0 hi)
       |succ i=>exact ⟨i,hi⟩
     obtain ⟨w,hw⟩:=ih T hT hD
     let c:=sumFin (fun j:Fin n=>M 0 j.succ*w j)
     let a:=c*(lam-M 0 0)⁻¹
     let v:Fin (n+1)→K:=Fin.cases a w
     obtain ⟨i,hi⟩:=hw.1
     refine ⟨v,⟨i.succ,hi⟩,?_⟩
     intro i
     rw[sumFin_head]
     induction i using Fin.cases with
     |zero=>
       change M 0 0*a+c=lam*a
       have hn:lam-M 0 0≠0:=by grind
       have he:=Field.mul_inv_cancel hn
       unfold a
       grind
     |succ i=>
       have h:=hU i.succ 0 (by change 0<i.val+1;omega)
       change M i.succ 0*a+sumFin (fun j:Fin n=>T i j*w j)=lam*w i
       rw[h,hw.2 i]
       grind
theorem upper_spectrum_exact {n:Nat}(M:Fin n→Fin n→K)(lam:K)(hU:∀i j,j<i→M i j=0):
 (∃v,eigen M v lam)↔∃i,M i i=lam:=by
 constructor
 · intro h
   apply Classical.byContradiction
   intro hn
   obtain ⟨v,hv⟩:=h
   have h0:∀i,M i i≠lam:=fun i hi=>hn ⟨i,hi⟩
   have hz:=upper_zero M v lam hU h0 hv.2
   obtain ⟨i,hi⟩:=hv.1
   exact hi (hz i)
 · exact upper_diag_eigen n M lam hU
theorem sum_perm {l r:List K}(h:List.Perm l r):l.sum=r.sum:=by
 induction h with
 |nil=>rfl
 |cons a h ih=>simp only[List.sum_cons,ih]
 |swap a b l=>simp only[List.sum_cons];grind
 |trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem sumFin_permutation {n:Nat}(f:Fin n→K)(p:Fin n→Fin n)(hi:∀i j,p i=p j→i=j)(hs:∀j,∃i,p i=j):
 sumFin (fun i=>f (p i))=sumFin f:=by
 have hN:((List.finRange n).map p).Nodup:=map_nodup p hi _ (List.nodup_finRange _)
 have hP:List.Perm ((List.finRange n).map p) (List.finRange n):=by
   apply (List.perm_ext_iff_of_nodup hN (List.nodup_finRange _)).mpr
   intro j
   constructor
   · intro _;exact List.mem_finRange _
   · intro _
     obtain ⟨i,hi⟩:=hs j
     exact List.mem_map.mpr ⟨i,List.mem_finRange _,hi⟩
 have H:=sum_perm (hP.map f)
 unfold sumFin
 rw[List.map_map] at H
 exact H

theorem eigen_reindex {n:Nat}(M:Fin n→Fin n→K)(p:Fin n→Fin n)
 (hi:∀i j,p i=p j→i=j)(hs:∀j,∃i,p i=j)(v:Fin n→K)(lam:K):
 eigen M v lam↔eigen (fun i j=>M (p i) (p j)) (fun i=>v (p i)) lam:=by
 constructor
 · intro h
   obtain ⟨j,hj⟩:=h.1
   obtain ⟨i,hi0⟩:=hs j
   refine ⟨⟨i,by change v (p i)≠0;rwa[hi0]⟩,?_⟩
   intro i
   rw[sumFin_permutation (fun j=>M (p i) j*v j) p hi hs]
   exact h.2 (p i)
 · intro h
   obtain ⟨i,hi0⟩:=h.1
   refine ⟨⟨p i,hi0⟩,?_⟩
   intro j
   obtain ⟨i,hi0⟩:=hs j
   have H:=h.2 i
   change sumFin (fun j=>M (p i) (p j)*v (p j))=lam*v (p i) at H
   rw[sumFin_permutation (fun j=>M (p i) j*v j) p hi hs,hi0] at H
   exact H
theorem rank_spectrum_exact {n:Nat}(M:Fin n→Fin n→K)(r:Fin n→Fin n)
 (hi:∀i j,r i=r j→i=j)(hs:∀j,∃i,r i=j)
 (hU:∀i j,r j<r i→M i j=0)(lam:K):
 (∃v,eigen M v lam)↔∃i,M i i=lam:=by
 let p:Fin n→Fin n:=fun i=>Classical.choose (hs i)
 have hp:∀i,r (p i)=i:=fun i=>Classical.choose_spec (hs i)
 have hpi:∀i j,p i=p j→i=j:=by intro i j h;rw[←hp i,←hp j,h]
 have hps:∀j,∃i,p i=j:=fun j=>⟨r j,hi _ _ (hp (r j))⟩
 let T:Fin n→Fin n→K:=fun i j=>M (p i) (p j)
 have hT:∀i j,j<i→T i j=0:=by
   intro i j h
   apply hU
   rw[hp i,hp j]
   exact h
 constructor
 · intro h
   obtain ⟨v,hv⟩:=h
   have hE:∃w,eigen T w lam:=⟨fun i=>v (p i),(eigen_reindex M p hpi hps v lam).mp hv⟩
   obtain ⟨i,hi0⟩:=(upper_spectrum_exact T lam hT).mp hE
   exact ⟨p i,hi0⟩
 · intro h
   obtain ⟨i,hi0⟩:=h
   obtain ⟨j,hj⟩:=hps i
   have hD:∃j,T j j=lam:=⟨j,by unfold T;rw[hj];exact hi0⟩
   obtain ⟨w,hw⟩:=(upper_spectrum_exact T lam hT).mpr hD
   let v:Fin n→K:=fun i=>w (r i)
   have he:(fun i=>v (p i))=w:=by funext i;unfold v;rw[hp]
   rw[←he] at hw
   exact ⟨v,(eigen_reindex M p hpi hps v lam).mpr hw⟩

theorem reEven_eigen_rev {m:Nat}(M:EvenIndex m→EvenIndex m→K)(v:EvenIndex m→K)(lam:K)(h:evEven M v lam):
 eigen (reEven m M) (fun i=>v (toEven m i)) lam:=by
 obtain ⟨i,hi⟩:=h.1
 refine ⟨⟨fromEven m i,by change v (toEven m (fromEven m i))≠0;rwa[to_from_even]⟩,?_⟩
 intro i
 rw[←sumEven_reindex m]
 simpa[reEven,to_from_even] using h.2 (toEven m i)
theorem reOdd_eigen_rev {m:Nat}(M:OddIndex m→OddIndex m→K)(v:OddIndex m→K)(lam:K)(h:evOdd M v lam):
 eigen (reOdd m M) (fun i=>v (toOdd m i)) lam:=by
 obtain ⟨i,hi⟩:=h.1
 refine ⟨⟨fromOdd m i,by change v (toOdd m (fromOdd m i))≠0;rwa[to_from_odd]⟩,?_⟩
 intro i
 rw[←sumOdd_reindex m]
 simpa[reOdd,to_from_odd] using h.2 (toOdd m i)
theorem triEven_exact {m:Nat}(a b:Mask m)(lam:K):
 (∃v,evEven (triEven a b) v lam)↔∃i,diagEven a b i=lam:=by
 let r:Fin (m+m)→Fin (m+m):=fun i=>⟨rankEven (toEven m i),rankEven_bound _⟩
 have hi:∀i j,r i=r j→i=j:=by
   intro i j h
   have he:=rankEven_inj (toEven m i) (toEven m j) (congrArg Fin.val h)
   simpa[from_to_even] using congrArg (fromEven m) he
 have hs:∀j,∃i,r i=j:=by
   intro j
   obtain ⟨i,hi⟩:=rankEven_surj j.val j.isLt
   refine ⟨fromEven m i,Fin.ext ?_⟩
   change rankEven (toEven m (fromEven m i))=j.val
   rwa[to_from_even]
 have hU:∀i j,r j<r i→reEven m (triEven (K:=K) a b) i j=0:=by
   intro i j h
   exact triEven_upper a b (toEven m i) (toEven m j) h
 have hD:∀i,triEven (K:=K) a b i i=diagEven a b i:=by
   intro i
   cases i with
   |inl i=>exact triEven_diag_first a b i
   |inr i=>exact triEven_diag_second a b i
 constructor
 · intro h
   obtain ⟨v,hv⟩:=h
   obtain ⟨i,hi0⟩:=(rank_spectrum_exact _ r hi hs hU lam).mp ⟨fun i=>v (toEven m i),reEven_eigen_rev _ _ _ hv⟩
   exact ⟨toEven m i,(hD _).symm.trans hi0⟩
 · intro h
   obtain ⟨i,hi0⟩:=h
   have H:∃j,reEven m (triEven (K:=K) a b) j j=lam:=⟨fromEven m i,by simp[reEven,to_from_even,hD,hi0]⟩
   obtain ⟨v,hv⟩:=(rank_spectrum_exact _ r hi hs hU lam).mpr H
   exact ⟨_,reEven_eigen m _ _ _ hv⟩
theorem triOdd_exact {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(lam:K):
 (∃v,evOdd (triOdd a b p q z) v lam)↔∃i,diagOdd a b z i=lam:=by
 let r:Fin (m+m+1)→Fin (m+m+1):=fun i=>⟨rankOdd (toOdd m i),rankOdd_bound _⟩
 have hi:∀i j,r i=r j→i=j:=by
   intro i j h
   have he:=rankOdd_inj (toOdd m i) (toOdd m j) (congrArg Fin.val h)
   simpa[from_to_odd] using congrArg (fromOdd m) he
 have hs:∀j,∃i,r i=j:=by
   intro j
   obtain ⟨i,hi⟩:=rankOdd_surj j.val j.isLt
   refine ⟨fromOdd m i,Fin.ext ?_⟩
   change rankOdd (toOdd m (fromOdd m i))=j.val
   rwa[to_from_odd]
 have hU:∀i j,r j<r i→reOdd m (triOdd (K:=K) a b p q z) i j=0:=by
   intro i j h
   exact triOdd_upper a b p q z (toOdd m i) (toOdd m j) h
 have hD:∀i,triOdd (K:=K) a b p q z i i=diagOdd a b z i:=by
   intro i
   rcases i with (i|i)|i
   · exact triOdd_diag_first a b p q z i
   · exact triOdd_diag_second a b p q z i
   · cases i;exact triOdd_diag_last a b p q z
 constructor
 · intro h
   obtain ⟨v,hv⟩:=h
   obtain ⟨i,hi0⟩:=(rank_spectrum_exact _ r hi hs hU lam).mp ⟨fun i=>v (toOdd m i),reOdd_eigen_rev _ _ _ hv⟩
   exact ⟨toOdd m i,(hD _).symm.trans hi0⟩
 · intro h
   obtain ⟨i,hi0⟩:=h
   have H:∃j,reOdd m (triOdd (K:=K) a b p q z) j j=lam:=⟨fromOdd m i,by simp[reOdd,to_from_odd,hD,hi0]⟩
   obtain ⟨v,hv⟩:=(rank_spectrum_exact _ r hi hs hU lam).mpr H
   exact ⟨_,reOdd_eigen m _ _ _ hv⟩

theorem PEven_scale {m:Nat}(v:EvenIndex m→K)(a:K):
 PEven (fun i=>a*v i)=(fun i=>a*PEven v i):=by
 funext i;cases i <;> simp[PEven] <;> grind
theorem POdd_scale {m:Nat}(v:OddIndex m→K)(a:K):
 POdd (fun i=>a*v i)=(fun i=>a*POdd v i):=by
 funext i;rcases i with (i|i)|i <;> simp[POdd] <;> grind
theorem even_exact {m:Nat}(a b:Mask m)(lam:K):
 (∃v,evEven (evenMat a b) v lam)↔∃i,diagEven a b i=lam:=by
 rw[←triEven_exact]
 constructor
 · intro h
   obtain ⟨v,hv⟩:=h
   let w:=QEven v
   have hp:PEven w=v:=(PEven_inv v).1
   refine ⟨w,?_,?_⟩
   · apply Classical.byContradiction
     intro h
     have hz:w=(fun _=>0):=by funext i;apply Classical.byContradiction;intro hn;exact h ⟨i,hn⟩
     obtain ⟨i,hi⟩:=hv.1
     apply hi
     rw[←hp,hz]
     cases i <;> simp[PEven] <;> grind
   · intro i
     have H:actEven (evenMat a b) v=(fun i=>lam*v i):=funext hv.2
     rw[←hp,conjEven,←PEven_scale] at H
     have HH:=congrArg QEven H
     rw[(PEven_inv _).2,(PEven_inv _).2] at HH
     exact congrFun HH i
 · intro h
   obtain ⟨w,hw⟩:=h
   refine ⟨PEven w,?_,?_⟩
   · apply Classical.byContradiction
     intro h
     have hz:PEven w=(fun _=>0):=by funext i;apply Classical.byContradiction;intro hn;exact h ⟨i,hn⟩
     have H:=congrArg QEven hz
     rw[(PEven_inv _).2] at H
     obtain ⟨i,hi⟩:=hw.1
     apply hi
     rw[H]
     cases i <;> simp[QEven] <;> grind
   · intro i
     have H:actEven (triEven a b) w=(fun i=>lam*w i):=funext hw.2
     exact congrFun ((conjEven a b w).trans ((congrArg PEven H).trans (PEven_scale w lam))) i
theorem odd_exact {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(lam:K):
 (∃v,evOdd (oddMat a b p q z) v lam)↔∃i,diagOdd a b z i=lam:=by
 rw[←triOdd_exact a b p q z]
 constructor
 · intro h
   obtain ⟨v,hv⟩:=h
   let w:=QOdd v
   have hp:POdd w=v:=(POdd_inv v).1
   refine ⟨w,?_,?_⟩
   · apply Classical.byContradiction
     intro h
     have hz:w=(fun _=>0):=by funext i;apply Classical.byContradiction;intro hn;exact h ⟨i,hn⟩
     obtain ⟨i,hi⟩:=hv.1
     apply hi
     rw[←hp,hz]
     rcases i with (i|i)|i <;> simp[POdd] <;> grind
   · intro i
     have H:actOdd (oddMat a b p q z) v=(fun i=>lam*v i):=funext hv.2
     rw[←hp,conjOdd,←POdd_scale] at H
     have HH:=congrArg QOdd H
     rw[(POdd_inv _).2,(POdd_inv _).2] at HH
     exact congrFun HH i
 · intro h
   obtain ⟨w,hw⟩:=h
   refine ⟨POdd w,?_,?_⟩
   · apply Classical.byContradiction
     intro h
     have hz:POdd w=(fun _=>0):=by funext i;apply Classical.byContradiction;intro hn;exact h ⟨i,hn⟩
     have H:=congrArg QOdd hz
     rw[(POdd_inv _).2] at H
     obtain ⟨i,hi⟩:=hw.1
     apply hi
     rw[H]
     rcases i with (i|i)|i <;> simp[QOdd] <;> grind
   · intro i
     have H:actOdd (triOdd a b p q z) w=(fun i=>lam*w i):=funext hw.2
     exact congrFun ((conjOdd a b p q z w).trans ((congrArg POdd H).trans (POdd_scale w lam))) i
theorem even_fin_exact {m:Nat}(a b:Mask m)(lam:K):
 (∃v,eigen (reEven m (evenMat a b)) v lam)↔∃i,diagEven a b i=lam:=by
 constructor
 · intro h
   obtain ⟨v,hv⟩:=h
   exact (even_exact a b lam).mp ⟨_,reEven_eigen m _ _ _ hv⟩
 · intro h
   obtain ⟨v,hv⟩:=(even_exact a b lam).mpr h
   exact ⟨_,reEven_eigen_rev _ _ _ hv⟩
theorem odd_fin_exact {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(lam:K):
 (∃v,eigen (reOdd m (oddMat a b p q z)) v lam)↔∃i,diagOdd a b z i=lam:=by
 constructor
 · intro h
   obtain ⟨v,hv⟩:=h
   exact (odd_exact a b p q z lam).mp ⟨_,reOdd_eigen m _ _ _ hv⟩
 · intro h
   obtain ⟨v,hv⟩:=(odd_exact a b p q z lam).mpr h
   exact ⟨_,reOdd_eigen_rev _ _ _ hv⟩
end Vu95ExactSpectrum
#print axioms Vu95ExactSpectrum.upper_spectrum_exact
#print axioms Vu95ExactSpectrum.sumFin_permutation
#print axioms Vu95ExactSpectrum.rank_spectrum_exact
#print axioms Vu95ExactSpectrum.triEven_exact
#print axioms Vu95ExactSpectrum.triOdd_exact
#print axioms Vu95ExactSpectrum.even_fin_exact
#print axioms Vu95ExactSpectrum.odd_fin_exact
