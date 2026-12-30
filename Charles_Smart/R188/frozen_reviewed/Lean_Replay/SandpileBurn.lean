import Std
namespace SandpileBurn
open Lean.Grind
abbrev Pt:=Int×Int
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
def east (p:Pt):Pt:=(p.1+1,p.2)
def west (p:Pt):Pt:=(p.1-1,p.2)
def north (p:Pt):Pt:=(p.1,p.2+1)
def south (p:Pt):Pt:=(p.1,p.2-1)
def Nbr (p q:Pt):Prop:=q=east p∨q=west p∨q=north p∨q=south p
def lap (u:Pt→Int)(p:Pt):Int:=u (east p)+u (west p)+u (north p)+u (south p)-4*u p
noncomputable def miss (Y:Pt→Prop)(p:Pt):Int:=if Y p then 0 else 1
noncomputable def missing (Y:Pt→Prop)(p:Pt):Int:=miss Y (east p)+miss Y (west p)+miss Y (north p)+miss Y (south p)
def Rule (u:Pt→Int)(Y:Pt→Prop):Prop:=∀p,Y p→lap u p+missing Y p≤2
theorem miss_nonneg (Y:Pt→Prop)(p:Pt):0≤miss Y p:=by unfold miss;split <;> omega
theorem miss_yes (Y:Pt→Prop)(p:Pt)(h:Y p):miss Y p=0:=by unfold miss;rw[if_pos h]
theorem miss_no (Y:Pt→Prop)(p:Pt)(h:¬Y p):miss Y p=1:=by unfold miss;rw[if_neg h]
theorem miss_zero (Y:Pt→Prop)(p:Pt)(h:miss Y p=0):Y p:=by unfold miss at h;split at h <;> grind
theorem forced_all (u:Pt→Int)(Y:Pt→Prop)(h:Rule u Y)(p q:Pt)(hp:Y p)(hh:2≤lap u p)(hn:Nbr p q):Y q:=by
 have hR:=h p hp
 unfold missing at hR
 have ha:=miss_nonneg Y (east p)
 have hb:=miss_nonneg Y (west p)
 have hc:=miss_nonneg Y (north p)
 have hd:=miss_nonneg Y (south p)
 rcases hn with hq|hq|hq|hq <;> subst q <;> apply miss_zero Y _ <;> omega
theorem forced_pair (u:Pt→Int)(Y:Pt→Prop)(h:Rule u Y)(p q r:Pt)(hp:Y p)(hh:1≤lap u p)
 (hq:Nbr p q)(hr:Nbr p r)(hne:q≠r):Y q∨Y r:=by
 by_cases hQ:Y q
 · exact Or.inl hQ
 · by_cases hR:Y r
   · exact Or.inr hR
   · have h1:=h p hp
     unfold missing at h1
     have ha:=miss_nonneg Y (east p)
     have hb:=miss_nonneg Y (west p)
     have hc:=miss_nonneg Y (north p)
     have hd:=miss_nonneg Y (south p)
     have hQ':miss Y q=1:=miss_no Y q hQ
     have hR':miss Y r=1:=miss_no Y r hR
     rcases hq with he|he|he|he <;> rcases hr with hf|hf|hf|hf <;> subst q <;> subst r <;> first | contradiction | omega
theorem cycle_full (n:Nat)(S:Nat→Prop)(hn:3≤n)
 (hord:∀i,1≤i→i<n→S i→S (i-1)∧S ((i+1)%n))
 (hexc:S 0→S 1∨S (n-1))
 (hne:∃i,i<n∧S i):∀i,i<n→S i:=by
 have down:∀i,1≤i→i<n→S i→S 1:=by
   intro i;induction i with
   | zero=>omega
   | succ i ih=>
     intro hi hj hs
     by_cases hz:i=0
     · subst i;exact hs
     · have hh:=hord (i+1) hi hj hs
       have he:(i+1)-1=i:=by omega
       rw[he] at hh
       exact ih (by omega) (by omega) hh.1
 obtain ⟨i,hi,hs⟩:=hne
 have hS1:S 1:=by
   by_cases hz:i=0
   · subst i
     rcases hexc hs with h|h
     · exact h
     · exact down (n-1) (by omega) (by omega) h
   · exact down i (by omega) hi hs
 have hS0:S 0:=(hord 1 (by omega) (by omega) hS1).1
 intro i
 induction i with
 | zero=>intro _;exact hS0
 | succ i ih=>
   intro hi
   by_cases hz:i=0
   · subst i;exact hS1
   · have hh:=hord i (by omega) (by omega) (ih (by omega))
     rw[Nat.mod_eq_of_lt hi] at hh
     exact hh.2
structure Cycle where
 n:Nat
 v:Nat→Pt
 size:3≤n
 prev:∀i,i<n→Nbr (v i) (v (if i=0 then n-1 else i-1))
 next:∀i,i<n→Nbr (v i) (v ((i+1)%n))
 distinct:∀i,i<n→v (if i=0 then n-1 else i-1)≠v ((i+1)%n)
def On (C:Cycle)(p:Pt):Prop:=∃i,i<C.n∧C.v i=p
def Covered (cs:List Cycle)(p:Pt):Prop:=∃C∈cs,On C p
theorem cycle_clean (u:Pt→Int)(Y:Pt→Prop)(h:Rule u Y)(C:Cycle)
 (hord:∀i,1≤i→i<C.n→Y (C.v i)→2≤lap u (C.v i))
 (hexc:Y (C.v 0)→1≤lap u (C.v 0))
 (hanchor:∃i,i<C.n∧¬Y (C.v i)):∀p,On C p→¬Y p:=by
 intro p hp hY
 obtain ⟨i,hi,he⟩:=hp
 have hne:∃i,i<C.n∧Y (C.v i):=⟨i,hi,by rwa[he]⟩
 have hF:=cycle_full C.n (fun i=>Y (C.v i)) C.size (by
   intro i h1 h2 hS
   have hH:=hord i h1 h2 hS
   have hPrev:=C.prev i h2
   rw[if_neg (by omega:i≠0)] at hPrev
   exact ⟨forced_all u Y h _ _ hS hH hPrev,forced_all u Y h _ _ hS hH (C.next i h2)⟩)
   (by
     intro hS
     have hH:=hexc hS
     have hP:=C.prev 0 (by have h:=C.size;omega)
     have hN:=C.next 0 (by have h:=C.size;omega)
     have hd:=C.distinct 0 (by have h:=C.size;omega)
     have hm:1%C.n=1:=Nat.mod_eq_of_lt (by have h:=C.size;omega)
     simp only[Nat.zero_add,hm] at hP hN hd
     exact (forced_pair u Y h _ _ _ hS hH hP hN hd).symm) hne
 obtain ⟨j,hj,hn⟩:=hanchor
 exact hn (hF j hj)
def StepOK (u:Pt→Int)(outside:Pt→Prop)(past:List Cycle)(C:Cycle):Prop:=
 (∀i,1≤i→i<C.n→2≤lap u (C.v i)∨outside (C.v i)∨Covered past (C.v i))∧
 (1≤lap u (C.v 0)∨outside (C.v 0)∨Covered past (C.v 0))∧
 (∃i,i<C.n∧(outside (C.v i)∨Covered past (C.v i)))
def WebOK (u:Pt→Int)(outside:Pt→Prop)(past:List Cycle):List Cycle→Prop
 | []=>True
 | C::cs=>StepOK u outside past C∧WebOK u outside (C::past) cs
theorem clear_web (u:Pt→Int)(Y outside:Pt→Prop)(h:Rule u Y)(hout:∀p,outside p→¬Y p)
 (past cs:List Cycle)(hPast:∀p,Covered past p→¬Y p)(hWeb:WebOK u outside past cs):
 ∀p,Covered cs p→¬Y p:=by
 induction cs generalizing past with
 | nil=>intro p hc;obtain ⟨c,hc,_⟩:=hc;simp at hc
 | cons C cs ih=>
   have hStep:=hWeb.1
   have hNext:=hWeb.2
   have hC:∀p,On C p→¬Y p:=by
     apply cycle_clean u Y h C
     · intro i h1 h2 hY
       rcases hStep.1 i h1 h2 with hH|hO|hP
       · exact hH
       · exact False.elim (hout _ hO hY)
       · exact False.elim (hPast _ hP hY)
     · intro hY
       rcases hStep.2.1 with hH|hO|hP
       · exact hH
       · exact False.elim (hout _ hO hY)
       · exact False.elim (hPast _ hP hY)
     · obtain ⟨i,hi,hh⟩:=hStep.2.2
       refine ⟨i,hi,?_⟩
       rcases hh with hO|hP
       · exact hout _ hO
       · exact hPast _ hP
   have hP':∀p,Covered (C::past) p→¬Y p:=by
     intro p hp
     obtain ⟨D,hD,ho⟩:=hp
     rcases List.mem_cons.mp hD with he|hm
     · subst D;exact hC p ho
     · exact hPast p ⟨D,hm,ho⟩
   have hTail:=ih (C::past) hP' hNext
   intro p hp
   obtain ⟨D,hD,ho⟩:=hp
   rcases List.mem_cons.mp hD with he|hm
   · subst D;exact hC p ho
   · exact hTail p ⟨D,hm,ho⟩
def LocalOK (u:Pt→Int)(outside:Pt→Prop)(cs:List Cycle):Prop:=
 ∀p,¬outside p→¬Covered cs p→∃T:Pt→Prop,T p∧
 (∀x,T x→∀y,Nbr x y→T y∨outside y∨Covered cs y)∧
 (∀Y:Pt→Prop,(∀x,Y x→T x)→(∃x,Y x)→¬Rule u Y)
theorem interior_clear (u:Pt→Int)(Y outside:Pt→Prop)(cs:List Cycle)(h:Rule u Y)
 (hout:∀p,outside p→¬Y p)(hweb:∀p,Covered cs p→¬Y p)(hlocal:LocalOK u outside cs):
 ∀p,¬Y p:=by
 intro p hp
 have hO:¬outside p:=fun he=>hout p he hp
 have hW:¬Covered cs p:=fun he=>hweb p he hp
 obtain ⟨T,hT,hN,hR⟩:=hlocal p hO hW
 let Z:Pt→Prop:=fun x=>Y x∧T x
 have hEq:∀x,T x→∀y,Nbr x y→(Y y↔Z y):=by
   intro x hx y hy
   constructor
   · intro hY
     rcases hN x hx y hy with ht|ho|hw
     · exact ⟨hY,ht⟩
     · exact False.elim (hout y ho hY)
     · exact False.elim (hweb y hw hY)
   · intro hz;exact hz.1
 have hMiss:∀x,T x→∀y,Nbr x y→miss Z y=miss Y y:=by
   intro x hx y hy
   have he:=hEq x hx y hy
   by_cases hY:Y y
   · rw[miss_yes _ _ (he.1 hY),miss_yes _ _ hY]
   · rw[miss_no _ _ (fun hz=>hY (he.2 hz)),miss_no _ _ hY]
 have hRule:Rule u Z:=by
   intro x hx
   have h1:=h x hx.1
   unfold missing at *
   rw[hMiss x hx.2 _ (Or.inl rfl),hMiss x hx.2 _ (Or.inr (Or.inl rfl)),
      hMiss x hx.2 _ (Or.inr (Or.inr (Or.inl rfl))),hMiss x hx.2 _ (Or.inr (Or.inr (Or.inr rfl)))]
   exact h1
 exact hR Z (fun x hx=>hx.2) ⟨p,hp,hT⟩ hRule
def inside (n:Nat)(p:Pt):Prop:=0<p.1∧p.1<(n:Int)∧0<p.2∧p.2<(n:Int)
def outside (n:Nat)(p:Pt):Prop:=¬inside n p
def gap (u v:Pt→Int)(p:Pt):Int:=u p-v p
def rowBound (f:Pt→Int)(i:Nat):Nat→Int
 | 0=>f (i,0)
 | j+1=>max (rowBound f i j) (f (i,j+1))
theorem row_bound (f:Pt→Int)(i j n:Nat)(hj:j≤n):f (i,j)≤rowBound f i n:=by
 induction n with
 | zero=>have he:j=0:=by omega
         subst j
         exact Int.le_refl _
 | succ n ih=>
   by_cases h:j≤n
   · have h1:=ih h
     simp only[rowBound,Int.max_def]
     split <;> omega
   · have he:j=n+1:=by omega
     rw[he]
     simp only[rowBound,Int.max_def]
     have he':((n+1:Nat):Int)=(n:Int)+1:=by omega
     rw[he']
     split <;> omega
def rectBound (f:Pt→Int)(n:Nat):Nat→Int
 | 0=>rowBound f 0 n
 | i+1=>max (rectBound f n i) (rowBound f (i+1) n)
theorem rect_bound (f:Pt→Int)(i j m n:Nat)(hi:i≤m)(hj:j≤n):f (i,j)≤rectBound f n m:=by
 induction m with
 | zero=>have he:i=0:=by omega
         subst i
         exact row_bound f 0 j n hj
 | succ m ih=>
   by_cases h:i≤m
   · have h1:=ih h
     simp only[rectBound,Int.max_def]
     split <;> omega
   · have he:i=m+1:=by omega
     rw[he]
     have h1:=row_bound f (m+1) j n hj
     simp only[rectBound,Int.max_def]
     split <;> omega
theorem gap_bounded (n:Nat)(u v:Pt→Int)(hout:∀p,outside n p→u p≤v p):
 ∃B:Int,∀p,gap u v p≤B:=by
 refine ⟨max 0 (rectBound (gap u v) n n),?_⟩
 intro p
 by_cases h:inside n p
 · obtain ⟨i,j⟩:=p
   unfold inside at h
   have hI:((i.toNat:Nat):Int)=i:=by omega
   have hJ:((j.toNat:Nat):Int)=j:=by omega
   have hh:=rect_bound (gap u v) i.toNat j.toNat n n (by omega) (by omega)
   rw[hI,hJ] at hh
   simp only[Int.max_def];split <;> omega
 · have hh:=hout p h
   unfold gap
   simp only[Int.max_def];split <;> omega
theorem max_exists (D:Pt→Int)(B:Int)(hB:∀p,D p≤B):
 ∃p,∀q,D q≤D p:=by
 have aux:∀n:Nat,(∃p,B-(n:Int)≤D p)→∃p,∀q,D q≤D p:=by
   intro n
   induction n with
   | zero=>intro h;obtain ⟨p,hp⟩:=h;exact ⟨p,fun q=>by have h:=hB q;omega⟩
   | succ n ih=>
     intro h
     by_cases he:∃p,B-(n:Int)≤D p
     · exact ih he
     · obtain ⟨p,hp⟩:=h
       refine ⟨p,?_⟩
       intro q
       have hq:¬B-(n:Int)≤D q:=fun hh=>he ⟨q,hh⟩
       omega
 exact aux (B-D (0,0)).toNat ⟨(0,0),by have h:=hB (0,0);omega⟩
theorem max_rule (n:Nat)(u v:Pt→Int)(hout:∀p,outside n p→u p≤v p)
 (hv:∀p,inside n p→lap v p≤2)(M:Int)(hM:0<M)(hBound:∀p,gap u v p≤M):
 Rule u (fun p=>gap u v p=M):=by
 intro p hp
 have hI:inside n p:=by
   by_cases h:inside n p
   · exact h
   · have h1:=hout p h
     unfold gap at hp
     omega
 have hV:=hv p hI
 have hmiss:∀q,miss (fun p=>gap u v p=M) q≤M-gap u v q:=by
   intro q
   unfold miss
   by_cases he:gap u v q=M
   · rw[if_pos he];omega
   · rw[if_neg he];have h:=hBound q;omega
 have hE:=hmiss (east p)
 have hW:=hmiss (west p)
 have hN:=hmiss (north p)
 have hS:=hmiss (south p)
 unfold missing gap at *
 unfold lap at hV ⊢
 omega
theorem certified_least (n:Nat)(u v:Pt→Int)(cs:List Cycle)
 (hweb:WebOK u (outside n) [] cs)(hlocal:LocalOK u (outside n) cs)
 (hout:∀p,outside n p→u p≤v p)(hv:∀p,inside n p→lap v p≤2):∀p,u p≤v p:=by
 intro p
 by_cases hp:u p≤v p
 · exact hp
 · obtain ⟨B,hB⟩:=gap_bounded n u v hout
   obtain ⟨a,ha⟩:=max_exists (gap u v) B hB
   let M:=gap u v a
   let Y:Pt→Prop:=fun x=>gap u v x=M
   have hM:0<M:=by have h:=ha p;unfold M gap at *;omega
   have hR:Rule u Y:=max_rule n u v hout hv M hM ha
   have hO:∀x,outside n x→¬Y x:=by
     intro x hx hY
     have hh:=hout x hx
     unfold Y gap at hY
     omega
   have hP:∀x,Covered [] x→¬Y x:=by intro x hx;obtain ⟨C,hC,_⟩:=hx;simp at hC
   have hW:=clear_web u Y (outside n) hR hO [] cs hP hweb
   have hEmpty:=interior_clear u Y (outside n) cs hR hO hW hlocal
   exact False.elim (hEmpty a rfl)
end SandpileBurn
#print axioms SandpileBurn.certified_least
#print axioms SandpileBurn.interior_clear
#print axioms SandpileBurn.cycle_full
#print axioms SandpileBurn.clear_web

