import GilbertOptimalRepair
namespace GilbertDPBacktrack
open Lean.Grind GilbertQ3
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def natMemB (i:Bin)(x:Nat):Bool:=decide (i.lo≤x)&&(i.ray||decide (x≤i.hi))
theorem natMemB_iff (i:Bin)(x:Nat):natMemB i x=true↔NatMem i x:=by unfold natMemB NatMem;simp
def natContainsB (L:List Bin)(x:Nat):Bool:=L.any (fun i=>natMemB i x)
theorem natContainsB_iff (L:List Bin)(x:Nat):natContainsB L x=true↔∃i∈L,NatMem i x:=by
 unfold natContainsB
 rw[List.any_eq_true]
 simp only[natMemB_iff]
def natTriB (a b t:Nat):Bool:=decide (a≤b+t)&&decide (b≤a+t)&&decide (t≤a+b)
theorem natTriB_iff (a b t:Nat):natTriB a b t=true↔NatTri a b t:=by unfold natTriB NatTri;simp;omega
def tableOK (io:Bool)(p:Plan)(c x:Nat):Bool:=natContainsB (GilbertQ3.read (table io p c) c) x
theorem tableOK_iff (_field:K)(io:Bool)(p:Plan)(c x:Nat):tableOK io p c x=true↔NFeasible io p c x:=by
 rw[integer_recovery (K:=K) io p c x,←table_correct (K:=K) io p c c (Nat.le_refl _) (x:K)]
 unfold tableOK Contains
 rw[natContainsB_iff]
 constructor
 · intro h;obtain ⟨i,hi,hm⟩:=h;exact ⟨i,hi,(natMem_iff (K:=K) i x).mp hm⟩
 · intro h;obtain ⟨i,hi,hm⟩:=h;exact ⟨i,hi,(natMem_iff (K:=K) i x).mpr hm⟩
def splitPoint (i j:Bin)(t:Nat):Nat×Nat:=
 let m:=max i.lo (max j.lo t)
 let d:=if j.ray then m else j.hi
 let x:=max i.lo (max (j.lo-t) (t-d))
 let y:=max j.lo (max (x-t) (t-x))
 (x,y)
theorem splitPoint_ok (i j:Bin)(gi:valid i=true)(gj:valid j=true)(t:Nat)(h:NatMem (joinBin i j) t):
 NatMem i (splitPoint i j t).1∧NatMem j (splitPoint i j t).2∧NatTri (splitPoint i j t).1 (splitPoint i j t).2 t:=by
 let m:=max i.lo (max j.lo t)
 let b:=if i.ray then m else i.hi
 let d:=if j.ray then m else j.hi
 let x:=max i.lo (max (j.lo-t) (t-d))
 let y:=max j.lo (max (x-t) (t-x))
 have hb:i.lo≤b:=by unfold valid at gi;dsimp[b,m];split <;> simp_all <;> omega
 have hd:j.lo≤d:=by unfold valid at gj;dsimp[d,m];split <;> simp_all <;> omega
 have hcond:i.lo≤d+t∧j.lo≤b+t∧t≤b+d:=by
   unfold NatMem joinBin at h
   dsimp[b,d,m]
   by_cases hr:i.ray=true <;> by_cases hs:j.ray=true <;> simp[hr,hs] at h ⊢ <;> omega
 have H:i.lo≤x∧x≤b∧j.lo≤y∧y≤d∧NatTri x y t:=by dsimp[x,y];unfold NatTri;omega
 change NatMem i x∧NatMem j y∧NatTri x y t
 refine ⟨⟨H.1,?_⟩,⟨H.2.2.1,?_⟩,H.2.2.2.2⟩
 · by_cases h:i.ray=true
   · exact Or.inl h
   · exact Or.inr (by simpa[b,h] using H.2.1)
 · by_cases h:j.ray=true
   · exact Or.inl h
   · exact Or.inr (by simpa[d,h] using H.2.2.2.1)
abbrev ChoiceTriple:=Nat×Nat×Nat
def parallelCandidates (c x:Nat):List ChoiceTriple:=(List.range (c+1)).map (fun a=>(a,x,x))
def seriesCandidates (io:Bool)(p q:Plan)(c t:Nat):List ChoiceTriple:=
 (List.range (c+1)).flatMap (fun a=>
   (GilbertQ3.read (table io p c) a).flatMap (fun i=>
     (GilbertQ3.read (table io q c) (c-a)).map (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2))))
def choiceOK (io:Bool)(p q:Plan)(c t:Nat)(ser:Bool)(s:ChoiceTriple):Bool:=
 decide (s.1≤c)&&tableOK io p s.1 s.2.1&&tableOK io q (c-s.1) s.2.2&&
 (if ser then natTriB s.2.1 s.2.2 t else decide (s.2.1=t)&&decide (s.2.2=t))
theorem choiceOK_iff (_field:K)(io:Bool)(p q:Plan)(c t:Nat)(ser:Bool)(s:ChoiceTriple):
 choiceOK io p q c t ser s=true↔
 s.1≤c∧NFeasible io p s.1 s.2.1∧NFeasible io q (c-s.1) s.2.2∧
 (if ser then NatTri s.2.1 s.2.2 t else s.2.1=t∧s.2.2=t):=by
 cases ser <;> simp[choiceOK,tableOK_iff (0:K),natTriB_iff] <;> grind
theorem parallel_choice (_field:K)(io:Bool)(p q:Plan)(c x:Nat)(h:NFeasible io (.par p q) c x):
 ∃s∈parallelCandidates c x,choiceOK io p q c x false s=true:=by
 obtain ⟨a,ha,hp,hq⟩:=h
 refine ⟨(a,x,x),?_,?_⟩
 · apply List.mem_map.mpr
   exact ⟨a,List.mem_range.mpr (by omega),rfl⟩
 · exact (choiceOK_iff (0:K) io p q c x false (a,x,x)).mpr ⟨ha,hp,hq,rfl,rfl⟩
theorem series_choice (_field:K)(io:Bool)(p q:Plan)(c t:Nat)(h:NFeasible io (.ser p q) c t):
 ∃s∈seriesCandidates io p q c t,choiceOK io p q c t true s=true:=by
 obtain ⟨a,ha,u,v,hp,hq,hT⟩:=h
 have hpc:Feasible io p a (u:K):=(integer_recovery (K:=K) io p a u).mp hp
 have hqc:Feasible io q (c-a) (v:K):=(integer_recovery (K:=K) io q (c-a) v).mp hq
 obtain ⟨i,hi,hm⟩:=(table_correct (K:=K) io p c a ha (u:K)).mpr hpc
 obtain ⟨j,hj,hn⟩:=(table_correct (K:=K) io q c (c-a) (by omega) (v:K)).mpr hqc
 have gi:valid i=true:=(valid_iff (K:=K) i).mpr (row_good (K:=K) io p c a ha i hi)
 have gj:valid j=true:=(valid_iff (K:=K) j).mpr (row_good (K:=K) io q c (c-a) (by omega) j hj)
 have hM:NatMem (joinBin i j) t:=(joinNat i j gi gj t).mpr ⟨u,v,(natMem_iff (K:=K) i u).mpr hm,(natMem_iff (K:=K) j v).mpr hn,hT⟩
 have H:=splitPoint_ok i j gi gj t hM
 let s:ChoiceTriple:=(a,(splitPoint i j t).1,(splitPoint i j t).2)
 have hS:s∈seriesCandidates io p q c t:=by
   unfold seriesCandidates
   apply List.mem_flatMap.mpr
   refine ⟨a,List.mem_range.mpr (by omega),?_⟩
   apply List.mem_flatMap.mpr
   exact ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
 have h1:NFeasible io p a s.2.1:=(integer_recovery (K:=K) io p a _).mpr ((table_correct (K:=K) io p c a ha _).mp ⟨i,hi,(natMem_iff (K:=K) i _).mp H.1⟩)
 have h2:NFeasible io q (c-a) s.2.2:=(integer_recovery (K:=K) io q (c-a) _).mpr ((table_correct (K:=K) io q c (c-a) (by omega) _).mp ⟨j,hj,(natMem_iff (K:=K) j _).mp H.2.1⟩)
 exact ⟨s,hS,(choiceOK_iff (0:K) io p q c t true s).mpr ⟨ha,h1,h2,H.2.2⟩⟩
def select (L:List ChoiceTriple)(ok:ChoiceTriple→Bool):Option ChoiceTriple:=L.find? ok
theorem select_exists (L:List ChoiceTriple)(ok:ChoiceTriple→Bool)(h:∃s∈L,ok s=true):∃s,select L ok=some s:=by
 unfold select
 cases he:L.find? ok with
 |none=>
   obtain ⟨s,hs,hok⟩:=h
   have H:=List.find?_eq_none.mp he s hs
   simp[hok] at H
 |some s=>exact ⟨s,rfl⟩
theorem select_sound (L:List ChoiceTriple)(ok:ChoiceTriple→Bool)(s:ChoiceTriple)(h:select L ok=some s):ok s=true:=by
 exact List.find?_some h
inductive Trace where
 |leaf (length:Nat)
 |par (a:Nat)(left right:Trace)
 |ser (a u v:Nat)(left right:Trace)
 deriving Repr
def recover (io:Bool):Plan→Nat→Nat→Option Trace
 |.leaf w,c,x=>if natMemB (leafBin io w c) x then some (.leaf x) else none
 |.par p q,c,x=>do
   let s←select (parallelCandidates c x) (choiceOK io p q c x false)
   let l←recover io p s.1 s.2.1
   let r←recover io q (c-s.1) s.2.2
   pure (.par s.1 l r)
 |.ser p q,c,x=>do
   let s←select (seriesCandidates io p q c x) (choiceOK io p q c x true)
   let l←recover io p s.1 s.2.1
   let r←recover io q (c-s.1) s.2.2
   pure (.ser s.1 s.2.1 s.2.2 l r)
def ValidTrace (io:Bool):Plan→Nat→Nat→Trace→Prop
 |.leaf w,c,x,.leaf y=>x=y∧NatMem (leafBin io w c) x
 |.par p q,c,x,.par a l r=>a≤c∧ValidTrace io p a x l∧ValidTrace io q (c-a) x r
 |.ser p q,c,x,.ser a u v l r=>a≤c∧ValidTrace io p a u l∧ValidTrace io q (c-a) v r∧NatTri u v x
 |_,_,_,_=>False
theorem trace_feasible (io:Bool)(p:Plan)(c x:Nat)(r:Trace)(h:ValidTrace io p c x r):NFeasible io p c x:=by
 induction p generalizing c x r with
 |leaf w=>
   cases r with
   |leaf y=>exact h.2
   |par _ _ _|ser _ _ _ _ _=>exact False.elim h
 |par p q ih iq=>
   cases r with
   |par a l r=>
     obtain ⟨ha,hl,hr⟩:=h
     exact ⟨a,ha,ih a x l hl,iq (c-a) x r hr⟩
   |leaf _|ser _ _ _ _ _=>exact False.elim h
 |ser p q ih iq=>
   cases r with
   |ser a u v l r=>
     obtain ⟨ha,hl,hr,hT⟩:=h
     exact ⟨a,ha,u,v,ih a u l hl,iq (c-a) v r hr,hT⟩
   |leaf _|par _ _ _=>exact False.elim h
theorem recover_sound (_field:K)(io:Bool)(p:Plan)(c x:Nat)(r:Trace)(h:recover io p c x=some r):ValidTrace io p c x r:=by
 induction p generalizing c x r with
 |leaf w=>
   unfold recover at h
   split at h
   · rename_i hOK
     have he:Trace.leaf x=r:=Option.some.inj h
     subst r
     exact ⟨rfl,(natMemB_iff _ _).mp hOK⟩
   · contradiction
 |par p q ih iq=>
   rw[recover] at h
   cases hs:select (parallelCandidates c x) (choiceOK io p q c x false) with
   |none=>simp[hs] at h
   |some s=>
     cases hl:recover io p s.1 s.2.1 with
     |none=>simp[hs,hl] at h
     |some l=>
       cases hr:recover io q (c-s.1) s.2.2 with
       |none=>simp[hs,hl,hr] at h
       |some z=>
         simp[hs,hl,hr] at h
         subst r
         have H:=(choiceOK_iff (0:K) io p q c x false s).mp (select_sound _ _ _ hs)
         obtain ⟨ha,_,_,he,he'⟩:=H
         have hL:=ih s.1 s.2.1 l hl
         have hR:=iq (c-s.1) s.2.2 z hr
         exact ⟨ha,he▸hL,he'▸hR⟩
 |ser p q ih iq=>
   rw[recover] at h
   cases hs:select (seriesCandidates io p q c x) (choiceOK io p q c x true) with
   |none=>simp[hs] at h
   |some s=>
     cases hl:recover io p s.1 s.2.1 with
     |none=>simp[hs,hl] at h
     |some l=>
       cases hr:recover io q (c-s.1) s.2.2 with
       |none=>simp[hs,hl,hr] at h
       |some z=>
         simp[hs,hl,hr] at h
         subst r
         have H:=(choiceOK_iff (0:K) io p q c x true s).mp (select_sound _ _ _ hs)
         exact ⟨H.1,ih s.1 s.2.1 l hl,iq (c-s.1) s.2.2 z hr,H.2.2.2⟩
theorem recover_complete (_field:K)(io:Bool)(p:Plan)(c x:Nat)(h:NFeasible io p c x):∃r,recover io p c x=some r:=by
 induction p generalizing c x with
 |leaf w=>
   refine ⟨.leaf x,?_⟩
   have H:NatMem (leafBin io w c) x:=h
   simp[recover,(natMemB_iff _ _).mpr H]
 |par p q ih iq=>
   obtain ⟨s,hs⟩:=select_exists _ _ (parallel_choice (0:K) io p q c x h)
   have H:=(choiceOK_iff (0:K) io p q c x false s).mp (select_sound _ _ _ hs)
   obtain ⟨l,hl⟩:=ih s.1 s.2.1 H.2.1
   obtain ⟨r,hr⟩:=iq (c-s.1) s.2.2 H.2.2.1
   exact ⟨.par s.1 l r,by simp[recover,hs,hl,hr]⟩
 |ser p q ih iq=>
   obtain ⟨s,hs⟩:=select_exists _ _ (series_choice (0:K) io p q c x h)
   have H:=(choiceOK_iff (0:K) io p q c x true s).mp (select_sound _ _ _ hs)
   obtain ⟨l,hl⟩:=ih s.1 s.2.1 H.2.1
   obtain ⟨r,hr⟩:=iq (c-s.1) s.2.2 H.2.2.1
   exact ⟨.ser s.1 s.2.1 s.2.2 l r,by simp[recover,hs,hl,hr]⟩
end GilbertDPBacktrack
#print axioms GilbertDPBacktrack.recover_sound
#print axioms GilbertDPBacktrack.recover_complete
