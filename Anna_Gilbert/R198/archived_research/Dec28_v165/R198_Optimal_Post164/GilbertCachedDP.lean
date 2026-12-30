import GilbertExecutableRepair
namespace GilbertCachedDP
open Lean.Grind GilbertQ3 GilbertDPBacktrack GilbertOptimalRepair
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
inductive Cache : Plan→Type where
 |leaf (w:Nat)(rows:List (List Bin)):Cache (.leaf w)
 |par {p q:Plan}(l:Cache p)(r:Cache q)(rows:List (List Bin)):Cache (.par p q)
 |ser {p q:Plan}(l:Cache p)(r:Cache q)(rows:List (List Bin)):Cache (.ser p q)
def rows {p:Plan}:Cache p→List (List Bin)
 |.leaf _ rows=>rows
 |.par _ _ rows=>rows
 |.ser _ _ rows=>rows
def cache (io:Bool)(C:Nat):(p:Plan)→Cache p
 |.leaf w=>.leaf w ((List.range (C+1)).map (fun c=>[leafBin io w c]))
 |.par p q=>
   let l:=cache io C p
   let r:=cache io C q
   .par l r ((List.range (C+1)).map (fun c=>tidy (raw false (rows l) (rows r) c)))
 |.ser p q=>
   let l:=cache io C p
   let r:=cache io C q
   .ser l r ((List.range (C+1)).map (fun c=>tidy (raw true (rows l) (rows r) c)))
theorem cache_rows (io:Bool)(C:Nat)(p:Plan):rows (cache io C p)=table io p C:=by
 induction p with
 |leaf w=>rfl
 |par p q ih iq=>
   change (List.range (C+1)).map (fun c=>tidy (raw false (rows (cache io C p)) (rows (cache io C q)) c))=table io (.par p q) C
   rw[ih,iq];rfl
 |ser p q ih iq=>
   change (List.range (C+1)).map (fun c=>tidy (raw true (rows (cache io C p)) (rows (cache io C q)) c))=table io (.ser p q) C
   rw[ih,iq];rfl
def cacheChoice (L R:List (List Bin))(c t:Nat)(ser:Bool)(s:ChoiceTriple):Bool:=
 decide (s.1≤c)&&natContainsB (GilbertQ3.read L s.1) s.2.1&&natContainsB (GilbertQ3.read R (c-s.1)) s.2.2&&
 (if ser then natTriB s.2.1 s.2.2 t else decide (s.2.1=t)&&decide (s.2.2=t))
theorem cap_natContains (_field:K)(io:Bool)(p:Plan)(C c x:Nat)(hc:c≤C):
 natContainsB (GilbertQ3.read (table io p C) c) x=true↔NFeasible io p c x:=by
 rw[natContainsB_iff,integer_recovery (K:=K) io p c x,←table_correct (K:=K) io p C c hc (x:K)]
 unfold Contains
 constructor
 · intro h;obtain ⟨i,hi,hm⟩:=h;exact ⟨i,hi,(natMem_iff (K:=K) i x).mp hm⟩
 · intro h;obtain ⟨i,hi,hm⟩:=h;exact ⟨i,hi,(natMem_iff (K:=K) i x).mpr hm⟩
theorem cacheChoice_iff (_field:K)(io:Bool)(p q:Plan)(C c t:Nat)(hc:c≤C)(ser:Bool)(s:ChoiceTriple):
 cacheChoice (rows (cache io C p)) (rows (cache io C q)) c t ser s=true↔
 choiceOK io p q c t ser s=true:=by
 rw[choiceOK_iff (0:K)]
 by_cases hs:s.1≤c
 · have h1:s.1≤C:=by omega
   have h2:c-s.1≤C:=by omega
   cases ser <;> simp[cacheChoice,cache_rows,hs,cap_natContains (0:K) io p C s.1 s.2.1 h1,cap_natContains (0:K) io q C (c-s.1) s.2.2 h2,natTriB_iff] <;> grind
 · simp[cacheChoice,hs]
def seriesCacheCandidates (L R:List (List Bin))(c t:Nat):List ChoiceTriple:=
 (List.range (c+1)).flatMap (fun a=>
   (GilbertQ3.read L a).flatMap (fun i=>
     (GilbertQ3.read R (c-a)).map (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2))))
theorem cached_series_choice (_field:K)(io:Bool)(p q:Plan)(C c t:Nat)(hc:c≤C)(h:NFeasible io (.ser p q) c t):
 ∃s∈seriesCacheCandidates (rows (cache io C p)) (rows (cache io C q)) c t,
  cacheChoice (rows (cache io C p)) (rows (cache io C q)) c t true s=true:=by
 obtain ⟨a,ha,u,v,hp,hq,hT⟩:=h
 have hpc:Feasible io p a (u:K):=(integer_recovery (K:=K) io p a u).mp hp
 have hqc:Feasible io q (c-a) (v:K):=(integer_recovery (K:=K) io q (c-a) v).mp hq
 obtain ⟨i,hi,hm⟩:=(table_correct (K:=K) io p C a (by omega) (u:K)).mpr hpc
 obtain ⟨j,hj,hn⟩:=(table_correct (K:=K) io q C (c-a) (by omega) (v:K)).mpr hqc
 have gi:valid i=true:=(valid_iff (K:=K) i).mpr (row_good (K:=K) io p C a (by omega) i hi)
 have gj:valid j=true:=(valid_iff (K:=K) j).mpr (row_good (K:=K) io q C (c-a) (by omega) j hj)
 have hM:NatMem (joinBin i j) t:=(joinNat i j gi gj t).mpr ⟨u,v,(natMem_iff (K:=K) i u).mpr hm,(natMem_iff (K:=K) j v).mpr hn,hT⟩
 have H:=splitPoint_ok i j gi gj t hM
 let s:ChoiceTriple:=(a,(splitPoint i j t).1,(splitPoint i j t).2)
 have hS:s∈seriesCacheCandidates (rows (cache io C p)) (rows (cache io C q)) c t:=by
   unfold seriesCacheCandidates
   rw[cache_rows,cache_rows]
   apply List.mem_flatMap.mpr
   refine ⟨a,List.mem_range.mpr (by omega),?_⟩
   apply List.mem_flatMap.mpr
   exact ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
 have h1:NFeasible io p a s.2.1:=(integer_recovery (K:=K) io p a _).mpr ((table_correct (K:=K) io p C a (by omega) _).mp ⟨i,hi,(natMem_iff (K:=K) i _).mp H.1⟩)
 have h2:NFeasible io q (c-a) s.2.2:=(integer_recovery (K:=K) io q (c-a) _).mpr ((table_correct (K:=K) io q C (c-a) (by omega) _).mp ⟨j,hj,(natMem_iff (K:=K) j _).mp H.2.1⟩)
 exact ⟨s,hS,(cacheChoice_iff (0:K) io p q C c t hc true s).mpr ((choiceOK_iff (0:K) io p q c t true s).mpr ⟨ha,h1,h2,H.2.2⟩)⟩
def recoverCached (io:Bool){p:Plan}:Cache p→Nat→Nat→Option Trace
 |.leaf w _,c,x=>if natMemB (leafBin io w c) x then some (.leaf x) else none
 |.par l r _,c,x=>do
   let s←select (parallelCandidates c x) (cacheChoice (rows l) (rows r) c x false)
   let t←recoverCached io l s.1 s.2.1
   let u←recoverCached io r (c-s.1) s.2.2
   pure (Trace.par s.1 t u)
 |.ser l r _,c,x=>do
   let s←select (seriesCacheCandidates (rows l) (rows r) c x) (cacheChoice (rows l) (rows r) c x true)
   let t←recoverCached io l s.1 s.2.1
   let u←recoverCached io r (c-s.1) s.2.2
   pure (Trace.ser s.1 s.2.1 s.2.2 t u)
theorem recoverCached_sound (_field:K)(io:Bool)(p:Plan)(C c x:Nat)(hc:c≤C)(r:Trace)
 (h:recoverCached io (cache io C p) c x=some r):ValidTrace io p c x r:=by
 induction p generalizing c x r with
 |leaf w=>
   change (if natMemB (leafBin io w c) x then some (.leaf x) else none)=some r at h
   split at h
   · rename_i hOK
     have he:Trace.leaf x=r:=Option.some.inj h
     subst r
     exact ⟨rfl,(natMemB_iff _ _).mp hOK⟩
   · contradiction
 |par p q ih iq=>
   let l:=cache io C p
   let r0:=cache io C q
   change (do let s←select (parallelCandidates c x) (cacheChoice (rows l) (rows r0) c x false);let t←recoverCached io l s.1 s.2.1;let u←recoverCached io r0 (c-s.1) s.2.2;pure (Trace.par s.1 t u))=some r at h
   cases hs:select (parallelCandidates c x) (cacheChoice (rows l) (rows r0) c x false) with
   |none=>simp[hs] at h
   |some s=>
     cases hl:recoverCached io l s.1 s.2.1 with
     |none=>simp[hs,hl] at h
     |some t=>
       cases hr:recoverCached io r0 (c-s.1) s.2.2 with
       |none=>simp[hs,hl,hr] at h
       |some u=>
         simp[hs,hl,hr] at h
         subst r
         have H0:cacheChoice (rows (cache io C p)) (rows (cache io C q)) c x false s=true:=select_sound _ _ _ hs
         have H:=(choiceOK_iff (0:K) io p q c x false s).mp ((cacheChoice_iff (0:K) io p q C c x hc false s).mp H0)
         obtain ⟨ha,_,_,he,he'⟩:=H
         have hL:=ih s.1 s.2.1 (by omega) t hl
         have hR:=iq (c-s.1) s.2.2 (by omega) u hr
         exact ⟨ha,he▸hL,he'▸hR⟩
 |ser p q ih iq=>
   let l:=cache io C p
   let r0:=cache io C q
   change (do let s←select (seriesCacheCandidates (rows l) (rows r0) c x) (cacheChoice (rows l) (rows r0) c x true);let t←recoverCached io l s.1 s.2.1;let u←recoverCached io r0 (c-s.1) s.2.2;pure (Trace.ser s.1 s.2.1 s.2.2 t u))=some r at h
   cases hs:select (seriesCacheCandidates (rows l) (rows r0) c x) (cacheChoice (rows l) (rows r0) c x true) with
   |none=>simp[hs] at h
   |some s=>
     cases hl:recoverCached io l s.1 s.2.1 with
     |none=>simp[hs,hl] at h
     |some t=>
       cases hr:recoverCached io r0 (c-s.1) s.2.2 with
       |none=>simp[hs,hl,hr] at h
       |some u=>
         simp[hs,hl,hr] at h
         subst r
         have H0:cacheChoice (rows (cache io C p)) (rows (cache io C q)) c x true s=true:=select_sound _ _ _ hs
         have H:=(choiceOK_iff (0:K) io p q c x true s).mp ((cacheChoice_iff (0:K) io p q C c x hc true s).mp H0)
         exact ⟨H.1,ih s.1 s.2.1 (by have h:=H.1;omega) t hl,iq (c-s.1) s.2.2 (by omega) u hr,H.2.2.2⟩
theorem recoverCached_complete (_field:K)(io:Bool)(p:Plan)(C c x:Nat)(hc:c≤C)(h:NFeasible io p c x):
 ∃r,recoverCached io (cache io C p) c x=some r:=by
 induction p generalizing c x with
 |leaf w=>
   refine ⟨.leaf x,?_⟩
   have H:NatMem (leafBin io w c) x:=h
   simp[cache,recoverCached,(natMemB_iff _ _).mpr H]
 |par p q ih iq=>
   let l:=cache io C p
   let r:=cache io C q
   have hC:∃s∈parallelCandidates c x,cacheChoice (rows l) (rows r) c x false s=true:=by
     obtain ⟨s,hs,hS⟩:=parallel_choice (0:K) io p q c x h
     exact ⟨s,hs,(cacheChoice_iff (0:K) io p q C c x hc false s).mpr hS⟩
   obtain ⟨s,hs⟩:=select_exists _ _ hC
   have H0:cacheChoice (rows (cache io C p)) (rows (cache io C q)) c x false s=true:=select_sound _ _ _ hs
   have H:=(choiceOK_iff (0:K) io p q c x false s).mp ((cacheChoice_iff (0:K) io p q C c x hc false s).mp H0)
   obtain ⟨t,ht⟩:=ih s.1 s.2.1 (by have h:=H.1;omega) H.2.1
   obtain ⟨u,hu⟩:=iq (c-s.1) s.2.2 (by omega) H.2.2.1
   refine ⟨.par s.1 t u,?_⟩
   change (do let s←select (parallelCandidates c x) (cacheChoice (rows l) (rows r) c x false);let t←recoverCached io l s.1 s.2.1;let u←recoverCached io r (c-s.1) s.2.2;pure (Trace.par s.1 t u))=_
   simp[hs,ht,hu,l,r]
 |ser p q ih iq=>
   let l:=cache io C p
   let r:=cache io C q
   obtain ⟨s,hs⟩:=select_exists _ _ (cached_series_choice (0:K) io p q C c x hc h)
   have H0:cacheChoice (rows (cache io C p)) (rows (cache io C q)) c x true s=true:=select_sound _ _ _ hs
   have H:=(choiceOK_iff (0:K) io p q c x true s).mp ((cacheChoice_iff (0:K) io p q C c x hc true s).mp H0)
   obtain ⟨t,ht⟩:=ih s.1 s.2.1 (by have h:=H.1;omega) H.2.1
   obtain ⟨u,hu⟩:=iq (c-s.1) s.2.2 (by omega) H.2.2.1
   refine ⟨.ser s.1 s.2.1 s.2.2 t u,?_⟩
   change (do let s←select (seriesCacheCandidates (rows l) (rows r) c x) (cacheChoice (rows l) (rows r) c x true);let t←recoverCached io l s.1 s.2.1;let u←recoverCached io r (c-s.1) s.2.2;pure (Trace.ser s.1 s.2.1 s.2.2 t u))=_
   simp[hs,ht,hu,l,r]

theorem flatMap_eq_on {α β:Type}(L:List α)(f g:α→List β)(h:∀a∈L,f a=g a):L.flatMap f=L.flatMap g:=by
 induction L with
 |nil=>rfl
 |cons a L ih=>
   simp only[List.flatMap_cons,h a (by simp)]
   rw[ih (fun b hb=>h b (by simp[hb]))]
theorem exact_row_same (io:Bool)(p:Plan)(C C' c:Nat)(hc:c≤C)(hc':c≤C'):
 GilbertQ3.read (table io p C) c=GilbertQ3.read (table io p C') c:=by
 induction p generalizing C C' c with
 |leaf w=>rw[row_leaf io w C c hc,row_leaf io w C' c hc']
 |par p q ih iq=>
   rw[row_par io p q C c hc,row_par io p q C' c hc']
   unfold raw
   congr 1
   apply flatMap_eq_on
   intro a ha
   have hA:a≤c:=by have H:=List.mem_range.mp ha;omega
   rw[ih C C' a (by omega) (by omega),iq C C' (c-a) (by omega) (by omega)]
 |ser p q ih iq=>
   rw[row_ser io p q C c hc,row_ser io p q C' c hc']
   unfold raw
   congr 1
   apply flatMap_eq_on
   intro a ha
   have hA:a≤c:=by have H:=List.mem_range.mp ha;omega
   rw[ih C C' a (by omega) (by omega),iq C C' (c-a) (by omega) (by omega)]
theorem cache_choice_exact (io:Bool)(p q:Plan)(C c t:Nat)(hc:c≤C)(ser:Bool)(s:ChoiceTriple):
 cacheChoice (rows (cache io C p)) (rows (cache io C q)) c t ser s=choiceOK io p q c t ser s:=by
 unfold cacheChoice choiceOK tableOK
 by_cases hs:s.1≤c
 · rw[cache_rows,cache_rows,exact_row_same io p C s.1 s.1 (by omega) (Nat.le_refl _),exact_row_same io q C (c-s.1) (c-s.1) (by omega) (Nat.le_refl _)]
 · simp[hs]
theorem cache_candidates_exact (io:Bool)(p q:Plan)(C c t:Nat)(hc:c≤C):
 seriesCacheCandidates (rows (cache io C p)) (rows (cache io C q)) c t=seriesCandidates io p q c t:=by
 unfold seriesCacheCandidates seriesCandidates
 rw[cache_rows,cache_rows]
 apply flatMap_eq_on
 intro a ha
 have hA:a≤c:=by have H:=List.mem_range.mp ha;omega
 rw[exact_row_same io p C c a (by omega) hA,exact_row_same io q C c (c-a) (by omega) (by omega)]
theorem selected_budget_le (io:Bool)(p q:Plan)(c x:Nat)(ser:Bool)(L:List ChoiceTriple)(s:ChoiceTriple)
 (h:select L (choiceOK io p q c x ser)=some s):s.1≤c:=by
 have H:=select_sound _ _ _ h
 unfold choiceOK at H
 simp only[Bool.and_eq_true,decide_eq_true_eq] at H
 exact H.1.1.1
theorem recoverCached_exact (io:Bool)(p:Plan)(C c x:Nat)(hc:c≤C):
 recoverCached io (cache io C p) c x=recover io p c x:=by
 induction p generalizing c x with
 |leaf w=>rfl
 |par p q ih iq=>
   let l:=cache io C p
   let r:=cache io C q
   change (do let s←select (parallelCandidates c x) (cacheChoice (rows l) (rows r) c x false);let t←recoverCached io l s.1 s.2.1;let u←recoverCached io r (c-s.1) s.2.2;pure (Trace.par s.1 t u))=recover io (.par p q) c x
   have he:cacheChoice (rows l) (rows r) c x false=choiceOK io p q c x false:=by funext s;exact cache_choice_exact io p q C c x hc false s
   rw[he,recover]
   cases hs:select (parallelCandidates c x) (choiceOK io p q c x false) with
   |none=>rfl
   |some s=>
     have hS:=selected_budget_le io p q c x false _ _ hs
     change (do let t←recoverCached io l s.1 s.2.1;let u←recoverCached io r (c-s.1) s.2.2;pure (Trace.par s.1 t u))=_
     have h1:=ih s.1 s.2.1 (by omega)
     have h2:=iq (c-s.1) s.2.2 (by omega)
     change recoverCached io l s.1 s.2.1=_ at h1
     change recoverCached io r (c-s.1) s.2.2=_ at h2
     rw[h1,h2]
     rfl
 |ser p q ih iq=>
   let l:=cache io C p
   let r:=cache io C q
   change (do let s←select (seriesCacheCandidates (rows l) (rows r) c x) (cacheChoice (rows l) (rows r) c x true);let t←recoverCached io l s.1 s.2.1;let u←recoverCached io r (c-s.1) s.2.2;pure (Trace.ser s.1 s.2.1 s.2.2 t u))=recover io (.ser p q) c x
   have he:cacheChoice (rows l) (rows r) c x true=choiceOK io p q c x true:=by funext s;exact cache_choice_exact io p q C c x hc true s
   have hE:seriesCacheCandidates (rows l) (rows r) c x=seriesCandidates io p q c x:=cache_candidates_exact io p q C c x hc
   rw[he,hE,recover]
   cases hs:select (seriesCandidates io p q c x) (choiceOK io p q c x true) with
   |none=>rfl
   |some s=>
     have hS:=selected_budget_le io p q c x true _ _ hs
     change (do let t←recoverCached io l s.1 s.2.1;let u←recoverCached io r (c-s.1) s.2.2;pure (Trace.ser s.1 s.2.1 s.2.2 t u))=_
     have h1:=ih s.1 s.2.1 (by omega)
     have h2:=iq (c-s.1) s.2.2 (by omega)
     change recoverCached io l s.1 s.2.1=_ at h1
     change recoverCached io r (c-s.1) s.2.2=_ at h2
     rw[h1,h2]
     rfl
end GilbertCachedDP
#print axioms GilbertCachedDP.recoverCached_sound
#print axioms GilbertCachedDP.recoverCached_complete
#print axioms GilbertCachedDP.recoverCached_exact
