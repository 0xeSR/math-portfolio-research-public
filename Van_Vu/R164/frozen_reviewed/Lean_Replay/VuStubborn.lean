import SmartTight
import GilbertSix
namespace VuStubborn
open Lean.Grind
structure Enum (α:Type) where
 all:List α
 nodup:all.Nodup
 complete:∀a:α,a∈all
def consFn {α:Type}{n:Nat}(a:α)(f:Fin n→α):Fin (n+1)→α:=fun i=>if hi:i.val=0 then a else f ⟨i.val-1,by omega⟩
def headFn {α:Type}{n:Nat}(f:Fin (n+1)→α):α:=f 0
def tailFn {α:Type}{n:Nat}(f:Fin (n+1)→α):Fin n→α:=fun i=>f ⟨i.val+1,by omega⟩
theorem head_cons {α:Type}{n:Nat}(a:α)(f:Fin n→α):headFn (consFn a f)=a:=rfl
theorem tail_cons {α:Type}{n:Nat}(a:α)(f:Fin n→α):tailFn (consFn a f)=f:=by
 funext i;simp[tailFn,consFn]
theorem cons_head_tail {α:Type}{n:Nat}(f:Fin (n+1)→α):consFn (headFn f) (tailFn f)=f:=by
 funext i
 unfold consFn headFn tailFn
 split
 · have hi:i=0:=Fin.ext ‹_›;rw[hi]
 · congr;change i.val-1+1=i.val;omega
theorem map_nodup_inj {α β:Type}(f:α→β)(L:List α)(h:L.Nodup)(hinj:∀a∈L,∀b∈L,f a=f b→a=b):(L.map f).Nodup:=by
 induction L with
 | nil=>simp
 | cons a L ih=>
   rw[List.nodup_cons] at h
   rw[List.map_cons,List.nodup_cons]
   refine ⟨?_,ih h.2 (fun x hx y hy=>hinj x (by simp[hx]) y (by simp[hy]))⟩
   intro hm
   obtain ⟨b,hb,he⟩:=List.mem_map.mp hm
   have heq:=hinj b (by simp[hb]) a (by simp) he
   exact h.1 (by rwa[←heq])
theorem flatMap_nodup {α β:Type}(L:List α)(f:α→List β)(h:L.Nodup)(hn:∀a∈L,(f a).Nodup)
 (hd:∀a∈L,∀b∈L,a≠b→∀x∈f a,∀y∈f b,x≠y):(L.flatMap f).Nodup:=by
 induction L with
 | nil=>simp
 | cons a L ih=>
   rw[List.nodup_cons] at h
   rw[List.flatMap_cons,List.nodup_append]
   refine ⟨hn a (by simp),ih h.2 (fun b hb=>hn b (by simp[hb])) (fun b hb c hc=>hd b (by simp[hb]) c (by simp[hc])),?_⟩
   intro x hx y hy
   obtain ⟨b,hb,hy'⟩:=List.mem_flatMap.mp hy
   exact hd a (by simp) b (by simp[hb]) (fun he=>h.1 (by rwa[he])) x hx y hy'
theorem flatMap_const_len {α β:Type}(L:List α)(f:α→List β)(k:Nat)(h:∀a∈L,(f a).length=k):
 (L.flatMap f).length=L.length*k:=by
 induction L with
 | nil=>simp
 | cons a L ih=>
   rw[List.flatMap_cons,List.length_append,h a (by simp),ih (fun b hb=>h b (by simp[hb]))]
   rw[List.length_cons,Nat.succ_mul];omega
theorem flatMap_bound_len {α β:Type}(L:List α)(f:α→List β)(k:Nat)(h:∀a∈L,(f a).length≤k):
 (L.flatMap f).length≤L.length*k:=by
 induction L with
 | nil=>simp
 | cons a L ih=>
   rw[List.flatMap_cons,List.length_append]
   have h1:=h a (by simp)
   have h2:=ih (fun b hb=>h b (by simp[hb]))
   rw[List.length_cons,Nat.succ_mul];omega
noncomputable def fnEnum {α:Type}(E:Enum α): (n:Nat)→Enum (Fin n→α)
 | 0=>⟨[Fin.elim0],by simp,fun f=>by
    have hh:f=Fin.elim0:=by funext i;exact Fin.elim0 i
    simp[hh]⟩
 | n+1=>
   let R:=fnEnum E n
   ⟨E.all.flatMap (fun a=>R.all.map (consFn a)),
    flatMap_nodup E.all _ E.nodup
      (fun a _=>map_nodup_inj _ _ R.nodup (fun f _ g _ h=>by have hh:=congrArg tailFn h;simpa[tail_cons] using hh))
      (fun a _ b _ h x hx y hy he=>by obtain ⟨v,_,rfl⟩:=List.mem_map.mp hx;obtain ⟨w,_,rfl⟩:=List.mem_map.mp hy;exact h (by have hh:=congrArg headFn he;simpa[head_cons] using hh)),
    fun f=>List.mem_flatMap.mpr ⟨headFn f,E.complete _,List.mem_map.mpr ⟨tailFn f,R.complete _,cons_head_tail f⟩⟩⟩
theorem fnEnum_len {α:Type}(E:Enum α)(n:Nat):(fnEnum E n).all.length=E.all.length^n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   change (E.all.flatMap (fun a=>(fnEnum E n).all.map (consFn a))).length=_
   rw[flatMap_const_len _ _ ((fnEnum E n).all.length) (fun _ _=>List.length_map _)]
   rw[ih,Nat.pow_succ,Nat.mul_comm]
def boolEnum:Enum Bool:=⟨[false,true],by decide,by intro a;cases a <;> simp⟩
noncomputable def enumCard {α:Type}(E:Enum α)(P:α→Prop):Nat:=by classical exact (E.all.filter (fun a=>decide (P a))).length
theorem filter_mem {α:Type}(E:Enum α)(P:α→Prop)(a:α):a∈E.all.filter (fun a=>@decide (P a) (Classical.propDecidable _))↔P a:=by
 classical
 simp [List.mem_filter,E.complete]
theorem enumBound {α:Type}(E:Enum α)(P:α→Prop)(L:List α)(h:∀a,P a→a∈L):enumCard E P≤L.length:=by
 classical
 unfold enumCard
 apply List.Nodup.length_le_of_subset (E.nodup.sublist List.filter_sublist)
 intro a ha
 exact h a ((filter_mem E P a).mp ha)
theorem enum_injection {α β:Type}(E:Enum α)(F:Enum β)(P:α→Prop)(f:α→β)(hinj:∀a b,P a→P b→f a=f b→a=b):enumCard E P≤F.all.length:=by
 classical
 unfold enumCard
 let L:=E.all.filter (fun a=>decide (P a))
 have hn:(L.map f).Nodup:=map_nodup_inj f L (E.nodup.sublist List.filter_sublist) (fun a ha b hb=>hinj a b ((filter_mem E P a).mp ha) ((filter_mem E P b).mp hb))
 have hh:=hn.length_le_of_subset (fun a _=>F.complete a)
 simpa [L] using hh
theorem enum_mono {α:Type}(E:Enum α)(P Q:α→Prop)(h:∀a,P a→Q a):enumCard E P≤enumCard E Q:=by
 classical
 apply enumBound E P (E.all.filter fun a=>decide (Q a))
 intro a ha
 exact (filter_mem E Q a).mpr (h a ha)
theorem enum_union {α:Type}(E:Enum α)(P Q:α→Prop):enumCard E (fun a=>P a∨Q a)≤enumCard E P+enumCard E Q:=by
 classical
 let L:=(E.all.filter fun a=>decide (P a))++(E.all.filter fun a=>decide (Q a))
 have hh:=enumBound E (fun a=>P a∨Q a) L (by
   intro a ha
   rcases ha with h|h
   · exact List.mem_append_left _ ((filter_mem E P a).mpr h)
   · exact List.mem_append_right _ ((filter_mem E Q a).mpr h))
 simpa [L,enumCard] using hh
abbrev SignArray (N:Nat):=Fin N→Fin N→Bool
abbrev Prefix (n:Nat):=Fin (n+1)→Fin n→Bool
abbrev Column (n:Nat):=Fin (n+1)→Bool
noncomputable def matrixEnum (N:Nat):Enum (SignArray N):=fnEnum (fnEnum boolEnum N) N
noncomputable def prefixEnum (n:Nat):Enum (Prefix n):=fnEnum (fnEnum boolEnum n) (n+1)
noncomputable def columnEnum (n:Nat):Enum (Column n):=fnEnum boolEnum (n+1)
theorem matrixEnum_len (N:Nat):(matrixEnum N).all.length=(2^N)^N:=by simp[matrixEnum,fnEnum_len,boolEnum]
theorem prefixEnum_len (n:Nat):(prefixEnum n).all.length=(2^n)^(n+1):=by simp[prefixEnum,fnEnum_len,boolEnum]
theorem columnEnum_len (n:Nat):(columnEnum n).all.length=2^(n+1):=by simp[columnEnum,fnEnum_len,boolEnum]
def pref {n:Nat}(M:SignArray (n+1)):Prefix n:=fun i j=>M i ⟨j.val,by omega⟩
def lastCol {n:Nat}(M:SignArray (n+1)):Column n:=fun i=>M i ⟨n,by omega⟩
def extend {n:Nat}(A:Prefix n)(v:Column n):SignArray (n+1):=fun i j=>if h:j.val<n then A i ⟨j.val,h⟩ else v i
theorem extend_spec {n:Nat}(M:SignArray (n+1)):extend (pref M) (lastCol M)=M:=by
 funext i j
 unfold extend
 split
 · rfl
 · have hj:j=⟨n,by omega⟩:=by
     apply Fin.ext
     change j.val=n
     have :=j.isLt;omega
   rw[hj];rfl
theorem pref_extend {n:Nat}(A:Prefix n)(v:Column n):pref (extend A v)=A:=by
 funext i j
 simp [pref,extend,j.isLt]
theorem last_extend {n:Nat}(A:Prefix n)(v:Column n):lastCol (extend A v)=v:=by
 funext i
 simp[lastCol,extend]
def switch {N:Nat}(s:Fin N→Bool)(M:SignArray N):SignArray N:=fun i j=>if i=j∧s i=true then !(M i j) else M i j
theorem switch_twice {N:Nat}(s:Fin N→Bool)(M:SignArray N):switch s (switch s M)=M:=by
 funext i j
 unfold switch
 split <;> simp_all
theorem switch_off {N:Nat}(s:Fin N→Bool)(M:SignArray N)(i j:Fin N)(h:i≠j):switch s M i j=M i j:=by simp[switch,h]
def twist (b x:Bool):Bool:=if b then !x else x
def rowPoss {N:Nat}(M:SignArray N)(i j:Fin N)(b:Bool):Prop:=i≠j∧∀k,k≠i→k≠j→M i k=twist b (M j k)
def transpose {N:Nat}(M:SignArray N):SignArray N:=fun i j=>M j i
def pairStable {N:Nat}(M:SignArray N):Prop:=(∃i j b,rowPoss M i j b)∨(∃i j b,rowPoss (transpose M) i j b)
theorem row_switch {N:Nat}(M:SignArray N)(s:Fin N→Bool)(i j:Fin N)(b:Bool)(h:rowPoss M i j b):rowPoss (switch s M) i j b:=by
 refine ⟨h.1,?_⟩
 intro k hi hj;rw[switch_off _ _ _ _ hi.symm,switch_off _ _ _ _ hj.symm];exact h.2 k hi hj
theorem col_switch {N:Nat}(M:SignArray N)(s:Fin N→Bool)(i j:Fin N)(b:Bool)(h:rowPoss (transpose M) i j b):rowPoss (transpose (switch s M)) i j b:=by
 refine ⟨h.1,?_⟩
 intro k hi hj
 unfold transpose
 rw[switch_off _ _ _ _ hi,switch_off _ _ _ _ hj];exact h.2 k hi hj
theorem stable_switch {N:Nat}(M:SignArray N)(s:Fin N→Bool)(h:pairStable M):pairStable (switch s M):=by
 rcases h with ⟨i,j,b,h⟩|⟨i,j,b,h⟩
 · exact Or.inl ⟨i,j,b,row_switch M s i j b h⟩
 · exact Or.inr ⟨i,j,b,col_switch M s i j b h⟩
noncomputable def prodEnum {α β:Type}(E:Enum α)(F:Enum β):Enum (α×β):=
 ⟨E.all.flatMap (fun a=>F.all.map (fun b=>(a,b))),
 flatMap_nodup E.all _ E.nodup
  (fun a _=>map_nodup_inj _ _ F.nodup (fun b _ c _ h=>(Prod.mk.inj h).2))
  (fun a _ b _ h x hx y hy he=>by
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hy
    exact h (Prod.mk.inj he).1),
 fun p=>List.mem_flatMap.mpr ⟨p.1,E.complete _,List.mem_map.mpr ⟨p.2,F.complete _,rfl⟩⟩⟩
theorem prodEnum_len {α β:Type}(E:Enum α)(F:Enum β):(prodEnum E F).all.length=E.all.length*F.all.length:=by
 apply flatMap_const_len
 intro a _;simp
theorem enum_injection_to {α β:Type}(E:Enum α)(F:Enum β)(P:α→Prop)(Q:β→Prop)(f:α→β)(hmap:∀a,P a→Q (f a))(hinj:∀a b,P a→P b→f a=f b→a=b):enumCard E P≤enumCard F Q:=by
 classical
 unfold enumCard
 let L:=E.all.filter (fun a=>decide (P a))
 have hn:(L.map f).Nodup:=map_nodup_inj f L (E.nodup.sublist List.filter_sublist) (fun a ha b hb=>hinj a b ((filter_mem E P a).mp ha) ((filter_mem E P b).mp hb))
 have hh:=hn.length_le_of_subset (fun a ha=>by
   obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
   exact (filter_mem F Q (f b)).mpr (hmap b ((filter_mem E P b).mp hb)))
 simpa [L] using hh
theorem enum_multi_union {α β:Type}(E:Enum α)(L:List β)(P:β→α→Prop)(B:Nat)
 (h:∀b∈L,enumCard E (P b)≤B):
 enumCard E (fun a=>∃b∈L,P b a)≤L.length*B:=by
 classical
 let F:=fun b=>E.all.filter (fun a=>decide (P b a))
 have hlen:(L.flatMap F).length≤L.length*B:=flatMap_bound_len L F B h
 have hsub:=enumBound E (fun a=>∃b∈L,P b a) (L.flatMap F) (by
   rintro a ⟨b,hb,ha⟩
   exact List.mem_flatMap.mpr ⟨b,hb,(filter_mem E (P b) a).mpr ha⟩)
 exact Nat.le_trans hsub hlen
def skip {N:Nat}(j:Fin N)(i:Fin (N-1)):Fin N:=if h:i.val<j.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩
theorem skip_range {N:Nat}(j r:Fin N)(h:r≠j):∃a:Fin (N-1),skip j a=r:=by
 by_cases hl:r.val<j.val
 · let a:Fin (N-1):=⟨r.val,by omega⟩
   exact ⟨a,by unfold skip;rw[ dif_pos hl]⟩
 · have hne:r.val≠j.val:=fun he=>h (Fin.ext he)
   let a:Fin (N-1):=⟨r.val-1,by have:=r.isLt;omega⟩
   refine ⟨a,?_⟩
   unfold skip
   have hh:¬a.val<j.val:=by change ¬r.val-1<j.val;omega
   rw[dif_neg hh]
   apply Fin.ext;change r.val-1+1=r.val;omega
def omitRow {N:Nat}(i j:Fin N)(M:SignArray N):((Fin (N-1)→Fin N→Bool)×(Bool×Bool)):=
 (fun r=>M (skip j r),(M j i,M j j))
theorem twist_inj (b a c:Bool)(h:twist b a=twist b c):a=c:=by cases b <;> cases a <;> cases c <;> simp_all[twist]
theorem omitRow_inj {N:Nat}(i j:Fin N)(b:Bool)(M W:SignArray N)(hM:rowPoss M i j b)(hW:rowPoss W i j b)
 (h:omitRow i j M=omitRow i j W):M=W:=by
 have hrest:∀r,r≠j→∀k,M r k=W r k:=by
   intro r hr k
   obtain ⟨a,ha⟩:=skip_range j r hr
   have hh:=congrFun (congrFun (Prod.mk.inj h).1 a) k
   change M (skip j a) k=W (skip j a) k at hh
   rwa[ha] at hh
 have h1: M j i=W j i:=(Prod.mk.inj (Prod.mk.inj h).2).1
 have h2: M j j=W j j:=(Prod.mk.inj (Prod.mk.inj h).2).2
 funext r k
 by_cases hr:r=j
 · subst r
   by_cases hk:k=i
   · subst k;exact h1
   · by_cases hk':k=j
     · subst k;exact h2
     · have hm:=hM.2 k hk hk'
       have hw:=hW.2 k hk hk'
       have he:=hrest i hM.1 k
       apply twist_inj b
       rw[←hm,←hw,he]
 · exact hrest r hr k
theorem row_pair_count (N:Nat)(i j:Fin N)(b:Bool):
 enumCard (matrixEnum N) (fun M=>rowPoss M i j b)≤(2^N)^(N-1)*4:=by
 let F:=prodEnum (fnEnum (fnEnum boolEnum N) (N-1)) (prodEnum boolEnum boolEnum)
 have hh:=enum_injection (matrixEnum N) F (fun M=>rowPoss M i j b) (omitRow i j) (fun a c ha hc h=>omitRow_inj i j b a c ha hc h)
 simpa [F,prodEnum_len,fnEnum_len,boolEnum] using hh
def allFin (N:Nat):List (Fin N):=List.ofFn id
theorem allFin_mem (N:Nat)(i:Fin N):i∈allFin N:=List.mem_ofFn.mpr ⟨i,rfl⟩
theorem allFin_len (N:Nat):(allFin N).length=N:=by simp[allFin]
def allPairs (N:Nat):List (Fin N×Fin N×Bool):=(allFin N).flatMap (fun i=>(allFin N).flatMap (fun j=>[ (i,j,false),(i,j,true)]))
theorem allPairs_mem {N:Nat}(i j:Fin N)(b:Bool):(i,j,b)∈allPairs N:=by
 apply List.mem_flatMap.mpr
 refine ⟨i,allFin_mem N i,?_⟩
 apply List.mem_flatMap.mpr
 refine ⟨j,allFin_mem N j,?_⟩
 cases b <;> simp
theorem allPairs_len (N:Nat):(allPairs N).length=N*(N*2):=by
 unfold allPairs
 have h:∀i∈allFin N,((allFin N).flatMap (fun j=>[(i,j,false),(i,j,true)])).length=N*2:=by
   intro i _
   rw[flatMap_const_len _ _ 2 (by intro j _;rfl),allFin_len]
 rw[flatMap_const_len _ _ (N*2) h,allFin_len]
theorem row_count (N:Nat):
 enumCard (matrixEnum N) (fun M=>∃i j b,rowPoss M i j b)≤N*(N*2)*((2^N)^(N-1)*4):=by
 have hh:=enum_multi_union (matrixEnum N) (allPairs N) (fun p M=>rowPoss M p.1 p.2.1 p.2.2) ((2^N)^(N-1)*4) (fun p _=>row_pair_count N _ _ _)
 rw[allPairs_len] at hh
 refine Nat.le_trans (enum_mono (matrixEnum N) _ _ ?_) hh
 rintro M ⟨i,j,b,h⟩
 exact ⟨(i,j,b),allPairs_mem i j b,h⟩
theorem transpose_twice {N:Nat}(M:SignArray N):transpose (transpose M)=M:=rfl
theorem col_count (N:Nat):
 enumCard (matrixEnum N) (fun M=>∃i j b,rowPoss (transpose M) i j b)≤enumCard (matrixEnum N) (fun M=>∃i j b,rowPoss M i j b):=
 enum_injection_to _ _ _ _ transpose (fun _ h=>h) (fun a b _ _ h=>by have he:=congrArg transpose h;exact he)
theorem stable_count (N:Nat):
 enumCard (matrixEnum N) pairStable≤2*(N*(N*2)*((2^N)^(N-1)*4)):=by
 have h1:=enum_union (matrixEnum N) (fun M=>∃i j b,rowPoss M i j b) (fun M=>∃i j b,rowPoss (transpose M) i j b)
 have h2:=row_count N
 have h3:=col_count N
 change enumCard (matrixEnum N) pairStable≤_ at h1
 omega
noncomputable def residualList {N:Nat}(P:SignArray N→Prop):List (SignArray N):=by classical exact (matrixEnum N).all.filter (fun M=>decide (P M∧¬pairStable M))
def fail {N:Nat}(P:SignArray N→Prop)(M:SignArray N):Prop:=∃s:Fin N→Bool,P (switch s M)
theorem all_masks_bound (N:Nat)(P:SignArray N→Prop):
 enumCard (matrixEnum N) (fail P)≤enumCard (matrixEnum N) pairStable+2^N*enumCard (matrixEnum N) (fun M=>P M∧¬pairStable M):=by
 classical
 let A:=(matrixEnum N).all.filter (fun M=>decide (pairStable M))
 let R:=residualList P
 let F:=fun s:Fin N→Bool=>R.map (switch s)
 let L:=A++(fnEnum boolEnum N).all.flatMap F
 have hsub:=enumBound (matrixEnum N) (fail P) L (by
   intro M hM
   by_cases h:pairStable M
   · exact List.mem_append_left _ ((filter_mem (matrixEnum N) pairStable M).mpr h)
   · obtain ⟨s,hP⟩:=hM
     have hres:P (switch s M)∧¬pairStable (switch s M):=⟨hP,fun hh=>h (by have hst:=stable_switch (switch s M) s hh;rw[switch_twice] at hst;exact hst)⟩
     have hm:switch s M∈R:=by simpa [R,residualList] using (filter_mem (matrixEnum N) (fun M=>P M∧¬pairStable M) _).mpr hres
     apply List.mem_append_right
     exact List.mem_flatMap.mpr ⟨s,(fnEnum boolEnum N).complete _,List.mem_map.mpr ⟨switch s M,hm,switch_twice s M⟩⟩)
 have hlen:((fnEnum boolEnum N).all.flatMap F).length=(2^N)*R.length:=by
   rw[flatMap_const_len _ _ R.length (by intro a _;simp[F]),fnEnum_len]
   rfl
 have hL:L.length=enumCard (matrixEnum N) pairStable+2^N*enumCard (matrixEnum N) (fun M=>P M∧¬pairStable M):=by
   unfold L
   rw[List.length_append,hlen]
   simp[A,R,residualList,enumCard]
 exact Nat.le_trans hsub (by rw[hL];exact Nat.le_refl _)
noncomputable def fullfiber {n:Nat}(a:Prefix n):List (SignArray (n+1)):=(columnEnum n).all.map (extend a)
theorem fullfiber_length {n:Nat}(a:Prefix n):(fullfiber a).length=2^(n+1):=by simp[fullfiber,columnEnum_len]
theorem fullfiber_mem {n:Nat}(M:SignArray (n+1)):M∈fullfiber (pref M):=List.mem_map.mpr ⟨lastCol M,(columnEnum n).complete _,extend_spec M⟩
theorem residual_count (n:Nat)(res comp:SignArray (n+1)→Prop)(rect large spanB:Prefix n→Prop)(L:Nat)
 (cover:∀M,res M→¬comp M→¬rect (pref M)→¬large (pref M)→spanB (pref M))
 (pointwise:∀a,spanB a→¬rect a→¬large a→enumCard (matrixEnum (n+1)) (fun M=>res M∧¬comp M∧pref M=a)≤L):
 enumCard (matrixEnum (n+1)) res≤enumCard (matrixEnum (n+1)) comp+(enumCard (prefixEnum n) rect+enumCard (prefixEnum n) large)*2^(n+1)+enumCard (prefixEnum n) spanB*L:=by
 classical
 let E:=matrixEnum (n+1)
 let F:=prefixEnum n
 let C:=E.all.filter (fun M=>decide (comp M))
 let R:=F.all.filter (fun a=>decide (rect a∨large a))
 let B:=F.all.filter (fun a=>decide (spanB a∧¬rect a∧¬large a))
 let G:=fun a:Prefix n=>E.all.filter (fun M=>decide (res M∧¬comp M∧pref M=a))
 have hG:∀a∈B,(G a).length≤L:=by
   intro a ha
   have hh:spanB a∧¬rect a∧¬large a:=(filter_mem F (fun a=>spanB a∧¬rect a∧¬large a) a).mp (by simpa[B] using ha)
   have hp:=pointwise a hh.1 hh.2.1 hh.2.2
   simpa[G,E,enumCard] using hp
 have hB:B.length≤enumCard F spanB:=by
   have hh:=enum_mono F (fun a=>spanB a∧¬rect a∧¬large a) spanB (fun a h=>h.1)
   simpa[B,enumCard] using hh
 have hR:R.length≤enumCard F rect+enumCard F large:=by
   have hh:=enum_union F rect large
   simpa[R,enumCard] using hh
 let T:=C++(R.flatMap fullfiber)++(B.flatMap G)
 have hsub:=enumBound E res T (by
   intro M hM
   by_cases hC:comp M
   · exact List.mem_append_left _ (List.mem_append_left _ ((filter_mem E comp M).mpr hC))
   · by_cases hR:rect (pref M)∨large (pref M)
     · have hR':pref M∈R:=by simpa[R] using (filter_mem F (fun a=>rect a∨large a) (pref M)).mpr hR
       exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pref M,hR',fullfiber_mem M⟩))
     · have hr:¬rect (pref M):=fun h=>hR (Or.inl h)
       have hl:¬large (pref M):=fun h=>hR (Or.inr h)
       have hb:pref M∈B:=by simpa[B] using (filter_mem F (fun a=>spanB a∧¬rect a∧¬large a) (pref M)).mpr ⟨cover M hM hC hr hl,hr,hl⟩
       have hg:M∈G (pref M):=by simpa[G] using (filter_mem E (fun M'=>res M'∧¬comp M'∧pref M'=pref M) M).mpr ⟨hM,hC,rfl⟩
       exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨pref M,hb,hg⟩))
 have hlenR:(R.flatMap fullfiber).length=R.length*2^(n+1):=flatMap_const_len R _ _ (fun a _=>fullfiber_length a)
 have hlenB:(B.flatMap G).length≤B.length*L:=flatMap_bound_len B G L hG
 have hlenB':(B.flatMap G).length≤enumCard F spanB*L:=Nat.le_trans hlenB (Nat.mul_le_mul_right L hB)
 have hlenR':(R.flatMap fullfiber).length≤(enumCard F rect+enumCard F large)*2^(n+1):=by rw[hlenR];exact Nat.mul_le_mul_right _ hR
 have hc:C.length=enumCard E comp:=by simp[C,enumCard]
 unfold T at hsub
 rw[List.length_append,List.length_append,hc] at hsub
 exact Nat.le_trans hsub (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hlenR') hlenB')
theorem conditional_count (n:Nat)(P comp:SignArray (n+1)→Prop)(rect large spanB:Prefix n→Prop)(L:Nat)
 (cover:∀M,P M→¬pairStable M→¬comp M→¬rect (pref M)→¬large (pref M)→spanB (pref M))
 (pointwise:∀a,spanB a→¬rect a→¬large a→enumCard (matrixEnum (n+1)) (fun M=>P M∧¬pairStable M∧¬comp M∧pref M=a)≤L):
 enumCard (matrixEnum (n+1)) (fail P)≤
 2*((n+1)*((n+1)*2)*((2^(n+1))^n*4))+2^(n+1)*(enumCard (matrixEnum (n+1)) comp+(enumCard (prefixEnum n) rect+enumCard (prefixEnum n) large)*2^(n+1)+enumCard (prefixEnum n) spanB*L):=by
 have h1:=all_masks_bound (n+1) P
 have h2:=stable_count (n+1)
 have h3:=residual_count n (fun M=>P M∧¬pairStable M) comp rect large spanB L (fun M h=>cover M h.1 h.2) (by
   intro a ha hr hl
   have hh:=pointwise a ha hr hl
   have he: (fun M=> (P M∧¬pairStable M)∧¬comp M∧pref M=a)=(fun M=>P M∧¬pairStable M∧¬comp M∧pref M=a):=by
     funext M;apply propext;grind
   rwa [he])
 have h4:=Nat.mul_le_mul_left (2^(n+1)) h3
 have h5: n+1-1=n:=by omega
 rw[h5] at h2
 exact Nat.le_trans h1 (Nat.add_le_add h2 h4)
section Algebra
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def sign (b:Bool):K:=if b then 1 else -1
def kernel {N:Nat}(M:SignArray N)(v:Fin N→K):Prop:=∀i,SmartTight.sumV (fun j=>sign (M i j)*v j)=0
def singular {N:Nat}(M:SignArray N):Prop:=∃v:Fin N→K,(∃j,v j≠0)∧kernel M v
def independentPrefix {n:Nat}(A:Prefix n):Prop:=∀v:Fin n→K,(∀i,SmartTight.sumV (fun j=>sign (A i j)*v j)=0)→∀j,v j=0
def cleanPrefix {n:Nat}(A:Prefix n):Prop:=∀w:Column n,(∃v:Fin n→K,∀i,SmartTight.sumV (fun j=>sign (A i j)*v j)=sign (w i))→∃j:Fin n,∃b:Bool,∀i,w i=twist b (A i j)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_last {n:Nat}(f:Fin (n+1)→K):SmartTight.sumV f=SmartTight.sumV (fun j:Fin n=>f ⟨j.val,by omega⟩)+f ⟨n,by omega⟩:=by
 induction n with
 | zero=>simp[SmartTight.sumV];grind
 | succ n ih=>
   simp only[SmartTight.sumV]
   let g:Fin (n+1)→K:=fun i=>f ⟨i.val+1,by omega⟩
   have hh:=ih g
   change SmartTight.sumV g=SmartTight.sumV (fun j:Fin n=>g ⟨j.val,by omega⟩)+g ⟨n,by omega⟩ at hh
   change f 0+SmartTight.sumV g=f 0+SmartTight.sumV (fun j:Fin n=>g ⟨j.val,by omega⟩)+g ⟨n,by omega⟩
   rw[hh];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem singular_last_in_span {n:Nat}(M:SignArray (n+1))(hi:independentPrefix (K:=K) (pref M))(hs:singular (K:=K) M):
 ∃v:Fin n→K,∀i,SmartTight.sumV (fun j=>sign (pref M i j)*v j)=sign (lastCol M i):=by
 obtain ⟨v,hv,hker⟩:=hs
 have hlast:v ⟨n,by omega⟩≠0:=by
   intro hz
   let w:Fin n→K:=fun j=>v ⟨j.val,by omega⟩
   have hpre:∀i,SmartTight.sumV (fun j=>sign (pref M i j)*w j)=0:=by
     intro i
     have h:=hker i
     unfold kernel at hker
     rw[sumV_last,hz] at h
     change SmartTight.sumV (fun j=>sign (pref M i j)*w j)+sign (lastCol M i)*0=0 at h
     grind
   have hw:=hi w hpre
   obtain ⟨j,hj⟩:=hv
   by_cases hlt:j.val<n
   · exact hj (hw ⟨j.val,hlt⟩)
   · have he:j=⟨n,by omega⟩:=by apply Fin.ext;change j.val=n;have:=j.isLt;omega
     exact hj (by rwa[he])
 let w:Fin n→K:=fun j=>v ⟨j.val,by omega⟩
 let c:K:= -(v ⟨n,by omega⟩)⁻¹
 refine ⟨fun j=>c*w j,?_⟩
 intro i
 have h:=hker i
 rw[sumV_last] at h
 change SmartTight.sumV (fun j=>sign (pref M i j)*w j)+sign (lastCol M i)*v ⟨n,by omega⟩=0 at h
 have hh:(fun j=>sign (pref M i j)*(c*w j))=(fun j=>c*(sign (pref M i j)*w j)):=by funext j;grind
 rw[hh,SmartTight.sumV_mul_left]
 unfold c
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem clean_span_excludes_residual {n:Nat}(M:SignArray (n+1))(hi:independentPrefix (K:=K) (pref M))(hc:cleanPrefix (K:=K) (pref M))(hs:singular (K:=K) M):pairStable M:=by
 obtain ⟨j,b,h⟩:=hc (lastCol M) (singular_last_in_span M hi hs)
 apply Or.inr
 refine ⟨⟨n,by omega⟩,⟨j.val,by omega⟩,b,?_,?_⟩
 · intro he
   have hval:=congrArg (fun i:Fin (n+1)=>i.val) he
   change n=j.val at hval
   have hj:=j.isLt
   omega
 · intro k _ _
   exact h k
end Algebra
theorem clean_cover {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
 {n:Nat}(M:SignArray (n+1))(hs:singular (K:=K) M)(ht:¬pairStable M):
 ¬independentPrefix (K:=K) (pref M)∨¬cleanPrefix (K:=K) (pref M):=by
 by_cases hi:independentPrefix (K:=K) (pref M)
 · right;intro hc;exact ht (clean_span_excludes_residual M hi hc hs)
 · exact Or.inl hi
def prefixSize (n:Nat):Nat:=(2^(n+1))^n
def colSize (n:Nat):Nat:=2^(n+1)
theorem prefixSize_alternative (n:Nat):(2^n)^(n+1)=prefixSize n:=by
 unfold prefixSize
 rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]
theorem totalSize_factor (n:Nat):(matrixEnum (n+1)).all.length=prefixSize n*colSize n:=by
 rw[matrixEnum_len]
 unfold prefixSize colSize
 rw[Nat.pow_succ]
theorem prefixSize_pos (n:Nat):0<prefixSize n:=by unfold prefixSize;exact Nat.pow_pos (Nat.pow_pos (by decide))
theorem colSize_pos (n:Nat):0<colSize n:=by unfold colSize;exact Nat.pow_pos (by decide)
section Norm
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cast_mul_nat (a b:Nat):((a*b:Nat):K)=(a:K)*(b:K):=by
 induction b with
 | zero=>rw[Nat.mul_zero,Semiring.natCast_zero];grind
 | succ b ih=>rw[Nat.mul_succ,GilbertSix.cast_add_nat,ih,Semiring.natCast_succ];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cast_pow_nat (a b:Nat):((a^b:Nat):K)=(a:K)^b:=by
 induction b with
 | zero=>rw[Nat.pow_zero,Semiring.natCast_one,Semiring.pow_zero]
 | succ b ih=>rw[Nat.pow_succ,cast_mul_nat,ih,Semiring.pow_succ]
noncomputable def probFailure (n:Nat)(P:SignArray (n+1)→Prop):K:=(enumCard (matrixEnum (n+1)) (fail P):K)/((matrixEnum (n+1)).all.length:K)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem normalize_identity (x p c a b d e l:K)(hp:p≠0)(hc:c≠0):
 (16*x^2*p+c*(a+(b+d)*c+e*l))*(p*c)⁻¹=16*x^2/c+a/p+b*c/p+d*c/p+e*l/p:=by
 have hpc:p*c≠0:=by grind
 have hp':p*p⁻¹=1:=by grind
 have hc':c*c⁻¹=1:=by grind
 have hpc':(p*c)*(p*c)⁻¹=1:=by grind
 have he:(p*c)⁻¹=p⁻¹*c⁻¹:=by grind
 rw[he]
 grind
theorem normalized_bound (n:Nat)(P comp:SignArray (n+1)→Prop)(rect large spanB:Prefix n→Prop)(L:Nat)
 (cover:∀M,P M→¬pairStable M→¬comp M→¬rect (pref M)→¬large (pref M)→spanB (pref M))
 (pointwise:∀a,spanB a→¬rect a→¬large a→enumCard (matrixEnum (n+1)) (fun M=>P M∧¬pairStable M∧¬comp M∧pref M=a)≤L):
 probFailure (K:=K) n P≤16*((n+1:Nat):K)^2/(colSize n:K)
   +(enumCard (matrixEnum (n+1)) comp:K)/(prefixSize n:K)
   +(enumCard (prefixEnum n) rect:K)*(colSize n:K)/(prefixSize n:K)
   +(enumCard (prefixEnum n) large:K)*(colSize n:K)/(prefixSize n:K)
   +(enumCard (prefixEnum n) spanB:K)*(L:K)/(prefixSize n:K):=by
 let p:K:=(prefixSize n:K)
 let c:K:=(colSize n:K)
 have hp:0<p:=GilbertSix.cast_pos_nat _ (prefixSize_pos n)
 have hc:0<c:=GilbertSix.cast_pos_nat _ (colSize_pos n)
 have hpc:0<p*c:=OrderedRing.mul_pos hp hc
 have h1:=conditional_count n P comp rect large spanB L cover pointwise
 have he:2*((n+1)*((n+1)*2)*((2^(n+1))^n*4))=16*(n+1)^2*prefixSize n:=by unfold prefixSize;grind
 rw[he] at h1
 change enumCard (matrixEnum (n+1)) (fail P)≤16*(n+1)^2*prefixSize n+colSize n*(enumCard (matrixEnum (n+1)) comp+(enumCard (prefixEnum n) rect+enumCard (prefixEnum n) large)*colSize n+enumCard (prefixEnum n) spanB*L) at h1
 have htmp:=GilbertSix.cast_mono_nat (K:=K) _ _ h1
 simp only[GilbertSix.cast_add_nat,cast_mul_nat,cast_pow_nat] at htmp
 have h2':(enumCard (matrixEnum (n+1)) (fail P):K)≤16*((n+1:Nat):K)^2*p+c*((enumCard (matrixEnum (n+1)) comp:K)+((enumCard (prefixEnum n) rect:K)+(enumCard (prefixEnum n) large:K))*c+(enumCard (prefixEnum n) spanB:K)*(L:K)):=by
   unfold p c
   rw [GilbertSix.cast_add_nat]
   grind
 have hi:=SmartTight.positive_inv (p*c) hpc
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right h2' (by grind:0≤(p*c)⁻¹)
 unfold probFailure
 rw[totalSize_factor,cast_mul_nat]
 change _/(p*c)≤_
 have heq:=normalize_identity (((n+1:Nat):K)) p c (enumCard (matrixEnum (n+1)) comp:K) (enumCard (prefixEnum n) rect:K) (enumCard (prefixEnum n) large:K) (enumCard (prefixEnum n) spanB:K) (L:K) (by grind) (by grind)
 rw [heq] at hh
 have hdiv:(enumCard (matrixEnum (n+1)) (fail P):K)/(p*c)=(enumCard (matrixEnum (n+1)) (fail P):K)*(p*c)⁻¹:=by grind
 rw [hdiv]
 exact hh
def Vanishes (f:Nat→K):Prop:=∀ε:K,0<ε→∃m,∀n≥m,f n<ε
theorem sum_five_vanishes (a b c d e f:Nat→K)
 (ha:Vanishes a)(hb:Vanishes b)(hc:Vanishes c)(hd:Vanishes d)(he:Vanishes e)
 (h:∀n,f n≤a n+b n+c n+d n+e n):Vanishes f:=by
 intro ε hε
 have hδ:0<ε/5:=SmartTight.positive_div ε 5 hε (by grind)
 obtain ⟨m1,hm1⟩:=ha _ hδ
 obtain ⟨m2,hm2⟩:=hb _ hδ
 obtain ⟨m3,hm3⟩:=hc _ hδ
 obtain ⟨m4,hm4⟩:=hd _ hδ
 obtain ⟨m5,hm5⟩:=he _ hδ
 refine ⟨m1+m2+m3+m4+m5,?_⟩
 intro n hn
 have h1:=hm1 n (by omega);have h2:=hm2 n (by omega);have h3:=hm3 n (by omega);have h4:=hm4 n (by omega);have h5:=hm5 n (by omega)
 have hh:=h n
 grind
theorem cube_step (n:Nat)(hn:4≤n):(n+1)^3≤2*n^3:=by
 have h1:4*n≤n*n:=Nat.mul_le_mul_right n hn
 have h2:4*(n*n)≤n*(n*n):=Nat.mul_le_mul_right (n*n) hn
 have h3:3*n+1≤n*n:=by omega
 grind
theorem cube_bound (n:Nat)(hn:10≤n):n^3≤2^n:=by
 induction n with
 | zero=>omega
 | succ n ih=>
   by_cases h:n<10
   · have he:n=9:=by omega
     subst n
     decide
   · have h1:=ih (by omega)
     have h2:=cube_step n (by omega)
     rw[Nat.pow_succ]
     exact Nat.le_trans h2 (by grind)
class ArchLike (K:Type) [NatCast K] [LT K] : Prop where
 exists_nat_gt : ∀x:K,∃n:Nat,x<(n:K)
theorem twin_vanishes [ArchLike K]:Vanishes (fun n=>16*((n+1:Nat):K)^2/(colSize n:K)):=by
 intro ε he
 obtain ⟨m,hm⟩:=ArchLike.exists_nat_gt (K:=K) (16/ε)
 refine ⟨m+10,?_⟩
 intro n hn
 let x:K:=((n+1:Nat):K)
 let c:K:=(colSize n:K)
 have hx:0<x:=GilbertSix.cast_pos_nat _ (by omega)
 have hc:0<c:=GilbertSix.cast_pos_nat _ (colSize_pos n)
 have h1:=GilbertSix.cast_mono_nat (K:=K) _ _ (cube_bound (n+1) (by omega))
 rw[cast_pow_nat] at h1
 change x^3≤c at h1
 have hi:=SmartTight.positive_inv c hc
 have hxinv:=SmartTight.positive_inv x hx
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 (by grind:0≤c⁻¹)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 (by grind:0≤16*x⁻¹)
 have hx1:x*x⁻¹=1:=by grind
 have hc1:c*c⁻¹=1:=by grind
 have hleft:x^3*c⁻¹*(16*x⁻¹)=16*x^2/c:=by
   rw [show (3:Nat)=2+1 by decide,Semiring.pow_succ]
   grind
 have hright:c*c⁻¹*(16*x⁻¹)=16/x:=by grind
 rw [hleft,hright] at h3
 have h4:16*x^2/c≤16/x:=h3
 have hnm:=GilbertSix.cast_mono_nat (K:=K) m (n+1) (by omega)
 have hmx:16/ε<x:=by unfold x;grind
 have h5:=OrderedRing.mul_lt_mul_of_pos_right hmx he
 have h6:=OrderedRing.mul_lt_mul_of_pos_right (a:=16) (b:=x*ε) (by grind) hxinv
 have h6a:16*x⁻¹=16/x:=by grind
 have h6b:(x*ε)*x⁻¹=ε:=by grind
 rw[h6a,h6b] at h6
 have h7:16/x<ε:=h6
 change 16*x^2/c<ε
 grind
theorem conditional_limit (P comp:(n:Nat)→SignArray (n+1)→Prop)(rect large spanB:(n:Nat)→Prefix n→Prop)(L:Nat→Nat)
 (cover:∀n M,P n M→¬pairStable M→¬comp n M→¬rect n (pref M)→¬large n (pref M)→spanB n (pref M))
 (pointwise:∀n a,spanB n a→¬rect n a→¬large n a→enumCard (matrixEnum (n+1)) (fun M=>P n M∧¬pairStable M∧¬comp n M∧pref M=a)≤L n)
 [ArchLike K]
 (hcomp:Vanishes (fun n=>(enumCard (matrixEnum (n+1)) (comp n):K)/(prefixSize n:K)))
 (hrect:Vanishes (fun n=>(enumCard (prefixEnum n) (rect n):K)*(colSize n:K)/(prefixSize n:K)))
 (hlarge:Vanishes (fun n=>(enumCard (prefixEnum n) (large n):K)*(colSize n:K)/(prefixSize n:K)))
 (hspan:Vanishes (fun n=>(enumCard (prefixEnum n) (spanB n):K)*(L n:K)/(prefixSize n:K))):
 Vanishes (fun n=>probFailure (K:=K) n (P n)):=
 sum_five_vanishes _ _ _ _ _ _ twin_vanishes hcomp hrect hlarge hspan
  (fun n=>normalized_bound n (P n) (comp n) (rect n) (large n) (spanB n) (L n) (cover n) (pointwise n))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pow_add_field (x:K)(m n:Nat):x^(m+n)=x^m*x^n:=by
 induction n with
 | zero=>rw [Nat.add_zero,Semiring.pow_zero];grind
 | succ n ih=>rw[Nat.add_succ,Semiring.pow_succ,ih,Semiring.pow_succ];grind
theorem pow_pos_field (x:K)(hx:0<x)(n:Nat):0<x^n:=by
 induction n with
 | zero=>rw[Semiring.pow_zero];grind
 | succ n ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_pos ih hx
theorem pow_ge_base (x:K)(hx:1≤x)(n:Nat):x≤x^(n+1):=by
 induction n with
 | zero=>rw[Semiring.pow_succ,Semiring.pow_zero];grind
 | succ n ih=>
   rw[Semiring.pow_succ]
   have hp:0≤x^(n+1):=by have :=pow_pos_field x (by grind) (n+1);grind
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hx hp
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ratio_cancel (a b C D:K)(ha:a≠0)(hb:b≠0):(C/(a*b))*(D*b)=C*D/a:=by
 have hab:a*b≠0:=by grind
 have ha':a*a⁻¹=1:=by grind
 have hb':b*b⁻¹=1:=by grind
 have hab':(a*b)*(a*b)⁻¹=1:=by grind
 have he:(a*b)⁻¹=a⁻¹*b⁻¹:=by grind
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pow_nonzero_field (x:K)(hx:x≠0)(n:Nat):x^n≠0:=by
 induction n with
 | zero=>rw[Semiring.pow_zero];grind
 | succ n ih=>rw[Semiring.pow_succ];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pow_ratio90 (x C D:K)(hx:x≠0):(C/x^99)*(D*x^90)=C*D/x^9:=by
 have hpow:x^99=x^9*x^90:=pow_add_field x 9 90
 rw[hpow]
 exact ratio_cancel _ _ _ _ (pow_nonzero_field x hx 9) (pow_nonzero_field x hx 90)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem div_cancel_right (a b:K)(hb:b≠0):(a/b)*b=a:=by grind
theorem separate_span_atom_limit [ArchLike K](s l:Nat→K)(C D:K)(hC:0≤C)(_hD:0≤D)
 (hl:∀n,0≤l n)
 (hs:∃m,∀n≥m,s n≤C/((n+1:Nat):K)^99)
 (hatom:∃m,∀n≥m,l n≤D*((n+1:Nat):K)^90):
 Vanishes (fun n=>s n*l n):=by
 intro ε he
 obtain ⟨ms,hms⟩:=hs
 obtain ⟨ma,hma⟩:=hatom
 obtain ⟨m,hm⟩:=ArchLike.exists_nat_gt (K:=K) (C*D/ε)
 refine ⟨ms+ma+m+1,?_⟩
 intro n hn
 let x:K:=((n+1:Nat):K)
 have hx:0<x:=GilbertSix.cast_pos_nat _ (by omega)
 have hx1:1≤x:=by
   have h:=GilbertSix.cast_mono_nat (K:=K) 1 (n+1) (by omega)
   rw[Semiring.natCast_one] at h
   exact h
 have hs':s n≤C/x^99:=hms n (by omega)
 have ha':l n≤D*x^90:=hma n (by omega)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hs' (hl n)
 have h99:=pow_pos_field x hx 99
 have hi:=SmartTight.positive_inv (x^99) h99
 have hr:0≤C/x^99:=by have hh:=OrderedRing.mul_nonneg hC (by grind:0≤(x^99)⁻¹);grind
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left ha' hr
 have h3:s n*l n≤C*D/x^9:=by
   rw[pow_ratio90 x C D (by grind)] at h2
   grind
 have hnm:=GilbertSix.cast_mono_nat (K:=K) m (n+1) (by omega)
 have hx9:x≤x^9:=pow_ge_base x hx1 8
 have hlt:C*D/ε<x^9:=by unfold x at *;grind
 have h4:=OrderedRing.mul_lt_mul_of_pos_right hlt he
 have hEq:(C*D/ε)*ε=C*D:=div_cancel_right _ _ (by grind)
 rw[hEq] at h4
 have h9:=pow_pos_field x hx 9
 have h5:=OrderedRing.mul_lt_mul_of_pos_right h4 (SmartTight.positive_inv _ h9)
 have hh:C*D*(x^9)⁻¹=C*D/x^9:=by grind
 have hh':x^9*ε*(x^9)⁻¹=ε:=by grind
 rw[hh,hh'] at h5
 grind
theorem conditional_limit90 [ArchLike K](P comp:(n:Nat)→SignArray (n+1)→Prop)(rect large spanB:(n:Nat)→Prefix n→Prop)(L:Nat→Nat)
 (cover:∀n M,P n M→¬pairStable M→¬comp n M→¬rect n (pref M)→¬large n (pref M)→spanB n (pref M))
 (pointwise:∀n a,spanB n a→¬rect n a→¬large n a→enumCard (matrixEnum (n+1)) (fun M=>P n M∧¬pairStable M∧¬comp n M∧pref M=a)≤L n)
 (hcomp:Vanishes (fun n=>(enumCard (matrixEnum (n+1)) (comp n):K)/(prefixSize n:K)))
 (hrect:Vanishes (fun n=>(enumCard (prefixEnum n) (rect n):K)*(colSize n:K)/(prefixSize n:K)))
 (hlarge:Vanishes (fun n=>(enumCard (prefixEnum n) (large n):K)*(colSize n:K)/(prefixSize n:K)))
 (C D:K)(hC:0≤C)(hD:0≤D)
 (xie_span:∃m,∀n≥m,(enumCard (prefixEnum n) (spanB n):K)/(prefixSize n:K)≤C/((n+1:Nat):K)^99)
 (atom90:∃m,∀n≥m,(L n:K)≤D*((n+1:Nat):K)^90):
 Vanishes (fun n=>probFailure (K:=K) n (P n)):=by
 apply conditional_limit P comp rect large spanB L cover pointwise hcomp hrect hlarge
 have h:=separate_span_atom_limit (fun n=>(enumCard (prefixEnum n) (spanB n):K)/(prefixSize n:K)) (fun n=>(L n:K)) C D hC hD (fun n=>GilbertSix.cast_nonneg_nat _) xie_span atom90
 have he:(fun n=>(enumCard (prefixEnum n) (spanB n):K)/(prefixSize n:K)*(L n:K))=(fun n=>(enumCard (prefixEnum n) (spanB n):K)*(L n:K)/(prefixSize n:K)):=by funext n;grind
 rwa[he] at h
end Norm
#print axioms VuStubborn.normalized_bound
#print axioms VuStubborn.conditional_limit
#print axioms VuStubborn.conditional_limit90
#print axioms VuStubborn.twin_vanishes
#print axioms VuStubborn.clean_span_excludes_residual
#print axioms VuStubborn.singular_last_in_span
#print axioms VuStubborn.stable_count
#print axioms VuStubborn.conditional_count
#print axioms VuStubborn.all_masks_bound
end VuStubborn
