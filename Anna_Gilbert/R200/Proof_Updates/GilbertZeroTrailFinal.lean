import GilbertRail
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace GilbertZero
open Lean.Grind
structure Host (N M:Nat) where
 a : Fin M→Fin N
 b : Fin M→Fin N
 distinct : ∀e,a e≠b e
 simple : ∀e f,(a e=a f∧b e=b f)∨(a e=b f∧b e=a f)→e=f
 terminal : Fin 3→Fin N
 terminals_distinct : Function.Injective terminal
def next (p:Fin 3):Fin 3:=⟨(p.val+1)%3,by omega⟩
theorem next_ne (p:Fin 3):next p≠p:=by decide +revert
inductive V (N M:Nat) where
 | base (v:Fin N)
 | priv (p:Fin 3)(i:Fin (M+1))
 deriving DecidableEq, Repr
inductive E (M:Nat) where
 | base (e:Fin M)
 | leg (p:Fin 3)(i:Fin (M+1))(b:Bool)
 deriving DecidableEq, Repr
def ends {N M:Nat}(H:Host N M):E M→V N M×V N M
 |.base e=>(.base (H.a e),.base (H.b e))
 |.leg p i false=>(.base (H.terminal p),.priv p i)
 |.leg p i true=>(.priv p i,.base (H.terminal (next p)))
def positive {M:Nat}:E M→Bool
 |.leg _ _ true=>true
 | _=>false
inductive BaseReach {N M:Nat}(H:Host N M)(C:List (Fin M)):Fin N→Fin N→Prop where
 |refl (v):BaseReach H C v v
 |edge (e:Fin M):e∉C→BaseReach H C (H.a e) (H.b e)
 |symm {u v}:BaseReach H C u v→BaseReach H C v u
 |trans {u v w}:BaseReach H C u v→BaseReach H C v w→BaseReach H C u w
def Cut {N M:Nat}(H:Host N M)(C:List (Fin M)):Prop:=
 ∀p:Fin 3,¬BaseReach H C (H.terminal p) (H.terminal (next p))
def anchor {N M:Nat}(H:Host N M):V N M→Fin N
 |.base v=>v
 |.priv p _=>H.terminal p
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def w {M:Nat}(e:E M):K:=if positive e then 1 else 0
structure Repair {N M:Nat}(H:Host N M) where
 dist : V N M→V N M→K
 support : List (E M)
 nonneg : ∀u v,0≤dist u v
 diagonal : ∀u,dist u u=0
 symmetric : ∀u v,dist u v=dist v u
 triangle : ∀u v z,dist u z≤dist u v+dist v z
 unchanged : ∀e,e∉support→dist (ends H e).1 (ends H e).2=w e
def IncreaseOnly {N M:Nat}{H:Host N M}(R:Repair (K:=K) H):Prop:=
 ∀e,w e≤R.dist (ends H e).1 (ends H e).2
noncomputable def sep {N M:Nat}(H:Host N M)(C:List (Fin M))(u v:V N M):K:=by
 classical
 exact if BaseReach H C (anchor H u) (anchor H v) then 0 else 1
theorem sep_zero {N M:Nat}(H:Host N M)(C:List (Fin M))(u v:V N M)
 (h:BaseReach H C (anchor H u) (anchor H v)):sep (K:=K) H C u v=0:=by
 classical
 simp [sep,h]
theorem sep_one {N M:Nat}(H:Host N M)(C:List (Fin M))(u v:V N M)
 (h:¬BaseReach H C (anchor H u) (anchor H v)):sep (K:=K) H C u v=1:=by
 classical
 simp [sep,h]
noncomputable def cutRepair {N M:Nat}(H:Host N M)(C:List (Fin M))(hc:Cut H C):Repair (K:=K) H where
 dist:=sep H C
 support:=C.map E.base
 nonneg:=by
   intro u v
   classical
   unfold sep
   split <;> grind
 diagonal:=by intro u;exact sep_zero H C u u (.refl _)
 symmetric:=by
   intro u v
   classical
   unfold sep
   have he:BaseReach H C (anchor H u) (anchor H v)↔BaseReach H C (anchor H v) (anchor H u):=⟨.symm,.symm⟩
   simp [he]
 triangle:=by
   intro u v z
   classical
   unfold sep
   split <;> split <;> split <;> grind [BaseReach.trans]
 unchanged:=by
   intro e he
   cases e with
   |base e=>
     have hn:e∉C:=by intro h;exact he (List.mem_map.mpr ⟨e,h,rfl⟩)
     exact sep_zero H C _ _ (.edge _ hn)
   |leg p i b=>
     cases b
     · exact sep_zero H C _ _ (.refl _)
     · exact sep_one H C _ _ (hc p)
theorem cutRepair_size {N M:Nat}(H:Host N M)(C:List (Fin M))(hc:Cut H C):
 (cutRepair (K:=K) H C hc).support.length=C.length:=by simp [cutRepair]
theorem cutRepair_IO {N M:Nat}(H:Host N M)(C:List (Fin M))(hc:Cut H C):
 IncreaseOnly (cutRepair (K:=K) H C hc):=by
 intro e
 cases e with
 |base e=>exact (cutRepair H C hc).nonneg _ _
 |leg p i b=>
   cases b
   · exact (cutRepair H C hc).nonneg _ _
   · change (1:K)≤sep H C (.priv p i) (.base (H.terminal (next p)))
     rw [sep_one H C (.priv p i) (.base (H.terminal (next p))) (hc p)]
     grind
def basePart {M:Nat}:E M→Option (Fin M)
 |.base e=>some e
 | _=>none
def copyPart {M:Nat}(p:Fin 3):E M→Option (Fin (M+1))
 |.leg q i _=>if p=q then some i else none
 | _=>none
theorem untouched_copy {N M:Nat}(H:Host N M)(S:List (E M))(h:S.length<M+1)(p:Fin 3):
 ∃i:Fin (M+1),E.leg p i false∉S∧E.leg p i true∉S:=by
 classical
 apply Classical.byContradiction
 intro hn
 have ha:(List.finRange (M+1))⊆S.filterMap (copyPart p):=by
   intro i _
   have hh:E.leg p i false∈S∨E.leg p i true∈S:=by
     by_cases hf:E.leg p i false∈S
     · exact Or.inl hf
     · by_cases ht:E.leg p i true∈S
       · exact Or.inr ht
       · exact False.elim (hn ⟨i,hf,ht⟩)
   rcases hh with hf|ht
   · exact List.mem_filterMap.mpr ⟨_,hf,by simp [copyPart]⟩
   · exact List.mem_filterMap.mpr ⟨_,ht,by simp [copyPart]⟩
 have hb: M+1≤(S.filterMap (copyPart p)).length:=by simpa using (List.nodup_finRange (M+1)).length_le_of_subset ha
 have hc:=List.length_filterMap_le (copyPart p) S
 omega
theorem reachable_zero {N M:Nat}{H:Host N M}(R:Repair (K:=K) H){u v:Fin N}
 (h:BaseReach H (R.support.filterMap basePart) u v):R.dist (.base u) (.base v)=0:=by
 induction h with
 |refl=>exact R.diagonal _
 |edge e he=>
   have hh:E.base e∉R.support:=by
     intro hm
     exact he (List.mem_filterMap.mpr ⟨_,hm,rfl⟩)
   exact R.unchanged _ hh
 |symm _ ih=>rw [R.symmetric];exact ih
 |@trans a b c _ _ ih1 ih2=>
   have ht:=R.triangle (.base a) (.base b) (.base c)
   rw [ih1,ih2] at ht
   have hn:=R.nonneg (.base a) (.base c)
   grind
theorem project_small {N M:Nat}{H:Host N M}(R:Repair (K:=K) H)(h:R.support.length<M+1):
 Cut H (R.support.filterMap basePart):=by
 intro p hp
 obtain ⟨i,hf,ht⟩:=untouched_copy H R.support h p
 have hz:=reachable_zero R hp
 have h0:R.dist (.base (H.terminal p)) (.priv p i)=0:=R.unchanged _ hf
 have h1:R.dist (.priv p i) (.base (H.terminal (next p)))=1:=R.unchanged _ ht
 have ht:=R.triangle (.priv p i) (.base (H.terminal p)) (.base (H.terminal (next p)))
 rw [R.symmetric (.priv p i) (.base (H.terminal p)),h0,hz,h1] at ht
 grind
theorem all_edges_cut {N M:Nat}(H:Host N M):Cut H (List.finRange M):=by
 intro p hp
 have he:∀u v,BaseReach H (List.finRange M) u v→u=v:=by
   intro u v h
   induction h with
   |refl=>rfl
   |edge e he=>exact False.elim (he (List.mem_finRange _))
   |symm _ ih=>exact ih.symm
   |trans _ _ ih1 ih2=>exact ih1.trans ih2
 exact next_ne p (H.terminals_distinct (he _ _ hp)).symm
theorem project {N M:Nat}{H:Host N M}(R:Repair (K:=K) H):
 ∃C:List (Fin M),Cut H C∧C.length≤R.support.length:=by
 by_cases h:R.support.length<M+1
 · exact ⟨_,project_small R h,List.length_filterMap_le _ _⟩
 · refine ⟨List.finRange M,all_edges_cut H,?_⟩
   simp;omega
theorem equivalence {N M:Nat}(H:Host N M)(k:Nat):
 (∃C:List (Fin M),Cut H C∧C.length≤k)↔
 (∃R:Repair (K:=K) H,R.support.length≤k)∧
 (∃R:Repair (K:=K) H,R.support.length≤k∧IncreaseOnly R):=by
 constructor
 · rintro ⟨C,hC,hk⟩
   have hs:(cutRepair (K:=K) H C hC).support.length≤k:=by rw [cutRepair_size];exact hk
   exact ⟨⟨_,hs⟩,⟨_,hs,cutRepair_IO H C hC⟩⟩
 · rintro ⟨⟨R,hR⟩,_⟩
   obtain ⟨C,hC,hb⟩:=project R
   exact ⟨C,hC,Nat.le_trans hb hR⟩
#print axioms cutRepair
#print axioms project
#print axioms equivalence
end Field

def cycleNext {l:Nat}(j:Fin l):Fin l:=
 if h:j.val+1<l then ⟨j.val+1,h⟩ else ⟨0,by omega⟩
theorem cycleNext_inj {l:Nat}:Function.Injective (cycleNext (l:=l)):=by
 intro a b h
 unfold cycleNext at h
 split at h <;> split at h <;> simp [Fin.ext_iff] at h <;> apply Fin.ext <;> omega
structure Cycle {N M:Nat}(H:Host N M)(l:Nat) where
 atLeastThree:3≤l
 vertex:Fin l→V N M
 edge:Fin l→E M
 vertexInj:Function.Injective vertex
 edgeInj:Function.Injective edge
 step:∀j,ends H (edge j)=(vertex j,vertex (cycleNext j))∨
          ends H (edge j)=(vertex (cycleNext j),vertex j)
theorem private_adj_terminal {N M:Nat}(H:Host N M)(e:E M)(p:Fin 3)(i:Fin (M+1))(u:V N M)
 (h:ends H e=(.priv p i,u)∨ends H e=(u,.priv p i)):
 ∃t:Fin 3,u=.base (H.terminal t):=by
 cases e with
 |base e=>simp [ends] at h
 |leg q k b=>
   cases b
   · simp [ends] at h
     exact ⟨q,h.1.symm⟩
   · simp [ends] at h
     exact ⟨next q,h.2.symm⟩
theorem private_successor {N M l:Nat}{H:Host N M}(C:Cycle H l)(j:Fin l)(p:Fin 3)(i:Fin (M+1))
 (h:C.vertex j=.priv p i):
 ∃t:Fin 3,C.vertex (cycleNext j)=.base (H.terminal t):=by
 have he:=C.step j
 rw [h] at he
 exact private_adj_terminal H _ _ _ _ he
theorem positive_terminal {N M l:Nat}{H:Host N M}(C:Cycle H l)(j:Fin l)
 (h:positive (C.edge j)=true):
 ∃q:Fin l,∃p:Fin 3,∃i:Fin (M+1),∃t:Fin 3,
   C.edge j=.leg p i true∧C.vertex q=.priv p i∧
   C.vertex (cycleNext q)=.base (H.terminal t):=by
 cases he:C.edge j with
 |base e=>simp [positive,he] at h
 |leg p i b=>
   cases b
   · simp [positive,he] at h
   · have hs:=C.step j
     rw [he] at hs
     rcases hs with hst|hst
     · have hv:C.vertex j=.priv p i:=(congrArg Prod.fst hst).symm
       obtain ⟨t,ht⟩:=private_successor C j p i hv
       exact ⟨j,p,i,t,rfl,hv,ht⟩
     · have hv:C.vertex (cycleNext j)=.priv p i:=(congrArg Prod.fst hst).symm
       obtain ⟨t,ht⟩:=private_successor C (cycleNext j) p i hv
       exact ⟨cycleNext j,p,i,t,rfl,hv,ht⟩
theorem terminal_unique {N M l:Nat}{H:Host N M}(C:Cycle H l)
 (j k q r:Fin l)(p s:Fin 3)(i a:Fin (M+1))(t:Fin 3)
 (hj:C.edge j=.leg p i true)(hk:C.edge k=.leg s a true)
 (hq:C.vertex q=.priv p i)(hr:C.vertex r=.priv s a)
 (ht:C.vertex (cycleNext q)=.base (H.terminal t))
 (hu:C.vertex (cycleNext r)=.base (H.terminal t)):j=k:=by
 have hqr:=cycleNext_inj (C.vertexInj (ht.trans hu.symm))
 rw [hqr] at hq
 have he:=V.priv.inj (hq.symm.trans hr)
 apply C.edgeInj
 rw [hj,hk,he.1,he.2]
noncomputable def positiveSlot {N M l:Nat}{H:Host N M}(C:Cycle H l)(j:Fin l):Fin 3:=by
 classical
 exact if h:positive (C.edge j)=true then
   Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (positive_terminal C j h))))
   else 0
theorem positiveSlot_witness {N M l:Nat}{H:Host N M}(C:Cycle H l)(j:Fin l)
 (h:positive (C.edge j)=true):
 ∃q:Fin l,∃p:Fin 3,∃i:Fin (M+1),C.edge j=.leg p i true∧C.vertex q=.priv p i∧
   C.vertex (cycleNext q)=.base (H.terminal (positiveSlot C j)):=by
 classical
 let h0:=positive_terminal C j h
 let q:=Classical.choose h0
 let h1:=Classical.choose_spec h0
 let p:=Classical.choose h1
 let h2:=Classical.choose_spec h1
 let i:=Classical.choose h2
 let h3:=Classical.choose_spec h2
 let t:=Classical.choose h3
 have h4:=Classical.choose_spec h3
 refine ⟨q,p,i,h4.1,h4.2.1,?_⟩
 have hh:positiveSlot C j=t:=by simp [positiveSlot,h,h0,h1,h2,h3,t]
 rw [hh]
 exact h4.2.2
def positiveIndices {N M l:Nat}{H:Host N M}(C:Cycle H l):List (Fin l):=
 (List.finRange l).filter (fun j=>positive (C.edge j))
theorem positive_bound {N M l:Nat}{H:Host N M}(C:Cycle H l):
 (positiveIndices C).length≤3:=by
 have hn:(positiveIndices C).Nodup:=List.Pairwise.filter _ (List.nodup_finRange l)
 have hm:((positiveIndices C).map (positiveSlot C)).Nodup:=by
   rw [List.Nodup,List.pairwise_map]
   exact List.Pairwise.imp_of_mem (fun {j k} hj hk hne he=>by
     have h1:positive (C.edge j)=true:=(List.mem_filter.mp hj).2
     have h2:positive (C.edge k)=true:=(List.mem_filter.mp hk).2
     obtain ⟨q,p,i,he1,hq,ht⟩:=positiveSlot_witness C j h1
     obtain ⟨r,s,a,he2,hr,hu⟩:=positiveSlot_witness C k h2
     rw [←he] at hu
     exact hne (terminal_unique C j k q r p s i a _ he1 he2 hq hr ht hu)) hn
 have hh:((positiveIndices C).map (positiveSlot C))⊆List.finRange 3:=fun j _=>List.mem_finRange j
 simpa using hm.length_le_of_subset hh
def weightNat {M:Nat}(e:E M):Nat:=if positive e then 1 else 0
def cycleEdges {N M l:Nat}{H:Host N M}(C:Cycle H l):List (E M):=
 (List.finRange l).map C.edge
theorem sum_binary {M:Nat}(L:List (E M)):
 (L.map weightNat).sum=L.countP positive:=by
 induction L with
 |nil=>rfl
 |cons e L ih=>
   cases h:positive e <;> simp [weightNat,h,ih,Nat.add_comm]
theorem max_binary {M:Nat}(L:List (E M)):
 (L.map weightNat).foldr max 0=(if L.countP positive=0 then 0 else 1):=by
 induction L with
 |nil=>rfl
 |cons e L ih=>
   cases h:positive e <;> simp [weightNat,h,ih] <;> split <;> simp_all
def excess {N M l:Nat}{H:Host N M}(C:Cycle H l):Int:=
 2*((cycleEdges C).map weightNat |>.foldr max 0 : Nat)-((cycleEdges C).map weightNat).sum
theorem signed_excess {N M l:Nat}{H:Host N M}(C:Cycle H l):
 excess C= -1∨excess C=0∨excess C=1:=by
 have hb:=positive_bound C
 have he:(cycleEdges C).countP positive=(positiveIndices C).length:=by
   unfold cycleEdges positiveIndices
   rw [List.countP_map,List.countP_eq_length_filter]
   rfl
 unfold excess
 rw [sum_binary,max_binary,he]
 split <;> omega
#print axioms positive_bound
#print axioms signed_excess

theorem ends_nonloop {N M:Nat}(H:Host N M)(e:E M):(ends H e).1≠(ends H e).2:=by
 cases e with
 |base e=>simp [ends,H.distinct e]
 |leg p i b=>cases b <;> simp [ends]
theorem ends_simple {N M:Nat}(H:Host N M)(e f:E M)
 (h:ends H e=ends H f∨ends H e=((ends H f).2,(ends H f).1)):e=f:=by
 have hn:∀p,H.terminal p≠H.terminal (next p):=fun p he=>next_ne p (H.terminals_distinct he).symm
 cases e with
 |base e=>
   cases f with
   |base f=>
     simp [ends] at h
     exact congrArg E.base (H.simple _ _ h)
   |leg p i b=>cases b <;> simp [ends] at h
 |leg p i b=>
   cases f with
   |base f=>cases b <;> simp [ends] at h
   |leg q j c=>
     cases b <;> cases c <;> simp [ends] at h <;> grind
def allP (M:Nat):List (Fin 3×Fin (M+1)):=
 (List.finRange 3).flatMap (fun p=>(List.finRange (M+1)).map (fun i=>(p,i)))
def vertices (N M:Nat):List (V N M):=
 (List.finRange N).map V.base ++ (allP M).map (fun pi=>V.priv pi.1 pi.2)
def edges (M:Nat):List (E M):=
 (List.finRange M).map E.base ++ (allP M).map (fun pi=>E.leg pi.1 pi.2 false) ++ (allP M).map (fun pi=>E.leg pi.1 pi.2 true)
theorem allP_complete {M:Nat}(p:Fin 3)(i:Fin (M+1)):(p,i)∈allP M:=by
 simp [allP,List.mem_flatMap,List.mem_map]
theorem vertices_complete {N M:Nat}(u:V N M):u∈vertices N M:=by
 cases u <;> simp [vertices,List.mem_map,allP_complete]
theorem edges_complete {M:Nat}(e:E M):e∈edges M:=by
 cases e with
 |base e=>simp [edges]
 |leg p i b=>cases b <;> simp [edges,allP_complete]
theorem length_const_flat {α β:Type}(f:α→List β)(L:List α)(n:Nat)
 (h:∀a,(f a).length=n):(L.flatMap f).length=L.length*n:=by
 induction L with
 |nil=>simp
 |cons a l ih=>simp [List.flatMap_cons,h,ih,Nat.add_mul,Nat.add_comm]
theorem allP_count (M:Nat):(allP M).length=3*(M+1):=by
 unfold allP
 rw [length_const_flat _ _ (M+1) (by simp)]
 simp
theorem vertex_count (N M:Nat):(vertices N M).length=N+3*(M+1):=by simp [vertices,allP_count]
theorem edge_count (M:Nat):(edges M).length=M+6*(M+1):=by simp [edges,allP_count];omega
theorem allP_nodup (M:Nat):(allP M).Nodup:=by
 unfold allP
 have hh:∀L:List (Fin 3),L.Nodup→(L.flatMap (fun p=>(List.finRange (M+1)).map (fun i=>(p,i)))).Nodup:=by
   intro L hn
   induction L with
   |nil=>simp
   |cons p L ih=>
     rw [List.nodup_cons] at hn
     simp only [List.flatMap_cons,List.nodup_append]
     refine ⟨List.Pairwise.map _ (fun _ _ h he=>h (Prod.mk.inj he).2) (List.nodup_finRange _),ih hn.2,?_⟩
     intro x hx y hy he
     obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
     obtain ⟨q,hq,hy⟩:=List.mem_flatMap.mp hy
     obtain ⟨j,_,rfl⟩:=List.mem_map.mp hy
     exact hn.1 ((Prod.mk.inj he).1 ▸ hq)
 exact hh _ (List.nodup_finRange _)
theorem vertices_nodup (N M:Nat):(vertices N M).Nodup:=by
 unfold vertices
 rw [List.nodup_append]
 refine ⟨List.Pairwise.map _ (fun _ _ h he=>h (V.base.inj he)) (List.nodup_finRange _),
    List.Pairwise.map _ (fun _ _ h he=>h (Prod.ext (V.priv.inj he).1 (V.priv.inj he).2)) (allP_nodup _),?_⟩
 intro x hx y hy he
 obtain ⟨v,_,rfl⟩:=List.mem_map.mp hx
 obtain ⟨p,_,rfl⟩:=List.mem_map.mp hy
 cases he
theorem edges_nodup (M:Nat):(edges M).Nodup:=by
 unfold edges
 repeat rw [List.nodup_append]
 refine ⟨⟨List.Pairwise.map _ (fun _ _ h he=>h (E.base.inj he)) (List.nodup_finRange _),
    List.Pairwise.map _ (fun _ _ h he=>h (Prod.ext (E.leg.inj he).1 (E.leg.inj he).2.1)) (allP_nodup _),?_⟩,
    List.Pairwise.map _ (fun _ _ h he=>h (Prod.ext (E.leg.inj he).1 (E.leg.inj he).2.1)) (allP_nodup _),?_⟩
 all_goals
   intro x hx y hy he
   simp only [List.mem_append,List.mem_map] at hx hy
   grind
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem ordinary_iff {N M:Nat}(H:Host N M)(k:Nat):
 (∃C:List (Fin M),Cut H C∧C.length≤k)↔(∃R:Repair (K:=K) H,R.support.length≤k):=by
 constructor
 · intro h;exact ((equivalence (K:=K) H k).mp h).1
 · rintro ⟨R,hR⟩
   obtain ⟨C,hC,hb⟩:=project R
   exact ⟨C,hC,Nat.le_trans hb hR⟩
theorem increase_iff {N M:Nat}(H:Host N M)(k:Nat):
 (∃C:List (Fin M),Cut H C∧C.length≤k)↔(∃R:Repair (K:=K) H,R.support.length≤k∧IncreaseOnly R):=by
 constructor
 · intro h;exact ((equivalence (K:=K) H k).mp h).2
 · rintro ⟨R,hR,_⟩
   exact (ordinary_iff H k).mpr ⟨R,hR⟩
end Field
#print axioms ends_simple
#print axioms vertices_nodup
#print axioms edges_nodup
#print axioms ordinary_iff
#print axioms increase_iff

inductive Trail {N M:Nat}(H:Host N M):V N M→V N M→List (E M)→Prop where
 |nil (u):Trail H u u []
 |edge {u v}(e:E M)(h:ends H e=(u,v)∨ends H e=(v,u)):Trail H u v [e]
 |cat {u v z L R}:Trail H u v L→Trail H v z R→Trail H u z (L++R)
theorem trail_reverse {N M:Nat}{H:Host N M}{u v:V N M}{L:List (E M)}(h:Trail H u v L):
 Trail H v u L.reverse:=by
 induction h with
 |nil=>exact .nil _
 |edge e he=>exact .edge e he.symm
 |cat _ _ ih1 ih2=>simpa [List.reverse_append] using Trail.cat ih2 ih1
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def walkCost {M:Nat}(c:E M→K)(L:List (E M)):K:=(L.map c).foldr (·+·) 0
theorem walkCost_cat {M:Nat}(c:E M→K)(L R:List (E M)):walkCost c (L++R)=walkCost c L+walkCost c R:=by
 induction L with
 |nil=>change walkCost c R=0+walkCost c R;grind
 |cons e L ih=>
   change c e+walkCost c (L++R)=c e+walkCost c L+walkCost c R
   rw [ih]
   grind
theorem walkCost_reverse {M:Nat}(c:E M→K)(L:List (E M)):walkCost c L.reverse=walkCost c L:=by
 induction L with
 |nil=>rfl
 |cons e L ih=>
   rw [List.reverse_cons,walkCost_cat,ih]
   change walkCost c L+(c e+0)=c e+walkCost c L
   grind
structure PathRepair {N M:Nat}(H:Host N M) where
 c : E M→K
 support : List (E M)
 nonneg : ∀e,0≤c e
 unchanged : ∀e,e∉support→c e=w e
 consistent : ∀e L,Trail H (ends H e).1 (ends H e).2 L→c e≤walkCost c L
def PathIO {N M:Nat}{H:Host N M}(R:PathRepair (K:=K) H):Prop:=∀e,w e≤R.c e
theorem trail_triangle {N M:Nat}{H:Host N M}(R:Repair (K:=K) H){u v:V N M}{L:List (E M)}
 (h:Trail H u v L):R.dist u v≤walkCost (fun e=>R.dist (ends H e).1 (ends H e).2) L:=by
 induction h with
 |nil=>
   rw [R.diagonal]
   change (0:K)≤0
   grind
 |edge e he=>
   change R.dist _ _≤R.dist (ends H e).1 (ends H e).2+0
   rcases he with he|he <;> rw [he]
   · grind
   · rw [R.symmetric]
     grind
 |@cat a b z L T hL hR ih1 ih2=>
   rw [walkCost_cat]
   have ht:=R.triangle a b z
   grind
def asPathRepair {N M:Nat}{H:Host N M}(R:Repair (K:=K) H):PathRepair (K:=K) H where
 c:=fun e=>R.dist (ends H e).1 (ends H e).2
 support:=R.support
 nonneg:=fun _=>R.nonneg _ _
 unchanged:=R.unchanged
 consistent:=fun _ _ h=>trail_triangle R h
theorem path_reachable_zero {N M:Nat}{H:Host N M}(R:PathRepair (K:=K) H){u v:Fin N}
 (h:BaseReach H (R.support.filterMap basePart) u v):
 ∃L,Trail H (.base u) (.base v) L∧walkCost R.c L=0:=by
 induction h with
 |refl=>exact ⟨[],.nil _,rfl⟩
 |edge e he=>
   have hh:E.base e∉R.support:=by
     intro hm
     exact he (List.mem_filterMap.mpr ⟨_,hm,rfl⟩)
   refine ⟨[.base e],.edge _ (Or.inl rfl),?_⟩
   change R.c (.base e)+0=0
   have hz:R.c (.base e)=0:=R.unchanged _ hh
   rw [hz]
   grind
 |symm _ ih=>
   obtain ⟨L,hL,hz⟩:=ih
   exact ⟨L.reverse,trail_reverse hL,by rw [walkCost_reverse,hz]⟩
 |trans _ _ ih1 ih2=>
   obtain ⟨L,hL,hz⟩:=ih1
   obtain ⟨T,hT,ht⟩:=ih2
   exact ⟨L++T,.cat hL hT,by rw [walkCost_cat,hz,ht];grind⟩
theorem path_project_small {N M:Nat}{H:Host N M}(R:PathRepair (K:=K) H)(h:R.support.length<M+1):
 Cut H (R.support.filterMap basePart):=by
 intro p hp
 obtain ⟨i,hf,ht⟩:=untouched_copy H R.support h p
 obtain ⟨L,hL,hz⟩:=path_reachable_zero R hp
 have h0:R.c (.leg p i false)=0:=R.unchanged _ hf
 have h1:R.c (.leg p i true)=1:=R.unchanged _ ht
 have hP:Trail H (.priv p i) (.base (H.terminal p)) [.leg p i false]:=.edge _ (Or.inr rfl)
 have htrail:Trail H (ends H (.leg p i true)).1 (ends H (.leg p i true)).2 ([.leg p i false]++L):=.cat hP hL
 have he:=R.consistent (.leg p i true) _ htrail
 rw [h1,walkCost_cat,hz] at he
 change (1:K)≤(R.c (.leg p i false)+0)+0 at he
 rw [h0] at he
 grind
theorem path_project {N M:Nat}{H:Host N M}(R:PathRepair (K:=K) H):
 ∃C:List (Fin M),Cut H C∧C.length≤R.support.length:=by
 by_cases h:R.support.length<M+1
 · exact ⟨_,path_project_small R h,List.length_filterMap_le _ _⟩
 · refine ⟨List.finRange M,all_edges_cut H,?_⟩
   simp;omega
theorem trail_ordinary_iff {N M:Nat}(H:Host N M)(k:Nat):
 (∃C:List (Fin M),Cut H C∧C.length≤k)↔(∃R:PathRepair (K:=K) H,R.support.length≤k):=by
 constructor
 · rintro ⟨C,hC,hk⟩
   exact ⟨asPathRepair (cutRepair (K:=K) H C hC),by change (cutRepair (K:=K) H C hC).support.length≤k;rw [cutRepair_size];exact hk⟩
 · rintro ⟨R,hR⟩
   obtain ⟨C,hC,hb⟩:=path_project R
   exact ⟨C,hC,Nat.le_trans hb hR⟩
theorem trail_increase_iff {N M:Nat}(H:Host N M)(k:Nat):
 (∃C:List (Fin M),Cut H C∧C.length≤k)↔(∃R:PathRepair (K:=K) H,R.support.length≤k∧PathIO R):=by
 constructor
 · rintro ⟨C,hC,hk⟩
   exact ⟨asPathRepair (cutRepair (K:=K) H C hC),by change (cutRepair (K:=K) H C hC).support.length≤k;rw [cutRepair_size];exact hk,cutRepair_IO H C hC⟩
 · rintro ⟨R,hR,_⟩
   exact (trail_ordinary_iff H k).mpr ⟨R,hR⟩
end Field
#print axioms path_project
#print axioms trail_ordinary_iff
#print axioms trail_increase_iff
end GilbertZero
