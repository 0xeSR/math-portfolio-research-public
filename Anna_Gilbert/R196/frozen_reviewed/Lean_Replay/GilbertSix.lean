import GilbertRail
namespace GilbertSix
open Lean.Grind
structure Host (N M:Nat) where
 left : Fin M→Fin N
 right : Fin M→Fin N
 increasing : ∀e,(left e).val<(right e).val
 simple : ∀e f,left e=left f→right e=right f→e=f
 port : Fin M→Bool→Fin 3
 port_distinct : ∀e r f s,
   (if r then right e else left e)=(if s then right f else left f) →
   port e r=port f s→e=f∧r=s
def Host.atVertex {N M:Nat}(H:Host N M)(e:Fin M)(r:Bool):Fin N:=if r then H.right e else H.left e
def A (p:Fin 3):Fin 7:=if p.val=0 then 1 else if p.val=1 then 3 else 6
def B (p:Fin 3):Fin 7:=if p.val=0 then 3 else if p.val=1 then 6 else 1
inductive V (N M:Nat) where
 | loc (v:Fin N)(i:Fin 7)
 | mid (e:Fin M)(i:Fin 2)
 deriving DecidableEq,Repr
inductive E (N M:Nat) where
 | chain (v:Fin N)(i:Fin 6)
 | heavy (v:Fin N)
 | port (e:Fin M)(r:Bool)
 | strip1 (e:Fin M)
 | strip2 (e:Fin M)
 | strip3 (e:Fin M)
 | stripHeavy (e:Fin M)
 deriving DecidableEq,Repr
def ci (i:Fin 6):Fin 7:=⟨i,by omega⟩
def cj (i:Fin 6):Fin 7:=⟨i.val+1,by omega⟩
def portA {N M:Nat}(H:Host N M)(e:Fin M)(r:Bool):V N M:=.loc (H.atVertex e r) (A (H.port e r))
def portB {N M:Nat}(H:Host N M)(e:Fin M)(r:Bool):V N M:=.loc (H.atVertex e r) (B (H.port e r))
def ends {N M:Nat}(H:Host N M):E N M→V N M×V N M
 | .chain v i=>(.loc v (ci i),.loc v (cj i))
 | .heavy v=>(.loc v 0,.loc v 6)
 | .port e r=>(portA H e r,portB H e r)
 | .strip1 e=>(portB H e false,.mid e 0)
 | .strip2 e=>(.mid e 0,.mid e 1)
 | .strip3 e=>(.mid e 1,portA H e true)
 | .stripHeavy e=>(portA H e false,portB H e true)
def family {N M:Nat}:E N M→Sum (Fin N) (Fin M)
 | .chain v _=>.inl v
 | .heavy v=>.inl v
 | .port e _=>.inr e
 | .strip1 e=>.inr e
 | .strip2 e=>.inr e
 | .strip3 e=>.inr e
 | .stripHeavy e=>.inr e
def light {N M:Nat}:E N M→Bool
 | .heavy _=>false
 | .stripHeavy _=>false
 | _=>true
theorem port_nonloop (p:Fin 3):A p≠B p:=by decide +revert
theorem port_nonchain (p:Fin 3)(i:Fin 6):
   ¬((A p=ci i∧B p=cj i)∨(A p=cj i∧B p=ci i)):=by decide +revert
theorem port_pair_unique (p q:Fin 3):
   ((A p=A q∧B p=B q)∨(A p=B q∧B p=A q))→p=q:=by decide +revert
theorem port_no_heavy (p:Fin 3):¬((A p=0∧B p=6)∨(A p=6∧B p=0)):=by decide +revert
theorem host_distinct {N M:Nat}(H:Host N M)(e:Fin M):H.atVertex e false≠H.atVertex e true:=by
  unfold Host.atVertex
  simp
  intro he
  have hh:=H.increasing e
  rw [he] at hh;omega
theorem ends_ne {N M:Nat}(H:Host N M)(e:E N M):(ends H e).1≠(ends H e).2:=by
  cases e <;> simp [ends,ci,cj,portA,portB,Fin.ext_iff] <;> try omega
  · intro he;exact port_nonloop _ (Fin.ext he)
  · intro he _
    exact host_distinct H _ (Fin.ext he)
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def wt {N M:Nat}(e:E N M):K:=if light e then 1 else 6
inductive Trail {N M:Nat}(H:Host N M):V N M→V N M→List (E N M)→Prop where
 | nil (v):Trail H v v []
 | edge {u v}(e:E N M)(h:(ends H e)=(u,v)∨(ends H e)=(v,u)):Trail H u v [e]
 | cat {u v w L R}(p:Trail H u v L)(q:Trail H v w R):Trail H u w (L++R)
def walkCost {N M:Nat}(c:E N M→K)(L:List (E N M)):K:=(L.map c).foldr (·+·) 0
structure Repair {N M:Nat}(H:Host N M)(k:Nat) where
 c : E N M→K
 support : List (E N M)
 budget : support.length≤M+k
 positive : ∀e,0<c e
 unchanged : ∀e,e∉support→c e=wt e
 consistent : ∀e L,Trail H (ends H e).1 (ends H e).2 L→c e≤walkCost c L
def IncreaseOnly {N M:Nat}{H:Host N M}{k:Nat}(R:Repair (K:=K) H k):Prop:=∀e,wt e≤R.c e
namespace Repair
variable {N M:Nat}{H:Host N M}{k:Nat}(R:Repair (K:=K) H k)
def localPaid (v:Fin N):Prop:=∃e∈R.support,family e=.inl v
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem local_chain_unchanged (v:Fin N)(i:Fin 6)(h:¬R.localPaid v):R.c (.chain v i)=1:=
  R.unchanged _ (fun he=>h ⟨_,he,rfl⟩)
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem local_heavy_unchanged (v:Fin N)(h:¬R.localPaid v):R.c (.heavy v)=6:=
  R.unchanged _ (fun he=>h ⟨_,he,rfl⟩)
theorem chain_trail (v:Fin N)(i:Fin 6):Trail H (V.loc v (ci i)) (V.loc v (cj i)) [.chain v i]:=
  .edge _ (Or.inl rfl)
theorem port_trail (e:Fin M)(r:Bool):Trail H (portA H e r) (portB H e r) [.port e r]:=
  .edge _ (Or.inl rfl)
theorem port_rev (e:Fin M)(r:Bool):Trail H (portB H e r) (portA H e r) [.port e r]:=
  .edge _ (Or.inr rfl)
theorem unpaid_port_forces_local (e:Fin M)(r:Bool)(hp:E.port e r∉R.support):R.localPaid (H.atVertex e r):=by
  by_cases hl:R.localPaid (H.atVertex e r)
  · exact hl
  · exfalso
    let v:=H.atVertex e r
    have hloc:R.c (.heavy v)=6:=R.local_heavy_unchanged v hl
    have hchain:∀i:Fin 6,R.c (.chain v i)=1:=fun i=>R.local_chain_unchanged v i hl
    have hport:R.c (.port e r)=1:=R.unchanged _ hp
    have hc:H.port e r=0∨H.port e r=1∨H.port e r=2:=by
      have h:= (H.port e r).isLt
      omega
    rcases hc with h0|h1|h2
    · have hP:Trail H (V.loc v 1) (V.loc v 3) [.port e r]:=by
        have hh:=port_trail (H:=H) e r
        change Trail H (V.loc v (A (H.port e r))) (V.loc v (B (H.port e r))) _ at hh
        rw [h0] at hh;exact hh
      have H0:Trail H (V.loc v 0) (V.loc v 1) [.chain v 0]:=chain_trail (H:=H) v 0
      have H3:Trail H (V.loc v 3) (V.loc v 4) [.chain v 3]:=chain_trail (H:=H) v 3
      have H4:Trail H (V.loc v 4) (V.loc v 5) [.chain v 4]:=chain_trail (H:=H) v 4
      have H5:Trail H (V.loc v 5) (V.loc v 6) [.chain v 5]:=chain_trail (H:=H) v 5
      have hwalk:Trail H (V.loc v 0) (V.loc v 6) [.chain v 0,.port e r,.chain v 3,.chain v 4,.chain v 5]:=
        .cat H0 (.cat hP (.cat H3 (.cat H4 H5)))
      have hineq:=R.consistent (.heavy v) _ hwalk
      simp [walkCost,hchain,hport,hloc] at hineq
      grind
    · have hP:Trail H (V.loc v 3) (V.loc v 6) [.port e r]:=by
        have hh:=port_trail (H:=H) e r
        change Trail H (V.loc v (A (H.port e r))) (V.loc v (B (H.port e r))) _ at hh
        rw [h1] at hh;exact hh
      have H0:Trail H (V.loc v 0) (V.loc v 1) [.chain v 0]:=chain_trail (H:=H) v 0
      have H1:Trail H (V.loc v 1) (V.loc v 2) [.chain v 1]:=chain_trail (H:=H) v 1
      have H2:Trail H (V.loc v 2) (V.loc v 3) [.chain v 2]:=chain_trail (H:=H) v 2
      have hwalk:Trail H (V.loc v 0) (V.loc v 6) [.chain v 0,.chain v 1,.chain v 2,.port e r]:=
        .cat H0 (.cat H1 (.cat H2 hP))
      have hineq:=R.consistent (.heavy v) _ hwalk
      simp [walkCost,hchain,hport,hloc] at hineq
      grind
    · have hP:Trail H (V.loc v 1) (V.loc v 6) [.port e r]:=by
        have hh:=port_rev (H:=H) e r
        change Trail H (V.loc v (B (H.port e r))) (V.loc v (A (H.port e r))) _ at hh
        rw [h2] at hh;exact hh
      have H0:Trail H (V.loc v 0) (V.loc v 1) [.chain v 0]:=chain_trail (H:=H) v 0
      have hwalk:Trail H (V.loc v 0) (V.loc v 6) [.chain v 0,.port e r]:=.cat H0 hP
      have hineq:=R.consistent (.heavy v) _ hwalk
      simp [walkCost,hchain,hport,hloc] at hineq
      grind
theorem family_hit (e:Fin M):∃f∈R.support,family f=.inr e:=by
  by_cases h:∃f∈R.support,family f=.inr e
  · exact h
  · exfalso
    have hp0:R.c (.port e false)=1:=R.unchanged _ (fun he=>h ⟨_,he,rfl⟩)
    have hp1:R.c (.port e true)=1:=R.unchanged _ (fun he=>h ⟨_,he,rfl⟩)
    have hs1:R.c (.strip1 e)=1:=R.unchanged _ (fun he=>h ⟨_,he,rfl⟩)
    have hs2:R.c (.strip2 e)=1:=R.unchanged _ (fun he=>h ⟨_,he,rfl⟩)
    have hs3:R.c (.strip3 e)=1:=R.unchanged _ (fun he=>h ⟨_,he,rfl⟩)
    have hh:R.c (.stripHeavy e)=6:=R.unchanged _ (fun he=>h ⟨_,he,rfl⟩)
    have h1:Trail H (portB H e false) (V.mid e 0) [.strip1 e]:=.edge _ (Or.inl rfl)
    have h2:Trail H (V.mid e 0) (V.mid e 1) [.strip2 e]:=.edge _ (Or.inl rfl)
    have h3:Trail H (V.mid e 1) (portA H e true) [.strip3 e]:=.edge _ (Or.inl rfl)
    have hw:Trail H (portA H e false) (portB H e true) [.port e false,.strip1 e,.strip2 e,.strip3 e,.port e true]:=
      .cat (port_trail e false) (.cat h1 (.cat h2 (.cat h3 (port_trail e true))))
    have hc:=R.consistent (.stripHeavy e) _ hw
    simp [walkCost,hp0,hp1,hs1,hs2,hs3,hh] at hc
    grind
noncomputable def uncovered (e:Fin M):Prop:=¬R.localPaid (H.atVertex e false)∧¬R.localPaid (H.atVertex e true)
noncomputable def basePick (e:Fin M):E N M:=by classical exact if R.uncovered e then .port e false else Classical.choose (R.family_hit e)
noncomputable def localPick (v:Fin N):E N M:=by classical exact if h:R.localPaid v then Classical.choose h else .heavy v
theorem both_ports_paid (e:Fin M)(h:R.uncovered e):E.port e false∈R.support∧E.port e true∈R.support:=by
  constructor
  · by_cases hp:E.port e false∈R.support
    · exact hp
    · exact False.elim (h.1 (R.unpaid_port_forces_local e false hp))
  · by_cases hp:E.port e true∈R.support
    · exact hp
    · exact False.elim (h.2 (R.unpaid_port_forces_local e true hp))
theorem basePick_family (e:Fin M):family (R.basePick e)=.inr e:=by
  classical
  unfold basePick
  split
  · rfl
  · exact (Classical.choose_spec (R.family_hit e)).2
theorem basePick_mem (e:Fin M):R.basePick e∈R.support:=by
  classical
  unfold basePick
  split
  · rename_i h;exact (R.both_ports_paid e h).1
  · exact (Classical.choose_spec (R.family_hit e)).1
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem localPick_family (v:Fin N)(h:R.localPaid v):family (R.localPick v)=.inl v:=by
  classical
  unfold localPick
  rw [dif_pos h]
  exact (Classical.choose_spec h).2
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem localPick_mem (v:Fin N)(h:R.localPaid v):R.localPick v∈R.support:=by
  classical
  unfold localPick
  rw [dif_pos h]
  exact (Classical.choose_spec h).1
def allFin (n:Nat):List (Fin n):=List.ofFn id
theorem allFin_mem {n:Nat}(i:Fin n):i∈allFin n:=List.mem_ofFn.mpr ⟨i,rfl⟩
theorem allFin_nodup (n:Nat):(allFin n).Nodup:=GilbertRail.nodup_ofFn id (fun _ _ h=>h)
noncomputable def paidVertices : List (Fin N):=by classical exact (allFin N).filter (fun v=>decide (R.localPaid v))
noncomputable def uncoveredEdges : List (Fin M):=by classical exact (allFin M).filter (fun e=>decide (R.uncovered e))
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem paidVertices_iff (v:Fin N):v∈R.paidVertices↔R.localPaid v:=by
  classical
  unfold paidVertices
  rw [List.mem_filter]
  simp [allFin_mem]
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem uncoveredEdges_iff (e:Fin M):e∈R.uncoveredEdges↔R.uncovered e:=by
  classical
  unfold uncoveredEdges
  rw [List.mem_filter]
  simp [allFin_mem]
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem paidVertices_nodup:R.paidVertices.Nodup:=List.Nodup.sublist List.filter_sublist (allFin_nodup N)
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem uncoveredEdges_nodup:R.uncoveredEdges.Nodup:=List.Nodup.sublist List.filter_sublist (allFin_nodup M)
theorem map_nodup_on {A B:Type}(L:List A)(f:A→B)(h:L.Nodup)
    (hi:∀a∈L,∀b∈L,f a=f b→a=b):(L.map f).Nodup:=by
  induction L with
  | nil=>simp
  | cons a L ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2 (fun b hb c hc=>hi b (by simp [hb]) c (by simp [hc]))⟩
    intro he
    obtain ⟨b,hb,hEq⟩:=List.mem_map.mp he
    have heq:=hi a (by simp) b (by simp [hb]) hEq.symm
    exact h.1 (heq ▸ hb)
noncomputable def baseList : List (E N M):=List.ofFn R.basePick
noncomputable def extraList : List (E N M):=R.uncoveredEdges.map (fun e=>E.port e true)
noncomputable def localList : List (E N M):=R.paidVertices.map R.localPick
theorem baseList_nodup:R.baseList.Nodup:=by
  unfold baseList
  apply GilbertRail.nodup_ofFn
  intro e f h
  have he:=R.basePick_family e
  have hf:=R.basePick_family f
  rw [h,hf] at he
  exact (Sum.inr.inj he).symm
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extraList_nodup:R.extraList.Nodup:=by
  unfold extraList
  apply map_nodup_on _ _ R.uncoveredEdges_nodup
  intro e _ f _ h
  exact (E.port.inj h).1
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem localList_nodup:R.localList.Nodup:=by
  unfold localList
  apply map_nodup_on _ _ R.paidVertices_nodup
  intro v hv w hw h
  have hv':=R.localPick_family v ((R.paidVertices_iff v).mp hv)
  have hw':=R.localPick_family w ((R.paidVertices_iff w).mp hw)
  rw [h,hw'] at hv'
  exact (Sum.inl.inj hv').symm
theorem base_extra_disjoint (a b:E N M)(ha:a∈R.baseList)(hb:b∈R.extraList):a≠b:=by
  classical
  obtain ⟨e,rfl⟩:=List.mem_ofFn.mp ha
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hb
  intro he
  have hbase:=R.basePick_family e
  rw [he] at hbase
  have hef:f=e:=Sum.inr.inj hbase
  subst f
  have hu: R.uncovered e:=(R.uncoveredEdges_iff e).mp hf
  unfold basePick at he
  rw [if_pos hu] at he
  have hh: false=true:=(E.port.inj he).2
  contradiction
theorem base_local_disjoint (a b:E N M)(ha:a∈R.baseList)(hb:b∈R.localList):a≠b:=by
  obtain ⟨e,rfl⟩:=List.mem_ofFn.mp ha
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hb
  intro he
  have hbase:=R.basePick_family e
  have hlocal:=R.localPick_family v ((R.paidVertices_iff v).mp hv)
  rw [he,hlocal] at hbase
  contradiction
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extra_local_disjoint (a b:E N M)(ha:a∈R.extraList)(hb:b∈R.localList):a≠b:=by
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hb
  intro heq
  have hbase:family (E.port e true:E N M)=Sum.inr e:=rfl
  have hlocal:=R.localPick_family v ((R.paidVertices_iff v).mp hv)
  rw [heq,hlocal] at hbase
  contradiction
theorem lower_count : R.uncoveredEdges.length+R.paidVertices.length≤k:=by
  have hN:(R.baseList++R.extraList++R.localList).Nodup:=by
    rw [List.nodup_append,List.nodup_append]
    refine ⟨⟨R.baseList_nodup,R.extraList_nodup,fun a ha b hb=>R.base_extra_disjoint a b ha hb⟩,R.localList_nodup,?_⟩
    intro a ha b hb
    rcases List.mem_append.mp ha with h|h
    · exact R.base_local_disjoint a b h hb
    · exact R.extra_local_disjoint a b h hb
  have hsub:∀a∈R.baseList++R.extraList++R.localList,a∈R.support:=by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨e,rfl⟩:=List.mem_ofFn.mp h
        exact R.basePick_mem e
      · obtain ⟨e,he,rfl⟩:=List.mem_map.mp h
        exact (R.both_ports_paid e ((R.uncoveredEdges_iff e).mp he)).2
    · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h
      exact R.localPick_mem v ((R.paidVertices_iff v).mp hv)
  have hlen:=hN.length_le_of_subset hsub
  simp [baseList,extraList,localList] at hlen
  have hb:=R.budget
  omega
noncomputable def cover : List (Fin N):=R.paidVertices++R.uncoveredEdges.map (fun e=>H.atVertex e false)
theorem cover_length:R.cover.length≤k:=by
  unfold cover
  simp
  have h:=R.lower_count
  omega
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cover_hits (e:Fin M):H.atVertex e false∈R.cover∨H.atVertex e true∈R.cover:=by
  classical
  by_cases h1:R.localPaid (H.atVertex e false)
  · exact Or.inl (List.mem_append_left _ ((R.paidVertices_iff _).mpr h1))
  · by_cases h2:R.localPaid (H.atVertex e true)
    · exact Or.inr (List.mem_append_left _ ((R.paidVertices_iff _).mpr h2))
    · have hu:R.uncovered e:=⟨h1,h2⟩
      exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨e,(R.uncoveredEdges_iff e).mpr hu,rfl⟩))
include R in
theorem necessity:∃C:List (Fin N),C.length≤k∧∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C:=
  ⟨R.cover,R.cover_length,R.cover_hits⟩
end Repair
end Field
section Metric
variable {N M:Nat}(H:Host N M)(allowed:E N M→Prop)
inductive LP:V N M→V N M→Nat→Prop where
 | nil (v):LP v v 0
 | step {u v}(e:E N M)(h:(ends H e)=(u,v)∨(ends H e)=(v,u))(a:allowed e):LP u v 1
 | cat {u v w i j}(p:LP u v i)(q:LP v w j):LP u w (i+j)
theorem lp_reverse {u v:V N M}{i:Nat}(p:LP H allowed u v i):LP H allowed v u i:=by
 induction p with
 | nil v=>exact .nil v
 | step e h a=>exact .step e h.symm a
 | @cat u v w i j p q hp hq=> rw [Nat.add_comm];exact .cat hq hp
theorem lp_zero {u v:V N M}{i:Nat}(p:LP H allowed u v i)(hi:i=0):u=v:=by
 induction p with
 | nil v=>rfl
 | step e h a=>omega
 | @cat u v w i j p q hp hq=>exact (hp (by omega)).trans (hq (by omega))
noncomputable def D (u v:V N M):Nat:=by
 classical
 exact if LP H allowed u v 0 then 0 else if LP H allowed u v 1 then 1 else if LP H allowed u v 2 then 2 else if LP H allowed u v 3 then 3 else if LP H allowed u v 4 then 4 else if LP H allowed u v 5 then 5 else 6
theorem D_le (u v:V N M):D H allowed u v≤6:=by
  classical
  by_cases h0:LP H allowed u v 0
  · simp [D,h0] 
  · 
    by_cases h1:LP H allowed u v 1
    · simp [D,h0,h1] 
    · 
      by_cases h2:LP H allowed u v 2
      · simp [D,h0,h1,h2] 
      · 
        by_cases h3:LP H allowed u v 3
        · simp [D,h0,h1,h2,h3] 
        · 
          by_cases h4:LP H allowed u v 4
          · simp [D,h0,h1,h2,h3,h4] 
          · 
            by_cases h5:LP H allowed u v 5
            · simp [D,h0,h1,h2,h3,h4,h5] 
            · simp [D,h0,h1,h2,h3,h4,h5] 
theorem D_path (u v:V N M)(h:D H allowed u v<6):LP H allowed u v (D H allowed u v):=by
  classical
  by_cases h0:LP H allowed u v 0
  · simp [D,h0] at h ⊢
  · 
    by_cases h1:LP H allowed u v 1
    · simp [D,h0,h1] at h ⊢
    · 
      by_cases h2:LP H allowed u v 2
      · simp [D,h0,h1,h2] at h ⊢
      · 
        by_cases h3:LP H allowed u v 3
        · simp [D,h0,h1,h2,h3] at h ⊢
        · 
          by_cases h4:LP H allowed u v 4
          · simp [D,h0,h1,h2,h3,h4] at h ⊢
          · 
            by_cases h5:LP H allowed u v 5
            · simp [D,h0,h1,h2,h3,h4,h5] at h ⊢
            · simp [D,h0,h1,h2,h3,h4,h5] at h
theorem D_le_path {u v:V N M}{i:Nat}(p:LP H allowed u v i):D H allowed u v≤i:=by
  classical
  have hle:=D_le H allowed u v
  by_cases hh:i≥6
  · omega
  · have hi:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
    rcases hi with h|h|h|h|h|h <;> subst i <;> unfold D <;> repeat' (split <;> try omega <;> try contradiction)
theorem D_symm (u v:V N M):D H allowed u v=D H allowed v u:=by
 have h1:=D_le H allowed u v
 have h2:=D_le H allowed v u
 apply Nat.le_antisymm
 · by_cases h:D H allowed v u<6
   · exact D_le_path H allowed (lp_reverse H allowed (D_path H allowed v u h))
   · omega
 · by_cases h:D H allowed u v<6
   · exact D_le_path H allowed (lp_reverse H allowed (D_path H allowed u v h))
   · omega
theorem D_zero (u v:V N M):D H allowed u v=0↔u=v:=by
 constructor
 · intro h
   exact lp_zero H allowed (D_path H allowed u v (by omega)) h
 · rintro rfl
   have hh:=D_le_path H allowed (LP.nil u)
   omega
theorem D_tri (u v w:V N M):D H allowed u w≤D H allowed u v+D H allowed v w:=by
 by_cases h:D H allowed u v+D H allowed v w<6
 · exact D_le_path H allowed (LP.cat (D_path H allowed u v (by omega)) (D_path H allowed v w (by omega)))
 · have :=D_le H allowed u w
   omega
theorem lp_potential {u v:V N M}{i:Nat}(p:LP H allowed u v i)(f:V N M→Nat)
 (h:∀e,allowed e→f (ends H e).1≤f (ends H e).2+1∧f (ends H e).2≤f (ends H e).1+1):
 f u≤f v+i∧f v≤f u+i:=by
 induction p with
 | nil v=>simp
 | step e he ha=>
   have hh:=h e ha
   rcases he with he|he <;> rw [he] at hh <;> simp at hh <;> omega
 | cat p q hp hq=>omega
theorem D_potential (u v:V N M)(f:V N M→Nat)
 (h:∀e,allowed e→f (ends H e).1≤f (ends H e).2+1∧f (ends H e).2≤f (ends H e).1+1)
 (hgap:f u=0∧f v=6):D H allowed u v=6:=by
 have hle:=D_le H allowed u v
 by_cases hh:D H allowed u v=6
 · exact hh
 · have hp:=D_path H allowed u v (by omega)
   have hs:=lp_potential H allowed hp f h
   omega
end Metric
section Upper
variable {N M:Nat}(H:Host N M)(C:List (Fin N))
noncomputable def unpaid (e:Fin M):Bool:=if H.atVertex e false∈C then false else true
noncomputable def paidPort (e:Fin M)(r:Bool):Bool:=r != unpaid H C e
noncomputable def repairSupport : List (E N M):=List.ofFn (fun e=>E.port e (!(unpaid H C e)))++C.map (fun v=>E.chain v 0)
theorem support_length:(repairSupport H C).length=M+C.length:=by simp[repairSupport]
theorem unpaid_at_cover (hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)(e:Fin M)(r:Bool)(hp:paidPort H C e r=false):H.atVertex e r∈C:=by
  classical
  cases r <;> unfold paidPort unpaid at hp <;> split at hp <;> simp_all
  exact (hc e).resolve_left ‹_›
theorem paid_one (e:Fin M):paidPort H C e false=true∨paidPort H C e true=true:=by
  unfold paidPort
  cases unpaid H C e <;> decide
noncomputable def survives : E N M→Prop
 | .chain v i=>¬(v∈C∧i=0)
 | .port e r=>paidPort H C e r=false
 | .heavy _=>False
 | .stripHeavy _=>False
 | _=>True
theorem survives_iff (e:E N M):survives H C e↔light e=true∧e∉repairSupport H C:=by
  classical
  cases e <;> simp [survives,light,repairSupport,List.mem_ofFn,paidPort]
  · grind
  · exact eq_comm
def localSide (r:Bool)(p:Fin 3)(paid:Bool)(i:Fin 7):Nat:=
  if r then (if i=B p then 6 else if i=A p∧paid then 4 else 5)
  else (if i=A p then 0 else if i=B p∧paid then 2 else 1)
abbrev close1 (a b:Nat):Prop:=a≤b+1∧b≤a+1
abbrev close3 (a b:Nat):Prop:=a≤b+3∧b≤a+3
theorem localSide_bound (r p paid i):localSide r p paid i≤6:=by decide +revert
theorem localSide_chain (r p paid i):close1 (localSide r p paid (ci i)) (localSide r p paid (cj i)):=by decide +revert
theorem localSide_port (r p paid q):p≠q∨paid=false→close1 (localSide r p paid (A q)) (localSide r p paid (B q)):=by decide +revert
theorem localSide_left (p paid):localSide false p paid (A p)=0:=by decide +revert
theorem localSide_right (p paid):localSide true p paid (B p)=6:=by decide +revert
theorem localSide_strip (p q a b):a=true∨b=true→close3 (localSide false p a (B p)) (localSide true q b (A q)):=by decide +revert
def interp (a b k:Nat):Nat:=if a≤b then min b (a+k) else max b (a-k)
theorem interp_bound (a b k:Nat)(ha:a≤6)(hb:b≤6):interp a b k≤6:=by
 unfold interp
 split <;> omega
theorem interp_first (a b:Nat):close1 a (interp a b 1):=by
 unfold interp close1
 split <;> omega
theorem interp_middle (a b:Nat):close1 (interp a b 1) (interp a b 2):=by
 unfold interp close1
 split <;> omega
theorem interp_last (a b:Nat)(h:close3 a b):close1 (interp a b 2) b:=by
 unfold interp close1 close3 at *
 split <;> omega
noncomputable def localP (z:Fin N)(v:Fin N)(i:Fin 7):Nat:=
 if v=z then if z∈C then if i=0 then 0 else 6 else i.val else 3
noncomputable def stripP (e:Fin M)(v:Fin N)(i:Fin 7):Nat:=
 if v=H.atVertex e false then localSide false (H.port e false) (paidPort H C e false) i
 else if v=H.atVertex e true then localSide true (H.port e true) (paidPort H C e true) i
 else 3
def liftP (P:Fin N→Fin 7→Nat):V N M→Nat
 | .loc v i=>P v i
 | .mid e j=>interp (P (H.atVertex e false) (B (H.port e false))) (P (H.atVertex e true) (A (H.port e true))) (j.val+1)
theorem liftP_strip1 (P:Fin N→Fin 7→Nat)(e:Fin M):close1 (liftP H P (ends H (.strip1 e)).1) (liftP H P (ends H (.strip1 e)).2):=by
 exact interp_first _ _
theorem liftP_strip2 (P:Fin N→Fin 7→Nat)(e:Fin M):close1 (liftP H P (ends H (.strip2 e)).1) (liftP H P (ends H (.strip2 e)).2):=by
 exact interp_middle _ _
theorem liftP_strip3 (P:Fin N→Fin 7→Nat)(e:Fin M)(h:close3 (P (H.atVertex e false) (B (H.port e false))) (P (H.atVertex e true) (A (H.port e true)))):close1 (liftP H P (ends H (.strip3 e)).1) (liftP H P (ends H (.strip3 e)).2):=by
 exact interp_last _ _ h
theorem localP_bound (z v:Fin N)(i:Fin 7):localP C z v i≤6:=by
 unfold localP
 have hi:=i.isLt
 split
 · split
   · split <;> omega
   · omega
 · omega
theorem localP_chain (z v:Fin N)(i:Fin 6)(h:survives H C (.chain v i)):close1 (localP C z v (ci i)) (localP C z v (cj i)):=by
 simp [survives] at h
 unfold localP
 by_cases hz:v=z
 · subst v
   rw [if_pos rfl,if_pos rfl]
   by_cases hc:z∈C
   · have hi:i≠0:=fun hi=>h hc hi
     have hci:ci i≠0:=by intro he;apply hi;apply Fin.ext;have he' := congrArg (fun j:Fin 7=>j.val) he;exact he'
     have hcj:cj i≠0:=by intro he;have hh:=congrArg Fin.val he;simp [cj] at hh
     simp [hc,hci,hcj,close1]
   · simp [hc,ci,cj,close1];omega
 · simp [hz,close1]
theorem localP_port (z:Fin N)(hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)(e:Fin M)(r:Bool)(h:survives H C (.port e r)):close1 (localP C z (H.atVertex e r) (A (H.port e r))) (localP C z (H.atVertex e r) (B (H.port e r))) :=by
  have hp:paidPort H C e r=false:=h
  have hcov:=unpaid_at_cover H C hc e r hp
  unfold localP
  by_cases hz:H.atVertex e r=z
  · rw [hz] at hcov
    have hA:∀p:Fin 3,A p≠0:=by decide
    have hB:∀p:Fin 3,B p≠0:=by decide
    simp [hz,hcov,hA,hB,close1]
  · simp [hz,close1]
theorem localP_strip (z:Fin N)(e:Fin M):close3 (localP C z (H.atVertex e false) (B (H.port e false))) (localP C z (H.atVertex e true) (A (H.port e true))) :=by
  have h1:=localP_bound C z (H.atVertex e false) (B (H.port e false))
  have h2:=localP_bound C z (H.atVertex e true) (A (H.port e true))
  have hd:=host_distinct H e
  unfold close3
  by_cases h:H.atVertex e false=z
  · have h':H.atVertex e true≠z:=fun he=>hd (h.trans he.symm)
    simp [localP,h'] at *
    omega
  · have he:localP C z (H.atVertex e false) (B (H.port e false))=3:=by simp[localP,h]
    rw [he];omega
theorem localP_endpoint (z:Fin N):liftP H (localP C z) (ends H (.heavy z)).1=0∧liftP H (localP C z) (ends H (.heavy z)).2=6:=by
  change localP C z z 0=0∧localP C z z 6=6
  by_cases hc:z∈C <;> simp[localP,hc] <;> decide
theorem stripP_bound (e:Fin M)(v:Fin N)(i:Fin 7):stripP H C e v i≤6:=by
 unfold stripP
 split
 · exact localSide_bound _ _ _ _
 · split
   · exact localSide_bound _ _ _ _
   · omega
theorem stripP_chain (e:Fin M)(v:Fin N)(i:Fin 6):close1 (stripP H C e v (ci i)) (stripP H C e v (cj i)):=by
 unfold stripP
 by_cases h:v=H.atVertex e false
 · simp [h];exact localSide_chain _ _ _ _
 · simp only [h,if_false]
   by_cases h':v=H.atVertex e true
   · simp [h'];exact localSide_chain _ _ _ _
   · simp [h',close1]
theorem stripP_port (e f:Fin M)(r:Bool)(h:survives H C (.port f r)):close1 (stripP H C e (H.atVertex f r) (A (H.port f r))) (stripP H C e (H.atVertex f r) (B (H.port f r))) :=by
 have hp:paidPort H C f r=false:=h
 unfold stripP
 by_cases h1:H.atVertex f r=H.atVertex e false
 · simp only [h1,if_true]
   apply localSide_port
   by_cases h2:H.port e false=H.port f r
   · right
     obtain ⟨he,hr⟩:=H.port_distinct f r e false (by simpa [Host.atVertex] using h1) h2.symm
     subst f;subst r;exact hp
   · exact Or.inl h2
 · simp only [h1,if_false]
   by_cases h2:H.atVertex f r=H.atVertex e true
   · simp only [h2,if_true]
     apply localSide_port
     by_cases h3:H.port e true=H.port f r
     · right
       obtain ⟨he,hr⟩:=H.port_distinct f r e true (by simpa [Host.atVertex] using h2) h3.symm
       subst f;subst r;exact hp
     · exact Or.inl h3
   · simp [h2,close1]
theorem other_strip_neutral (e f:Fin M)(h:e≠f):
 (H.atVertex f false≠H.atVertex e false∧H.atVertex f false≠H.atVertex e true)∨
 (H.atVertex f true≠H.atVertex e false∧H.atVertex f true≠H.atVertex e true):=by
  have he:=H.increasing e
  have hf:=H.increasing f
  have hdn:=host_distinct H f
  by_cases h1:H.atVertex f false=H.atVertex e false
  · right
    constructor
    · intro hh;exact hdn (h1.trans hh.symm)
    · intro hh
      have heq:=H.simple f e (by simpa [Host.atVertex] using h1) (by simpa [Host.atVertex] using hh)
      exact h heq.symm
  · by_cases h2:H.atVertex f false=H.atVertex e true
    · right
      constructor
      · intro hh
        simp [Host.atVertex] at h2 hh
        rw [h2,hh] at hf
        omega
      · intro hh;exact hdn (h2.trans hh.symm)
    · exact Or.inl ⟨h1,h2⟩
theorem stripP_strip (e f:Fin M):close3 (stripP H C e (H.atVertex f false) (B (H.port f false))) (stripP H C e (H.atVertex f true) (A (H.port f true))) :=by
  by_cases he:e=f
  · subst f
    have hd:=host_distinct H e
    simp only [stripP,if_neg hd.symm]
    exact localSide_strip _ _ _ _ (paid_one H C e)
  · have h1:=stripP_bound H C e (H.atVertex f false) (B (H.port f false))
    have h2:=stripP_bound H C e (H.atVertex f true) (A (H.port f true))
    rcases other_strip_neutral H e f he with h|h
    · have hh:stripP H C e (H.atVertex f false) (B (H.port f false))=3:=by simp [stripP,h.1,h.2]
      unfold close3;rw [hh];omega
    · have hh:stripP H C e (H.atVertex f true) (A (H.port f true))=3:=by simp [stripP,h.1,h.2]
      unfold close3;rw [hh];omega
theorem stripP_endpoint (e:Fin M):liftP H (stripP H C e) (ends H (.stripHeavy e)).1=0∧liftP H (stripP H C e) (ends H (.stripHeavy e)).2=6:=by
  change stripP H C e (H.atVertex e false) (A (H.port e false))=0∧stripP H C e (H.atVertex e true) (B (H.port e true))=6
  have hd:=host_distinct H e
  simp only [stripP,if_neg hd.symm]
  exact ⟨localSide_left _ _,localSide_right _ _⟩
theorem localP_all (z:Fin N)(hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)(f:E N M)(h:survives H C f):close1 (liftP H (localP C z) (ends H f).1) (liftP H (localP C z) (ends H f).2):=by
  cases f with
  | chain v i=>exact localP_chain H C z v i h
  | heavy v=>exact False.elim h
  | port e r=>exact localP_port H C z hc e r h
  | strip1 e=>exact liftP_strip1 H _ e
  | strip2 e=>exact liftP_strip2 H _ e
  | strip3 e=>exact liftP_strip3 H _ e (localP_strip H C z e)
  | stripHeavy e=>exact False.elim h
theorem stripP_all (e:Fin M)(f:E N M)(h:survives H C f):close1 (liftP H (stripP H C e) (ends H f).1) (liftP H (stripP H C e) (ends H f).2):=by
  cases f with
  | chain v i=>exact stripP_chain H C e v i
  | heavy v=>exact False.elim h
  | port f r=>exact stripP_port H C e f r h
  | strip1 f=>exact liftP_strip1 H _ f
  | strip2 f=>exact liftP_strip2 H _ f
  | strip3 f=>exact liftP_strip3 H _ f (stripP_strip H C e f)
  | stripHeavy f=>exact False.elim h
theorem heavy_distance (hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)(f:E N M)(h:light f=false):D H (survives H C) (ends H f).1 (ends H f).2=6:=by
 cases f <;> try contradiction
 · exact D_potential H _ _ _ _ (localP_all H C _ hc) (localP_endpoint H C _)
 · exact D_potential H _ _ _ _ (stripP_all H C _) (stripP_endpoint H C _)
theorem light_distance (f:E N M)(h:survives H C f):D H (survives H C) (ends H f).1 (ends H f).2=1:=by
 have hle:D H (survives H C) (ends H f).1 (ends H f).2≤1:=D_le_path H (survives H C) (LP.step f (Or.inl (Prod.eta _).symm) h)
 have hd:=ends_ne H f
 have hz:D H (survives H C) (ends H f).1 (ends H f).2≠0:=fun h0=>hd ((D_zero H _ _ _).mp h0)
 omega
section FieldUpper
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cast_add_nat (a b:Nat):((a+b:Nat):K)=(a:K)+(b:K):=by
 induction b with
 | zero=>rw [Nat.add_zero,Semiring.natCast_zero];grind
 | succ b ih=>rw [Nat.add_succ,Semiring.natCast_succ,ih,Semiring.natCast_succ];grind
theorem cast_nonneg_nat (a:Nat):0≤(a:K):=by
 induction a with
 | zero=>rw [Semiring.natCast_zero];grind
 | succ a ih=>rw [Semiring.natCast_succ];grind
theorem cast_mono_nat (a b:Nat)(h:a≤b):(a:K)≤(b:K):=by
 have hb:b=a+(b-a):=by omega
 conv => rhs;rw [hb,cast_add_nat]
 have hh:=cast_nonneg_nat (K:=K) (b-a)
 grind
theorem cast_pos_nat (a:Nat)(h:0<a):0<(a:K):=by
 have ha:a=(a-1)+1:=by omega
 rw [ha,cast_add_nat,Semiring.natCast_one]
 have hh:=cast_nonneg_nat (K:=K) (a-1)
 grind
noncomputable def metric (u v:V N M):K:=(D H (survives H C) u v:K)
theorem metric_tri (u v w:V N M):metric (K:=K) H C u w≤metric H C u v+metric H C v w:=by
 unfold metric
 have h:=cast_mono_nat (K:=K) _ _ (D_tri H (survives H C) u v w)
 rwa [cast_add_nat] at h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem metric_symm (u v:V N M):metric (K:=K) H C u v=metric H C v u:=by
 unfold metric;rw [D_symm]
theorem metric_pos (u v:V N M)(h:u≠v):0<metric (K:=K) H C u v:=by
 unfold metric
 have hz:D H (survives H C) u v≠0:=fun h0=>h ((D_zero H _ _ _).mp h0)
 exact cast_pos_nat (D H (survives H C) u v) (by omega)
theorem walkCost_append (c:E N M→K)(L R:List (E N M)):walkCost c (L++R)=walkCost c L+walkCost c R:=by
 induction L with
 | nil=>simp [walkCost];grind
 | cons f L ih=>simp [walkCost] at ih ⊢;grind
theorem metric_trail {u v:V N M}{L:List (E N M)}(p:Trail H u v L):
 metric (K:=K) H C u v≤walkCost (fun e=>metric H C (ends H e).1 (ends H e).2) L:=by
 induction p with
 | nil v=>
   have hz: D H (survives H C) v v=0:=(D_zero H _ v v).mpr rfl
   simp [walkCost,metric,hz,Semiring.natCast_zero]
 | edge e he=>
   rcases he with h|h
   · simp [walkCost,h]
     grind
   · simp [walkCost,h,metric_symm H C]
     grind
 | @cat u v w L R p q hp hq=>
   rw[walkCost_append]
   have hh:=metric_tri (K:=K) H C u v w
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem metric_unchanged (hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)(e:E N M)(h:e∉repairSupport H C):
 metric (K:=K) H C (ends H e).1 (ends H e).2=wt e:=by
 unfold metric wt
 cases he:light e
 · have hh:=heavy_distance H C hc e he
   rw [hh]
   simp [Semiring.natCast_succ,Semiring.natCast_zero];grind
 · have hh:=light_distance H C e ((survives_iff H C e).mpr ⟨he,h⟩)
   rw [hh,Semiring.natCast_one];rfl
theorem metric_increase (hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)(e:E N M):
 wt (K:=K) e≤metric H C (ends H e).1 (ends H e).2:=by
 cases he:light e
 · unfold metric wt
   rw [he,heavy_distance H C hc e he]
   simp
   grind
 · unfold wt
   rw [he]
   have h:=ends_ne H e
   have hh:D H (survives H C) (ends H e).1 (ends H e).2≠0:=fun h0=>h ((D_zero H _ _ _).mp h0)
   have hle:=cast_mono_nat (K:=K) 1 (D H (survives H C) (ends H e).1 (ends H e).2) (by omega)
   rw [Semiring.natCast_one] at hle
   exact hle
noncomputable def buildRepair (k:Nat)(hC:C.length≤k)(hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C):Repair (K:=K) H k where
 c e:=metric H C (ends H e).1 (ends H e).2
 support:=repairSupport H C
 budget:=by rw [support_length];omega
 positive e:=metric_pos H C _ _ (ends_ne H e)
 unchanged:=metric_unchanged H C hc
 consistent e L p:=metric_trail H C p
theorem sufficiency (k:Nat)(hC:C.length≤k)(hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C):
 ∃R:Repair (K:=K) H k,IncreaseOnly R:=
 ⟨buildRepair H C k hC hc,metric_increase H C hc⟩
theorem reduction (k:Nat):
 (∃C:List (Fin N),C.length≤k∧∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)↔
 ∃R:Repair (K:=K) H k,IncreaseOnly R:=by
 constructor
 · rintro ⟨C,hC,hc⟩;exact sufficiency H C k hC hc
 · rintro ⟨R,_⟩;exact R.necessity
theorem reduction_MR (k:Nat):
 (∃C:List (Fin N),C.length≤k∧∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)↔
 Nonempty (Repair (K:=K) H k):=by
 constructor
 · rintro ⟨C,hC,hc⟩;exact ⟨buildRepair H C k hC hc⟩
 · rintro ⟨R⟩;exact R.necessity
end FieldUpper
end Upper
theorem ends_simple {N M:Nat}(H:Host N M)(e f:E N M)
 (h:(ends H e)=(ends H f)∨(ends H e)=((ends H f).2,(ends H f).1)):e=f:=by
  cases e <;> cases f <;> simp [ends,portA,portB,ci,cj] at h ⊢
  all_goals try grind [host_distinct,port_nonchain,port_no_heavy,port_pair_unique,Host.atVertex,Host.port_distinct,Host.simple,Host.increasing,ci,cj]
  case chain.port v i e r =>
    have hp:=port_nonchain (H.port e r) i
    rcases h with h|h <;> apply hp <;> unfold ci cj <;> grind
  case port.chain e r v i =>
    have hp:=port_nonchain (H.port e r) i
    rcases h with h|h <;> apply hp <;> unfold ci cj <;> grind
section DefMetric
variable {N M:Nat} (H:Host N M) {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure MetricRepair (k:Nat) where
 d:V N M→V N M→K
 support:List (E N M)
 budget:support.length≤M+k
 zero:∀v,d v v=0
 positive:∀u v,u≠v→0<d u v
 symm:∀u v,d u v=d v u
 triangle:∀u v w,d u w≤d u v+d v w
 unchanged:∀e,e∉support→d (ends H e).1 (ends H e).2=wt e
def MetricIncrease {k:Nat}(R:MetricRepair (K:=K) H k):Prop:=∀e,wt e≤R.d (ends H e).1 (ends H e).2
namespace MetricRepair
variable {H}{k:Nat}(R:MetricRepair (K:=K) H k)
theorem trail {u v:V N M}{L:List (E N M)}(p:Trail H u v L):R.d u v≤walkCost (fun e=>R.d (ends H e).1 (ends H e).2) L:=by
 induction p with
 | nil v=>simp [walkCost,R.zero]
 | edge e he=>
   rcases he with he|he <;> simp [walkCost,he,R.symm] <;> grind
 | @cat u v w L R' p q hp hq=>
   rw [walkCost_append]
   have h:=R.triangle u v w
   grind
def toRepair:Repair (K:=K) H k where
 c e:=R.d (ends H e).1 (ends H e).2
 support:=R.support
 budget:=R.budget
 positive e:=R.positive _ _ (ends_ne H e)
 unchanged:=R.unchanged
 consistent _e _L p:=R.trail p
end MetricRepair
noncomputable def metricWitness (C:List (Fin N))(k:Nat)(hC:C.length≤k)(hc:∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C):MetricRepair (K:=K) H k where
 d:=metric H C
 support:=repairSupport H C
 budget:=by rw [support_length];omega
 zero v:=by unfold metric;rw [(D_zero H _ v v).mpr rfl,Semiring.natCast_zero]
 positive:=metric_pos H C
 symm:=metric_symm H C
 triangle:=metric_tri H C
 unchanged:=metric_unchanged H C hc
theorem metric_reduction (k:Nat):
 (∃C:List (Fin N),C.length≤k∧∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)↔
 ∃R:MetricRepair (K:=K) H k,MetricIncrease H R:=by
 constructor
 · rintro ⟨C,hC,hc⟩
   exact ⟨metricWitness H C k hC hc,metric_increase H C hc⟩
 · rintro ⟨R,_⟩
   exact R.toRepair.necessity
theorem metric_reduction_MR (k:Nat):
 (∃C:List (Fin N),C.length≤k∧∀e:Fin M,H.atVertex e false∈C∨H.atVertex e true∈C)↔
 Nonempty (MetricRepair (K:=K) H k):=by
 constructor
 · rintro ⟨C,hC,hc⟩
   exact ⟨metricWitness H C k hC hc⟩
 · rintro ⟨R⟩
   exact R.toRepair.necessity
end DefMetric
#print axioms GilbertSix.reduction
#print axioms GilbertSix.reduction_MR
#print axioms GilbertSix.metric_reduction
#print axioms GilbertSix.metric_reduction_MR
#print axioms GilbertSix.ends_simple
end GilbertSix

