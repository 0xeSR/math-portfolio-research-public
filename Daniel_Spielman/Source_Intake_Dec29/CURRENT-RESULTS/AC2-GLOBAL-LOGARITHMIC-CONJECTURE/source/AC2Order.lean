import AC2Projection
import AC2DegreeBridge
open Finset Classical
namespace AC2Order
open AC2 AC2Graph AC2DegreeBridge AC2Prefix AC2Projection
noncomputable section

def active {r:ℕ}(s:Phase r):Finset (V r):=
  univ.filter (fun u=>nc u∨∃g∈s.todo,u=center g)

lemma mem_active {r:ℕ}(s:Phase r)(u:V r):
    u∈active s↔nc u∨∃g∈s.todo,u=center g:=by simp [active]

lemma active_initial (r:ℕ):active (initial r)=univ:=by
  ext u
  rw [mem_active]
  simp only [mem_univ,iff_true]
  rcases u with ⟨g,a⟩
  cases a with
  |inr i=>exact Or.inl ⟨g,i,rfl⟩
  |inl a=>cases a;exact Or.inr ⟨g,List.mem_ofFn.mpr ⟨g,rfl⟩,rfl⟩

lemma active_remove {r:ℕ}(s:Phase r)(hs:invariant s)(g:Gadget r)(done:List (Piece r)):
    active (⟨s.todo.erase g,done⟩:Phase r)=(active s).erase (center g):=by
  ext u
  rw [mem_active,mem_erase,mem_active]
  constructor
  · intro hu
    rcases hu with hnc|⟨j,hj,he⟩
    · exact ⟨fun h=>center_not_nc g (h ▸ hnc),Or.inl hnc⟩
    · obtain ⟨hne,hm⟩:=(hs.1.mem_erase_iff).mp hj
      have huc:u≠center g:=by
        intro hx
        exact hne (congrArg Prod.fst (he.symm.trans hx))
      exact ⟨huc,Or.inr ⟨j,hm,he⟩⟩
  · rintro ⟨hne,hnc|⟨j,hj,he⟩⟩
    · exact Or.inl hnc
    · have hne':j≠g:=fun h=>hne (h ▸ he)
      exact Or.inr ⟨j,(hs.1.mem_erase_iff).mpr ⟨hne',hj⟩,he⟩

def degreeInvariant {r:ℕ}(c:ℕ)(s:Phase r):Prop:=
  firstPhase c (active s) (cappedMultiplicity c (project s).edges)

lemma degree_initial (r c:ℕ)(hc:c≤2):degreeInvariant c (initial r):=by
  unfold degreeInvariant
  rw [active_initial,project_initial]
  exact firstPhase_actual_initial r c hc

theorem phase_degree_preserves {r c:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (ho:∀s g,(order s g).Perm (canonicalB g))
    (s:Phase r)(hs:invariant s)(hd:degreeInvariant c s):
    ∀z∈phaseStep pick order s,degreeInvariant c z.1:=by
  intro z hz
  unfold phaseStep at hz
  by_cases hn:s.todo=[]
  · rw [if_pos hn] at hz;simp [pureL] at hz;subst z;exact hd
  · rw [if_neg hn] at hz
    unfold mapL at hz
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hz
    let g:=pick s
    let bs:=order s g
    have hfill:∀e∈f.1,nc e.left∧nc e.right:=by
      intro e he
      obtain ⟨_,⟨a,ha,hl⟩,⟨b,hb,hr⟩⟩:=
        sampler_support _ (by positivity) _ (spokes_valid bs (A g)) f hf e he
      obtain ⟨i,hi⟩:=spoke_mem g bs (ho s g) a ha
      obtain ⟨j,hj⟩:=spoke_mem g bs (ho s g) b hb
      exact ⟨⟨g,i,hl.trans hi⟩,⟨g,j,hr.trans hj⟩⟩
    change degreeInvariant c (⟨s.todo.erase g,s.done++[⟨g,bs,f.1⟩]⟩:Phase r)
    unfold degreeInvariant
    rw [active_remove s hs g]
    have he:(project (⟨s.todo.erase g,s.done++[⟨g,bs,f.1⟩]⟩:Phase r)).edges=
        outsideEdges (center g) (project s).edges++f.1:=by
      rw [outside_project s hs g]
      simp [project,List.flatMap_append,List.append_assoc]
    rw [he]
    exact firstPhase_actual_preserved (active s) (project s).edges f.1 g hd hfill

theorem reachable_degree {r c:ℕ}(hc:c≤2)
    (pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)
    (ho:∀s g,(order s g).Perm (canonicalB g))(k:ℕ):
    ∀z∈run (phaseStep pick order) k (initial r),invariant z.1∧degreeInvariant c z.1:=
  run_support (phaseStep pick order) (fun s=>invariant s∧degreeInvariant c s)
    (fun s hs z hz=>⟨phase_preserves pick order hp ho s hs.1 z hz,
      phase_degree_preserves pick order ho s hs.1 hs.2 z hz⟩)
    k (initial r) ⟨initial_valid r,degree_initial r c hc⟩

/-- The actual capped multiplicities of the source multiedge lists force
every legal factor-two minimum-degree pivot to be an unprocessed center. -/
theorem legal_vertex_is_pending_center {r c:ℕ}(hr:1≤r)(hc:0<c)
    (s:Phase r)(hs:invariant s)(hd:degreeInvariant c s)(hn:s.todo≠[])
    (u:V r)(hu:u∈active s)
    (hlegal:∀v∈active s,degree (active s) (cappedMultiplicity c (project s).edges) u≤
      2*degree (active s) (cappedMultiplicity c (project s).edges) v):
    ∃g∈s.todo,u=center g:=by
  obtain ⟨g,hg⟩:=List.exists_mem_of_ne_nil s.todo hn
  have hactive:center g∈active s:=(mem_active s _).mpr (Or.inr ⟨g,hg,rfl⟩)
  obtain ⟨j,hj⟩:=actual_order_forced hr hc (active s) (project s).edges hd g hactive u hu hlegal
  rcases (mem_active s u).mp hu with hnc|ht
  · rw [hj] at hnc;exact (center_not_nc j hnc).elim
  · exact ht

#print axioms active_initial
#print axioms phase_degree_preserves
#print axioms reachable_degree
#print axioms legal_vertex_is_pending_center
end
end AC2Order
