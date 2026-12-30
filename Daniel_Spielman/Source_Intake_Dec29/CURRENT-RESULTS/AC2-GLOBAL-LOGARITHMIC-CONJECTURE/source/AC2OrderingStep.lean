import AC2DegreeBridge
open Finset Classical
namespace AC2OrderingStep
open AC2 AC2Graph AC2GraphBridge AC2DegreeBridge
noncomputable section
set_option maxHeartbeats 1000000

def activeSupported {r:ℕ}(S:Finset (V r))(es:List (AC2.Edge (V r))):Prop :=
  ∀e∈es,e.left∈S∧e.right∈S

lemma neighborCount_pos {V:Type*}(ns:List (AC2.Neighbor V))(a:AC2.Neighbor V)
    (ha:a∈ns)(hc:0<a.copies):0<neighborCount ns a.vertex:=by
  induction ns with
  |nil=>contradiction
  |cons b ns ih=>
    change 0<(if b.vertex=a.vertex then b.copies else 0)+neighborCount ns a.vertex
    rcases List.mem_cons.mp ha with rfl|ha
    · simp;omega
    · have h:=ih ha
      omega

lemma multiplicity_positive_exists {V:Type*}(es:List (AC2.Edge V))(u v:V)
    (h:0<edgeMultiplicity es u v):∃e∈es,connects u v e:=by
  induction es with
  |nil=>simp [edgeMultiplicity] at h
  |cons e es ih=>
    by_cases he:connects u v e
    · exact ⟨e,by simp,he⟩
    · rw [multiplicity_cons,if_neg he,zero_add] at h
      obtain ⟨f,hf,hc⟩:=ih h
      exact ⟨f,by simp [hf],hc⟩

lemma center_neighbors_nc {r c:ℕ}(hc:0<c)(S:Finset (V r))(es:List (AC2.Edge (V r)))
    (hs:activeSupported S es)(h:firstPhase c S (cappedMultiplicity c es))
    (hpos:positiveEdges es)(g:Gadget r)(hg:center g∈S)
    (ns:List (AC2.Neighbor (V r)))(hperm:(AC2.group (center g) es).Perm ns):
    ∀a∈ns,nc a.vertex:=by
  intro a ha
  have ha':a∈AC2.group (center g) es:=hperm.mem_iff.mpr ha
  have hv:=group_valid _ _ hpos a ha'
  have hcount:=neighborCount_pos _ a ha' hv.2
  rw [group_counts] at hcount
  obtain ⟨e,he,hcon⟩:=multiplicity_positive_exists es (center g) a.vertex hcount
  have heS:=hs e he
  have huv:a.vertex∈S:=by
    rcases hcon with ⟨_,hr⟩|⟨hl,_⟩
    · exact hr ▸ heS.2
    · exact hl ▸ heS.1
  have hcap:0<cappedMultiplicity c es (center g) a.vertex:=lt_min hc hcount
  rw [h.2.1 g hg a.vertex huv] at hcap
  have hsp:a.vertex∈AC2Graph.spokes g:=by by_contra he; simp [he] at hcap
  exact spokes_nc g a.vertex hsp

lemma outsideEdges_mem {V:Type*}(v:V)(es:List (AC2.Edge V))(e:AC2.Edge V)
    (he:e∈AC2.outsideEdges v es):e∈es∧¬AC2.touch v e:=by
  induction es with
  |nil=>simp [AC2.outsideEdges] at he
  |cons a es ih=>
    by_cases h:AC2.touch v a
    · rw [AC2.outsideEdges,if_pos h] at he
      obtain ⟨hm,hn⟩:=ih he
      exact ⟨by simp [hm],hn⟩
    · rw [AC2.outsideEdges,if_neg h] at he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨by simp,h⟩
      · obtain ⟨hm,hn⟩:=ih he
        exact ⟨by simp [hm],hn⟩

lemma supported_after_center {r c:ℕ}(S:Finset (V r))(es fill:List (AC2.Edge (V r)))
    (g:Gadget r)(hs:activeSupported S es)(h:firstPhase c S (cappedMultiplicity c es))
    (hf:∀e∈fill,nc e.left∧nc e.right):
    activeSupported (S.erase (center g)) (AC2.outsideEdges (center g) es++fill):=by
  intro e he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨hm,hn⟩:=outsideEdges_mem _ _ _ he
    obtain ⟨hl,hr⟩:=hs e hm
    have hn':e.left≠center g∧e.right≠center g:=not_or.mp hn
    exact ⟨mem_erase.mpr ⟨hn'.1,hl⟩,mem_erase.mpr ⟨hn'.2,hr⟩⟩
  · obtain ⟨hl,hr⟩:=hf e he
    have h1:e.left≠center g:=by intro he;exact center_not_nc g (he ▸ hl)
    have h2:e.right≠center g:=by intro he;exact center_not_nc g (he ▸ hr)
    exact ⟨mem_erase.mpr ⟨h1,h.1 _ hl⟩,mem_erase.mpr ⟨h2,h.1 _ hr⟩⟩

/-- For actual edge-list source steps, any legal factor-two minimum-degree
pivot must be a center until the last center, and every actual sampled
outcome preserves the degree and edge-support invariant. -/
theorem actual_legal_sourceStep {r c:ℕ}(hr:1≤r)(hc:0<c)(S:Finset (V r))
    (s:AC2.ElimState (V r))(hs:AC2.validState s)(hS:activeSupported S s.edges)
    (h:firstPhase c S (cappedMultiplicity c s.edges))(g:Gadget r)(hg:center g∈S)
    (u:V r)(hu:u∈S)(hlegal:∀v∈S,degree S (cappedMultiplicity c s.edges) u≤
      2*degree S (cappedMultiplicity c s.edges) v)
    (ns:List (AC2.Neighbor (V r)))(ho:(AC2.group u s.edges).Perm ns):
    isCenter u∧∀z∈AC2.sourceStep s u ns,
      firstPhase c (S.erase u) (cappedMultiplicity c z.1.edges)∧
      activeSupported (S.erase u) z.1.edges:=by
  have hcenter:=actual_order_forced hr hc S s.edges h g hg u hu hlegal
  refine ⟨hcenter,?_⟩
  obtain ⟨j,rfl⟩:=hcenter
  have hnc:=center_neighbors_nc hc S s.edges hS h hs.1 j hu ns ho
  have hn:=validN_perm _ _ ho (group_valid _ _ hs.1)
  intro z hz
  unfold AC2.sourceStep AC2.mapL at hz
  obtain ⟨fill,hfill,rfl⟩:=List.mem_map.mp hz
  have hf:∀ e∈fill.1,nc e.left∧nc e.right:=by
    intro e he
    by_cases hn0:ns=[]
    · subst ns
      have heq:fill=([],1):=by simpa [sampler,pureL] using hfill
      rw [heq] at he
      exact (List.not_mem_nil he).elim
    · obtain ⟨_,⟨a,ha,heA⟩,⟨b,hb,heB⟩⟩:=
        sampler_support _ (dmass_pos ns hn hn0) ns hn fill hfill e he
      exact ⟨heA.symm ▸ hnc a ha,heB.symm ▸ hnc b hb⟩
  exact ⟨firstPhase_actual_preserved S s.edges fill.1 j h hf,
    supported_after_center S s.edges fill.1 j hS h hf⟩

theorem actual_initial_supported (r:ℕ):activeSupported (univ:Finset (V r)) (initialEdges r):=by
  intro e he
  exact ⟨mem_univ _,mem_univ _⟩

#print axioms actual_legal_sourceStep
#print axioms actual_initial_supported
end
end AC2OrderingStep
