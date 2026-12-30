import AC2GraphBridge
open Finset Classical
namespace AC2DegreeBridge
open AC2 AC2Graph AC2GraphBridge
noncomputable section
set_option maxHeartbeats 1000000

def connects {V:Type*}(u v:V)(e:AC2.Edge V):Prop :=
  (e.left=u∧e.right=v)∨(e.left=v∧e.right=u)
def edgeMultiplicity {V:Type*}(es:List (AC2.Edge V))(u v:V):ℕ :=
  (es.map (fun e=>if connects u v e then 1 else 0)).sum
def cappedMultiplicity {V:Type*}(c:ℕ)(es:List (AC2.Edge V))(u v:V):ℕ:=
  min c (edgeMultiplicity es u v)
def neighborCount {V:Type*}(ns:List (AC2.Neighbor V))(u:V):ℕ :=
  (ns.map (fun a=>if a.vertex=u then a.copies else 0)).sum

lemma connects_iff {V:Type*}(u v:V)(e:AC2.Edge V):
    connects u v e↔AC2.touch u e∧AC2.other u e=v:=by
  unfold connects AC2.touch AC2.other
  by_cases h:e.left=u
  · rw [if_pos h]
    constructor
    · rintro (⟨_,hr⟩|⟨hl,hr⟩)
      · exact ⟨Or.inl h,hr⟩
      · exact ⟨Or.inl h,hr.trans (h.symm.trans hl)⟩
    · rintro ⟨_,hr⟩
      exact Or.inl ⟨h,hr⟩
  · rw [if_neg h]
    constructor
    · rintro (⟨hl,_⟩|⟨hl,hr⟩)
      · exact (h hl).elim
      · exact ⟨Or.inr hr,hl⟩
    · rintro ⟨hl,hr⟩
      rcases hl with hl|hl
      · exact (h hl).elim
      · exact Or.inr ⟨hr,hl⟩

lemma multiplicity_append {V:Type*}(a b:List (AC2.Edge V))(u v:V):
    edgeMultiplicity (a++b) u v=edgeMultiplicity a u v+edgeMultiplicity b u v:=by
  simp [edgeMultiplicity]
lemma multiplicity_cons {V:Type*}(e:AC2.Edge V)(es:List (AC2.Edge V))(u v:V):
    edgeMultiplicity (e::es) u v=(if connects u v e then 1 else 0)+edgeMultiplicity es u v:=rfl

lemma neighborCount_add {V:Type*}(ns:List (AC2.Neighbor V))(u b:V)(w:ℝ):
    neighborCount (AC2.addNeighbor b w ns) u=neighborCount ns u+(if b=u then 1 else 0):=by
  induction ns with
  |nil=>simp [AC2.addNeighbor,neighborCount]
  |cons a ns ih=>
    by_cases h:a.vertex=b
    · unfold AC2.addNeighbor
      rw [if_pos h]
      by_cases hu:b=u <;> simp [neighborCount,h,hu,add_assoc,add_comm,add_left_comm]
    · unfold AC2.addNeighbor
      rw [if_neg h]
      change (if a.vertex=u then a.copies else 0)+neighborCount (AC2.addNeighbor b w ns) u=
        (if a.vertex=u then a.copies else 0)+neighborCount ns u+(if b=u then 1 else 0)
      rw [ih,add_assoc]

theorem group_counts {V:Type*}(es:List (AC2.Edge V))(u v:V):
    neighborCount (AC2.group u es) v=edgeMultiplicity es u v:=by
  induction es with
  |nil=>rfl
  |cons e es ih=>
    rw [multiplicity_cons,connects_iff]
    by_cases he:AC2.touch u e
    · rw [AC2.group,if_pos he,neighborCount_add,ih]
      simp [he,add_comm]
    · rw [AC2.group,if_neg he,ih]
      simp [he]

lemma neighborCount_append {V:Type*}(a b:List (AC2.Neighbor V))(u:V):
    neighborCount (a++b) u=neighborCount a u+neighborCount b u:=by simp [neighborCount]
lemma neighborCount_Bs {V:Type*}(bs:List V)(u:V)(h:bs.Nodup):
    neighborCount (bs.map AC2.bNeighbor) u=if u∈bs then 2 else 0:=by
  induction bs with
  |nil=>simp [neighborCount]
  |cons b bs ih=>
    obtain ⟨hn,hd⟩:=List.nodup_cons.mp h
    change (if b=u then 2 else 0)+neighborCount (bs.map AC2.bNeighbor) u=_
    rw [ih hd]
    by_cases he:b=u
    · subst u;simp [hn]
    · have hn':u≠b:=Ne.symm he
      simp [he,hn']
lemma spokes_count {V:Type*}(bs:List V)(a u:V)(h:bs.Nodup)(ha:a∉bs):
    neighborCount (AC2.spokes bs a) u=if u=a∨u∈bs then 2 else 0:=by
  unfold AC2.spokes
  rw [neighborCount_append,neighborCount_Bs _ _ h]
  by_cases he:u=a
  · subst u;simp [neighborCount,AC2.aNeighbor,ha]
  · have hn:a≠u:=Ne.symm he
    simp [neighborCount,AC2.aNeighbor,he,hn]

lemma spokes_iff_A_Bs {r:ℕ}(g:Gadget r)(u:V r):
    u∈AC2Graph.spokes g↔u=A g∨u∈badBs g:=by
  constructor
  · intro hu
    obtain ⟨j,_,rfl⟩:=mem_map.mp hu
    by_cases hj:j.val=0
    · left
      simp [spokeEmb,A,leaf,hj]
    · right
      have hlt:j.val-1<r:=by omega
      have he:spokeEmb g j=B g ⟨j.val-1,hlt⟩:=by
        change leaf g (⟨j.val,_⟩:NC r)=leaf g ⟨j.val-1+1,_⟩
        apply congrArg (leaf g)
        apply Fin.ext
        change j.val=j.val-1+1
        omega
      rw [he]
      simp [badBs,rawBs,List.mem_ofFn]
  · rintro (rfl|hu)
    · exact mem_map.mpr ⟨⟨0,by omega⟩,mem_univ _,rfl⟩
    · obtain ⟨j,rfl⟩:=rawBs_mem g u (by simpa [badBs] using hu)
      exact mem_map.mpr ⟨⟨j.val+1,by omega⟩,mem_univ _,rfl⟩

theorem initial_center_multiplicity {r:ℕ}(g:Gadget r)(u:V r):
    edgeMultiplicity (initialEdges r) (center g) u=if u∈AC2Graph.spokes g then 2 else 0:=by
  rw [←group_counts,group_initial_exact]
  have hn:(badBs g).Nodup:=by simpa [badBs] using rawBs_nodup g
  have ha:A g∉badBs g:=by simpa [badBs] using rawBs_A_notmem g
  rw [spokes_count _ _ _ hn ha]
  by_cases hs:u∈AC2Graph.spokes g
  · have h':u=A g∨u∈badBs g:=(spokes_iff_A_Bs g u).mp hs
    simp [hs,h']
  · have h':¬(u=A g∨u∈badBs g):=fun he=>hs ((spokes_iff_A_Bs g u).mpr he)
    simp [hs,h']

lemma multiplicity_flatMap_ge {V α:Type*}(ls:List α)(f:α→List (AC2.Edge V))
    (a:α)(ha:a∈ls)(u v:V):
    edgeMultiplicity (f a) u v≤edgeMultiplicity (ls.flatMap f) u v:=by
  induction ls with
  |nil=>contradiction
  |cons b ls ih=>
    rw [List.flatMap_cons,multiplicity_append]
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    · have hh:=ih ha
      omega

lemma multiplicity_splitPair {V:Type*}(u v:V)(w:ℝ):
    edgeMultiplicity (splitPair u v w) u v=2:=by
  simp [edgeMultiplicity,splitPair,connects]
lemma multiplicity_splitPair_rev {V:Type*}(u v:V)(w:ℝ):
    edgeMultiplicity (splitPair u v w) v u=2:=by
  simp [edgeMultiplicity,splitPair,connects]

theorem initial_clique_multiplicity {r:ℕ}(g:Gadget r)(i:NC r)(u:V r)
    (hu:u∈cliqueNbrs g i):2≤edgeMultiplicity (initialEdges r) (leaf g i) u:=by
  obtain ⟨j,hj,rfl⟩:=mem_map.mp hu
  change 2≤edgeMultiplicity (initialEdges r) (leaf g i) (leaf g j)
  have hne:j≠i:=ne_of_mem_erase hj
  have hlocal:2≤edgeMultiplicity ((univ:Finset (CliqueLabels r)).toList.flatMap cliqueEdges)
      (leaf g i) (leaf g j):=by
    rcases lt_or_gt_of_ne hne with hji|hij
    · let a:CliqueLabels r:=(g,⟨(j,i),hji⟩)
      have ha:a∈(univ:Finset (CliqueLabels r)).toList:=by simp
      have h:=multiplicity_flatMap_ge _ cliqueEdges a ha (leaf g i) (leaf g j)
      simpa [a,cliqueEdges,multiplicity_splitPair_rev] using h
    · let a:CliqueLabels r:=(g,⟨(i,j),hij⟩)
      have ha:a∈(univ:Finset (CliqueLabels r)).toList:=by simp
      have h:=multiplicity_flatMap_ge _ cliqueEdges a ha (leaf g i) (leaf g j)
      simpa [a,cliqueEdges,multiplicity_splitPair] using h
  unfold initialEdges
  rw [multiplicity_append,multiplicity_append]
  omega

theorem firstPhase_actual_initial (r c:ℕ)(hc:c≤2):
    firstPhase c univ (cappedMultiplicity c (initialEdges r)):=by
  refine ⟨fun _ _=>mem_univ _,?_,?_⟩
  · intro g hg u hu
    unfold cappedMultiplicity
    rw [initial_center_multiplicity]
    split_ifs <;> simp [Nat.min_eq_left hc]
  · intro g i u hu
    unfold cappedMultiplicity
    exact le_min le_rfl (hc.trans (initial_clique_multiplicity g i u hu))

lemma multiplicity_outside {V:Type*}(es:List (AC2.Edge V))(z u v:V)
    (hu:u≠z)(hv:v≠z):
    edgeMultiplicity (AC2.outsideEdges z es) u v=edgeMultiplicity es u v:=by
  induction es with
  |nil=>rfl
  |cons e es ih=>
    by_cases hz:AC2.touch z e
    · have hn:¬connects u v e:=by
        intro he
        rcases he with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [AC2.touch,hl,hr,hu,hv] at hz
      rw [AC2.outsideEdges,if_pos hz,multiplicity_cons,if_neg hn,zero_add,ih]
    · rw [AC2.outsideEdges,if_neg hz,multiplicity_cons,multiplicity_cons,ih]

lemma multiplicity_avoid {V:Type*}(es:List (AC2.Edge V))(u v:V)
    (h:∀e∈es,¬AC2.touch u e):edgeMultiplicity es u v=0:=by
  induction es with
  |nil=>rfl
  |cons e es ih=>
    have hn:¬connects u v e:=fun he=>h e (by simp) ((connects_iff u v e).mp he).1
    rw [multiplicity_cons,if_neg hn,zero_add,ih (fun f hf=>h f (by simp [hf]))]

/-- Actual edge-list update after selecting a center and appending arbitrary
    sampler fill edges whose endpoints are all noncenters. Capping copies is
    handled by the actual counted multiplicities on that list. -/
theorem firstPhase_actual_preserved {r c:ℕ}(S:Finset (V r))
    (es fill:List (AC2.Edge (V r)))(g:Gadget r)
    (h:firstPhase c S (cappedMultiplicity c es))
    (hf:∀e∈fill,nc e.left∧nc e.right):
    firstPhase c (S.erase (center g))
      (cappedMultiplicity c (AC2.outsideEdges (center g) es++fill)):=by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have hn:u≠center g:=by intro he;subst u;exact center_not_nc g hu
    exact mem_erase.mpr ⟨hn,h.1 u hu⟩
  · intro j hj u hu
    have h1:=ne_of_mem_erase hj
    have h2:=ne_of_mem_erase hu
    have hfill:edgeMultiplicity fill (center j) u=0:=by
      apply multiplicity_avoid
      intro e he ht
      obtain ⟨hl,hr⟩:=hf e he
      rcases ht with h|h
      · exact center_not_nc j (h ▸ hl)
      · exact center_not_nc j (h ▸ hr)
    unfold cappedMultiplicity
    rw [multiplicity_append,multiplicity_outside es (center g) (center j) u h1 h2,hfill,add_zero]
    exact h.2.1 j (mem_of_mem_erase hj) u (mem_of_mem_erase hu)
  · intro j i u hu
    have h1:leaf j i≠center g:=by intro he;cases he
    have h2:u≠center g:=by intro he;subst u;exact center_not_nc g (cliqueNbrs_nc j i _ hu)
    have he:=h.2.2 j i u hu
    unfold cappedMultiplicity at he ⊢
    rw [multiplicity_append,multiplicity_outside es (center g) (leaf j i) u h1 h2]
    exact he.trans (min_le_min_left _ (Nat.le_add_right _ _))

theorem actual_order_forced {r c:ℕ}(hr:1≤r)(hc:0<c)(S:Finset (V r))
    (es:List (AC2.Edge (V r)))(h:firstPhase c S (cappedMultiplicity c es))
    (g:Gadget r)(hg:center g∈S)(u:V r)(hu:u∈S)
    (hlegal:∀v∈S,degree S (cappedMultiplicity c es) u≤2*degree S (cappedMultiplicity c es) v):
    isCenter u:=forced_center hr hc S _ h g hg u hu hlegal

#print axioms group_counts
#print axioms initial_center_multiplicity
#print axioms initial_clique_multiplicity
#print axioms firstPhase_actual_initial
#print axioms firstPhase_actual_preserved
#print axioms actual_order_forced
end
end AC2DegreeBridge
