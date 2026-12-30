import AC2Prefix
import AC2GraphBridge
import AC2Endpoint
open Finset Classical
namespace AC2Projection
open AC2 AC2Graph AC2GraphBridge AC2Prefix
noncomputable section

def tinyList (r:ℕ):List (AC2.Edge (V r)):= (univ:Finset (CliqueLabels r)).toList.flatMap cliqueEdges
def bridgeList (r:ℕ):List (AC2.Edge (V r)):= (univ:Finset (BridgeLabels r)).toList.flatMap bridgeEdges
def project {r:ℕ}(s:Phase r):ElimState (V r):=
  ⟨s.todo.flatMap starEdges++tinyList r++bridgeList r++s.done.flatMap Piece.fill,
    s.done.reverse.map (fun p=>(center p.g,AC2.spokes p.bs (A p.g)))⟩

lemma project_initial {r:ℕ}:project (initial r)=⟨initialEdges r,[]⟩:=by
  simp [project,initial,initialEdges,gadgetList,tinyList,bridgeList,id]
  rfl

lemma fill_no_center {r:ℕ}(s:Phase r)(hs:invariant s)(g:Gadget r):
    ∀e∈s.done.flatMap Piece.fill,¬AC2.touch (center g) e:=by
  intro e he
  obtain ⟨p,hp,he⟩:=List.mem_flatMap.mp he
  obtain ⟨hw,⟨i,hi⟩,⟨j,hj⟩⟩:=(hs.2.2.2 p hp).2 e he
  simp [AC2.touch,hi,hj,leaf,center]

lemma group_project {r:ℕ}(s:Phase r)(hs:invariant s)(g:Gadget r)(hg:g∈s.todo):
    AC2.group (center g) (project s).edges=AC2.spokes (badBs g) (A g):=by
  unfold project
  simp only
  rw [group_append_outside_right _ _ _ (fill_no_center s hs g)]
  unfold tinyList bridgeList
  rw [group_append_outside_right _ _ _ (bridge_no_center g)]
  rw [group_append_outside_right _ _ _ (clique_no_center g)]
  rw [group_gadget_list g _ hs.1 hg,group_star_exact]

lemma group_policy_perm {r:ℕ}(s:Phase r)(hs:invariant s)(g:Gadget r)(hg:g∈s.todo)
    (bs:List (V r))(hbs:bs.Perm (canonicalB g)):
    (AC2.group (center g) (project s).edges).Perm (AC2.spokes bs (A g)):=by
  rw [group_project s hs g hg]
  have hh:(badBs g).Perm bs:=(List.reverse_perm (rawBs g)).trans hbs.symm
  exact (hh.map bNeighbor).append_right _

lemma outside_append {V:Type*}(v:V)(a b:List (AC2.Edge V)):
    outsideEdges v (a++b)=outsideEdges v a++outsideEdges v b:=by
  induction a with
  |nil=>rfl
  |cons e es ih=>by_cases h:AC2.touch v e <;> simp [outsideEdges,h,ih]

lemma outside_none {V:Type*}(v:V)(es:List (AC2.Edge V))(h:∀e∈es,¬AC2.touch v e):
    outsideEdges v es=es:=by
  induction es with
  |nil=>rfl
  |cons e es ih=>
    rw [outsideEdges,if_neg (h e (by simp)),ih (fun q hq=>h q (by simp [hq]))]

lemma outside_all {V:Type*}(v:V)(es:List (AC2.Edge V))(h:∀e∈es,AC2.touch v e):
    outsideEdges v es=[]:=by
  induction es with
  |nil=>rfl
  |cons e es ih=>
    rw [outsideEdges,if_pos (h e (by simp)),ih (fun q hq=>h q (by simp [hq]))]

lemma touch_star_self {r:ℕ}(g:Gadget r)(e:AC2.Edge (V r))(he:e∈starEdges g):AC2.touch (center g) e:=by
  rcases List.mem_append.mp he with he|he
  · obtain ⟨hl,hr⟩:=splitPair_ends _ _ _ _ he
    exact Or.inl hl
  · obtain ⟨b,hb,he⟩:=List.mem_flatMap.mp he
    obtain ⟨hl,hr⟩:=splitPair_ends _ _ _ _ he
    exact Or.inl hl

lemma outside_pending {r:ℕ}(g:Gadget r)(todo:List (Gadget r))(hn:todo.Nodup):
    outsideEdges (center g) (todo.flatMap starEdges)=(todo.erase g).flatMap starEdges:=by
  induction todo with
  |nil=>rfl
  |cons h todo ih=>
    obtain ⟨hnot,ht⟩:=List.nodup_cons.mp hn
    by_cases he:h=g
    · subst h
      simp only [List.flatMap_cons,List.erase_cons_head]
      rw [outside_append,outside_all _ _ (touch_star_self g),List.nil_append]
      apply outside_none
      intro e he
      obtain ⟨h,hh,hhe⟩:=List.mem_flatMap.mp he
      exact other_star_no_center g h (by intro rfl;exact hnot hh) e hhe
    · rw [List.flatMap_cons,List.erase_cons_tail (by simpa using he),List.flatMap_cons,outside_append,
      outside_none _ _ (other_star_no_center g h he),ih ht]

lemma outside_project {r:ℕ}(s:Phase r)(hs:invariant s)(g:Gadget r):
    outsideEdges (center g) (project s).edges=
      (s.todo.erase g).flatMap starEdges++tinyList r++bridgeList r++s.done.flatMap Piece.fill:=by
  unfold project
  simp only
  simp only [outside_append]
  unfold tinyList bridgeList
  rw [outside_pending g s.todo hs.1,
    outside_none _ _ (clique_no_center g),outside_none _ _ (bridge_no_center g),
    outside_none _ _ (fill_no_center s hs g)]

/-- Concrete prefix projection is exactly the actual source step on the
residual graph and stored pivots. No substitute elimination algorithm. -/
theorem phaseStep_actual {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (s:Phase r)(hs:invariant s)(hn:s.todo≠[])(ho:(order s (pick s)).Perm (canonicalB (pick s))):
    mapL (phaseStep pick order s) project=
    sourceStep (project s) (center (pick s)) (AC2.spokes (order s (pick s)) (A (pick s))):=by
  unfold phaseStep
  rw [if_neg hn]
  have hmass:dmass (AC2.spokes (order s (pick s)) (A (pick s)))=(r:ℝ)+2:=by
    rw [spokes_mass,ho.length_eq,canonicalB_length]
  unfold sourceStep
  rw [hmass]
  unfold mapL
  rw [List.map_map]
  apply List.map_congr_left
  intro z hz
  apply Prod.ext
  · change project (⟨s.todo.erase (pick s),s.done++[⟨pick s,order s (pick s),z.1⟩]⟩:Phase r)=
      ⟨outsideEdges (center (pick s)) (project s).edges++z.1,(center (pick s),AC2.spokes (order s (pick s)) (A (pick s)))::(project s).pivots⟩
    rw [outside_project s hs (pick s)]
    simp [project,List.flatMap_append,List.reverse_append,List.map_append,List.append_assoc]
  · rfl

lemma project_valid {r:ℕ}(s:Phase r)(hs:invariant s):validState (project s):=by
  constructor
  · intro e he
    change e∈s.todo.flatMap starEdges++tinyList r++bridgeList r++s.done.flatMap Piece.fill at he
    rcases List.mem_append.mp he with he|he
    · apply initialEdges_positive r e
      unfold initialEdges
      rcases List.mem_append.mp he with he|he
      · rcases List.mem_append.mp he with he|he
        · obtain ⟨g,hg,hge⟩:=List.mem_flatMap.mp he
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨g,List.mem_ofFn.mpr ⟨g,rfl⟩,hge⟩))))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he)))
      · exact List.mem_append.mpr (Or.inr he)
    · obtain ⟨p,hp,hpe⟩:=List.mem_flatMap.mp he
      exact ((hs.2.2.2 p hp).2 e hpe).1
  · intro p hp
    change p∈s.done.reverse.map (fun a=>(center a.g,AC2.spokes a.bs (A a.g))) at hp
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
    exact spokes_valid _ _

lemma pivot_spokes {r:ℕ}(g:Gadget r)(bs:List (V r))(hbs:bs.Perm (canonicalB g))(x:V r→ℝ):
    AC2.pivotEnergy x (center g) (AC2.spokes bs (A g))=AC2Graph.pivotEnergy x g:=by
  have hm:dmass (AC2.spokes bs (A g))=(r:ℝ)+2:=by rw [spokes_mass,hbs.length_eq,canonicalB_length]
  have hf:firstM x (AC2.spokes bs (A g))=2*x (A g)+∑j:Fin r,x (B g j):=by
    unfold firstM
    rw [sumN_perm (AC2.spokes bs (A g)) (AC2.spokes (canonicalB g) (A g)) ((hbs.map bNeighbor).append_right _) (fun a=>a.weight*x a.vertex)]
    unfold AC2.spokes canonicalB sumN
    simp [List.map_map,List.map_ofFn,List.sum_ofFn,Function.comp_def,bNeighbor,aNeighbor]
    ring
  unfold AC2.pivotEnergy AC2Graph.pivotEnergy
  rw [hm,hf]

lemma test_other_center {r:ℕ}(g h:Gadget r)(hne:h≠g):test g (center h)=0:=by simp [test,center,A,leaf,hne]
lemma test_other_leaf {r:ℕ}(g h:Gadget r)(i:NC r)(hne:h≠g):test g (leaf h i)=0:=by simp [test_leaf,hne]
lemma other_pivot_zero {r:ℕ}(g h:Gadget r)(hne:h≠g):AC2Graph.pivotEnergy (test g) h=0:=by
  unfold AC2Graph.pivotEnergy
  have hA:test g (A h)=0:=test_other_leaf g h _ hne
  have hB (j:Fin r):test g (B h j)=0:=test_other_leaf g h _ hne
  simp [test_other_center g h hne,hA,hB]

lemma test_all_pivots_zero {r:ℕ}(s:Phase r)(hs:invariant s)(g:Gadget r):
    factorEnergy (project s) (test g)=0:=by
  unfold factorEnergy project
  simp only [List.map_map,Function.comp_def]
  have he (p:Piece r)(hp:p∈s.done.reverse):
      AC2.pivotEnergy (test g) (center p.g) (AC2.spokes p.bs (A p.g))=0:=by
    rw [pivot_spokes p.g p.bs ((hs.2.2.2 p (List.mem_reverse.mp hp)).1)]
    by_cases h:p.g=g
    · rw [h,bad_pivot_zero]
    · exact other_pivot_zero g p.g h
  have hh:s.done.reverse.map (fun p=>AC2.pivotEnergy (test g) (center p.g) (AC2.spokes p.bs (A p.g)))=s.done.reverse.map (fun _=>0):=by
    apply List.map_congr_left
    exact he
  rw [hh];simp

lemma other_fill_zero {r:ℕ}(g:Gadget r)(p:Piece r)(hp:goodPiece p)(hne:p.g≠g):
    energy (test g) p.fill=0:=by
  unfold energy
  have h:p.fill.map (edgeEnergy (test g))=p.fill.map (fun _=>0):=by
    apply List.map_congr_left
    intro e he
    obtain ⟨hw,⟨i,hi⟩,⟨j,hj⟩⟩:=hp.2 e he
    unfold edgeEnergy
    rw [hi,hj,test_other_leaf g p.g i hne,test_other_leaf g p.g j hne]
    ring
  rw [h];simp

lemma fill_selected {r:ℕ}(ps:List (Piece r))(hn:(ps.map Piece.g).Nodup)
    (h:∀p∈ps,goodPiece p)(p:Piece r)(hp:p∈ps):
    energy (test p.g) (ps.flatMap Piece.fill)=energy (test p.g) p.fill:=by
  induction ps with
  |nil=>contradiction
  |cons a ps ih=>
    obtain ⟨ha,ht⟩:=List.nodup_cons.mp hn
    rw [List.flatMap_cons,energy_append]
    rcases List.mem_cons.mp hp with he|hp
    · subst a
      have hz:energy (test p.g) (ps.flatMap Piece.fill)=0:=by
        rw [energy_flatMap]
        have heq:ps.map (fun z=>energy (test p.g) z.fill)=ps.map (fun _=>0):=by
          apply List.map_congr_left
          intro z hz
          apply other_fill_zero p.g z (h z (by simp [hz]))
          intro hzg;exact ha (List.mem_map.mpr ⟨z,hz,hzg⟩)
        rw [heq];simp
      rw [hz,add_zero]
    · have hne:a.g≠p.g:=fun he=>ha (List.mem_map.mpr ⟨p,hp,he.symm⟩)
      rw [other_fill_zero p.g a (h a (by simp)) hne,zero_add,ih ht (fun z hz=>h z (by simp [hz])) hp]

theorem actual_bad_witness {r:ℕ}(hr:2≤r)(s:Phase r)(hs:invariant s)(hn:s.todo=[])(hbad:bad s):
    ∃g:Gadget r,1≤originalEnergy (test g)∧totalEnergy (project s) (test g)≤3/(r:ℝ):=by
  obtain ⟨p,hp,he⟩:=hbad
  refine ⟨p.g,original_test_energy_ge_one hr p.g,?_⟩
  unfold totalEnergy
  rw [test_all_pivots_zero s hs p.g,add_zero]
  unfold project
  simp only
  rw [hn,List.flatMap_nil,List.nil_append,energy_append,energy_append]
  unfold tinyList bridgeList
  rw [tinyEdges_energy,bridgeEdges_energy,
    fill_selected s.done hs.2.1 hs.2.2.2 p hp,he]
  have hh:=residual_small (show 1≤r by omega) p.g
  linarith

lemma factor_contains_pivot {r:ℕ}(s:Phase r)(hs:invariant s)(p:Piece r)(hp:p∈s.done)(x:V r→ℝ):
    AC2Graph.pivotEnergy x p.g≤factorEnergy (project s) x:=by
  rw [←pivot_spokes p.g p.bs ((hs.2.2.2 p hp).1)]
  unfold factorEnergy project
  simp only [List.map_map,Function.comp_def]
  apply List.single_le_sum
  · intro v hv
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hv
    exact pivot_nonneg _ _ _ (spokes_valid _ _)
  · exact List.mem_map.mpr ⟨p,List.mem_reverse.mpr hp,rfl⟩

theorem actual_anchor_witness {r:ℕ}(s:Phase r)(hs:invariant s)(hbad:bad s):
    ∃g:Gadget r,0<originalEnergy (anchor g)∧originalEnergy (anchor g)≤factorEnergy (project s) (anchor g):=by
  obtain ⟨p,hp,he⟩:=hbad
  refine ⟨p.g,?_,?_⟩
  · rw [anchor_original_eq];positivity
  · rw [anchor_original_eq,←anchor_pivot_eq]
    exact factor_contains_pivot s hs p hp (anchor p.g)

#print axioms group_policy_perm
#print axioms phaseStep_actual
#print axioms project_valid
#print axioms actual_bad_witness
#print axioms actual_anchor_witness
end
end AC2Projection
