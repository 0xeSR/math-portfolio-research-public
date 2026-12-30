import AC2Graph
import AC2Global
open Finset
namespace AC2GraphBridge
open AC2 AC2Graph
noncomputable section
set_option maxHeartbeats 1000000

def splitPair {V:Type*}(u v:V)(w:ℝ):List (AC2.Edge V):=
  [⟨u,v,w/2⟩,⟨u,v,w/2⟩]

lemma splitPair_energy {V:Type*}(u v:V)(w:ℝ)(x:V→ℝ):
    AC2.energy x (splitPair u v w)=w*(x u-x v)^2:=by
  simp [splitPair,AC2.energy,AC2.edgeEnergy]
  ring

lemma splitPair_pos {V:Type*}(u v:V)(w:ℝ)(hw:0<w):AC2.positiveEdges (splitPair u v w):=by
  intro e he
  simp [splitPair] at he
  subst e
  positivity

lemma splitPair_ends {V:Type*}(u v:V)(w:ℝ)(e:AC2.Edge V)(he:e∈splitPair u v w):
    e.left=u∧e.right=v:=by simp [splitPair] at he;subst e;exact ⟨rfl,rfl⟩

lemma energy_flatMap {V α:Type*}(x:V→ℝ)(l:List α)(f:α→List (AC2.Edge V)):
    AC2.energy x (l.flatMap f)=(l.map (fun a=>AC2.energy x (f a))).sum:=by
  induction l with
  |nil=>rfl
  |cons a l ih=>simp only [List.flatMap_cons,AC2.energy_append,List.map_cons,List.sum_cons,ih]

lemma sum_univ_toList {α:Type*}[Fintype α](f:α→ℝ):
    ((univ:Finset α).toList.map f).sum=∑ a:α,f a:=by
  classical
  conv_rhs=>rw [←(univ:Finset α).toList_toFinset,List.sum_toFinset _ (univ:Finset α).nodup_toList]

def rawBs {r:ℕ}(g:Gadget r):List (V r):=List.ofFn (B g)
def badBs {r:ℕ}(g:Gadget r):List (V r):=(rawBs g).reverse
lemma badBs_length {r:ℕ}(g:Gadget r):(badBs g).length=r:=by simp [badBs,rawBs]
lemma rawBs_nodup {r:ℕ}(g:Gadget r):(rawBs g).Nodup:=by
  apply List.nodup_ofFn_ofInjective
  intro a b h
  apply Fin.ext
  have hh:=congrArg Prod.snd h
  simp [B,leaf] at hh
  omega
lemma rawBs_mem {r:ℕ}(g:Gadget r)(b:V r)(hb:b∈rawBs g):∃j:Fin r,b=B g j:=by
  obtain ⟨j,hj⟩:=List.mem_ofFn.mp hb
  exact ⟨j,hj.symm⟩
lemma badBs_zero {r:ℕ}(g:Gadget r)(b:V r)(hb:b∈badBs g):test g b=0:=by
  obtain ⟨j,rfl⟩:=rawBs_mem g b (by simpa [badBs] using hb)
  exact test_B g j
lemma rawBs_A_notmem {r:ℕ}(g:Gadget r):A g∉rawBs g:=by
  intro ha
  obtain ⟨j,hj⟩:=rawBs_mem g _ ha
  have h:=congrArg Prod.snd hj
  simp [A,B,leaf] at h

def bEdges {V:Type*}(v:V)(bs:List V):List (AC2.Edge V):=
  bs.flatMap (fun b=>splitPair v b 1)
def starEdges {r:ℕ}(g:Gadget r):List (AC2.Edge (V r)):=
  splitPair (center g) (A g) 2++bEdges (center g) (rawBs g)

def cliqueEdges {r:ℕ}(a:CliqueLabels r):List (AC2.Edge (V r)):=
  splitPair (leaf a.1 a.2.val.1) (leaf a.1 a.2.val.2) (eps r)
def bridgeEdges {r:ℕ}(a:BridgeLabels r):List (AC2.Edge (V r)):=
  splitPair (booster (bridgeStart a)) (booster (bridgeEnd a)) 1

def originalEdge {r:ℕ}:EdgeLabels r→AC2.Edge (V r)
  | .inl (g,.inl _) => ⟨center g,A g,2⟩
  | .inl (g,.inr j) => ⟨center g,B g j,1⟩
  | .inr (.inl a) => ⟨leaf a.1 a.2.val.1,leaf a.1 a.2.val.2,eps r⟩
  | .inr (.inr a) => ⟨booster (bridgeStart a),booster (bridgeEnd a),1⟩
def split2 {V:Type*}(e:AC2.Edge V):List (AC2.Edge V):=splitPair e.left e.right e.weight

def gadgetList (r:ℕ):List (Gadget r):=List.ofFn id

def initialEdges (r:ℕ):List (AC2.Edge (V r)):=
  ((gadgetList r).flatMap starEdges)++
   ((univ:Finset (CliqueLabels r)).toList.flatMap cliqueEdges)++
   ((univ:Finset (BridgeLabels r)).toList.flatMap bridgeEdges)

lemma starEdges_energy {r:ℕ}(g:Gadget r)(x:V r→ℝ):
    AC2.energy x (starEdges g)=starEnergy x g:=by
  unfold starEdges starEnergy bEdges rawBs
  rw [AC2.energy_append,splitPair_energy,energy_flatMap]
  simp_rw [splitPair_energy,one_mul]
  simp [List.map_ofFn,List.sum_ofFn,Function.comp_def]

lemma tinyEdges_energy {r:ℕ}(x:V r→ℝ):
    AC2.energy x ((univ:Finset (CliqueLabels r)).toList.flatMap cliqueEdges)=tinyEnergy x:=by
  rw [energy_flatMap,sum_univ_toList]
  unfold tinyEnergy cliqueEdges
  simp_rw [splitPair_energy]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro g _
  let f:NC r×NC r→ℝ:=fun q=>eps r*(x (leaf g q.1)-x (leaf g q.2))^2
  change (∑ q:{q:NC r×NC r//q.1<q.2},f q.val)=_
  rw [←Finset.sum_subtype (univ.filter (fun q:NC r×NC r=>q.1<q.2))
      (by intro q;simp) f,Finset.sum_filter,Fintype.sum_prod_type]

lemma bridgeEdges_energy {r:ℕ}(x:V r→ℝ):
    AC2.energy x ((univ:Finset (BridgeLabels r)).toList.flatMap bridgeEdges)=bridgeEnergy x:=by
  rw [energy_flatMap,sum_univ_toList]
  unfold bridgeEnergy bridgeEdges
  simp_rw [splitPair_energy,one_mul]

theorem actual_initial_energy {r:ℕ}(x:V r→ℝ):
    AC2.energy x (initialEdges r)=originalEnergy x:=by
  unfold initialEdges originalEnergy
  rw [AC2.energy_append,AC2.energy_append,tinyEdges_energy,bridgeEdges_energy,energy_flatMap]
  simp_rw [starEdges_energy]
  simp [gadgetList,List.map_ofFn,List.sum_ofFn,Function.comp_def]

lemma group_append_outside_left {V:Type*}(v:V)(a b:List (AC2.Edge V))
    (h:∀e∈a,¬AC2.touch v e):AC2.group v (a++b)=AC2.group v b:=by
  induction a with
  |nil=>rfl
  |cons e a ih=>simp [AC2.group,h e (by simp),ih (fun f hf=>h f (by simp [hf]))]

lemma group_append_outside_right {V:Type*}(v:V)(a b:List (AC2.Edge V))
    (h:∀e∈b,¬AC2.touch v e):AC2.group v (a++b)=AC2.group v a:=by
  induction a with
  |nil=>simpa using group_append_outside_left v b [] h
  |cons e a ih=>simp [AC2.group,ih]

lemma group_outside_other {V:Type*}(v w:V)(es:List (AC2.Edge V))
    (h:∀e∈es,AC2.touch v e→¬AC2.touch w e):
    AC2.group v (AC2.outsideEdges w es)=AC2.group v es:=by
  induction es with
  |nil=>rfl
  |cons e es ih=>
    have hh:=ih (fun f hf=>h f (by simp [hf]))
    by_cases hw:AC2.touch w e
    · have hv:¬AC2.touch v e:=fun he=>h e (by simp) he hw
      simp [AC2.outsideEdges,AC2.group,hw,hv,hh]
    · simp [AC2.outsideEdges,AC2.group,hw,hh]

lemma addNeighbor_twice {V:Type*}(b:V)(w:ℝ)(ns:List (AC2.Neighbor V))
    (h:∀a∈ns,a.vertex≠b):
    AC2.addNeighbor b (w/2) (AC2.addNeighbor b (w/2) ns)=ns++[⟨b,w,2⟩]:=by
  induction ns with
  |nil=>simp [AC2.addNeighbor]
  |cons a ns ih=>
    simp [AC2.addNeighbor,h a (by simp),ih (fun e he=>h e (by simp [he]))]

lemma group_splitPair {V:Type*}(v b:V)(w:ℝ)(es:List (AC2.Edge V)):
    AC2.group v (splitPair v b w++es)=
      AC2.addNeighbor b (w/2) (AC2.addNeighbor b (w/2) (AC2.group v es)):=by
  simp [splitPair,AC2.group,AC2.touch,AC2.other]

lemma group_bEdges {V:Type*}(v:V)(bs:List V)(h:bs.Nodup):
    AC2.group v (bEdges v bs)=bs.reverse.map AC2.bNeighbor:=by
  induction bs with
  |nil=>rfl
  |cons b bs ih=>
    obtain ⟨hnot,hnodup⟩:=List.nodup_cons.mp h
    unfold bEdges
    rw [List.flatMap_cons,group_splitPair]
    change AC2.addNeighbor b (1/2) (AC2.addNeighbor b (1/2) (AC2.group v (bEdges v bs)))=_
    rw [ih hnodup,addNeighbor_twice]
    · simp [AC2.bNeighbor,List.reverse_cons]
    · intro a ha
      obtain ⟨b',hb',rfl⟩:=List.mem_map.mp ha
      simp [AC2.bNeighbor]
      exact fun he=>hnot (by simpa [he] using hb')

theorem group_star_exact {r:ℕ}(g:Gadget r):
    AC2.group (center g) (starEdges g)=AC2.spokes (badBs g) (A g):=by
  unfold starEdges
  rw [group_splitPair,group_bEdges _ _ (rawBs_nodup g),addNeighbor_twice]
  · rfl
  · intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    simp [AC2.bNeighbor]
    exact fun he=>rawBs_A_notmem g (by simpa [he] using hb)

lemma clique_no_center {r:ℕ}(g:Gadget r)(e:AC2.Edge (V r))
    (he:e∈(univ:Finset (CliqueLabels r)).toList.flatMap cliqueEdges):¬AC2.touch (center g) e:=by
  obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp he
  obtain ⟨hl,hr⟩:=splitPair_ends _ _ _ _ ha
  simp [AC2.touch,hl,hr,leaf,center]
lemma bridge_no_center {r:ℕ}(g:Gadget r)(e:AC2.Edge (V r))
    (he:e∈(univ:Finset (BridgeLabels r)).toList.flatMap bridgeEdges):¬AC2.touch (center g) e:=by
  obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp he
  obtain ⟨hl,hr⟩:=splitPair_ends _ _ _ _ ha
  simp [AC2.touch,hl,hr,booster,leaf,center]
lemma other_star_no_center {r:ℕ}(g h:Gadget r)(hne:h≠g)(e:AC2.Edge (V r))
    (he:e∈starEdges h):¬AC2.touch (center g) e:=by
  rcases List.mem_append.mp he with he|he
  · obtain ⟨hl,hr⟩:=splitPair_ends _ _ _ _ he
    simp [AC2.touch,hl,hr,center,A,leaf,hne]
  · obtain ⟨b,hb,heb⟩:=List.mem_flatMap.mp he
    obtain ⟨j,rfl⟩:=rawBs_mem h b hb
    obtain ⟨hl,hr⟩:=splitPair_ends _ _ _ _ heb
    simp [AC2.touch,hl,hr,center,B,leaf,hne]

lemma group_gadget_list {r:ℕ}(g:Gadget r)(ls:List (Gadget r))(hn:ls.Nodup)(hg:g∈ls):
    AC2.group (center g) (ls.flatMap starEdges)=AC2.group (center g) (starEdges g):=by
  induction ls with
  |nil=>contradiction
  |cons h ls ih=>
    obtain ⟨hnot,hnodup⟩:=List.nodup_cons.mp hn
    by_cases he:h=g
    · subst h
      rw [List.flatMap_cons,group_append_outside_right]
      intro e he
      obtain ⟨h,hh,he⟩:=List.mem_flatMap.mp he
      exact other_star_no_center g h (fun he=>hnot (he ▸ hh)) e he
    · have hgm:g∈ls:=by rcases List.mem_cons.mp hg with e|e;exact (he e.symm).elim;exact e
      rw [List.flatMap_cons,group_append_outside_left _ _ _ (other_star_no_center g h he),ih hnodup hgm]

theorem group_initial_exact {r:ℕ}(g:Gadget r):
    AC2.group (center g) (initialEdges r)=AC2.spokes (badBs g) (A g):=by
  unfold initialEdges
  rw [group_append_outside_right _ _ _ (bridge_no_center g),
      group_append_outside_right _ _ _ (clique_no_center g)]
  have hn:(gadgetList r).Nodup:=List.nodup_ofFn_ofInjective Function.injective_id
  have hg:g∈gadgetList r:=List.mem_ofFn.mpr ⟨g,rfl⟩
  rw [group_gadget_list g (gadgetList r) hn hg,group_star_exact]

theorem initialEdges_positive (r:ℕ):AC2.positiveEdges (initialEdges r):=by
  intro e he
  rw [initialEdges] at he
  rcases List.mem_append.mp he with he|he
  · rcases List.mem_append.mp he with he|he
    · obtain ⟨g,hg,he⟩:=List.mem_flatMap.mp he
      rcases List.mem_append.mp he with he|he
      · exact splitPair_pos _ _ _ (by norm_num) _ he
      · obtain ⟨b,hb,he⟩:=List.mem_flatMap.mp he
        exact splitPair_pos _ _ _ (by norm_num) _ he
    · obtain ⟨a,ha,he⟩:=List.mem_flatMap.mp he
      exact splitPair_pos _ _ _ (eps_pos r) _ he
  · obtain ⟨a,ha,he⟩:=List.mem_flatMap.mp he
    exact splitPair_pos _ _ _ (by norm_num) _ he

lemma flatMap_len_const {α β:Type*}(ls:List α)(f:α→List β)(c:ℕ)
    (h:∀ a∈ls,(f a).length=c):(ls.flatMap f).length=ls.length*c:=by
  induction ls with
  |nil=>simp
  |cons a ls ih=>
    rw [List.flatMap_cons,List.length_append,h a (by simp),ih (fun b hb=>h b (by simp [hb]))]
    simp [Nat.add_mul,add_comm]

lemma starEdges_length {r:ℕ}(g:Gadget r):(starEdges g).length=2*(r+1):=by
  unfold starEdges bEdges
  rw [List.length_append,flatMap_len_const _ _ 2 (fun b _=>rfl)]
  simp [splitPair,rawBs,Nat.mul_add,add_comm,mul_comm]
  omega

theorem actual_edge_count_bound (r:ℕ)(hr:1≤r):(initialEdges r).length≤1280*r^6:=by
  unfold initialEdges
  rw [List.length_append,List.length_append,
    flatMap_len_const _ _ (2*(r+1)) (fun g _=>starEdges_length g),
    flatMap_len_const _ _ 2 (fun a _=>rfl),
    flatMap_len_const _ _ 2 (fun a _=>rfl)]
  have h:=edge_count_bound r hr
  unfold edgeCount at h
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at h
  simp only [gadgetList,List.length_ofFn,Finset.length_toList,card_univ,Fintype.card_fin,Fintype.card_prod]
  nlinarith

#print axioms actual_edge_count_bound
#print axioms actual_initial_energy
#print axioms group_star_exact
#print axioms group_initial_exact
#print axioms group_outside_other
#print axioms initialEdges_positive
end
end AC2GraphBridge
