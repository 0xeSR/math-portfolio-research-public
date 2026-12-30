import GilbertRail
namespace GilbertRailWidth
open GilbertRail
def railBit (r:Bool):Nat:=if r then 1 else 0
def vertexCode {n:Nat}:V n→Nat
 | .s=>0
 | .t=>1
 | .p r i=>2+6*i.val+railBit r
 | .m r i=>4+6*i.val+railBit r
 | .q r i=>6+6*i.val+railBit r
theorem vertex_code_bound {n:Nat}(v:V n):vertexCode v<6*(n+1)+2:=by
  cases v <;> simp [vertexCode,railBit] <;> try split <;> omega
theorem vertex_code_injective {n:Nat}(v w:V n)(h:vertexCode v=vertexCode w):v=w:=by
  cases v <;> cases w <;> simp [vertexCode,railBit,Fin.ext_iff] at h ⊢ <;> grind
def pLabel (r:Bool)(i:Nat):Nat:=4*i+1+railBit r
def qLabel (r:Bool)(i:Nat):Nat:=pLabel r i+2
def label {n:Nat}:V n→Option Nat
 | .s=>some 0
 | .p r i=>some (pLabel r i)
 | .q r i=>some (qLabel r i)
 | _=>none
def spineBag {n:Nat}(j:Nat)(v:V n):Prop:=v=V.t∨∃l,label v=some l∧j≤l∧l≤j+2
def pathBag {n:Nat}(j:Nat)(v:V n):Prop:=spineBag j v∨∃r i,v=V.m r i∧j=pLabel r i
def pendantBag {n:Nat}(r:Bool)(i:Fin (n+1))(v:V n):Prop:=v=V.p r i∨v=V.m r i∨v=V.q r i
def pathCode {n:Nat}(j:Nat)(v:V n):Nat:=
 match v with
 | .t=>0
 | .s=>1
 | .p r i=>pLabel r i-j+1
 | .q r i=>qLabel r i-j+1
 | .m _ _=>4
theorem label_injective {n:Nat}(v w:V n)(l:Nat)(hv:label v=some l)(hw:label w=some l):v=w:=by
  cases v <;> cases w <;> simp [label,pLabel,qLabel,railBit,Fin.ext_iff] at * <;> grind
theorem pLabel_injective {n:Nat}(r s:Bool)(i k:Fin (n+1))(h:pLabel r i=pLabel s k):r=s∧i=k:=by
  unfold pLabel railBit at h
  cases r <;> cases s <;> simp [Fin.ext_iff] at * <;> omega
theorem pathCode_bound {n:Nat}(j:Nat)(v:V n)(h:pathBag j v):pathCode j v<5:=by
  rcases h with h|h
  · rcases h with rfl|⟨l,h1,h2,h3⟩
    · simp [pathCode]
    · cases v <;> simp [label,pathCode] at * <;> omega
  · obtain ⟨r,i,rfl,_⟩:=h
    simp [pathCode]
theorem spineCode_bound {n:Nat}(j:Nat)(v:V n)(h:spineBag j v):pathCode j v<4:=by
  rcases h with rfl|⟨l,h1,h2,h3⟩
  · simp [pathCode]
  · cases v <;> simp [label,pathCode] at * <;> omega
theorem pathCode_injective {n:Nat}(j:Nat)(v w:V n)(hv:pathBag j v)(hw:pathBag j w)(he:pathCode j v=pathCode j w):v=w:=by
  rcases hv with hv|hv <;> rcases hw with hw|hw
  · rcases hv with rfl|⟨l,hl,hj1,hj2⟩ <;> rcases hw with heq|⟨k,hk,hj3,hj4⟩
    · exact heq.symm
    · cases w <;> simp [label,pathCode] at * <;> omega
    · subst w;cases v <;> simp [label,pathCode] at * <;> omega
    · have hvcode:pathCode j v=l-j+1:=by cases v <;> simp [label,pathCode] at * <;> omega
      have hwcode:pathCode j w=k-j+1:=by cases w <;> simp [label,pathCode] at * <;> omega
      have hkl:l=k:=by omega
      exact label_injective v w l hl (by rw [hkl];exact hk)
  · obtain ⟨r,i,rfl,_⟩:=hw
    have hh:=spineCode_bound j v hv
    change pathCode j v=4 at he
    omega
  · obtain ⟨r,i,rfl,_⟩:=hv
    have hh:=spineCode_bound j w hw
    change 4=pathCode j w at he
    omega
  · obtain ⟨r,i,rfl,hi⟩:=hv
    obtain ⟨s,k,rfl,hk⟩:=hw
    have hh:pLabel r i=pLabel s k:=by omega
    obtain ⟨hrs,hik⟩:=pLabel_injective r s i k hh
    subst s;subst k;rfl
theorem path_width_at_most_four {n:Nat}(j:Nat):
    ∃c:{v:V n // pathBag j v}→Fin 5,∀v w,c v=c w→v=w:=by
  refine ⟨fun v=>⟨pathCode j v.val,pathCode_bound j v.val v.property⟩,?_⟩
  intro v w he
  apply Subtype.ext
  exact pathCode_injective j v.val w.val v.property w.property (congrArg Fin.val he)
theorem spine_width_at_most_three {n:Nat}(j:Nat):
    ∃c:{v:V n // spineBag j v}→Fin 4,∀v w,c v=c w→v=w:=by
  refine ⟨fun v=>⟨pathCode j v.val,spineCode_bound j v.val v.property⟩,?_⟩
  intro v w he
  apply Subtype.ext
  exact pathCode_injective j v.val w.val (Or.inl v.property) (Or.inl w.property) (congrArg Fin.val he)
theorem path_interval {n:Nat}(v:V n)(j k l:Nat)(hjk:j≤k)(hkl:k≤l)(hj:pathBag j v)(hl:pathBag l v):pathBag k v:=by
  cases v <;> simp [pathBag,spineBag,label,pLabel,qLabel] at * <;> grind
def last (n:Nat):Nat:=4*(n+1)
theorem pLabel_bound {n:Nat}(r:Bool)(i:Fin (n+1)):pLabel r i≤last n:=by
  cases r <;> simp [pLabel,railBit,last] <;> omega
theorem qLabel_bound {n:Nat}(r:Bool)(i:Fin (n+1)):qLabel r i≤last n:=by
  cases r <;> simp [qLabel,pLabel,railBit,last] <;> omega
theorem spineP {n:Nat}(r:Bool)(i:Fin (n+1)):spineBag (pLabel r i) (V.p r i):=by
  exact Or.inr ⟨_,rfl,by omega,by omega⟩
theorem spineQ {n:Nat}(r:Bool)(i:Fin (n+1)):spineBag (pLabel r i) (V.q r i):=by
  exact Or.inr ⟨_,rfl,by unfold qLabel;omega,by unfold qLabel;omega⟩
theorem path_vertex_coverage {n:Nat}(v:V n):∃j≤last n,pathBag j v:=by
  cases v with
  | s=>exact ⟨0,by omega,Or.inl (Or.inr ⟨0,rfl,by omega,by omega⟩)⟩
  | t=>exact ⟨0,by omega,Or.inl (Or.inl rfl)⟩
  | p r i=>exact ⟨pLabel r i,pLabel_bound r i,Or.inl (spineP r i)⟩
  | q r i=>exact ⟨pLabel r i,pLabel_bound r i,Or.inl (spineQ r i)⟩
  | m r i=>exact ⟨pLabel r i,pLabel_bound r i,Or.inr ⟨r,i,rfl,rfl⟩⟩
theorem path_edge_coverage {n:Nat}(e:E n):
    ∃j≤last n,pathBag j (endpoints e).1∧pathBag j (endpoints e).2:=by
  cases e with
  | terminal =>
    exact ⟨0,by omega,Or.inl (Or.inr ⟨0,rfl,by omega,by omega⟩),Or.inl (Or.inl rfl)⟩
  | lead r =>
    refine ⟨0,by omega,Or.inl (Or.inr ⟨0,rfl,by omega,by omega⟩),Or.inl (Or.inr ⟨pLabel r 0,rfl,by omega,?_⟩)⟩
    cases r <;> decide
  | tail r =>
    exact ⟨pLabel r n,pLabel_bound r (lstStage n),Or.inl (spineQ r (lstStage n)),Or.inl (Or.inl rfl)⟩
  | short r i =>
    exact ⟨pLabel r i,pLabel_bound r i,Or.inl (spineP r i),Or.inl (spineQ r i)⟩
  | det1 r i =>
    exact ⟨pLabel r i,pLabel_bound r i,Or.inl (spineP r i),Or.inr ⟨r,i,rfl,rfl⟩⟩
  | det2 r i =>
    exact ⟨pLabel r i,pLabel_bound r i,Or.inr ⟨r,i,rfl,rfl⟩,Or.inl (spineQ r i)⟩
  | rungP i =>
    refine ⟨pLabel false i,pLabel_bound false i,Or.inl (spineP false i),Or.inl (Or.inr ⟨pLabel true i,rfl,?_,?_⟩)⟩ <;> simp [pLabel,railBit] <;> omega
  | rungQ i =>
    refine ⟨qLabel false i,qLabel_bound false i,Or.inl (Or.inr ⟨qLabel false i,rfl,by omega,by omega⟩),Or.inl (Or.inr ⟨qLabel true i,rfl,?_,?_⟩)⟩ <;> simp [qLabel,pLabel,railBit] <;> omega
  | link r i =>
    refine ⟨qLabel r i,qLabel_bound r (stage0 i),Or.inl (Or.inr ⟨qLabel r i,rfl,by omega,by omega⟩),Or.inl (Or.inr ⟨pLabel r (i.val+1),rfl,?_,?_⟩)⟩ <;> simp [qLabel,pLabel] <;> omega
theorem spine_interval {n:Nat}(v:V n)(j k l:Nat)(hjk:j≤k)(hkl:k≤l)(hj:spineBag j v)(hl:spineBag l v):spineBag k v:=by
  rcases hj with ht|⟨a,ha,haj,hal⟩
  · exact Or.inl ht
  · rcases hl with ht|⟨b,hb,hbl,hbu⟩
    · exact Or.inl ht
    · have he:a=b:=Option.some.inj (ha.symm.trans hb)
      exact Or.inr ⟨a,ha,by omega,by omega⟩
inductive TreeBag (n:Nat) where
 | spine (j:Fin (last n+1))
 | pendant (r:Bool)(i:Fin (n+1))
 deriving DecidableEq,Repr
def contains {n:Nat}:TreeBag n→V n→Prop
 | .spine j=>spineBag j
 | .pendant r i=>pendantBag r i
def parentSpine {n:Nat}(r:Bool)(i:Fin (n+1)):Fin (last n+1):=⟨pLabel r i,by have:=pLabel_bound r i;omega⟩
def root (n:Nat):TreeBag n:=.spine ⟨0,by omega⟩
def parent {n:Nat}:TreeBag n→Option (TreeBag n)
 | .spine j=>if h:j.val=0 then none else some (.spine ⟨j.val-1,by omega⟩)
 | .pendant r i=>some (.spine (parentSpine r i))
def depth {n:Nat}:TreeBag n→Nat
 | .spine j=>j
 | .pendant r i=>pLabel r i+1
def bagAdjacent {n:Nat}(u v:TreeBag n):Prop:=parent u=some v∨parent v=some u
theorem parent_root {n:Nat}(b:TreeBag n):parent b=none↔b=root n:=by
  cases b with
  | spine j =>
    constructor
    · intro h
      by_cases hj:j.val=0
      · exact congrArg TreeBag.spine (Fin.ext hj)
      · have h' : parent (TreeBag.spine j)=some (TreeBag.spine ⟨j.val-1,by omega⟩):=by
          change (if h:j.val=0 then none else some (TreeBag.spine ⟨j.val-1,by omega⟩))=_
          rw [dif_neg hj]
        rw [h'] at h
        contradiction
    · intro h
      unfold root at h
      have hj: j.val=0:=congrArg Fin.val (TreeBag.spine.inj h)
      change (if h:j.val=0 then none else some (TreeBag.spine ⟨j.val-1,by omega⟩))=none
      rw [dif_pos hj]
  | pendant r i => simp [parent,root]
theorem parent_depth {n:Nat}(b c:TreeBag n)(h:parent b=some c):depth c<depth b:=by
  cases b with
  | spine j =>
    simp [parent] at h
    obtain ⟨h0,rfl⟩:=h
    simp [depth]
    have hh:j.val≠0:=by intro he;apply h0;apply Fin.ext;exact he
    omega
  | pendant r i =>
    simp [parent] at h
    subst c;simp [depth,parentSpine]
theorem pendant_width {n:Nat}(r:Bool)(i:Fin (n+1)):
    ∃c:{v:V n // pendantBag r i v}→Fin 4,∀v w,c v=c w→v=w:=by
  let code:V n→Fin 4:=fun v=>match v with | .p _ _=>0 | .m _ _=>1 | .q _ _=>2 | _=>3
  refine ⟨fun v=>code v.val,?_⟩
  intro v w he
  apply Subtype.ext
  rcases v.property with hp|hm|hq <;> rcases w.property with hp'|hm'|hq'
  all_goals grind
theorem tree_width_at_most_three {n:Nat}(b:TreeBag n):
    ∃c:{v:V n // contains b v}→Fin 4,∀v w,c v=c w→v=w:=by
  cases b with
  | spine j => exact spine_width_at_most_three j
  | pendant r i => exact pendant_width r i
theorem pendant_parent_contains {n:Nat}(r:Bool)(i:Fin (n+1))(v:V n)
    (h:pendantBag r i v)(hn:v≠V.m r i):spineBag (parentSpine r i) v:=by
  rcases h with rfl|rfl|rfl
  · exact spineP r i
  · contradiction
  · exact spineQ r i
theorem no_m_spine {n:Nat}(r:Bool)(i:Fin (n+1))(j:Nat):¬spineBag j (V.m r i):=by simp [spineBag,label]
theorem pendant_unique {n:Nat}(r s:Bool)(i k:Fin (n+1))(v:V n)
    (h:pendantBag r i v)(h':pendantBag s k v):r=s∧i=k:=by
  unfold pendantBag at h h'
  rcases h with rfl|rfl|rfl <;> simp_all
theorem path_nonmid_spine {n:Nat}(j:Nat)(v:V n)(h:pathBag j v)(hm:∀r i,v≠V.m r i):spineBag j v:=by
  rcases h with h|⟨r,i,he,_⟩
  · exact h
  · exact False.elim ((hm r i) he)
theorem tree_vertex_coverage {n:Nat}(v:V n):∃b:TreeBag n,contains b v:=by
  by_cases hm:∃r i,v=V.m r i
  · obtain ⟨r,i,rfl⟩:=hm
    exact ⟨.pendant r i,Or.inr (Or.inl rfl)⟩
  · obtain ⟨j,hj,hv⟩:=path_vertex_coverage v
    exact ⟨.spine ⟨j,by omega⟩,path_nonmid_spine j v hv (fun r i he=>hm ⟨r,i,he⟩)⟩
theorem tree_edge_from_path {n:Nat}(e:E n)
    (h1:∀r i,(endpoints e).1≠V.m r i)(h2:∀r i,(endpoints e).2≠V.m r i):
    ∃b:TreeBag n,contains b (endpoints e).1∧contains b (endpoints e).2:=by
  obtain ⟨j,hj,hv,hw⟩:=path_edge_coverage e
  exact ⟨.spine ⟨j,by omega⟩,path_nonmid_spine j _ hv h1,path_nonmid_spine j _ hw h2⟩
theorem tree_edge_coverage {n:Nat}(e:E n):
    ∃b:TreeBag n,contains b (endpoints e).1∧contains b (endpoints e).2:=by
  cases e with
  | det1 r i=>exact ⟨.pendant r i,Or.inl rfl,Or.inr (Or.inl rfl)⟩
  | det2 r i=>exact ⟨.pendant r i,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
  | _=>apply tree_edge_from_path <;> simp [endpoints]
inductive InBagPath {n:Nat}(v:V n):TreeBag n→TreeBag n→Prop where
 | refl {b}(h:contains b v):InBagPath v b b
 | edge {b c}(ha:bagAdjacent b c)(hb:contains b v)(hc:contains c v):InBagPath v b c
 | trans {b c d}(p:InBagPath v b c)(q:InBagPath v c d):InBagPath v b d
 | symm {b c}(p:InBagPath v b c):InBagPath v c b
theorem consecutive_spine {n:Nat}(j:Nat)(hj:j+1≤last n):
    bagAdjacent (TreeBag.spine (n:=n) ⟨j,by omega⟩) (TreeBag.spine ⟨j+1,by omega⟩):=by
  apply Or.inr
  change (if h:j+1=0 then none else some (TreeBag.spine ⟨j+1-1,by omega⟩))=some (.spine ⟨j,by omega⟩)
  rw [dif_neg (by omega : j+1≠0)]
  congr 2
theorem spine_occurrence_connected {n:Nat}(v:V n)(j k:Fin (last n+1))(hj:spineBag j v)(hk:spineBag k v):
    InBagPath v (.spine j) (.spine k):=by
  have forward:∀(a b:Nat)(ha:a<last n+1)(hb:b<last n+1),a≤b→spineBag a v→spineBag b v→
      InBagPath v (.spine ⟨a,ha⟩) (.spine ⟨b,hb⟩):=by
    intro a b ha hb hab
    induction hab with
    | refl=>intro h _;exact .refl h
    | @step b hab ih =>
      intro hA hB
      have hmid:spineBag b v:=spine_interval v a b (b+1) hab (by omega) hA hB
      have hp:=ih (by omega) hA hmid
      exact .trans hp (.edge (consecutive_spine (n:=n) b (by omega)) hmid hB)
  by_cases h:j.val≤k.val
  · exact forward j k j.isLt k.isLt h hj hk
  · exact .symm (forward k j k.isLt j.isLt (by omega) hk hj)
theorem pendant_attachment {n:Nat}(r:Bool)(i:Fin (n+1)):bagAdjacent (TreeBag.pendant r i) (TreeBag.spine (parentSpine r i)):=Or.inl rfl
theorem tree_occurrence_connected {n:Nat}(v:V n)(b c:TreeBag n)(hb:contains b v)(hc:contains c v):
    InBagPath v b c:=by
  cases b with
  | spine j =>
    cases c with
    | spine k=>exact spine_occurrence_connected v j k hb hc
    | pendant r i =>
      have hmid:v≠V.m r i:=by intro he;subst v;exact no_m_spine r i j hb
      have hp:=pendant_parent_contains r i v hc hmid
      exact .trans (spine_occurrence_connected v j (parentSpine r i) hb hp)
        (.symm (.edge (pendant_attachment r i) hc hp))
  | pendant r i =>
    cases c with
    | spine j =>
      have hmid:v≠V.m r i:=by intro he;subst v;exact no_m_spine r i j hc
      have hp:=pendant_parent_contains r i v hb hmid
      exact .trans (.edge (pendant_attachment r i) hb hp) (spine_occurrence_connected v (parentSpine r i) j hp hc)
    | pendant s k =>
      obtain ⟨h1,h2⟩:=pendant_unique r s i k v hb hc
      subst s;subst k
      exact .refl hb
theorem path_decomposition_certificate (n:Nat):
    (∀v:V n,∃j≤last n,pathBag j v)∧
    (∀e:E n,∃j≤last n,pathBag j (endpoints e).1∧pathBag j (endpoints e).2)∧
    (∀v:V n,∀j k l:Nat,j≤k→k≤l→pathBag j v→pathBag l v→pathBag k v)∧
    (∀j:Nat,∃c:{v:V n // pathBag j v}→Fin 5,∀v w,c v=c w→v=w):=
  ⟨path_vertex_coverage,path_edge_coverage,path_interval,path_width_at_most_four⟩
theorem tree_decomposition_certificate (n:Nat):
    (∀v:V n,∃b:TreeBag n,contains b v)∧
    (∀e:E n,∃b:TreeBag n,contains b (endpoints e).1∧contains b (endpoints e).2)∧
    (∀v:V n,∀b c:TreeBag n,contains b v→contains c v→InBagPath v b c)∧
    (∀b:TreeBag n,∃c:{v:V n // contains b v}→Fin 4,∀v w,c v=c w→v=w)∧
    (∀b:TreeBag n,parent b=none↔b=root n)∧
    (∀b c:TreeBag n,parent b=some c→depth c<depth b):=
  ⟨tree_vertex_coverage,tree_edge_coverage,tree_occurrence_connected,tree_width_at_most_three,parent_root,parent_depth⟩
def decode {n:Nat}(k:Fin (6*(n+1)+2)):V n:=
 if k.val=0 then .s else if k.val=1 then .t else
  let i:Fin (n+1):=⟨(k.val-2)/6,by omega⟩
  match (k.val-2)%6 with
  | 0=>.p false i | 1=>.p true i | 2=>.m false i | 3=>.m true i | 4=>.q false i | _=>.q true i
theorem code_decode {n:Nat}(k:Fin (6*(n+1)+2)):vertexCode (decode k)=k.val:=by
  have hk:=k.isLt
  unfold decode
  split
  · simp_all [vertexCode]
  · split
    · simp_all [vertexCode]
    · split <;> simp [vertexCode,railBit] <;> try omega
      have hlt:=Nat.mod_lt (k.val-2) (show 0<6 by decide)
      have hc:(k.val-2)%6=0∨(k.val-2)%6=1∨(k.val-2)%6=2∨(k.val-2)%6=3∨(k.val-2)%6=4∨(k.val-2)%6=5:=by omega
      rcases hc with h|h|h|h|h|h <;> first | contradiction | omega
theorem vertex_count_exact (n:Nat):
    ∃c:V n→Fin (6*(n+1)+2),(∀v w,c v=c w→v=w)∧(∀k,∃v,c v=k):=by
  refine ⟨fun v=>⟨vertexCode v,vertex_code_bound v⟩,?_,?_⟩
  · intro v w h
    exact vertex_code_injective v w (congrArg Fin.val h)
  · intro k
    exact ⟨decode k,Fin.ext (code_decode k)⟩
inductive BagReach {n:Nat}:TreeBag n→TreeBag n→Prop where
 | refl (b):BagReach b b
 | edge {b c}(h:bagAdjacent b c):BagReach b c
 | trans {b c d}(p:BagReach b c)(q:BagReach c d):BagReach b d
 | symm {b c}(p:BagReach b c):BagReach c b
theorem parent_reaches_root {n:Nat}(b:TreeBag n):BagReach b (root n):=by
  generalize h:depth b=d
  induction d using Nat.strongRecOn generalizing b with
  | ind d ih =>
    cases hp:parent b with
    | none=>have he:=(parent_root b).mp hp;subst b;exact .refl _
    | some c =>
      have hd:=parent_depth b c hp
      exact .trans (.edge (Or.inl hp)) (ih (depth c) (by omega) c rfl)
theorem bag_graph_connected {n:Nat}(b c:TreeBag n):BagReach b c:=
  .trans (parent_reaches_root b) (.symm (parent_reaches_root c))
theorem adjacent_different_depth {n:Nat}(b c:TreeBag n)(h:bagAdjacent b c):depth b≠depth c:=by
  rcases h with h|h
  · have hh:=parent_depth b c h;omega
  · have hh:=parent_depth c b h;omega
theorem unique_lower_neighbor {n:Nat}(b c d:TreeBag n)(hc:bagAdjacent b c)(hd:bagAdjacent b d)
    (hcl:depth c<depth b)(hdl:depth d<depth b):c=d:=by
  have hp:parent b=some c:=by
    rcases hc with h|h
    · exact h
    · have hcontra:=parent_depth c b h;omega
  have hq:parent b=some d:=by
    rcases hd with h|h
    · exact h
    · have hcontra:=parent_depth d b h;omega
  exact Option.some.inj (hp.symm.trans hq)
theorem finite_argmax (k:Nat)(hk:0<k)(f:Fin k→Nat):∃i:Fin k,∀j:Fin k,f j≤f i:=by
  induction k with
  | zero=>omega
  | succ k ih =>
    by_cases h:k=0
    · subst k
      refine ⟨⟨0,by omega⟩,?_⟩
      intro j
      have he:j=⟨0,by omega⟩:=Fin.ext (by omega)
      rw [he]
      exact Nat.le_refl _
    · let f':Fin k→Nat:=fun i=>f ⟨i.val,by omega⟩
      obtain ⟨i,hi⟩:=ih (by omega) f'
      let q:Fin (k+1):=⟨i.val,by omega⟩
      let z:Fin (k+1):=⟨k,by omega⟩
      by_cases hq:f z≤f q
      · refine ⟨q,?_⟩
        intro j
        by_cases hj:j.val=k
        · have he:j=z:=Fin.ext hj
          rw [he];exact hq
        · exact hi ⟨j.val,by omega⟩
      · refine ⟨z,?_⟩
        intro j
        by_cases hj:j.val=k
        · have he:j=z:=Fin.ext hj
          rw [he]
          exact Nat.le_refl _
        · have h1:f j≤f q:=hi ⟨j.val,by omega⟩
          omega
def nextC {k:Nat}(i:Fin k):Fin k:=if h:i.val+1<k then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
def prevC {k:Nat}(i:Fin k):Fin k:=if h:i.val=0 then ⟨k-1,by omega⟩ else ⟨i.val-1,by omega⟩
theorem next_prev {k:Nat}(i:Fin k):nextC (prevC i)=i:=by
  have hi:=i.isLt
  by_cases hz:i.val=0
  · have hp:prevC i=⟨k-1,by omega⟩:=by unfold prevC;rw [dif_pos hz]
    rw [hp]
    have hh:¬(⟨k-1,by omega⟩:Fin k).val+1<k:=by change ¬ k-1+1<k;omega
    unfold nextC
    rw [dif_neg hh]
    apply Fin.ext
    change 0=i.val
    exact hz.symm
  · have hp:prevC i=⟨i.val-1,by omega⟩:=by unfold prevC;rw [dif_neg hz]
    rw [hp]
    have hh:(⟨i.val-1,by omega⟩:Fin k).val+1<k:=by change i.val-1+1<k;omega
    unfold nextC
    rw [dif_pos hh]
    apply Fin.ext
    change i.val-1+1=i.val
    omega
theorem neighbors_different {k:Nat}(hk:3≤k)(i:Fin k):prevC i≠nextC i:=by
  intro he
  have hv:=congrArg Fin.val he
  unfold prevC nextC at hv
  split at hv <;> split at hv <;> simp at hv <;> omega
theorem bag_graph_no_simple_cycle {n k:Nat}(hk:3≤k)(f:Fin k→TreeBag n)
    (hinj:∀i j,f i=f j→i=j)(hadj:∀i,bagAdjacent (f i) (f (nextC i))):False:=by
  obtain ⟨i,hi⟩:=finite_argmax k (by omega) (fun j=>depth (f j))
  have hc:bagAdjacent (f i) (f (prevC i)):=by
    have hp:=hadj (prevC i)
    rw [next_prev] at hp
    exact hp.elim Or.inr Or.inl
  have hd:=hadj i
  have hcl:=hi (prevC i)
  have hdl:=hi (nextC i)
  have hcne:=adjacent_different_depth _ _ hc
  have hdne:=adjacent_different_depth _ _ hd
  have heq:=unique_lower_neighbor _ _ _ hc hd (by omega) (by omega)
  exact neighbors_different hk i (hinj _ _ heq)
section Weight
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pref_constant (x:Nat→K)(k:Nat):pref x (fun _=>false) false k=total k x:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [pref_succ,total,ih];unfold item;simp
theorem item_bound {n:Nat}(x:Nat→K)(T:K)(hx:∀i<n+1,1≤x i)(ht:total (n+1) x=2*T)(i:Fin (n+1)):x i≤2*T:=by
  have hn:∀k<n+1,0≤x k:=fun k hk=>by have:=hx k hk;grind
  have hp:=pref_nonneg x (fun _=>false) false i (fun k hk=>hn k (by omega))
  rw [pref_constant] at hp
  have hm:=pref_mono x (fun _=>false) false (i.val+1) (n+1) (by omega) hn
  rw [pref_constant,pref_constant,total,ht] at hm
  grind
theorem weight_bound {n:Nat}(x:Nat→K)(T:K)(hx:∀i<n+1,1≤x i)(hT:1≤T)(ht:total (n+1) x=2*T)
    (e:E n):wt x T e≤4*T+6*(n:K)+8:=by
  have hn:=cast_nonneg (K:=K) n
  cases e <;> simp [wt,Wterm,Lambda] <;> try grind
  · rename_i r i;have hb:=item_bound x T hx ht i;grind
  · rename_i r i;have hb:=item_bound x T hx ht i;grind
end Weight
end GilbertRailWidth

#print axioms GilbertRailWidth.vertex_count_exact
#print axioms GilbertRailWidth.path_decomposition_certificate
#print axioms GilbertRailWidth.tree_decomposition_certificate
#print axioms GilbertRailWidth.bag_graph_no_simple_cycle
#print axioms GilbertRailWidth.weight_bound

