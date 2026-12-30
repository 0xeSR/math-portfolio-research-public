import Q2IntervalPlan
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2PlanConstruct
open Q2GraphGlue Q2GraphNames Q2IntervalPlan Q2GraphWalk

def indexFour : List (Option (Fin 3)) := [none,some 0,some 1,some 2]

theorem indexFour_mem (i : Option (Fin 3)) : i∈indexFour := by
  cases i with
  | none => simp [indexFour]
  | some i =>
    have hi := i.isLt
    have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
    rcases h with h|h|h
    · have h' : i=0 := Fin.ext h
      simp [h',indexFour]
    · have h' : i=1 := Fin.ext h
      simp [h',indexFour]
    · have h' : i=2 := Fin.ext h
      simp [h',indexFour]

def outOf (drop : Option (Fin 3)) (i : Fin 3) : Option (Fin 3) :=
  match drop with
  | none => some i
  | some j => if i=j then none else some i

theorem outOf_injective (drop : Option (Fin 3)) : ∀ i j,outOf drop i=outOf drop j→i=j := by
  intro i j h
  cases drop with
  | none => simpa [outOf] using h
  | some k =>
    by_cases hi : i=k <;> by_cases hj : j=k <;> simp_all [outOf]

theorem outOf_covers (drop v : Option (Fin 3)) (h : v≠drop) :
    ∃ i, outOf drop i=v := by
  cases drop with
  | none =>
    cases v with
    | none => exact False.elim (h rfl)
    | some i => exact ⟨i,rfl⟩
  | some k =>
    cases v with
    | none => exact ⟨k,by simp [outOf]⟩
    | some i =>
      have hne : i≠k := by intro he; exact h (congrArg some he)
      exact ⟨i,by simp [outOf,hne]⟩

theorem pick_three {U : Type} (f : Option (Fin 3)→U)
    (hf : ∀ i j,f i=f j→i=j) (L : List U) (hlen : L.length≤3)
    (hcover : ∀ v∈L,∃ i,f i=v) :
    ∃ out : Fin 3→Option (Fin 3), (∀ i j,out i=out j→i=j) ∧
      ∀ v∈L, ∃ i,f (out i)=v := by
  classical
  have hnd : (indexFour.map f).Nodup := by
    have hh : indexFour.Nodup := by decide
    rw [List.Nodup,List.pairwise_map]
    exact hh.imp (fun hn he => hn (hf _ _ he))
  have hdrop : ∃ i : Option (Fin 3), f i∉L := by
    by_cases h : ∃ i : Option (Fin 3), f i∉L
    · exact h
    · exfalso
      have hsub : indexFour.map f ⊆ L := by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
        by_cases hiL : f i∈L
        · exact hiL
        · exact False.elim (h ⟨i,hiL⟩)
      have hh := hnd.length_le_of_subset hsub
      simp [indexFour] at hh
      omega
  obtain ⟨drop,hd⟩ := hdrop
  refine ⟨outOf drop,outOf_injective drop,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := hcover v hv
  have hne : i≠drop := by intro he; subst i; exact hd (hi ▸ hv)
  obtain ⟨j,hj⟩ := outOf_covers drop i hne
  exact ⟨j,by rw [hj,hi]⟩

theorem active_mem {U : Type} {A : Fin 3→U} (p : NamedPlan U A) (i : Fin 3) :
    A i∈p.names := by
  rw [←p.active_names i]
  exact p.label_mem _

theorem four_injective {U : Type} {A : Fin 3→U} (p : NamedPlan U A) (fresh : U)
    (hA : ∀ i j,A i=A j→i=j) (hn : fresh∉p.names) :
    ∀ i j,NamedLift A fresh i=NamedLift A fresh j→i=j := by
  intro i j he
  cases i <;> cases j
  · rfl
  · rename_i j
    change fresh=A j at he
    exact False.elim (hn (he.symm ▸ active_mem p j))
  · rename_i i
    change A i=fresh at he
    exact False.elim (hn (he ▸ active_mem p i))
  · rename_i i j
    exact congrArg some (hA i j he)

theorem active_injective {U : Type} {A : Fin 3→U} (p : NamedPlan U A) (hp : p.good) :
    ∀ i j,A i=A j→i=j := by
  induction p with
  | base => exact hp
  | @step A p fresh es out ih =>
    intro i j he
    exact hp.2.2 i j (four_injective p fresh (ih hp.1) hp.2.1 _ _ he)

theorem lift_edges {U W : Type} (f : W→U) (E : List (Edge U))
    (h : ∀ e∈E,(∃ a,f a=e.left) ∧ (∃ b,f b=e.right)) :
    ∃ L : List (Edge W), L.map (Edge.map f)=E := by
  induction E with
  | nil => exact ⟨[],rfl⟩
  | cons e L ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h e (by simp)
    obtain ⟨R,hR⟩ := ih (fun x hx => h x (by simp [hx]))
    let d : Edge W := ⟨a,b,e.weight,e.positive⟩
    refine ⟨d::R,?_⟩
    simp only [List.map_cons,hR]
    congr 1
    cases e
    simp_all [d,Edge.map]

def closed {U : Type} [DecidableEq U] (P : List U) (e : Edge U) : Bool :=
  decide (e.left∈P ∧ e.right∈P)

def processed {U : Type} [DecidableEq U] (D : Decomp U) (P : List U) : List (Edge U) :=
  D.edges.filter (closed P)

def added {U : Type} [DecidableEq U] (D : Decomp U) (P : List U) (x : U) : List (Edge U) :=
  (processed D (P++[x])).filter (fun e => !closed P e)

theorem processed_split {U : Type} [DecidableEq U] (D : Decomp U) (P : List U) (x : U) :
    (processed D P++added D P x).Perm (processed D (P++[x])) := by
  have hp := List.filter_append_perm (closed P) (processed D (P++[x]))
  have he : (processed D (P++[x])).filter (closed P)=processed D P := by
    unfold processed
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases h : e.left∈P ∧ e.right∈P
    · have h' : e.left∈P++[x] ∧ e.right∈P++[x] :=
        ⟨List.mem_append_left _ h.1,List.mem_append_left _ h.2⟩
      simp [closed,h,h']
    · simp [closed,h]
  rw [he] at hp
  exact hp

theorem added_endpoints {U : Type} [DecidableEq U] (D : Decomp U) (P S : List U) (x : U)
    (he : ordered D=P++x::S) (e : Edge U) (hedge : e∈added D P x) :
    (e.left=x ∧ e.right∈live D P x) ∨ (e.right=x ∧ e.left∈live D P x) := by
  unfold added processed at hedge
  have hp := List.mem_filter.mp hedge
  have hp' := List.mem_filter.mp hp.1
  have hnew : e.left∈P++[x] ∧ e.right∈P++[x] := of_decide_eq_true hp'.2
  have hold : ¬(e.left∈P ∧ e.right∈P) := by
    intro hh
    simp [closed,hh] at hp
  rcases List.mem_append.mp hnew.1 with h1|h1 <;>
    rcases List.mem_append.mp hnew.2 with h2|h2
  · exact False.elim (hold ⟨h1,h2⟩)
  · have h2' : e.right=x := by simpa using h2
    exact Or.inr ⟨h2',earlier_neighbor_live D P S x he e hp'.1 e.left h1 (Or.inr ⟨rfl,h2'⟩)⟩
  · have h1' : e.left=x := by simpa using h1
    exact Or.inl ⟨h1',earlier_neighbor_live D P S x he e hp'.1 e.right h2 (Or.inl ⟨h1',rfl⟩)⟩
  · have h1' : e.left=x := by simpa using h1
    have h2' : e.right=x := by simpa using h2
    exact False.elim (D.no_loops e hp'.1 (h1'.trans h2'.symm))

def nextLive {U : Type} (D : Decomp U) (P S : List U) : List U :=
  match S with
  | [] => []
  | x::_ => live D P x

def Covers {U : Type} (A : Fin 3→Sum U (Fin 3)) (L : List U) : Prop :=
  ∀ u∈L,∃ i,A i=Sum.inl u

theorem nextLive_bound {U : Type} (D : Decomp U) (P S : List U)
    (he : ordered D=P++S) : (nextLive D P S).length≤3 := by
  cases S with
  | nil => simp [nextLive]
  | cons x S => exact live_bound D P S x he

theorem transition_cover {U : Type} (D : Decomp U) (P S : List U) (x : U)
    (he : ordered D=P++x::S) (A : Fin 3→Sum U (Fin 3))
    (hc : Covers A (live D P x)) :
    ∀ u∈nextLive D (P++[x]) S, ∃ i : Option (Fin 3),NamedLift A (Sum.inl x) i=Sum.inl u := by
  cases S with
  | nil => simp [nextLive]
  | cons y S =>
    intro u hu
    have hh := live_transition D P S x y he hu
    rcases List.mem_cons.mp hh with h|h
    · exact ⟨none,by rw [h];rfl⟩
    · obtain ⟨i,hi⟩ := hc u h
      exact ⟨some i,hi⟩

theorem finish_plan {U : Type} [DecidableEq U] (D : Decomp U) (P S : List U)
    (he : ordered D=P++S) {A : Fin 3→Sum U (Fin 3)} (p : NamedPlan (Sum U (Fin 3)) A)
    (hg : p.good) (hn : ∀ u,Sum.inl u∈p.names ↔ u∈P)
    (hE : p.edges.Perm ((processed D P).map (Edge.map Sum.inl)))
    (hC : Covers A (nextLive D P S)) :
    ∃ A' : Fin 3→Sum U (Fin 3),∃ p' : NamedPlan (Sum U (Fin 3)) A',
      p'.good ∧ p'.edges.Perm (D.edges.map (Edge.map Sum.inl)) ∧
      p'.names.length=p.names.length+S.length := by
  induction S generalizing P A with
  | nil =>
    have hh : processed D P=D.edges := by
      unfold processed
      apply List.filter_eq_self.mpr
      intro e hedge
      have hends := D.edge_ends e hedge
      have h1 := (ordered_mem D e.left).mpr hends.1
      have h2 := (ordered_mem D e.right).mpr hends.2
      rw [he,List.append_nil] at h1 h2
      simp [closed,h1,h2]
    exact ⟨A,p,hg,by simpa [hh] using hE,by simp⟩
  | cons x S ih =>
    have horder' : ordered D=(P++[x])++S := by simpa [List.append_assoc] using he
    have hnd := ordered_nodup D
    rw [he,List.nodup_append] at hnd
    have hxp : x∉P := by
      intro hx
      exact hnd.2.2 x hx x (by simp) rfl
    have hxfresh : Sum.inl x∉p.names := fun h => hxp ((hn x).mp h)
    have hcov : Covers A (live D P x) := hC
    let f := NamedLift A (Sum.inl x)
    have hlocal : ∀ e∈(added D P x).map (Edge.map (Sum.inl : U→Sum U (Fin 3))),
          (∃ a,f a=e.left) ∧ (∃ b,f b=e.right) := by
      intro e he'
      obtain ⟨e',headd,rfl⟩ := List.mem_map.mp he'
      rcases added_endpoints D P S x he e' headd with h|h
      · obtain ⟨i,hi⟩ := hcov _ h.2
        exact ⟨⟨none,by change Sum.inl x=Sum.inl e'.left; rw [h.1]⟩,
          ⟨some i,hi⟩⟩
      · obtain ⟨i,hi⟩ := hcov _ h.2
        exact ⟨⟨some i,hi⟩,⟨none,by change Sum.inl x=Sum.inl e'.right;rw [h.1]⟩⟩
    obtain ⟨es,hes⟩ := lift_edges f _ hlocal
    have hbound : ((nextLive D (P++[x]) S).map (Sum.inl : U→Sum U (Fin 3))).length≤3 := by
      simpa using nextLive_bound D (P++[x]) S horder'
    have hcover : ∀ v∈(nextLive D (P++[x]) S).map (Sum.inl : U→Sum U (Fin 3)),∃ i,f i=v := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact transition_cover D P S x he A hcov u hu
    obtain ⟨out,hout,houtcover⟩ := pick_three f (four_injective p (Sum.inl x) (active_injective p hg) hxfresh) _ hbound hcover
    let p' := p.step (Sum.inl x) es out
    have hg' : p'.good := ⟨hg,hxfresh,hout⟩
    have hn' : ∀ u, Sum.inl u∈p'.names ↔ u∈P++[x] := by
      intro u
      change Sum.inl u∈Sum.inl x::p.names ↔ _
      simp only [List.mem_cons,Sum.inl.injEq,hn,List.mem_append,List.mem_nil_iff,or_false]
      exact Or.comm
    have hE' : p'.edges.Perm ((processed D (P++[x])).map (Edge.map Sum.inl)) := by
      change (p.edges++es.map (Edge.map f)).Perm _
      rw [hes]
      have h1 := hE.append_right ((added D P x).map (Edge.map Sum.inl))
      have h2 := (processed_split D P x).map (Edge.map (Sum.inl : U→Sum U (Fin 3)))
      rw [List.map_append] at h2
      exact h1.trans h2
    have hC' : Covers (fun i => f (out i)) (nextLive D (P++[x]) S) := by
      intro u hu
      exact houtcover (Sum.inl u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
    obtain ⟨A',q,hq,hqe,hql⟩ := ih (P++[x]) horder' p' hg' hn' hE' hC'
    refine ⟨A',q,hq,hqe,?_⟩
    rw [hql]
    change (Sum.inl x::p.names).length+S.length=p.names.length+(x::S).length
    simp only [List.length_cons]
    omega

theorem construct_named_plan {U : Type} [DecidableEq U] (D : Decomp U) :
    ∃ A : Fin 3→Sum U (Fin 3),∃ p : NamedPlan (Sum U (Fin 3)) A,
      p.good ∧ p.edges.Perm (D.edges.map (Edge.map Sum.inl)) ∧
      p.names.length=3+D.vertices.length := by
  let p : NamedPlan (Sum U (Fin 3)) (fun i => Sum.inr i) := .base _
  have hg : p.good := by
    intro i j h
    exact Sum.inr.inj h
  have hn : ∀ u : U,Sum.inl u∈p.names ↔ u∈([]:List U) := by
    intro u
    change Sum.inl u ∈ List.ofFn (fun i : Fin 3=> Sum.inr i) ↔ _
    simp
  have hE : p.edges.Perm ((processed D []).map (Edge.map Sum.inl)) := by
    simp [p,NamedPlan.edges,processed,closed]
  have hC : Covers (fun i => Sum.inr i) (nextLive D [] (ordered D)) := by
    cases h : ordered D with
    | nil => simp [Covers,nextLive]
    | cons x S => simp [Covers,nextLive,live]
  obtain ⟨A,q,hq,hqe,hql⟩ := finish_plan D [] (ordered D) (by simp) p hg hn hE hC
  refine ⟨A,q,hq,hqe,?_⟩
  rw [hql]
  change (List.ofFn (fun i : Fin 3 => (Sum.inr i : Sum U (Fin 3)))).length+(ordered D).length=3+D.vertices.length
  simp [ordered]

theorem walk_perm {U : Type} {E F : List (Edge U)} (h : E.Perm F) (w : Edge U→Nat)
    {u v : U} {n : Nat} (p : Walk E w u v n) : Walk F w u v n := by
  induction p with
  | nil => exact Walk.nil _
  | step e p he hv ih => exact Walk.step e ih (h.mem_iff.mp he) hv
  | back e p he hv ih => exact Walk.back e ih (h.mem_iff.mp he) hv

theorem sum_perm {L M : List Nat} (h : L.Perm M) : L.sum=M.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b L => simp only [List.sum_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem repair_perm {U : Type} {E F : List (Edge U)} (h : E.Perm F) (io : Bool)
    (budget : Nat) (w : Edge U→Nat) (hw : WeightRepair io E budget w) :
    WeightRepair io F budget w := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    exact hw.1 e (h.mem_iff.mpr he)
  · intro e he n p
    exact hw.2.1 e (h.mem_iff.mpr he) n (walk_perm h.symm w p)
  · intro hi e he
    exact hw.2.2.1 hi e (h.mem_iff.mpr he)
  · have hs := sum_perm (h.map (fun e => if (w e:Int)=e.weight then (0:Nat) else 1))
    rw [←hs]
    exact hw.2.2.2

def namedDecEq {U : Type} : {A : Fin 3→U}→(p : NamedPlan U A)→DecidableEq p.vertices
| _,.base _ => inferInstance
| _,.step p _ _ _ => letI := namedDecEq p; inferInstance

theorem decomp_graph_run {U : Type} [DecidableEq U] (D : Decomp U) :
    ∃ A : Fin 3→Sum U (Fin 3),∃ p : NamedPlan (Sum U (Fin 3)) A,
      p.good ∧ p.names.length=3+D.vertices.length ∧
      ∀ io : Bool, ∀ budget : Nat,
      (∃ c t,c≤budget ∧ Reach (p.schedule.toSchedule io) c t) ↔
      ∃ w, WeightRepair io D.edges budget w := by
  obtain ⟨A,p,hg,hE,hlen⟩ := construct_named_plan D
  refine ⟨A,p,hg,hlen,?_⟩
  intro io budget
  letI := namedDecEq p
  have hn : ∀ e∈p.edges,e.left≠e.right := by
    intro e he hh
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hE.mem_iff.mp he)
    exact D.no_loops a ha (Sum.inl.inj hh)
  have h1 := named_plan_graph_repair p hg io budget hn
  have h2 : (∃ w,WeightRepair io p.edges budget w) ↔
      ∃ w,WeightRepair io (D.edges.map (Edge.map (Sum.inl : U→Sum U (Fin 3)))) budget w :=
    ⟨fun ⟨w,h⟩ => ⟨w,repair_perm hE io budget w h⟩,
      fun ⟨w,h⟩ => ⟨w,repair_perm hE.symm io budget w h⟩⟩
  have h3 := repair_map_equiv (Sum.inl : U→Sum U (Fin 3)) (fun a b h => Sum.inl.inj h) D.edges io budget
  exact h1.trans (h2.trans h3.symm)

#print axioms repair_perm
#print axioms decomp_graph_run
#print axioms construct_named_plan
#print axioms finish_plan
#print axioms processed_split
#print axioms added_endpoints
#print axioms pick_three
end Q2PlanConstruct
