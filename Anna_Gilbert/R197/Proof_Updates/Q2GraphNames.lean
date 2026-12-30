import Q2GraphWalk
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2GraphNames
open Q2GraphGlue Q2GraphWalk

/-- A concrete chain of named four-bags, with three persistent active slots.
Every introduced name is fresh; it may be an original vertex or a dummy. -/
def NamedLift {U : Type} (A : Fin 3→U) (fresh : U) : Option (Fin 3)→U
  | none => fresh
  | some i => A i

inductive NamedPlan (U : Type) : (Fin 3→U) → Type
| base (A : Fin 3→U) : NamedPlan U A
| step {A : Fin 3→U} (p : NamedPlan U A) (fresh : U)
    (edges : List (Edge (Option (Fin 3)))) (out : Fin 3→Option (Fin 3)) :
    NamedPlan U (fun i => NamedLift A fresh (out i))

def NamedPlan.names {U : Type} : {A : Fin 3→U} → NamedPlan U A → List U
| _,.base A => List.ofFn A
| _,.step p fresh _ _ => fresh::p.names

def NamedPlan.good {U : Type} : {A : Fin 3→U} → NamedPlan U A → Prop
| _,.base A => ∀ i j, A i=A j→i=j
| _,.step p fresh _ out => p.good ∧ fresh∉p.names ∧ ∀ i j,out i=out j→i=j

def NamedPlan.edges {U : Type} : {A : Fin 3→U} → NamedPlan U A → List (Edge U)
| _,.base _ => []
| _,@NamedPlan.step U A p fresh edges out => p.edges ++ edges.map (Edge.map (NamedLift A fresh))

@[reducible] def NamedPlan.vertices {U : Type} : {A : Fin 3→U} → NamedPlan U A → Type
| _,.base _ => Fin 3
| _,.step p _ _ _ => Option p.vertices

def NamedPlan.label {U : Type} : {A : Fin 3→U} → (p : NamedPlan U A) → p.vertices→U
| _,.base A => A
| _,.step p fresh _ _ => fun v => match v with
  | none => fresh
  | some i => p.label i

def NamedPlan.active {U : Type} : {A : Fin 3→U} → (p : NamedPlan U A) → Fin 3→p.vertices
| _,.base _ => id
| _,.step p _ _ out => fun i => liftFour p.active (out i)

theorem NamedPlan.active_names {U : Type} {A : Fin 3→U} (p : NamedPlan U A) (i : Fin 3) :
    p.label (p.active i)=A i := by
  induction p generalizing i with
  | base => rfl
  | @step A p fresh edges out ih =>
    unfold NamedPlan.active
    cases h : out i with
    | none => simp [h,liftFour,NamedPlan.label,NamedLift]
    | some j => simpa [h,liftFour,NamedPlan.label,NamedLift] using ih j

theorem NamedPlan.label_mem {U : Type} {A : Fin 3→U} (p : NamedPlan U A) (i : p.vertices) :
    p.label i∈p.names := by
  induction p with
  | base => exact List.mem_ofFn.mpr ⟨i,rfl⟩
  | step p fresh edges out ih =>
    cases i with
    | none => simp [NamedPlan.label,NamedPlan.names]
    | some v => exact List.mem_cons_of_mem _ (ih v)

theorem NamedPlan.label_injective {U : Type} {A : Fin 3→U} (p : NamedPlan U A) (hp : p.good) :
    ∀ i j : p.vertices,p.label i=p.label j→i=j := by
  induction p with
  | base => exact hp
  | step p fresh edges out ih =>
    intro i j hij
    cases i <;> cases j
    · rfl
    · rename_i j
      have hm := p.label_mem j
      change fresh = p.label j at hij
      exact False.elim (hp.2.1 (hij.symm ▸ hm))
    · rename_i i
      have hm := p.label_mem i
      change p.label i = fresh at hij
      exact False.elim (hp.2.1 (hij ▸ hm))
    · rename_i i j
      exact congrArg some (ih hp.1 i j hij)

def NamedPlan.schedule {U : Type} : {A : Fin 3→U} → (p : NamedPlan U A) →
    GraphSchedule p.vertices p.active
| _,.base _ => .base
| _,.step p _ edges out => .step p.schedule edges out

theorem edge_map_comp {U V W : Type} (f : U→V) (g : V→W) (e : Edge U) :
    Edge.map g (Edge.map f e)=Edge.map (fun x => g (f x)) e := by cases e; rfl

theorem mapped_edges {U : Type} {A : Fin 3→U} (p : NamedPlan U A) :
    p.schedule.edges.map (Edge.map p.label)=p.edges := by
  induction p with
  | base => rfl
  | @step A p fresh edges out ih =>
    change (((p.schedule.edges.map (Edge.map some)) ++
      (edges.map (Edge.map (liftFour p.active)))).map (Edge.map (NamedPlan.label (p.step fresh edges out)))) =
      p.edges ++ edges.map (Edge.map (NamedLift A fresh))
    rw [List.map_append]
    have h1 : (p.schedule.edges.map (Edge.map some)).map (Edge.map (NamedPlan.label (p.step fresh edges out)))=p.edges := by
      rw [←ih,List.map_map]
      apply List.map_congr_left
      intro e he
      rw [Function.comp_apply,edge_map_comp]
      rfl
    have h2 : (edges.map (Edge.map (liftFour p.active))).map (Edge.map (NamedPlan.label (p.step fresh edges out)))=
        edges.map (Edge.map (NamedLift A fresh)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      rw [Function.comp_apply,edge_map_comp]
      congr 1
      funext i
      cases i with
      | none => rfl
      | some i => exact p.active_names i
    rw [h1,h2]

theorem no_loops_under_label {U : Type} {A : Fin 3→U} (p : NamedPlan U A)
    (hn : ∀ e∈p.edges,e.left≠e.right) :
    ∀ e∈p.schedule.edges,e.left≠e.right := by
  intro e he hh
  have hm : Edge.map p.label e∈p.edges := by
    rw [←mapped_edges p]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  exact hn _ hm (congrArg p.label hh)

theorem edge_map_injective {U V : Type} (f : U→V)
    (hf : ∀ u v,f u=f v→u=v) :
    ∀ e e' : Edge U,Edge.map f e=Edge.map f e'→e=e' := by
  intro e e' h
  cases e with
  | mk u v w hp =>
    cases e' with
    | mk u' v' w' hp' =>
      have h1 : f u=f u' := congrArg Edge.left h
      have h2 : f v=f v' := congrArg Edge.right h
      have h3 : w=w' := congrArg Edge.weight h
      have hu := hf _ _ h1
      have hv := hf _ _ h2
      subst u'; subst v'; subst w'
      rfl

theorem map_walk {U V : Type} (f : V→U) (w : Edge U→Nat)
    {E : List (Edge V)} {u v : V} {n : Nat}
    (h : Walk E (fun e => w (Edge.map f e)) u v n) :
    Walk (E.map (Edge.map f)) w (f u) (f v) n := by
  induction h with
  | nil => exact Walk.nil _
  | step e p he hv ih =>
    exact Walk.step (Edge.map f e) ih (List.mem_map.mpr ⟨e,he,rfl⟩) (congrArg f hv)
  | back e p he hv ih =>
    exact Walk.back (Edge.map f e) ih (List.mem_map.mpr ⟨e,he,rfl⟩) (congrArg f hv)

theorem reflect_walk {U V : Type} (f : V→U) (hf : ∀ u v,f u=f v→u=v)
    (w : Edge U→Nat) {E : List (Edge V)} {u v : U} {n : Nat}
    (p : Walk (E.map (Edge.map f)) w u v n) (x : V) (hx : u=f x) :
    ∃ y : V,v=f y ∧ Walk E (fun e => w (Edge.map f e)) x y n := by
  induction p with
  | nil => exact ⟨x,hx,Walk.nil _⟩
  | step e p he hv ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨y,hy,hywalk⟩ := ih
    have heq : a.left=y := hf _ _ hy
    have hy' : Walk E (fun e => w (Edge.map f e)) x a.left _ := heq.symm ▸ hywalk
    exact ⟨a.right,hv,Walk.step a hy' ha rfl⟩
  | back e p he hv ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨y,hy,hywalk⟩ := ih
    have heq : a.right=y := hf _ _ hy
    have hy' : Walk E (fun e => w (Edge.map f e)) x a.right _ := heq.symm ▸ hywalk
    exact ⟨a.left,hv,Walk.back a hy' ha rfl⟩

theorem repair_pullback_iff {U V : Type} (f : V→U) (hf : ∀ u v,f u=f v→u=v)
    (w : Edge U→Nat) (E : List (Edge V)) (io : Bool) (budget : Nat) :
    WeightRepair io (E.map (Edge.map f)) budget w ↔
      WeightRepair io E budget (fun e => w (Edge.map f e)) := by
  have hmap : ((E.map (Edge.map f)).map (fun e => if (w e:Int)=e.weight then (0:Nat) else 1)) =
      E.map (fun e => if (w (Edge.map f e):Int)=e.weight then (0:Nat) else 1) := by
    induction E with
    | nil => rfl
    | cons a L ih =>
      simp only [List.map_cons]
      rw [ih]
      rfl
  constructor
  · intro h
    refine ⟨fun e he => h.1 _ (List.mem_map.mpr ⟨e,he,rfl⟩),?_,?_,?_⟩
    · intro e he n p
      exact h.2.1 (Edge.map f e) (List.mem_map.mpr ⟨e,he,rfl⟩) n (map_walk f w p)
    · intro hi e he
      exact h.2.2.1 hi _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    · have hc := h.2.2.2
      rw [←hmap]
      exact hc
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact h.1 a ha
    · intro e he n p
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨y,hy,hp⟩ := reflect_walk f hf w p a.left rfl
      have hy' : a.right=y := hf _ _ hy
      exact h.2.1 a ha n (hy'.symm ▸ hp)
    · intro hi e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact h.2.2.1 hi a ha
    · rw [hmap]
      exact h.2.2.2

noncomputable def pushWeight {U V : Type} (f : V→U) (w : Edge V→Nat) (e : Edge U) : Nat := by
  classical
  exact if h : ∃ a : Edge V, Edge.map f a=e then w (Classical.choose h) else 1

theorem pushWeight_eq {U V : Type} (f : V→U) (hf : ∀ u v,f u=f v→u=v)
    (w : Edge V→Nat) (e : Edge V) :
    pushWeight f w (Edge.map f e)=w e := by
  classical
  unfold pushWeight
  split
  · rename_i h
    have he := edge_map_injective f hf _ _ (Classical.choose_spec h)
    rw [he]
  · rename_i h
    exact False.elim (h ⟨e,rfl⟩)

theorem repair_map_equiv {U V : Type} (f : V→U) (hf : ∀ u v,f u=f v→u=v)
    (E : List (Edge V)) (io : Bool) (budget : Nat) :
    (∃ w,WeightRepair io E budget w) ↔
    ∃ w,WeightRepair io (E.map (Edge.map f)) budget w := by
  constructor
  · rintro ⟨w,hw⟩
    let w' := pushWeight f w
    refine ⟨w',(repair_pullback_iff f hf w' E io budget).mpr ?_⟩
    have he : (fun e => w' (Edge.map f e))=w := by
      funext e
      exact pushWeight_eq f hf w e
    rw [he]
    exact hw
  · rintro ⟨w,hw⟩
    exact ⟨_,(repair_pullback_iff f hf w E io budget).mp hw⟩

theorem named_plan_graph_repair {U : Type} {A : Fin 3→U}
    (p : NamedPlan U A) [DecidableEq p.vertices] (hp : p.good)
    (io : Bool) (budget : Nat) (hn : ∀ e∈p.edges,e.left≠e.right) :
    (∃ c t,c≤budget ∧ Reach (p.schedule.toSchedule io) c t) ↔
    ∃ w,WeightRepair io p.edges budget w := by
  have h1 := graph_run_iff_repair p.schedule io budget (no_loops_under_label p hn)
  have h2 := repair_map_equiv p.label (p.label_injective hp) p.schedule.edges io budget
  rw [mapped_edges p] at h2
  exact h1.trans h2

#print axioms map_walk
#print axioms reflect_walk
#print axioms repair_map_equiv
#print axioms named_plan_graph_repair
#print axioms NamedPlan.active_names
#print axioms NamedPlan.label_injective
#print axioms mapped_edges
#print axioms no_loops_under_label
#print axioms edge_map_injective
end Q2GraphNames
