import Std
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2GraphGlue
universe u
structure PMetric {V : Type u} (d : V → V → Int) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

def Arms {V : Type u} (d : V → V → Int) (a b c : V) (x y z : Int) : Prop :=
  0≤x ∧ 0≤y ∧ 0≤z ∧
  d a b ≤ x+y ∧ x≤d a b+y ∧ y≤d a b+x ∧
  d a c ≤ x+z ∧ x≤d a c+z ∧ z≤d a c+x ∧
  d b c ≤ y+z ∧ y≤d b c+z ∧ z≤d b c+y

def armDist {V : Type u} (d : V → V → Int) (a b c : V) (x y z : Int) (v : V) : Int :=
  min (d v a+x) (min (d v b+y) (d v c+z))

theorem arm_nonneg {V : Type u} {d : V → V → Int} (hd : PMetric d)
    {a b c : V} {x y z : Int} (ha : Arms d a b c x y z) (v : V) :
    0≤armDist d a b c x y z v := by
  have h1 := hd.nonneg v a
  have h2 := hd.nonneg v b
  have h3 := hd.nonneg v c
  unfold Arms at ha
  unfold armDist
  omega

theorem arm_at {V : Type u} {d : V → V → Int} (hd : PMetric d)
    {a b c : V} {x y z : Int} (ha : Arms d a b c x y z) :
    armDist d a b c x y z a=x ∧ armDist d a b c x y z b=y ∧ armDist d a b c x y z c=z := by
  have hab := hd.symm a b
  have hac := hd.symm a c
  have hbc := hd.symm b c
  have haa := hd.refl a
  have hbb := hd.refl b
  have hcc := hd.refl c
  unfold Arms at ha
  unfold armDist
  omega

theorem arm_lip {V : Type u} {d : V → V → Int} (hd : PMetric d)
    (a b c : V) (x y z : Int) (u v : V) :
    armDist d a b c x y z u ≤ d u v+armDist d a b c x y z v := by
  have h1 := hd.triangle u v a
  have h2 := hd.triangle u v b
  have h3 := hd.triangle u v c
  unfold armDist
  omega

theorem arm_sum {V : Type u} {d : V → V → Int} (hd : PMetric d)
    {a b c : V} {x y z : Int} (ha : Arms d a b c x y z) (u v : V) :
    d u v ≤ armDist d a b c x y z u + armDist d a b c x y z v := by
  have haa := hd.refl a
  have hbb := hd.refl b
  have hcc := hd.refl c
  have hab := hd.symm a b
  have hac := hd.symm a c
  have hbc := hd.symm b c
  have hav := hd.symm a v
  have hbv := hd.symm b v
  have hcv := hd.symm c v
  have hA := hd.triangle u a v
  have hB := hd.triangle u b v
  have hC := hd.triangle u c v
  have hAB := hd.triangle a b v
  have hAC := hd.triangle a c v
  have hBA := hd.triangle b a v
  have hBC := hd.triangle b c v
  have hCA := hd.triangle c a v
  have hCB := hd.triangle c b v
  unfold Arms at ha
  unfold armDist
  omega

def extended {V : Type u} (d : V → V → Int) (a b c : V) (x y z : Int) :
    Option V → Option V → Int
| some u,some v => d u v
| none,some v => armDist d a b c x y z v
| some u,none => armDist d a b c x y z u
| none,none => 0

theorem extend_metric {V : Type u} {d : V → V → Int} (hd : PMetric d)
    {a b c : V} {x y z : Int} (ha : Arms d a b c x y z) :
    PMetric (extended d a b c x y z) := by
  constructor
  · intro u v
    cases u <;> cases v <;> simp only [extended]
    · omega
    · exact arm_nonneg hd ha _
    · exact arm_nonneg hd ha _
    · exact hd.nonneg _ _
  · intro u
    cases u <;> simp [extended,hd.refl]
  · intro u v
    cases u <;> cases v <;> simp [extended,hd.symm]
  · intro u v w
    cases u <;> cases v <;> cases w <;> simp only [extended]
    · omega
    · omega
    · rename_i v
      have := arm_nonneg hd ha v
      omega
    · rename_i v w
      have := arm_lip hd a b c x y z w v
      have hs := hd.symm v w
      omega
    · omega
    · rename_i u w
      exact arm_sum hd ha u w
    · rename_i u v
      exact arm_lip hd a b c x y z u v
    · exact hd.triangle _ _ _

def boundary {V : Type u} (d : V→V→Int) (A : Fin 3→V) : Fin 3→Fin 3→Int :=
  fun i j => d (A i) (A j)

def liftFour {V : Type u} (A : Fin 3→V) : Option (Fin 3)→Option V
  | none => none
  | some i => some (A i)

def fourOf {V : Type u} (d : Option V→Option V→Int) (A : Fin 3→V) :
    Option (Fin 3)→Option (Fin 3)→Int :=
  fun i j => d (liftFour A i) (liftFour A j)

theorem pullback {V W : Type u} {d : V→V→Int} (hd : PMetric d) (f : W→V) :
    PMetric (fun x y => d (f x) (f y)) :=
  ⟨fun _ _ => hd.nonneg _ _,fun _ => hd.refl _,fun _ _ => hd.symm _ _,fun _ _ _ => hd.triangle _ _ _⟩

theorem gluing_four {V : Type u} {d : V→V→Int} (hd : PMetric d) (A : Fin 3→V)
    (f : Option (Fin 3)→Option (Fin 3)→Int) (hf : PMetric f)
    (ha : ∀ i j, f (some i) (some j) = d (A i) (A j)) :
    ∃ d' : Option V→Option V→Int, PMetric d' ∧
      (∀ u v, d' (some u) (some v) = d u v) ∧ fourOf d' A = f := by
  let x := f none (some 0)
  let y := f none (some 1)
  let z := f none (some 2)
  have hArms : Arms d (A 0) (A 1) (A 2) x y z := by
    unfold Arms
    have h01 := ha 0 1
    have h02 := ha 0 2
    have h12 := ha 1 2
    have hx := hf.nonneg none (some 0)
    have hy := hf.nonneg none (some 1)
    have hz := hf.nonneg none (some 2)
    have hs0 := hf.symm none (some 0)
    have hs1 := hf.symm none (some 1)
    have hs2 := hf.symm none (some 2)
    have hs01 := hf.symm (some 0) (some 1)
    have hs02 := hf.symm (some 0) (some 2)
    have hs12 := hf.symm (some 1) (some 2)
    have h1 := hf.triangle (some 0) none (some 1)
    have h2 := hf.triangle none (some 1) (some 0)
    have h3 := hf.triangle none (some 0) (some 1)
    have h4 := hf.triangle (some 0) none (some 2)
    have h5 := hf.triangle none (some 2) (some 0)
    have h6 := hf.triangle none (some 0) (some 2)
    have h7 := hf.triangle (some 1) none (some 2)
    have h8 := hf.triangle none (some 2) (some 1)
    have h9 := hf.triangle none (some 1) (some 2)
    dsimp [x,y,z]
    omega
  let d' := extended d (A 0) (A 1) (A 2) x y z
  have ht := arm_at hd hArms
  refine ⟨d',extend_metric hd hArms,fun u v => rfl,?_⟩
  have hAll : ∀ i : Fin 3, armDist d (A 0) (A 1) (A 2) x y z (A i) = f none (some i) := by
    intro i
    have h : i=0 ∨ i=1 ∨ i=2 := by
      have hi := i.isLt
      have hval : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
      rcases hval with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases h with rfl|rfl|rfl
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2
  funext i j
  cases i <;> cases j
  · exact (hf.refl none).symm
  · rename_i j
    exact hAll j
  · rename_i i
    exact (hAll i).trans (hf.symm none (some i))
  · rename_i i j
    exact (ha i j).symm

abbrev Local := Nat → (Option (Fin 3)→Option (Fin 3)→Int) → Prop

inductive Schedule : (V : Type) → (Fin 3→V) → Type 1
| base : Schedule (Fin 3) id
| step {V : Type} {A : Fin 3→V} (p : Schedule V A) (condition : Local)
    (out : Fin 3→Option (Fin 3)) : Schedule (Option V) (fun i => liftFour A (out i))

def Satisfies : {V : Type} → {A : Fin 3→V} → Schedule V A → Nat → (V→V→Int) → Prop
| _,_,.base,c,_ => c=0
| _,_,@Schedule.step V A p cond out,c,d =>
  ∃ c0 c1, c=c0+c1 ∧ Satisfies p c0 (fun u v => d (some u) (some v)) ∧
    cond c1 (fourOf d A)

def Reach : {V : Type} → {A : Fin 3→V} → Schedule V A → Nat → (Fin 3→Fin 3→Int) → Prop
| _,_,.base,c,t => c=0 ∧ PMetric t
| _,_,.step p cond out,c,t =>
  ∃ c0 c1 t0 f, c=c0+c1 ∧ Reach p c0 t0 ∧ PMetric f ∧
    (∀ i j, f (some i) (some j)=t0 i j) ∧ cond c1 f ∧
    (∀ i j, t i j=f (out i) (out j))

theorem reach_exact {V : Type} {A : Fin 3→V} (p : Schedule V A) (c : Nat)
    (t : Fin 3→Fin 3→Int) :
    Reach p c t ↔ ∃ d : V→V→Int, PMetric d ∧ Satisfies p c d ∧ boundary d A=t := by
  induction p generalizing c t with
  | base =>
    constructor
    · intro h
      exact ⟨t,h.2,by simpa [Satisfies] using h.1,rfl⟩
    · rintro ⟨d,hd,hs,hb⟩
      exact ⟨by simpa [Satisfies] using hs,hb ▸ hd⟩
  | @step V A p cond out ih =>
    constructor
    · rintro ⟨c0,c1,t0,f,hcost,hreach,hf,ha,hcond,ht⟩
      obtain ⟨d,hd,hS,hb⟩ := (ih c0 t0).mp hreach
      have hh : ∀ i j, f (some i) (some j)=d (A i) (A j) := by
        intro i j
        have he := congrFun (congrFun hb i) j
        exact (ha i j).trans he.symm
      obtain ⟨d',hd',hold,hfour⟩ := gluing_four hd A f hf hh
      refine ⟨d',hd',?_,?_⟩
      · refine ⟨c0,c1,hcost,?_,?_⟩
        · have hD : (fun u v => d' (some u) (some v))=d := by funext u v; exact hold u v
          rw [hD]; exact hS
        · rw [hfour]; exact hcond
      · funext i j
        have hFo := congrFun (congrFun hfour (out i)) (out j)
        exact hFo.trans (ht i j).symm
    · rintro ⟨d,hd,hS,hb⟩
      obtain ⟨c0,c1,hcost,hprev,hcond⟩ := hS
      let d0 : V→V→Int := fun u v => d (some u) (some v)
      let t0 := boundary d0 A
      let f := fourOf d A
      have hd0 : PMetric d0 := pullback hd some
      have hf : PMetric f := pullback hd (liftFour A)
      have hr := (ih c0 t0).mpr ⟨d0,hd0,hprev,rfl⟩
      refine ⟨c0,c1,t0,f,hcost,hr,hf,fun i j => rfl,hcond,?_⟩
      intro i j
      exact (congrFun (congrFun hb i) j).symm

structure Edge (V : Type) where
  left : V
  right : V
  weight : Int
  positive : 0 < weight

def Edge.map {V W : Type} (f : V→W) (e : Edge V) : Edge W :=
  ⟨f e.left,f e.right,e.weight,e.positive⟩

def changeCost {V : Type} (d : V→V→Int) (e : Edge V) : Nat :=
  if d e.left e.right=e.weight then 0 else 1

def totalCost {V : Type} (edges : List (Edge V)) (d : V→V→Int) : Nat :=
  (edges.map (changeCost d)).sum

def ModeOK {V : Type} (io : Bool) (edges : List (Edge V)) (d : V→V→Int) : Prop :=
  io = true → ∀ e ∈ edges, e.weight≤d e.left e.right

def EdgeCondition (io : Bool) (edges : List (Edge (Option (Fin 3)))) : Local :=
  fun c d => c=totalCost edges d ∧ ModeOK io edges d

theorem cost_map {V W : Type} (f : V→W) (edges : List (Edge V)) (d : W→W→Int) :
    totalCost (edges.map (Edge.map f)) d = totalCost edges (fun u v => d (f u) (f v)) := by
  induction edges with
  | nil => rfl
  | cons e l ih =>
    simp only [totalCost,List.map_cons,List.sum_cons] at *
    rw [ih]
    rfl

theorem mode_map {V W : Type} (f : V→W) (io : Bool) (edges : List (Edge V)) (d : W→W→Int) :
    ModeOK io (edges.map (Edge.map f)) d ↔ ModeOK io edges (fun u v => d (f u) (f v)) := by
  constructor
  · intro h hi e he
    exact h hi _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  · intro h hi e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact h hi x hx

theorem cost_append {V : Type} (xs ys : List (Edge V)) (d : V→V→Int) :
    totalCost (xs++ys) d = totalCost xs d+totalCost ys d := by
  simp [totalCost]

theorem mode_append {V : Type} (io : Bool) (xs ys : List (Edge V)) (d : V→V→Int) :
    ModeOK io (xs++ys) d ↔ ModeOK io xs d ∧ ModeOK io ys d := by
  constructor
  · intro h
    exact ⟨fun hi e he => h hi _ (List.mem_append_left _ he),
      fun hi e he => h hi _ (List.mem_append_right _ he)⟩
  · intro ⟨hx,hy⟩ hi e he
    rcases List.mem_append.mp he with he|he
    · exact hx hi e he
    · exact hy hi e he

inductive GraphSchedule : (V : Type) → (Fin 3→V) → Type 1
| base : GraphSchedule (Fin 3) id
| step {V : Type} {A : Fin 3→V} (p : GraphSchedule V A)
    (edges : List (Edge (Option (Fin 3)))) (out : Fin 3→Option (Fin 3)) :
    GraphSchedule (Option V) (fun i => liftFour A (out i))

def GraphSchedule.toSchedule (io : Bool) : {V : Type} → {A : Fin 3→V} →
    GraphSchedule V A → Schedule V A
| _,_,.base => .base
| _,_,.step p edges out => .step (p.toSchedule io) (EdgeCondition io edges) out

def GraphSchedule.edges : {V : Type} → {A : Fin 3→V} → GraphSchedule V A → List (Edge V)
| _,_,.base => []
| _,_,@GraphSchedule.step V A p eds out =>
    (p.edges.map (Edge.map some)) ++ (eds.map (Edge.map (liftFour A)))

theorem satisfies_graph {V : Type} {A : Fin 3→V} (p : GraphSchedule V A) (io : Bool)
    (c : Nat) (d : V→V→Int) :
    Satisfies (p.toSchedule io) c d ↔ c=totalCost p.edges d ∧ ModeOK io p.edges d := by
  induction p generalizing c with
  | base => simp [GraphSchedule.toSchedule,GraphSchedule.edges,Satisfies,totalCost,ModeOK]
  | @step V A p eds out ih =>
    change (∃ c0 c1, c=c0+c1 ∧ Satisfies (p.toSchedule io) c0
      (fun u v => d (some u) (some v)) ∧ EdgeCondition io eds c1 (fourOf d A)) ↔ _
    rw [GraphSchedule.edges,cost_append,cost_map,cost_map,mode_append,mode_map,mode_map]
    constructor
    · rintro ⟨c0,c1,hc,h0,h1⟩
      obtain ⟨h0a,h0b⟩ := (ih c0 _).mp h0
      obtain ⟨h1a,h1b⟩ := h1
      exact ⟨by rw [hc,h0a,h1a]; rfl,h0b,h1b⟩
    · rintro ⟨hc,h0,h1⟩
      refine ⟨_,_,hc,(ih _ _).mpr ⟨rfl,h0⟩,rfl,h1⟩

theorem full_graph_run_iff {V : Type} {A : Fin 3→V} (p : GraphSchedule V A) (io : Bool)
    (c : Nat) (t : Fin 3→Fin 3→Int) :
    Reach (p.toSchedule io) c t ↔
    ∃ d : V→V→Int, PMetric d ∧ c=totalCost p.edges d ∧ ModeOK io p.edges d ∧ boundary d A=t := by
  constructor
  · intro h
    obtain ⟨d,hd,hS,hb⟩ := (reach_exact _ _ _).mp h
    have hh := (satisfies_graph p io c d).mp hS
    exact ⟨d,hd,hh.1,hh.2,hb⟩
  · rintro ⟨d,hd,hc,hm,hb⟩
    exact (reach_exact _ _ _).mpr ⟨d,hd,(satisfies_graph p io c d).mpr ⟨hc,hm⟩,hb⟩

def floorMetric {V : Type} [DecidableEq V] (d : V→V→Int) (u v : V) : Int :=
  if u=v then 0 else max 1 (d u v)

theorem floor_is_metric {V : Type} [DecidableEq V] {d : V→V→Int} (h : PMetric d) :
    PMetric (floorMetric d) ∧ ∀ u v, u≠v → 0<floorMetric d u v := by
  constructor
  · constructor
    · intro u v
      unfold floorMetric
      split <;> omega
    · intro u; simp [floorMetric]
    · intro u v
      have hs := h.symm u v
      by_cases he : u=v
      · subst v; rfl
      · simp [floorMetric,he,Ne.symm he,hs]
    · intro u v w
      by_cases huv : u=v
      · subst v; simp [floorMetric]
      · by_cases hvw : v=w
        · subst w; simp [floorMetric]
        · by_cases huw : u=w
          · simp [floorMetric,hvw,huw]
            omega
          · simp [floorMetric,huv,hvw,huw]
            have ht := h.triangle u v w
            omega
  · intro u v hne
    simp [floorMetric,hne]
    omega

theorem floor_cost {V : Type} [DecidableEq V] (edges : List (Edge V)) (d : V→V→Int)
    (hne : ∀ e∈edges,e.left≠e.right) :
    totalCost edges (floorMetric d) ≤ totalCost edges d := by
  induction edges with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have hne' := hne e (by simp)
    have htail := ih (fun x hx => hne x (by simp [hx]))
    have hsingle : changeCost (floorMetric d) e ≤ changeCost d e := by
      unfold changeCost floorMetric
      simp only [hne',if_false]
      have hp := e.positive
      by_cases he : d e.left e.right=e.weight
      · simp [he]
        omega
      · simp [he]
        split <;> omega
    simp only [totalCost,List.map_cons,List.sum_cons] at *
    omega

theorem floor_mode {V : Type} [DecidableEq V] (edges : List (Edge V)) (d : V→V→Int)
    (io : Bool) (hne : ∀ e∈edges,e.left≠e.right) (h : ModeOK io edges d) :
    ModeOK io edges (floorMetric d) := by
  intro hi e he
  have h0 := h hi e he
  simp [floorMetric,hne e he]
  omega

theorem run_budget_iff_metric {V : Type} [DecidableEq V] {A : Fin 3→V}
    (p : GraphSchedule V A) (io : Bool) (budget : Nat)
    (hne : ∀ e∈p.edges,e.left≠e.right) :
    (∃ c t, c≤budget ∧ Reach (p.toSchedule io) c t) ↔
    ∃ d : V→V→Int, PMetric d ∧ (∀ u v,u≠v→0<d u v) ∧
      totalCost p.edges d≤budget ∧ ModeOK io p.edges d := by
  constructor
  · rintro ⟨c,t,hc,hr⟩
    obtain ⟨d,hd,hcost,hm,_⟩ := (full_graph_run_iff p io c t).mp hr
    have h := floor_is_metric hd
    exact ⟨floorMetric d,h.1,h.2,by have hb := floor_cost p.edges d hne; omega,
      floor_mode p.edges d io hne hm⟩
  · rintro ⟨d,hd,_,hc,hm⟩
    exact ⟨totalCost p.edges d,boundary d A,hc,(full_graph_run_iff p io _ _).mpr
      ⟨d,hd,rfl,hm,rfl⟩⟩

#print axioms floor_is_metric
#print axioms floor_cost
#print axioms run_budget_iff_metric
#print axioms satisfies_graph
#print axioms full_graph_run_iff
#print axioms gluing_four
#print axioms reach_exact
#print axioms arm_at
#print axioms arm_lip
#print axioms arm_sum
#print axioms extend_metric
end Q2GraphGlue
