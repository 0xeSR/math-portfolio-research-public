import Q2Profiles
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2TraceBuild
open Q2Profiles

abbrev Node := Bool × Fin 3
abbrev State := Node → Int

inductive Op where
| idle
| upper (c : Fin 3) (w : Int)
| lower (c : Fin 3) (q : Int)
| keep (c : Fin 3) (w : Int)
| remove (c : Fin 3) (q K : Int) (io : Bool)

def other (c i : Fin 3) : Fin 3 :=
  if c≠0 ∧ i≠0 then 0 else if c≠1 ∧ i≠1 then 1 else 2

inductive Origin where
| born (value : Int)
| ordinary (prev : Fin 3) (delta : Int)
| mark (prev : Fin 3) (delta : Int)
deriving DecidableEq

def ordinaryArcs (o : Op) (i : Fin 3) : List (Origin) :=
  match o with
  | .idle => [.ordinary i 0]
  | .upper c w => [.ordinary i 0] ++ if i=c then [] else [.ordinary (other c i) w]
  | .lower _ _ => [.ordinary i 0]
  | .keep c w => [.ordinary i (if i=c then 0 else w)]
  | .remove c _ _ _ => if i=c then [.ordinary i 0] else []

def freshArcs (o : Op) (n : Node) : List Origin :=
  let (s,i) := n
  match o with
  | .idle => []
  | .upper c w => if s=false ∧ i=c then [.born w] else []
  | .lower c q => if s=true then
      if i=c then [.born (-q)] else [.mark (other c i) (-q)] else []
  | .keep c w => if s=true ∧ i≠c then [.born 0,.mark i (-w)] else []
  | .remove c q K io => if i=c then [] else
      if s=false then [.born K] else [.born 0] ++ if io=true then [.mark i (-q)] else []

def origins (o : Op) (n : Node) : List Origin :=
  ordinaryArcs o n.2 ++ freshArcs o n

theorem origins_nonempty (o : Op) (n : Node) : origins o n≠[] := by
  rcases n with ⟨s,i⟩
  cases o with
  | idle => simp [origins,ordinaryArcs,freshArcs]
  | upper c w =>
    by_cases h : i=c <;> cases s <;> simp [origins,ordinaryArcs,freshArcs,h]
  | lower c q => cases s <;> by_cases h : i=c <;> simp [origins,ordinaryArcs,freshArcs,h]
  | keep c w => cases s <;> by_cases h : i=c <;> simp [origins,ordinaryArcs,freshArcs,h]
  | remove c q K io => cases io <;> cases s <;> by_cases h : i=c <;>
      simp [origins,ordinaryArcs,freshArcs,h]

theorem mark_only_demand (o : Op) (n : Node) (i : Fin 3) (d : Int)
    (h : Origin.mark i d∈origins o n) : n.1=true := by
  rcases n with ⟨s,k⟩
  cases s
  · cases o <;> simp [origins,ordinaryArcs,freshArcs] at h
    all_goals split at h <;> simp_all
  · rfl

theorem ordinary_shared (o : Op) (i j : Fin 3) (d : Int) (s : Bool) :
    Origin.ordinary j d∈origins o (s,i) ↔ Origin.ordinary j d∈ordinaryArcs o i := by
  unfold origins
  rw [List.mem_append]
  have h : Origin.ordinary j d∉freshArcs o (s,i) := by
    cases o <;> cases s <;> simp [freshArcs]
    all_goals split <;> simp_all
  simp [h]

def evalOrigin (st : State) (n : Node) : Origin→Int
| .born v => v
| .ordinary j d => st (n.1,j)+d
| .mark j d => st (false,j)+d

def update (o : Op) (st : State) (n : Node) : Int :=
  ((origins o n).map (evalOrigin st n)).min?.getD 0

theorem update_attains (o : Op) (st : State) (n : Node) :
    (∃ a,a∈origins o n ∧ evalOrigin st n a=update o st n) ∧
    ∀ a,a∈origins o n → update o st n≤evalOrigin st n a := by
  have hne : (origins o n).map (evalOrigin st n)≠[] := by
    intro h
    exact origins_nonempty o n (List.map_eq_nil_iff.mp h)
  cases h : ((origins o n).map (evalOrigin st n)).min? with
  | none => exact False.elim (hne (List.min?_eq_none_iff.mp h))
  | some x =>
    have hh := List.min?_eq_some_iff.mp h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hh.1
    unfold update
    rw [h]
    exact ⟨⟨a,ha,he⟩,fun a ha => hh.2 _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

def bandAt (p : Bounds) (i : Fin 3) : Band :=
  if i=0 then p.a else if i=1 then p.b else p.c
def signed (p : Bounds) (n : Node) : Int :=
  if n.1 then -(bandAt p n.2).lo else (bandAt p n.2).hi

theorem upper_update (p : Bounds) (w : Int) (n : Node) :
    update (.upper 2 w) (signed p) n=signed (upperC p w) n := by
  rcases n with ⟨s,i⟩
  cases s <;> rcases fin3_cases i with rfl|rfl|rfl <;>
    simp [update,origins,ordinaryArcs,freshArcs,evalOrigin,other,signed,bandAt,upperC,List.min?_cons] <;> omega

theorem lower_update (p : Bounds) (q : Int) (n : Node) :
    update (.lower 2 q) (signed p) n=signed (lowerC p q) n := by
  rcases n with ⟨s,i⟩
  cases s <;> rcases fin3_cases i with rfl|rfl|rfl <;>
    simp [update,origins,ordinaryArcs,freshArcs,evalOrigin,other,signed,bandAt,lowerC,List.min?_cons] <;> omega

theorem keep_update (p : Bounds) (w : Int) (n : Node)
    (hn : normalized p) (h0 : 0≤p.c.lo) :
    update (.keep 2 w) (signed p) n=signed (slide p ⟨w,w⟩) n := by
  have hs := slide_stationary p ⟨w,w⟩ hn h0
  rcases n with ⟨s,i⟩
  cases s <;> rcases fin3_cases i with rfl|rfl|rfl <;>
    simp [update,origins,ordinaryArcs,freshArcs,evalOrigin,signed,bandAt,slide,pairBand,intersect,List.min?_cons] <;>
    unfold normalized at hn <;> omega

def removed (p : Bounds) (q K : Int) (io : Bool) : Bounds :=
  ⟨⟨if io then max 0 (q-p.a.hi) else 0,K⟩,
   ⟨if io then max 0 (q-p.b.hi) else 0,K⟩,p.c⟩

theorem remove_update (p : Bounds) (q K : Int) (io : Bool) (n : Node) :
    update (.remove 2 q K io) (signed p) n=signed (removed p q K io) n := by
  rcases n with ⟨s,i⟩
  cases io <;> cases s <;> rcases fin3_cases i with rfl|rfl|rfl <;>
    simp [update,origins,ordinaryArcs,freshArcs,evalOrigin,signed,bandAt,removed,List.min?_cons] <;> omega

#print axioms remove_update
#print axioms origins_nonempty
#print axioms mark_only_demand
#print axioms ordinary_shared
#print axioms update_attains
#print axioms upper_update
#print axioms lower_update
#print axioms keep_update
end Q2TraceBuild
