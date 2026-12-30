import Q2TimestampBridge
namespace GilbertQ2ActualTraceRank
open GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence GilbertQ2RankClipping GilbertQ2TimestampBridge
open Q2TraceBuild Q2ChosenTrace
set_option autoImplicit false
set_option maxHeartbeats 5000000

def atR (r:R) (n:Node) : Ranked :=
  if n.1 then (if n.2=0 then r.ra else if n.2=1 then r.rb else r.rc)
  else (if n.2=0 then r.da else if n.2=1 then r.db else r.dc)

def asR (cut:Nat) (r:Row) : R := ⟨project cut (false,0) (r (false,0)),project cut (false,1) (r (false,1)),project cut (false,2) (r (false,2)),
  project cut (true,0) (r (true,0)),project cut (true,1) (r (true,1)),project cut (true,2) (r (true,2))⟩

theorem atR_asR (cut:Nat) (r:Row) (n:Node) : atR (asR cut r) n=project cut n (r n) := by
  rcases n with ⟨s,i⟩
  have h:i=0∨i=1∨i=2:=by omega
  cases s <;> rcases h with h|h|h <;> subst i <;> rfl

def coarseOrigin (r:R) (n:Node) : Origin→Ranked
  | .born v=>fresh v
  | .ordinary j d=>plusRank d (atR r (n.1,j))
  | .mark j d=>marking d (atR r (false,j))

theorem coarse_matches (cut:Nat) (r:Row) (n:Node) (a:Origin) : coarseOrigin (asR cut r) n a=projectedOrigin cut r n a := by
  cases a <;> simp [coarseOrigin,projectedOrigin,atR_asR]

def best (a:Ranked) : List Ranked→Ranked
  | []=>a
  | b::t=>best (prefer a b) t

theorem prefer_member (a b:Ranked) : prefer a b=a∨prefer a b=b := by
  unfold prefer
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · have h:a.v=b.v:=by omega
      cases ha:a.fresh <;> cases hb:b.fresh
      · left; cases a; simp_all
      · right; cases b; simp_all
      · left; cases a; simp_all
      · left; cases a; simp_all

theorem best_spec (a:Ranked) (xs:List Ranked) : best a xs∈a::xs ∧ ∀ b,b∈a::xs→Rel (best a xs) b := by
  induction xs generalizing a with
  | nil=>
    refine ⟨by simp [best],?_⟩
    intro b hb
    simp at hb
    subst b
    exact ⟨Int.le_refl _,fun _ h=>h⟩
  | cons b t ih=>
    have h:=ih (prefer a b)
    simp only [best]
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp h.1 with he|he
      · rw [he]
        rcases prefer_member a b with hp|hp <;> simp [hp]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
    · intro x hx
      rcases List.mem_cons.mp hx with he|he
      · subst x
        exact rel_trans _ _ _ (h.2 _ (by simp)) (prefer_first a b)
      · rcases List.mem_cons.mp he with he|he
        · subst x
          exact rel_trans _ _ _ (h.2 _ (by simp)) (prefer_second a b)
        · exact h.2 x (List.mem_cons_of_mem _ he)

theorem rel_antisymm (a b:Ranked) (ha:Rel a b) (hb:Rel b a) : a=b := by
  have he:a.v=b.v:=by have h1:=ha.1;have h2:=hb.1;omega
  have hf:a.fresh=b.fresh:=by
    cases h1:a.fresh <;> cases h2:b.fresh <;> try rfl
    · have hh:=ha.2 he h2; simp [h1] at hh
    · have hh:=hb.2 he.symm h1; simp [h2] at hh
  cases a;cases b;simp_all

def bestOf (xs:List Ranked) : Ranked := match xs with
  | []=>fresh 0
  | a::t=>best a t

theorem bestOf_exact (xs:List Ranked) (p:Ranked) (hp:p∈xs)
    (hbest:∀ b,b∈xs→Rel p b) : bestOf xs=p := by
  cases xs with
  | nil=>simp at hp
  | cons a t=>
    have h:=best_spec a t
    exact rel_antisymm _ _ (h.2 _ hp) (hbest _ h.1)

def rankOriginStep (o:Q2TraceBuild.Op) (p:R) (n:Node) : Ranked := bestOf ((origins o n).map (coarseOrigin p n))

theorem actual_choice_rank (cut:Nat) (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) (n:Node)
    (hcut:cut≤t+1) :
    rankOriginStep (ops t) (asR cut (rows ops init t)) n=project cut n (rows ops init (t+1) n) := by
  have h:=selected_projection_local cut ops init t n hcut
  obtain ⟨a,ha,he⟩:=h.1
  apply bestOf_exact
  · exact List.mem_map.mpr ⟨a,ha,by rw [coarse_matches,←he]⟩
  · intro b hb
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb
    rw [coarse_matches]
    exact h.2 c hc

#print axioms actual_choice_rank
end GilbertQ2ActualTraceRank
