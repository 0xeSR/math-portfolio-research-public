import Q2RankClipping
import Q2ChosenTrace
namespace GilbertQ2TimestampBridge
open GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence
open Q2TraceBuild Q2ChosenTrace
set_option autoImplicit false
set_option maxHeartbeats 4000000

/- Coarsen exact global timestamps at a fixed first-shared-switch
   time. For distances use latest birth; for demands latest mark.
   A tied label newer than the cutoff must displace an old tied one. -/
def project (cut:Nat) (n:Node) (a:Label) : Ranked :=
  ⟨a.value,decide (cut≤if n.1 then a.mark else a.birth)⟩

theorem project_prefer (cut:Nat) (n:Node) (a b:Label)
    (ha:n.1=false→a.mark=0) (hb:n.1=false→b.mark=0)
    (h:a.prefer b) : Rel (project cut n a) (project cut n b) := by
  rcases n with ⟨s,i⟩
  cases s <;> simp [project,Rel,Label.prefer] at * <;> omega

theorem project_add (cut:Nat) (s:Bool) (i j:Fin 3) (a:Label) (d:Int) :
    project cut (s,i) (addOrd a d)=plusRank d (project cut (s,j) a) := by
  cases s <;> simp [project,addOrd,plusRank,Int.add_comm]

theorem project_birth (cut t:Nat) (n:Node) (v:Int) (h:cut≤t) :
    project cut n (makeBirth n v t)=fresh v := by
  rcases n with ⟨s,i⟩
  cases s <;> simp [project,makeBirth,fresh,h]

theorem project_mark (cut t:Nat) (i j:Fin 3) (d:Int) (a:Label) (h:cut≤t) :
    project cut (true,i) (setMark a d t)=marking d (project cut (false,j) a) := by
  simp [project,setMark,marking,fresh,h,Int.add_comm]

theorem distance_labels (ops:Nat→Op) (init:State) (t:Nat) (n:Node) (h:n.1=false) :
    (rows ops init t n).mark=0 := by
  obtain ⟨c,hc⟩:=selected_trace ops init t n
  exact (distance_no_marks hc h).2

theorem selected_label_projects_best (cut:Nat) (ops:Nat→Op) (init:State) (t:Nat) (n:Node)
    (a:Label) (cnt:Nat) (tr:Trace ops init t n a cnt) :
    Rel (project cut n (rows ops init t n)) (project cut n a) :=
  project_prefer cut n _ _ (distance_labels ops init t n) (fun hn=>(distance_no_marks tr hn).2) (selected_preferred tr)

/- Actual local candidates preserve coarse origin priority. Their
   projected values are precisely birth, ordinary and marked updates. -/
def projectedOrigin (cut:Nat) (r:Row) (n:Node) : Origin→Ranked
  | .born v=>fresh v
  | .ordinary j d=>plusRank d (project cut (n.1,j) (r (n.1,j)))
  | .mark j d=>marking d (project cut (false,j) (r (false,j)))

theorem eval_projected (cut:Nat) (ops:Nat→Op) (init:State) (t:Nat) (n:Node) (a:Origin)
    (hcut:cut≤t+1) (ha:a∈origins (ops t) n) :
    project cut n (evaluate (rows ops init t) t n a).label=projectedOrigin cut (rows ops init t) n a := by
  cases a with
  | born v=>exact project_birth cut (t+1) n v hcut
  | ordinary j d=>
    rcases n with ⟨s,i⟩
    exact project_add cut s i j _ d
  | mark j d=>
    rcases n with ⟨s,i⟩
    have hs:=mark_only_demand _ _ _ _ ha
    change s=true at hs
    subst s
    exact project_mark cut (t+1) i j d _ hcut

theorem selected_projection_local (cut:Nat) (ops:Nat→Op) (init:State) (t:Nat) (n:Node)
    (hcut:cut≤t+1) :
    (∃ a,a∈origins (ops t) n ∧ project cut n (rows ops init (t+1) n)=projectedOrigin cut (rows ops init t) n a) ∧
    ∀ a,a∈origins (ops t) n→Rel (project cut n (rows ops init (t+1) n)) (projectedOrigin cut (rows ops init t) n a) := by
  have h:=chosen_spec (ops t) (rows ops init t) t n
  obtain ⟨a,ha,he⟩:=h.1
  refine ⟨⟨a,ha,?_⟩,?_⟩
  · change project cut n (chosen (ops t) (rows ops init t) t n).label=_
    rw [he,eval_projected cut ops init t n a hcut ha]
  · intro b hb
    rw [←eval_projected cut ops init t n b hcut hb]
    apply project_prefer
    · exact distance_labels ops init (t+1) n
    · intro hfalse
      cases b with
      | born v=>simp [evaluate,makeBirth,hfalse]
      | ordinary j d=>
        have hx:=distance_labels ops init t (n.1,j) hfalse
        simpa [evaluate,addOrd] using hx
      | mark j d=>
        have hh:=mark_only_demand _ _ _ _ hb
        rw [hfalse] at hh
        contradiction
    · exact cand_label (h.2 b hb)

#print axioms selected_label_projects_best
#print axioms selected_projection_local
end GilbertQ2TimestampBridge
