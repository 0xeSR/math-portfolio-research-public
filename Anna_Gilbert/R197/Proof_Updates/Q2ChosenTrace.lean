import Q2TraceBuild
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2ChosenTrace
open Q2TraceBuild

structure Label where
  value : Int
  mark : Nat
  birth : Nat
deriving DecidableEq

def Label.prefer (a b : Label) : Prop :=
  a.value < b.value ∨ a.value=b.value ∧
    (b.mark<a.mark ∨ a.mark=b.mark ∧ b.birth≤a.birth)

instance (a b : Label) : Decidable (a.prefer b) := by
  unfold Label.prefer
  infer_instance

theorem prefer_total (a b : Label) : a.prefer b ∨ b.prefer a := by
  unfold Label.prefer
  omega

theorem prefer_trans {a b c : Label} (h1 : a.prefer b) (h2 : b.prefer c) : a.prefer c := by
  unfold Label.prefer at *
  omega

theorem prefer_antisymm {a b : Label} (h1 : a.prefer b) (h2 : b.prefer a) : a=b := by
  have he1 : a.value=b.value := by unfold Label.prefer at *; omega
  have he2 : a.mark=b.mark := by unfold Label.prefer at *; omega
  have he3 : a.birth=b.birth := by unfold Label.prefer at *; omega
  cases a; cases b; simp_all

theorem prefer_value {a b : Label} (h : a.prefer b) : a.value≤b.value := by
  unfold Label.prefer at h
  omega

def addOrd (a : Label) (d : Int) : Label := ⟨a.value+d,a.mark,a.birth⟩
def setMark (a : Label) (d : Int) (t : Nat) : Label := ⟨a.value+d,t,a.birth⟩
def makeBirth (n : Node) (v : Int) (t : Nat) : Label :=
  ⟨v,if n.1 then t else 0,t⟩

theorem prefer_addOrd {a b : Label} (h : a.prefer b) (d : Int) :
    (addOrd a d).prefer (addOrd b d) := by
  unfold Label.prefer addOrd at *
  dsimp
  omega

theorem prefer_setMark {a b : Label} (h : a.prefer b) (hm : a.mark=b.mark)
    (d : Int) (t : Nat) : (setMark a d t).prefer (setMark b d t) := by
  unfold Label.prefer setMark at *
  dsimp
  omega

structure Candidate where
  label : Label
  origin : Origin

def rank (a : Origin) : Nat :=
  match a with
  | .born _ => 3
  | .ordinary i _ => i.val
  | .mark i _ => i.val

def Candidate.prefer (a b : Candidate) : Prop :=
  a.label.value < b.label.value ∨ a.label.value=b.label.value ∧
    (b.label.mark<a.label.mark ∨ a.label.mark=b.label.mark ∧
      (b.label.birth<a.label.birth ∨ a.label.birth=b.label.birth ∧ rank a.origin≤rank b.origin))

instance (a b : Candidate) : Decidable (a.prefer b) := by
  unfold Candidate.prefer
  infer_instance

theorem cand_total (a b : Candidate) : a.prefer b ∨ b.prefer a := by
  unfold Candidate.prefer
  omega

theorem cand_trans {a b c : Candidate} (h1 : a.prefer b) (h2 : b.prefer c) : a.prefer c := by
  unfold Candidate.prefer at *
  omega

theorem cand_label {a b : Candidate} (h : a.prefer b) : a.label.prefer b.label := by
  unfold Candidate.prefer Label.prefer at *
  omega

theorem cand_tie {a b : Candidate} (h : a.prefer b) (he : a.label=b.label) :
    rank a.origin≤rank b.origin := by
  unfold Candidate.prefer at h
  rw [he] at h
  omega

def select (a : Candidate) (xs : List Candidate) : Candidate :=
  match xs with
  | [] => a
  | b::bs => select (if b.prefer a then b else a) bs

theorem select_min (a : Candidate) (xs : List Candidate) :
    select a xs∈a::xs ∧ ∀ b∈a::xs,(select a xs).prefer b := by
  induction xs generalizing a with
  | nil =>
    refine ⟨by simp [select],?_⟩
    intro b hb
    have he : b=a := by simpa using hb
    subst b
    unfold select Candidate.prefer
    omega
  | cons b bs ih =>
    unfold select
    by_cases hab : b.prefer a
    · rw [if_pos hab]
      have h := ih b
      refine ⟨List.mem_cons_of_mem _ h.1,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with he|he
      · subst c
        exact cand_trans (h.2 b (by simp)) hab
      · exact h.2 c he
    · rw [if_neg hab]
      have h := ih a
      refine ⟨?_,?_⟩
      · rcases List.mem_cons.mp h.1 with he|he
        · simp [he]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
      · intro c hc
        rcases List.mem_cons.mp hc with he|he
        · subst c
          exact h.2 _ (by simp)
        · rcases List.mem_cons.mp he with hh|hh
          · subst c
            have hab' : a.prefer b := by
              rcases cand_total a b with h|h
              · exact h
              · exact False.elim (hab h)
            exact cand_trans (h.2 a (by simp)) hab'
          · exact h.2 c (List.mem_cons_of_mem _ hh)

abbrev Row := Node→Label

def evaluate (r : Row) (t : Nat) (n : Node) (a : Origin) : Candidate :=
  ⟨match a with
    | .born v => makeBirth n v (t+1)
    | .ordinary j d => addOrd (r (n.1,j)) d
    | .mark j d => setMark (r (false,j)) d (t+1),a⟩

def chosen (o : Op) (r : Row) (t : Nat) (n : Node) : Candidate :=
  match (origins o n).map (evaluate r t n) with
  | [] => ⟨⟨0,0,0⟩,.born 0⟩
  | a::xs => select a xs

theorem chosen_spec (o : Op) (r : Row) (t : Nat) (n : Node) :
    (∃ a,a∈origins o n ∧ chosen o r t n=evaluate r t n a) ∧
    ∀ a,a∈origins o n → (chosen o r t n).prefer (evaluate r t n a) := by
  have hne : (origins o n).map (evaluate r t n)≠[] := by
    intro h
    exact origins_nonempty o n (List.map_eq_nil_iff.mp h)
  cases h : (origins o n).map (evaluate r t n) with
  | nil => exact False.elim (hne h)
  | cons a xs =>
    unfold chosen
    rw [h]
    have hh := select_min a xs
    have hm : select a xs∈(origins o n).map (evaluate r t n) := by rw [h]; exact hh.1
    obtain ⟨b,hb,hb'⟩ := List.mem_map.mp hm
    refine ⟨⟨b,hb,hb'.symm⟩,?_⟩
    intro b hb
    apply hh.2
    rw [←h]
    exact List.mem_map.mpr ⟨b,hb,rfl⟩

theorem evaluate_value (r : Row) (t : Nat) (n : Node) (a : Origin) :
    (evaluate r t n a).label.value=evalOrigin (fun m => (r m).value) n a := by
  cases a <;> rfl

theorem chosen_value (o : Op) (r : Row) (t : Nat) (n : Node) :
    (chosen o r t n).label.value=update o (fun m => (r m).value) n := by
  have h := chosen_spec o r t n
  have hu := update_attains o (fun m => (r m).value) n
  obtain ⟨a,ha,ha'⟩ := h.1
  obtain ⟨b,hb,hb'⟩ := hu.1
  have h1 := hu.2 a ha
  have h2 := prefer_value (cand_label (h.2 b hb))
  rw [evaluate_value,hb'] at h2
  rw [ha',evaluate_value]
  rw [ha',evaluate_value] at h2
  omega

def rows (ops : Nat→Op) (init : State) : Nat→Row
| 0 => fun n => ⟨init n,0,0⟩
| t+1 => fun n => (chosen (ops t) (rows ops init t) t n).label

def numerical (ops : Nat→Op) (init : State) : Nat→State
| 0 => init
| t+1 => update (ops t) (numerical ops init t)

theorem rows_numeric (ops : Nat→Op) (init : State) (t : Nat) (n : Node) :
    (rows ops init t n).value=numerical ops init t n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    change (chosen (ops t) (rows ops init t) t n).label.value=_
    rw [chosen_value]
    have h : (fun m => (rows ops init t m).value)=numerical ops init t := by
      funext m
      exact ih m
    rw [h]
    rfl

inductive Trace (ops : Nat→Op) (init : State) : Nat→Node→Label→Nat→Prop
| init (n) : Trace ops init 0 n ⟨init n,0,0⟩ 0
| born {t n v} (h : Origin.born v∈origins (ops t) n) :
    Trace ops init (t+1) n (makeBirth n v (t+1)) 0
| ordinary {t n j d a count} (h : Origin.ordinary j d∈origins (ops t) n)
    (p : Trace ops init t (n.1,j) a count) :
    Trace ops init (t+1) n (addOrd a d) count
| marked {t n j d a count} (h : Origin.mark j d∈origins (ops t) n)
    (p : Trace ops init t (false,j) a count) :
    Trace ops init (t+1) n (setMark a d (t+1)) (count+1)

theorem distance_no_marks {ops : Nat→Op} {init : State} {t : Nat} {n : Node}
    {a : Label} {count : Nat} (p : Trace ops init t n a count)
    (h : n.1=false) : count=0 ∧ a.mark=0 := by
  induction p with
  | init => exact ⟨rfl,rfl⟩
  | born hmem => simp [makeBirth,h]
  | ordinary hmem p ih =>
    have hh := ih h
    exact ⟨hh.1,hh.2⟩
  | marked hmem p ih =>
    have hh := mark_only_demand _ _ _ _ hmem
    rw [h] at hh
    contradiction

theorem trace_marks_bound {ops : Nat→Op} {init : State} {t : Nat} {n : Node}
    {a : Label} {count : Nat} (p : Trace ops init t n a count) : count≤1 := by
  induction p with
  | init => omega
  | born => omega
  | ordinary _ _ ih => exact ih
  | marked _ p _ => have hh := distance_no_marks p rfl; omega

theorem trace_timestamp_bound {ops : Nat→Op} {init : State} {t : Nat} {n : Node}
    {a : Label} {count : Nat} (p : Trace ops init t n a count) :
    a.birth≤t ∧ a.mark≤t := by
  induction p with
  | init => simp
  | born => unfold makeBirth; dsimp; split <;> omega
  | ordinary _ _ ih => unfold addOrd; dsimp; omega
  | marked _ _ ih => unfold setMark; dsimp; omega

theorem selected_trace (ops : Nat→Op) (init : State) (t : Nat) (n : Node) :
    ∃ count,Trace ops init t n (rows ops init t n) count := by
  induction t generalizing n with
  | zero => exact ⟨0,Trace.init n⟩
  | succ t ih =>
    obtain ⟨a,ha,he⟩ := (chosen_spec (ops t) (rows ops init t) t n).1
    change ∃ count,Trace ops init (t+1) n (chosen (ops t) (rows ops init t) t n).label count
    rw [he]
    cases a with
    | born v => exact ⟨0,Trace.born ha⟩
    | ordinary j d =>
      obtain ⟨c,hc⟩ := ih (n.1,j)
      exact ⟨c,Trace.ordinary ha hc⟩
    | mark j d =>
      obtain ⟨c,hc⟩ := ih (false,j)
      exact ⟨c+1,Trace.marked ha hc⟩

theorem selected_preferred {ops : Nat→Op} {init : State} {t : Nat} {n : Node}
    {a : Label} {count : Nat} (p : Trace ops init t n a count) :
    (rows ops init t n).prefer a := by
  induction p with
  | init => exact (prefer_total _ _).elim id id
  | @born t n v h =>
    exact cand_label ((chosen_spec (ops t) (rows ops init t) t n).2 (.born v) h)
  | @ordinary t n j d a count h p ih =>
    have hC := cand_label ((chosen_spec (ops t) (rows ops init t) t n).2 (.ordinary j d) h)
    exact prefer_trans hC (prefer_addOrd ih d)
  | @marked t n j d a count h p ih =>
    have hC := cand_label ((chosen_spec (ops t) (rows ops init t) t n).2 (.mark j d) h)
    obtain ⟨c,hc⟩ := selected_trace ops init t (false,j)
    have h1 := (distance_no_marks hc rfl).2
    have h2 := (distance_no_marks p rfl).2
    exact prefer_trans hC (prefer_setMark ih (h1.trans h2.symm) d (t+1))

theorem chosen_smallest_ordinary (ops : Nat→Op) (init : State) (t : Nat) (n : Node)
    (i j : Fin 3) (a b : Int)
    (ho : (chosen (ops t) (rows ops init t) t n).origin=Origin.ordinary i a)
    (hj : Origin.ordinary j b∈origins (ops t) n)
    (he : (rows ops init (t+1) n)=addOrd (rows ops init t (n.1,j)) b) :
    i.val≤j.val := by
  have h := (chosen_spec (ops t) (rows ops init t) t n).2 (.ordinary j b) hj
  have he' : (chosen (ops t) (rows ops init t) t n).label =
      (evaluate (rows ops init t) t n (.ordinary j b)).label := he
  have hh := cand_tie h he'
  rw [ho] at hh
  exact hh

#print axioms distance_no_marks
#print axioms trace_marks_bound
#print axioms trace_timestamp_bound
#print axioms selected_trace
#print axioms selected_preferred
#print axioms chosen_smallest_ordinary
#print axioms select_min
#print axioms chosen_spec
#print axioms chosen_value
#print axioms rows_numeric
end Q2ChosenTrace
