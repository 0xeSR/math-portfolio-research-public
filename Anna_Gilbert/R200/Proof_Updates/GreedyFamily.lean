import Std
namespace GreedyFamily

inductive Vertex where
 | a | t | src (s : Bool) | privateV (s : Bool)
 | junction (branch stage : Nat)
 | middle (branch stage : Nat) (arm : Bool)
 deriving DecidableEq, Repr

inductive Edge where
 | source (s : Bool) | heavy (s : Bool) | light (s : Bool)
 | lead (branch : Nat) | tail (branch : Nat)
 | stepL (branch stage : Nat) (arm : Bool)
 | stepR (branch stage : Nat) (arm : Bool)
 deriving DecidableEq, Repr

def endpoints (k : Nat) : Edge → Vertex × Vertex
 | .source s => (.src s,.a)
 | .heavy s => (.src s,.privateV s)
 | .light s => (.t,.privateV s)
 | .lead b => (.a,.junction b 0)
 | .tail b => (.junction b (k-1),.t)
 | .stepL b j a => (.junction b j,.middle b j a)
 | .stepR b j a => (.middle b j a,.junction b (j+1))

def valid (k : Nat) : Edge → Prop
 | .source _ | .heavy _ | .light _ => True
 | .lead b | .tail b => b < k
 | .stepL b j a | .stepR b j a => b < k ∧ j < k-1 ∧ (j < b ∨ a = false)

def wt (k : Nat) : Edge → Nat
 | .heavy _ => 2*k+3
 | _ => 1

theorem noLoops (k : Nat) (e : Edge) : (endpoints k e).1 ≠ (endpoints k e).2 := by
 cases e <;> simp [endpoints]

theorem noParallel (k : Nat) (e f : Edge) :
 (endpoints k e = endpoints k f ∨
 endpoints k e = ((endpoints k f).2,(endpoints k f).1)) → e=f := by
 cases e <;> cases f <;> simp [endpoints] <;> grind

def words : Nat → List (List Bool)
 | 0 => [[]]
 | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_length (n : Nat) : (words n).length = 2^n := by
 induction n with
 | zero => simp [words]
 | succ n ih => simp [words, ih, Nat.pow_succ]; omega

theorem words_member_length {n : Nat} {w : List Bool} (h : w ∈ words n) :
 w.length = n := by
 induction n generalizing w with
 | zero => simpa [words] using h
 | succ n ih =>
   simp only [words, List.mem_append, List.mem_map] at h
   rcases h with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;> simp [ih hv]

def stages (b : Nat) : Nat → Nat → List Bool → List Edge
 | 0, _, _ => []
 | n+1, j, bits =>
   let a := if j < b then bits.headD false else false
   .stepL b j a :: .stepR b j a :: stages b n (j+1) bits.tail

def branchPath (k b : Nat) (bits : List Bool) : List Edge :=
 .lead b :: stages b (k-1) 0 bits ++ [.tail b]

def cycleEdges (k : Nat) (s : Bool) (b : Nat) (bits : List Bool) : List Edge :=
 .source s :: branchPath k b bits ++ [.light s,.heavy s]

structure Cycle where
 src : Bool
 branch : Nat
 bits : List Bool
 deriving DecidableEq, Repr

def branchCycles (b : Nat) : List Cycle :=
 (words b).map (Cycle.mk false b) ++ (words b).map (Cycle.mk true b)

def family : Nat → List Cycle
 | 0 => []
 | b+1 => family b ++ branchCycles b

theorem branchCycles_length (b : Nat) : (branchCycles b).length = 2 * 2^b := by
 simp [branchCycles, words_length]; omega

theorem family_length (k : Nat) : (family k).length + 2 = 2 * 2^k := by
 induction k with
 | zero => simp [family]
 | succ k ih =>
   simp [family, branchCycles_length, Nat.pow_succ] at *
   omega

theorem branchCycles_branch {b : Nat} {c : Cycle} (h : c ∈ branchCycles b) : c.branch = b := by
 simp only [branchCycles, List.mem_append, List.mem_map] at h
 rcases h with ⟨w,_,rfl⟩ | ⟨w,_,rfl⟩ <;> rfl

theorem family_branch_lt {k : Nat} {c : Cycle} (h : c ∈ family k) : c.branch < k := by
 induction k with
 | zero => simp [family] at h
 | succ k ih =>
   simp only [family, List.mem_append] at h
   rcases h with h|h
   · exact Nat.lt_succ_of_lt (ih h)
   · have := branchCycles_branch h; omega

def tag : Edge → Option Nat
 | .source _ | .heavy _ | .light _ => none
 | .lead b | .tail b | .stepL b _ _ | .stepR b _ _ => some b

def owner : Edge → Option Bool
 | .source s | .heavy s | .light s => some s
 | _ => none

-- Each incidence is membership in the explicit edge list of that cycle.
def hit (k : Nat) (e : Edge) (c : Cycle) : Bool :=
 decide (e ∈ cycleEdges k c.src c.branch c.bits)

def count (k : Nat) (e : Edge) (cs : List Cycle) : Nat :=
 (cs.filter (hit k e)).length

theorem stages_tag {b n j : Nat} {w : List Bool} {e : Edge}
 (h : e ∈ stages b n j w) : tag e = some b := by
 induction n generalizing j w with
 | zero => simp [stages] at h
 | succ n ih =>
   simp only [stages,List.mem_cons] at h
   rcases h with rfl | rfl | h
   · rfl
   · rfl
   · exact ih h

theorem hit_characterize (k : Nat) (e : Edge) (c : Cycle) :
 hit k e c = true →
 (owner e = some c.src ∨ tag e = some c.branch) := by
 intro h
 have hh : e ∈ cycleEdges k c.src c.branch c.bits := of_decide_eq_true h
 simp only [cycleEdges,branchPath,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hh
 rcases hh with ((h | (h | h) | h) | h | h)
 · subst e; exact Or.inl rfl
 · subst e; exact Or.inr rfl
 · exact Or.inr (stages_tag h)
 · subst e; exact Or.inr rfl
 · subst e; exact Or.inl rfl
 · subst e; exact Or.inl rfl

theorem lead_hits (k b : Nat) (c : Cycle) (h : c.branch = b) :
 hit k (.lead b) c = true := by
 simp [hit,cycleEdges,branchPath,h]

theorem count_append (k : Nat) (e : Edge) (cs ds : List Cycle) :
 count k e (cs++ds) = count k e cs + count k e ds := by
 simp [count]

theorem filter_len_le {α : Type} (p : α → Bool) (l : List α) :
 (l.filter p).length ≤ l.length := by
 exact List.length_filter_le _ _

theorem count_le (k : Nat) (e : Edge) (cs : List Cycle) :
 count k e cs ≤ cs.length := filter_len_le _ _

theorem count_zero_of_nohits (k : Nat) (e : Edge) (cs : List Cycle)
 (h : ∀ c ∈ cs, hit k e c = false) : count k e cs = 0 := by
 unfold count
 have hz : cs.filter (hit k e) = [] := by
   induction cs with
   | nil => rfl
   | cons c cs ih =>
     have hc := h c (by simp)
     have hh : ∀ c ∈ cs, hit k e c = false := fun c hc => h c (by simp [hc])
     simp [hc, ih hh]
 simp [hz]

theorem count_all_of_hits (k : Nat) (e : Edge) (cs : List Cycle)
 (h : ∀ c ∈ cs, hit k e c = true) : count k e cs = cs.length := by
 unfold count
 have hz : cs.filter (hit k e) = cs := List.filter_eq_self.mpr h
 rw [hz]

theorem count_branch_other (k b j : Nat) (e : Edge)
 (hTag : tag e = some j) (hOwner : owner e = none) (hNe : j ≠ b) :
 count k e (branchCycles b) = 0 := by
 apply count_zero_of_nohits
 intro c hc
 cases hh : hit k e c
 · rfl
 · have hc' := hit_characterize k e c hh
   have hb := branchCycles_branch hc
   simp [hTag,hOwner,hb,hNe] at hc'

theorem source_count_branch (k b : Nat) (e : Edge) (s : Bool)
 (hOwner : owner e = some s) (hTag : tag e = none) :
 count k e (branchCycles b) ≤ 2^b := by
 unfold branchCycles
 rw [count_append]
 cases s with
 | false =>
   have hz : count k e ((words b).map (Cycle.mk true b)) = 0 := by
     apply count_zero_of_nohits
     intro c hc
     simp only [List.mem_map] at hc
     obtain ⟨w,_,rfl⟩ := hc
     cases hh : hit k e (Cycle.mk true b w)
     · rfl
     · have := hit_characterize k e (Cycle.mk true b w) hh
       simp [hOwner,hTag] at this
   rw [hz, Nat.add_zero]
   calc
    _ ≤ ((words b).map (Cycle.mk false b)).length := count_le _ _ _
    _ = _ := by simp [words_length]
 | true =>
   have hz : count k e ((words b).map (Cycle.mk false b)) = 0 := by
     apply count_zero_of_nohits
     intro c hc
     simp only [List.mem_map] at hc
     obtain ⟨w,_,rfl⟩ := hc
     cases hh : hit k e (Cycle.mk false b w)
     · rfl
     · have := hit_characterize k e (Cycle.mk false b w) hh
       simp [hOwner,hTag] at this
   rw [hz, Nat.zero_add]
   calc
    _ ≤ ((words b).map (Cycle.mk true b)).length := count_le _ _ _
    _ = _ := by simp [words_length]

theorem source_count_family (k n : Nat) (e : Edge) (s : Bool)
 (hOwner : owner e = some s) (hTag : tag e = none) :
 count k e (family n) < 2^n := by
 induction n with
 | zero => simp [family,count]
 | succ n ih =>
   rw [family,count_append,Nat.pow_succ]
   have hb := source_count_branch k n e s hOwner hTag
   omega

theorem branch_count_family (k n j : Nat) (e : Edge)
 (hTag : tag e = some j) (hOwner : owner e = none) :
 count k e (family n) ≤ 2 * 2^j := by
 induction n with
 | zero => simp [family,count]
 | succ n ih =>
   rw [family,count_append]
   by_cases hj : j=n
   · subst j
     have hz : count k e (family n) = 0 := by
       apply count_zero_of_nohits
       intro c hc
       have hlt := family_branch_lt hc
       cases hh : hit k e c
       · rfl
       · have hc' := hit_characterize k e c hh
         simp [hTag,hOwner] at hc'
         omega
     rw [hz,Nat.zero_add]
     calc
      _ ≤ (branchCycles n).length := count_le _ _ _
      _ = _ := branchCycles_length _
   · rw [count_branch_other k n j e hTag hOwner hj,Nat.add_zero]
     exact ih

theorem lead_count (k n : Nat) :
 count k (.lead n) (family (n+1)) = 2 * 2^n := by
 rw [family,count_append]
 have hz : count k (.lead n) (family n) = 0 := by
   apply count_zero_of_nohits
   intro c hc
   have hlt := family_branch_lt hc
   cases hh : hit k (.lead n) c
   · rfl
   · have hc' := hit_characterize k (.lead n) c hh
     simp [tag,owner] at hc'
     omega
 rw [hz,Nat.zero_add]
 rw [count_all_of_hits k (.lead n) (branchCycles n)
   (fun c hc => lead_hits k n c (branchCycles_branch hc)),branchCycles_length]

theorem branch_smaller_strict (k n j : Nat) (e : Edge)
 (hj : j<n) (hTag : tag e = some j) (hOwner : owner e = none) :
 count k e (family (n+1)) < count k (.lead n) (family (n+1)) := by
 rw [lead_count]
 have hb := branch_count_family k (n+1) j e hTag hOwner
 have hp : 2^j < 2^n := Nat.pow_lt_pow_right (by omega) hj
 omega

theorem source_strict (k n : Nat) (e : Edge) (s : Bool)
 (hOwner : owner e = some s) (hTag : tag e = none) :
 count k e (family (n+1)) < count k (.lead n) (family (n+1)) := by
 rw [lead_count]
 have hs := source_count_family k (n+1) e s hOwner hTag
 simpa [Nat.pow_succ, Nat.mul_comm] using hs

theorem absent_branch_zero (k n j : Nat) (e : Edge)
 (hj : n ≤ j) (hTag : tag e = some j) (hOwner : owner e = none) :
 count k e (family n) = 0 := by
 apply count_zero_of_nohits
 intro c hc
 have hb := family_branch_lt hc
 cases hh : hit k e c
 · rfl
 · have hc' := hit_characterize k e c hh
   simp [hTag,hOwner] at hc'
   omega

theorem count_full_iff (k : Nat) (e : Edge) (cs : List Cycle) :
 count k e cs = cs.length → ∀ c ∈ cs, hit k e c = true := by
 induction cs with
 | nil => simp
 | cons c cs ih =>
   intro h
   cases he : hit k e c
   · have hh : count k e cs ≤ cs.length := count_le _ _ _
     simp [count,he] at h
     unfold count at hh
     omega
   · have htail : count k e cs = cs.length := by
       simp [count,he] at h
       simpa [count] using h
     intro d hd
     rcases List.mem_cons.mp hd with rfl|hd
     · exact he
     · exact ih htail d hd

theorem edge_partition (e : Edge) :
 (∃ s, owner e = some s ∧ tag e = none) ∨
 (∃ b, tag e = some b ∧ owner e = none) := by
 cases e <;> simp [owner,tag]

theorem maximizer_removes_largest (k n : Nat) (e : Edge)
 (hmax : ∀ f, count k f (family (n+1)) ≤ count k e (family (n+1))) :
 tag e = some n ∧ owner e = none ∧
 (∀ c ∈ branchCycles n, hit k e c = true) ∧
 (∀ c ∈ family n, hit k e c = false) := by
 have hl := hmax (.lead n)
 rcases edge_partition e with ⟨s,hs,ht⟩ | ⟨b,hb,ho⟩
 · have hh := source_strict k n e s hs ht
   omega
 · have hbn : b=n := by
     by_cases h : b<n
     · have hh := branch_smaller_strict k n b e h hb ho
       omega
     · by_cases hj : n<b
       · have hz := absent_branch_zero k (n+1) b e (by omega) hb ho
         have hp : 0 < 2^n := Nat.two_pow_pos n
         rw [lead_count,hz] at hl
         omega
       · omega
   subst b
   have hz := absent_branch_zero k n n e (by omega) hb ho
   have hfull : count k e (branchCycles n) = (branchCycles n).length := by
     rw [lead_count,family,count_append,hz,Nat.zero_add] at hl
     have hle := count_le k e (branchCycles n)
     rw [branchCycles_length] at *
     omega
   refine ⟨hb,ho,count_full_iff k e (branchCycles n) hfull,?_⟩
   intro c hc
   have hlt := family_branch_lt hc
   cases hh : hit k e c
   · rfl
   · have hc' := hit_characterize k e c hh
     simp [hb,ho] at hc'
     omega

theorem delete_max_next (k n : Nat) (e : Edge)
 (hmax : ∀ f, count k f (family (n+1)) ≤ count k e (family (n+1))) :
 (family (n+1)).filter (fun c => !(hit k e c)) = family n := by
 obtain ⟨_,_,hyes,hno⟩ := maximizer_removes_largest k n e hmax
 simp only [family,List.filter_append]
 have ha : (family n).filter (fun c => !(hit k e c)) = family n := by
   apply List.filter_eq_self.mpr
   intro c hc
   simp [hno c hc]
 have helper : ∀ cs : List Cycle, (∀ c ∈ cs, hit k e c = true) →
    cs.filter (fun c => !(hit k e c)) = [] := by
   intro cs
   induction cs with
   | nil => simp
   | cons c cs ih =>
     intro h
     have hc := h c (by simp)
     have hh : ∀ c ∈ cs, hit k e c = true := fun c hc => h c (by simp [hc])
     simp [hc,ih hh]
 have hb := helper (branchCycles n) hyes
 simp [ha,hb]

-- Every run of exact greedy maximum incidence takes precisely n deletions.
inductive GreedyRun (k : Nat) : List Cycle → Nat → Prop where
 | done : GreedyRun k [] 0
 | step {cs : List Cycle} {r : Nat} (e : Edge)
   (hne : cs ≠ [])
   (hmax : ∀ f, count k f cs ≤ count k e cs)
   (next : GreedyRun k (cs.filter (fun c => !(hit k e c))) r) :
   GreedyRun k cs (r+1)

theorem greedy_steps (k n r : Nat) (h : GreedyRun k (family n) r) : r=n := by
 induction n generalizing r with
 | zero =>
   cases h with
   | done => rfl
   | step e hne _ _ => exact False.elim (hne rfl)
 | succ n ih =>
   generalize heq : family (n+1) = cs at h
   cases h with
   | done =>
     have hh := family_length (n+1)
     rw [heq] at hh
     simp [Nat.pow_succ] at hh
     have hp : 0 < 2^n := Nat.two_pow_pos n
     omega
   | step e hne hmax hnext =>
     subst cs
     have he := delete_max_next k n e hmax
     rw [he] at hnext
     have hr := ih _ hnext
     omega

theorem stages_length (b n j : Nat) (w : List Bool) :
 (stages b n j w).length = 2*n := by
 induction n generalizing j w with
 | zero => rfl
 | succ n ih => simp [stages,ih]; omega

theorem cycle_weight (k b : Nat) (s : Bool) (w : List Bool) (hk : 0<k) :
 ((cycleEdges k s b w).map (wt k)).sum = 4*k+5 := by
 have hstage : ∀ n j w, ((stages b n j w).map (wt k)).sum = 2*n := by
   intro n
   induction n with
   | zero => simp [stages]
   | succ n ih =>
     intro j w
     simp [stages,wt,ih]; omega
 simp [cycleEdges,branchPath,wt,hstage,List.sum_append]
 omega

theorem unit_deficit (k b : Nat) (s : Bool) (w : List Bool) (hk : 0<k) :
 2 * wt k (.heavy s) - ((cycleEdges k s b w).map (wt k)).sum = 1 := by
 rw [cycle_weight k b s w hk]
 simp [wt]; omega

inductive Walk (k : Nat) : Vertex → Vertex → List Edge → Prop where
 | nil (v : Vertex) : Walk k v v []
 | fwd (e : Edge) {v : Vertex} {es : List Edge}
   (h : Walk k (endpoints k e).2 v es) :
   Walk k (endpoints k e).1 v (e::es)
 | rev (e : Edge) {v : Vertex} {es : List Edge}
   (h : Walk k (endpoints k e).1 v es) :
   Walk k (endpoints k e).2 v (e::es)

theorem walk_append {k : Nat} {u v z : Vertex} {es fs : List Edge}
 (p : Walk k u v es) (q : Walk k v z fs) :
 Walk k u z (es++fs) := by
 induction p with
 | nil => exact q
 | fwd e h ih => exact Walk.fwd e (ih q)
 | rev e h ih => exact Walk.rev e (ih q)

theorem stages_walk (k b n j : Nat) (w : List Bool) :
 Walk k (.junction b j) (.junction b (j+n)) (stages b n j w) := by
 induction n generalizing j w with
 | zero => simp [stages]; exact Walk.nil _
 | succ n ih =>
   unfold stages
   let a := if j < b then w.headD false else false
   have h := ih (j+1) w.tail
   have heq : j+1+n = j+(n+1) := by omega
   rw [heq] at h
   exact Walk.fwd (.stepL b j a) (Walk.fwd (.stepR b j a) h)

theorem branch_walk (k b : Nat) (w : List Bool) :
 Walk k .a .t (branchPath k b w) := by
 have h := stages_walk k b (k-1) 0 w
 simp only [Nat.zero_add] at h
 have ht : Walk k (.junction b (k-1)) .t [.tail b] :=
   Walk.fwd (.tail b) (Walk.nil _)
 have hc := walk_append h ht
 exact Walk.fwd (.lead b) hc

theorem cycle_walk (k b : Nat) (s : Bool) (w : List Bool) :
 Walk k (.src s) (.src s) (cycleEdges k s b w) := by
 have h : Walk k .t (.src s) [.light s,.heavy s] :=
   Walk.fwd (.light s) (Walk.rev (.heavy s) (Walk.nil _))
 exact Walk.fwd (.source s) (walk_append (branch_walk k b w) h)

theorem stages_valid {k b n j : Nat} (hb : b<k) (hj : j+n≤k-1)
 (w : List Bool) (e : Edge) (he : e∈stages b n j w) : valid k e := by
 induction n generalizing j w with
 | zero => simp [stages] at he
 | succ n ih =>
   simp only [stages,List.mem_cons] at he
   rcases he with rfl|rfl|he
   · simp only [valid]
     refine ⟨hb,by omega,?_⟩
     by_cases h : j<b <;> simp [h]
   · simp only [valid]
     refine ⟨hb,by omega,?_⟩
     by_cases h : j<b <;> simp [h]
   · exact ih (by omega) _ he

theorem cycle_valid {k b : Nat} (hb : b<k) (s : Bool) (w : List Bool)
 (e : Edge) (he : e∈cycleEdges k s b w) : valid k e := by
 simp only [cycleEdges,branchPath,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
 rcases he with ((h | (h | h) | h) | h | h)
 · subst e; trivial
 · subst e; exact hb
 · exact stages_valid hb (by omega) w e h
 · subst e; exact hb
 · subst e; trivial
 · subst e; trivial

-- Rank-potential lower bound on every ordinary walk edge; heavy edges add one.
def rank (k : Nat) : Vertex → Nat
 | .src _ => 0
 | .a => 1
 | .junction _ j => 2+2*j
 | .middle _ j _ => 3+2*j
 | .t => 2*k+1
 | .privateV _ => 2*k+2

theorem rank_weight {k : Nat} (hk : 0<k) (e : Edge) (h : valid k e) :
 rank k (endpoints k e).1 ≤ rank k (endpoints k e).2 ∧
 wt k e = rank k (endpoints k e).2 - rank k (endpoints k e).1 +
 (match e with | .heavy _ => 1 | _ => 0) := by
 cases e <;> simp [endpoints,rank,wt] at * <;> omega

-- All cycle descriptors generated have valid edge lists and deficit one.
theorem family_cycle_realized {k : Nat} {c : Cycle} (hc : c∈family k) :
 Walk k (.src c.src) (.src c.src) (cycleEdges k c.src c.branch c.bits) ∧
 (∀ e∈cycleEdges k c.src c.branch c.bits, valid k e) ∧
 2 * wt k (.heavy c.src) - ((cycleEdges k c.src c.branch c.bits).map (wt k)).sum = 1 := by
 have hb := family_branch_lt hc
 exact ⟨cycle_walk _ _ _ _,cycle_valid hb _ _,unit_deficit _ _ _ _ (by omega)⟩

theorem lead_is_max (k n : Nat) (e : Edge) :
 count k e (family (n+1)) ≤ count k (.lead n) (family (n+1)) := by
 rcases edge_partition e with ⟨s,hs,ht⟩ | ⟨b,hb,ho⟩
 · exact Nat.le_of_lt (source_strict k n e s hs ht)
 · by_cases h : b<n
   · exact Nat.le_of_lt (branch_smaller_strict k n b e h hb ho)
   · by_cases hj : n<b
     · rw [absent_branch_zero k (n+1) b e (by omega) hb ho]
       exact Nat.zero_le _
     · have he : b=n := by omega
       subst b
       rw [lead_count]
       exact branch_count_family k (n+1) n e hb ho

theorem greedy_exists (k n : Nat) : GreedyRun k (family n) n := by
 induction n with
 | zero => exact GreedyRun.done
 | succ n ih =>
   have hmax := lead_is_max k n
   have he := delete_max_next k n (.lead n) hmax
   have hn : family (n+1) ≠ [] := by
     intro hh
     have hf := family_length (n+1)
     rw [hh] at hf
     simp [Nat.pow_succ] at hf
     have hp := Nat.two_pow_pos n
     omega
   apply GreedyRun.step (.lead n) hn hmax
   rw [he]
   exact ih

def covers (k : Nat) (es : List Edge) : Prop :=
 ∀ c ∈ family k, ∃ e ∈ es, hit k e c = true

theorem two_source_cover (k : Nat) : covers k [.source false,.source true] := by
 intro c hc
 refine ⟨.source c.src, ?_, ?_⟩
 · cases c.src <;> simp
 · simp [hit,cycleEdges]

theorem no_single_cover (k : Nat) (hk : 2≤k) (e : Edge) :
 ¬covers k [e] := by
 intro h
 have ha : ∀ c ∈ family k, hit k e c = true := by
   intro c hc
   obtain ⟨f,hf,hh⟩ := h c hc
   simp at hf; subst f; exact hh
 have hfull := count_all_of_hits k e (family k) ha
 have hlen := family_length k
 have hk' : k=(k-1)+1 := by omega
 have hmax := lead_is_max k (k-1) e
 rw [lead_count,←hk'] at hmax
 -- use bound of maximum as 2^k, express it via pow successor
 have hp : 2^k = 2*2^(k-1) := by
   calc
    2^k = 2^((k-1)+1) := congrArg (fun n : Nat => 2^n) hk'
    _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
 rw [←hp] at hmax
 have hp4 : 4≤2^k := by
   have hh : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by omega) hk
   simpa using hh
 omega

theorem no_empty_cover (k : Nat) (hk : 2≤k) : ¬covers k [] := by
 intro h
 apply no_single_cover k hk (.source false)
 intro c hc
 obtain ⟨_,he,_⟩ := h c hc
 simp at he

theorem optimum_cover_two (k : Nat) (hk : 2≤k) :
 covers k [.source false,.source true] ∧
 ∀ es : List Edge, covers k es → 2≤es.length := by
 refine ⟨two_source_cover k, ?_⟩
 intro es h
 cases es with
 | nil => exact False.elim (no_empty_cover k hk h)
 | cons e es =>
   cases es with
   | nil => exact False.elim (no_single_cover k hk e h)
   | cons f es => simp

theorem nodup_injective_map {A B : Type} (f : A→B)
 (hinj : ∀ a b, f a=f b → a=b) (xs : List A) (hx : xs.Nodup) :
 (xs.map f).Nodup := by
 induction xs with
 | nil => simp
 | cons x xs ih =>
   rw [List.nodup_cons] at hx
   simp only [List.map_cons,List.nodup_cons,List.mem_map]
   refine ⟨?_,ih hx.2⟩
   intro h
   obtain ⟨a,ha,he⟩ := h
   have hh := hinj a x he
   subst a
   exact hx.1 ha

theorem words_nodup (n : Nat) : (words n).Nodup := by
 induction n with
 | zero => simp [words]
 | succ n ih =>
   rw [words,List.nodup_append]
   refine ⟨nodup_injective_map _ (by simp) _ ih,
     nodup_injective_map _ (by simp) _ ih,?_⟩
   intro a ha b hb
   rcases List.mem_map.mp ha with ⟨w,_,rfl⟩
   rcases List.mem_map.mp hb with ⟨v,_,rfl⟩
   simp

theorem words_complete (n : Nat) (w : List Bool) (h : w.length=n) :
 w∈words n := by
 induction n generalizing w with
 | zero => simpa [words] using h
 | succ n ih =>
   cases w with
   | nil => simp at h
   | cons a w =>
     simp only [List.length_cons,Nat.add_right_cancel_iff] at h
     cases a <;> simp [words,List.mem_append,List.mem_map,ih _ h]

theorem branchCycles_nodup (b : Nat) : (branchCycles b).Nodup := by
 rw [branchCycles,List.nodup_append]
 refine ⟨nodup_injective_map _ (by simp) _ (words_nodup b),
   nodup_injective_map _ (by simp) _ (words_nodup b),?_⟩
 intro a ha c hc
 rcases List.mem_map.mp ha with ⟨w,_,rfl⟩
 rcases List.mem_map.mp hc with ⟨v,_,rfl⟩
 simp

theorem family_nodup (k : Nat) : (family k).Nodup := by
 induction k with
 | zero => simp [family]
 | succ k ih =>
   rw [family,List.nodup_append]
   refine ⟨ih,branchCycles_nodup _,?_⟩
   intro a ha c hc he
   have h1 := family_branch_lt ha
   have h2 := branchCycles_branch hc
   subst c
   omega

def validWalk (k : Nat) (es : List Edge) : Prop := ∀ e∈es, valid k e
def wsum (k : Nat) (es : List Edge) : Nat := (es.map (wt k)).sum

theorem same_rank_walk_bound {k : Nat} (hk : 0<k) {u v : Vertex}
 {es : List Edge} (p : Walk k u v es) (hv : validWalk k es) :
 (rank k v : Int) - (rank k u : Int) ≤ (wsum k es : Int) ∧
 (rank k u : Int) - (rank k v : Int) ≤ (wsum k es : Int) := by
 induction p with
 | nil => simp [wsum]
 | @fwd e v es p ih =>
   have h := rank_weight hk e (hv e (by simp))
   have ht := ih (fun f hf => hv f (by simp [hf]))
   simp only [wsum,List.map_cons,List.sum_cons] at *
   omega
 | @rev e v es p ih =>
   have h := rank_weight hk e (hv e (by simp))
   have ht := ih (fun f hf => hv f (by simp [hf]))
   simp only [wsum,List.map_cons,List.sum_cons] at *
   omega

inductive ForwardLight (k : Nat) : Vertex → Vertex → List Edge → Prop where
 | nil (v : Vertex) : ForwardLight k v v []
 | step (e : Edge) {v : Vertex} {es : List Edge}
   (hLight : ∀ s, e ≠ .heavy s)
   (h : ForwardLight k (endpoints k e).2 v es) :
   ForwardLight k (endpoints k e).1 v (e::es)

theorem rank_strict {k : Nat} (hk : 0<k) (e : Edge) (he : valid k e) :
 rank k (endpoints k e).1 < rank k (endpoints k e).2 := by
 cases e <;> simp [endpoints,rank] at * <;> omega

theorem equality_forces_forward {k : Nat} (hk : 0<k) {u v : Vertex}
 {es : List Edge} (p : Walk k u v es) (hv : validWalk k es)
 (hEq : (wsum k es : Int) = (rank k v : Int) - (rank k u : Int)) :
 ForwardLight k u v es := by
 induction p with
 | nil => exact ForwardLight.nil _
 | @fwd e v es p ih =>
   have h := rank_weight hk e (hv e (by simp))
   have ht : validWalk k es := fun f hf => hv f (by simp [hf])
   have hb := same_rank_walk_bound hk p ht
   simp only [wsum,List.map_cons,List.sum_cons] at hEq hb ⊢
   have hl : ∀ s, e ≠ .heavy s := by
     intro s he
     subst e
     simp [endpoints,rank,wt] at *
     omega
   have hgap : wt k e = rank k (endpoints k e).2 - rank k (endpoints k e).1 := by
     cases e <;> simp_all
   apply ForwardLight.step e hl
   apply ih ht
   unfold wsum
   omega
 | @rev e v es p ih =>
   have h := rank_weight hk e (hv e (by simp))
   have hs := rank_strict hk e (hv e (by simp))
   have ht : validWalk k es := fun f hf => hv f (by simp [hf])
   have hb := same_rank_walk_bound hk p ht
   simp only [wsum,List.map_cons,List.sum_cons] at hEq hb ⊢
   omega

-- Any violation of an edge against an alternate walk is necessarily heavy
-- with deficit exactly one, and the alternate walk is forward and all-light.
theorem all_walk_violations_unit {k : Nat} (hk : 0<k) (e : Edge)
 (he : valid k e) {es : List Edge}
 (p : Walk k (endpoints k e).1 (endpoints k e).2 es)
 (hv : validWalk k es) (hbad : wsum k es < wt k e) :
 (∃ s, e=.heavy s) ∧ wt k e = wsum k es + 1 ∧
 ForwardLight k (endpoints k e).1 (endpoints k e).2 es := by
 have hgap := rank_weight hk e he
 have hb := same_rank_walk_bound hk p hv
 have hh : ∃ s, e=.heavy s := by
   cases e <;> simp [endpoints,rank,wt] at hgap hb hbad ⊢ <;> omega
 obtain ⟨s,rfl⟩ := hh
 have hEq : (wsum k es : Int) =
   (rank k (endpoints k (.heavy s)).2 : Int) -
   (rank k (endpoints k (.heavy s)).1 : Int) := by
   simp [endpoints,rank,wt] at *
   omega
 refine ⟨⟨s,rfl⟩,?_,equality_forces_forward hk p hv hEq⟩
 simp [endpoints,rank,wt] at *
 omega

end GreedyFamily
#print axioms GreedyFamily.family_cycle_realized
#print axioms GreedyFamily.greedy_steps
#print axioms GreedyFamily.greedy_exists
#print axioms GreedyFamily.optimum_cover_two
#print axioms GreedyFamily.all_walk_violations_unit
