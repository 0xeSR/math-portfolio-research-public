import GreedyWidth
/-! A minimum budget selected from a finite Boolean table. -/
namespace Gilbert.OptimalBudget
open Gilbert.GraphDecision Gilbert.MRPseudo Finset SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} {io : Bool}

theorem full (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (io : Bool) :
    Repair G w G.edgeFinset.card io := by
  let k := 1 + ∑ e ∈ G.edgeFinset, |w e|
  have p : 0 < k := by unfold k; positivity
  refine ⟨fun _ => k,fun _ _ => p,?_,?_,card_filter_le _ _⟩
  · intro x y a t
    cases t with
    | nil => exact (a.ne rfl).elim
    | cons e t =>
      have r := MetricBridge.walk_nonneg G (fun _ => k) (fun _ => p.le) t
      simp only [wt,Cut.walkWeight,Walk.edges_cons,List.map_cons,List.sum_cons] at *
      exact le_add_of_nonneg_right r
  · intro _ e m
    have h := single_le_sum (f:=fun i => |w i|) (fun _ _ => abs_nonneg _) (mem_edgeFinset.mpr m)
    unfold k
    linarith [le_abs_self (w e)]

lemma monotone {c b : ℕ} (h : Repair G w c io) (l : c ≤ b) : Repair G w b io := by
  obtain ⟨r,p,t,i,s⟩ := h
  exact ⟨r,p,t,i,s.trans l⟩

def minimum (m : ℕ) (can : ℕ → Bool) :=
  let S := (range (m+1)).filter (fun i => can i)
  if h : S.Nonempty then S.min' h else m

theorem optimal (can : ℕ → Bool) (test : ∀ c ≤ G.edgeFinset.card, can c = true ↔ Repair G w c io)
    (b : ℕ) : minimum G.edgeFinset.card can ≤ b ↔ Repair G w b io := by
  let m := G.edgeFinset.card
  let S := (range (m+1)).filter (fun i => can i)
  have a : m ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),(test m le_rfl).mpr (full G w io)⟩
  have ne : S.Nonempty := ⟨_,a⟩
  have eq : minimum m can = S.min' ne := dif_pos ne
  rw [eq]
  constructor
  · intro h
    obtain ⟨k,r⟩ := mem_filter.mp (min'_mem S ne)
    exact monotone ((test _ (Nat.le_of_lt_succ (mem_range.mp k))).mp r) h
  · intro h
    rcases le_total m b with p|p
    · exact (min'_le S _ a).trans p
    · exact min'_le S b (mem_filter.mpr ⟨mem_range.mpr (by omega),(test _ p).mpr h⟩)

end Gilbert.OptimalBudget
#print axioms Gilbert.OptimalBudget.optimal
