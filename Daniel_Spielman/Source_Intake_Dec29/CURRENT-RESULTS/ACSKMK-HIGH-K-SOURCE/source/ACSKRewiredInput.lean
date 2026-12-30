import ACSKRewire
namespace ACSKGraph
open ACSK Finset
noncomputable section
/-- The pair-weight transposition used for sampling is exactly the graph obtained
by redirecting the specific original simple edges, with exactly k split copies. -/
theorem rew_input_edge {N q k P:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) (e:E N q k P) (x y:V N P)
    (h:rewireSym D (endpoint N q k P hN e)=s(x,y)) :
    (rewGraph D (initialGraph N q k P hN M)).weight x y=weight N q k P M e ∧
    (rewGraph D (initialGraph N q k P hN M)).count x y=k := by
  have hh := congrArg (rewireSym D) h
  rw [rew_involutive] at hh
  exact source_initial_graph_exact N q k P hN M e _ _ hh

theorem rew_input_nonedge {N q k P:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) (x y:V N P)
    (h:∀e:E N q k P,rewireSym D (endpoint N q k P hN e)≠s(x,y)) :
    (rewGraph D (initialGraph N q k P hN M)).weight x y=0 ∧
    (rewGraph D (initialGraph N q k P hN M)).count x y=0 := by
  apply source_initial_graph_nonedge N q k P hN M (rewirePair D x y) (rewirePair D y x)
  intro e he
  apply h e
  have h': endpoint N q k P hN e=rewireSym D s(x,y) := he
  rw [h',rew_involutive]

#print axioms rew_input_edge
#print axioms rew_input_nonedge
end
end ACSKGraph
