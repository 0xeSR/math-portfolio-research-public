import SixGraph
namespace Gilbert.SixPotential
open Gilbert.Bivalued Gilbert.SixSite Gilbert.SixGraph SimpleGraph Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {H : SimpleGraph V}
  {L : Layout H} {P : Ports H} {U : Finset V}

def extend (L : Layout H) (g : V × X → ℤ) : Y H → ℤ
  | .inl p => g p
  | .inr (d,false) => (2*g (B L d)+g (A L d.symm))/3
  | .inr (d,true) => (g (B L d)+2*g (A L d.symm))/3

lemma bounded {g : V × X → ℤ} (h : Valid L P U ∅ g) {u v : Y H} (a : Edge L u v)
    (k : s(u,v) ∉ support L P U) (m : wt s(u,v) = 1) :
    |extend L g u - extend L g v| ≤ 1 := by
  cases a with
  | chain v i =>
    apply h.2.1
    by_cases b : i.val = 0
    · have z : i = 0 := Fin.ext b
      subst i
      exact Or.inr (fun y => k (mem_union_right _
        (mem_image_of_mem (central (H:=H)) y)))
    · exact Or.inl b
  | port d =>
    exact h.2.2.1 d (fun y => k (mem_union_left _ (mem_image_of_mem (short L) y)))
  | localH v => norm_num [Gilbert.SixGraph.read,site,heavy] at m
  | globalH d a => norm_num [Gilbert.SixGraph.read,site,A,B,heavy,a.ne] at m
  | start d a | middle d a | finish d a =>
    have z := h.2.2.2 d a (notMem_empty _)
    simp only [extend,abs_le] at z ⊢
    omega

lemma distance {g : V × X → ℤ} (h : Valid L P U ∅ g) {u v : Y H}
    (p : ((graph L).deleteEdges ↑(support L P U)).Walk u v)
    (m : ∀ e ∈ p.edges, wt e = 1) :
    |extend L g u - extend L g v| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    obtain ⟨adj,ne⟩ := deleteEdges_adj.mp e
    simp only [Walk.edges_cons,List.forall_mem_cons] at m
    have l : |extend L g u - extend L g v| ≤ 1 := by
      rcases adj with a|a
      · exact bounded h a ne m.1
      · rw [abs_sub_comm]
        rw [Sym2.eq_swap] at ne
        have r := m.1
        rw [Sym2.eq_swap] at r
        exact bounded h a ne r
    have r := ih m.2
    have t := abs_sub_le (extend L g u) (extend L g v) (extend L g w)
    simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one]; omega

lemma heavy_path (l : Local L P U ∅) (r : Strip L P U ∅) {u v : Y H}
    (a : Edge L u v) (m : wt s(u,v) = 6) :
    ∃ g, Valid L P U ∅ g ∧ extend L g u = 0 ∧ extend L g v = 6 := by
  cases a with
  | localH v => exact l v
  | globalH d h => exact r d h
  | chain v i => rw [chainVal] at m; norm_num at m
  | port d => rw [portVal] at m; norm_num at m
  | _ => norm_num [Gilbert.SixGraph.read,site,heavy,Gilbert.SixGraph.inner] at m

theorem on_graph [Fintype V] [DecidableRel H.Adj]
    (l : Local L P U ∅) (r : Strip L P U ∅) (io : Bool) :
    Gilbert.SupportWalk.On (graph L) wt (support L P U) io := by
  apply (Gilbert.LightPaths.light_test (a:=1) (b:=6) (by norm_num) (by norm_num)
    values 5 (by norm_num) (by norm_num) io).mpr
  intro u v a _ z p m
  rcases a with a|a
  · obtain ⟨g,h,x,y⟩ := heavy_path l r a z
    have t := distance h p m
    rw [x,y] at t; norm_num at t
    omega
  · rw [Sym2.eq_swap] at z
    obtain ⟨g,h,x,y⟩ := heavy_path l r a z
    have t := distance h p m
    rw [x,y] at t; norm_num at t
    omega

end Gilbert.SixPotential
#print axioms Gilbert.SixPotential.on_graph
