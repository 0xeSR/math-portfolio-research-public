import SixTags
namespace Gilbert.SixLower
open Gilbert.Bivalued Gilbert.SixSite Gilbert.SixGraph Gilbert.SixTags SimpleGraph Finset
open Gilbert.Glue (PM)
open scoped Classical
variable {V : Type*} [LinearOrder V] {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
  {L : Layout H} {Z : Finset (Label H)} {d : Y H → Y H → ℝ}

def Keeps (L : Layout H) (Z : Finset (Label H)) (d : Y H → Y H → ℝ) :=
  ∀ u v, Edge L u v → tag L s(u,v) ∉ Z → d u v = wt s(u,v)

lemma shortcut (f : X → ℝ) (h : ∀ i : Fin 6, |f i.castSucc - f i.succ| ≤ 1)
    (l : f 0 = 0) (r : f 6 = 6) (j : Slot) (m : |f (left j) - f (right j)| ≤ 1) : False := by
  have b0 : |f 0 - f 1| ≤ 1 := h 0
  have b1 : |f 1 - f 2| ≤ 1 := h 1
  have b2 : |f 2 - f 3| ≤ 1 := h 2
  have b3 : |f 3 - f 4| ≤ 1 := h 3
  have b4 : |f 4 - f 5| ≤ 1 := h 4
  have b5 : |f 5 - f 6| ≤ 1 := h 5
  rw [abs_le] at m b0 b1 b2 b3 b4 b5
  fin_cases j <;> norm_num [left,right] at m <;> linarith

lemma local_charge (p : PM univ d) (h : Keeps L Z d) :
    unpaid H Z.toLeft ⊆ Z.toRight.toLeft := by
  intro v a
  obtain ⟨j,e,m⟩ := (mem_filter.mp a).2
  subst v
  by_contra y
  simp only [mem_toLeft,mem_toRight] at y m
  let u : Y H := site (j.fst,0)
  have dif (b c : Y H) (k : d b c = 1) : |d u b - d u c| ≤ 1 := by
    have tri := fun x y z => p.tri x (mem_univ _) y (mem_univ _) z (mem_univ _)
    rw [abs_le]
    constructor <;> linarith only [k,p.symm b (mem_univ _) c (mem_univ _),tri u b c,tri u c b]
  refine shortcut (fun i => d u (site (j.fst,i))) ?_ (p.zero u (mem_univ _)) ?_ (L.slot j) ?_
  · intro i
    apply dif
    exact (h _ _ (.chain j.fst i) (by rw [private_edge _ _ _ _ (Or.inl (Or.inl rfl))]; exact y)).trans
      (chainVal _ _)
  · refine (h _ _ (.localH j.fst) (by rw [private_edge _ _ _ _ (Or.inr rfl)]; exact y)).trans ?_
    simp [Gilbert.SixGraph.read,heavy]
  · apply dif
    have b : tag L (short L j) ∉ Z := by rw [port]; exact m
    exact (h _ _ (.port j) b).trans (portVal L j)

lemma strip_charge (p : PM univ d) (h : Keeps L Z d) :
    bare H Z.toLeft ⊆ Z.toRight.toRight := by
  have oriented (j : H.Dart) (a : j.fst < j.snd)
      (b : ∀ t ∈ Z.toLeft, SimpleGraph.Dart.edge t ≠ j.edge) : j.edge ∈ Z.toRight.toRight := by
    by_contra ne
    simp only [mem_toRight] at ne
    have l := h _ _ (.globalH j a) (by rw [target]; exact ne)
    have f := h _ _ (.port j) (by
      change tag L (short L j) ∉ Z
      rw [port]; exact fun m => b _ (mem_toLeft.mpr m) rfl)
    have r := h _ _ (.port j.symm) (by
      change tag L (short L j.symm) ∉ Z
      rw [port]; exact fun m => b _ (mem_toLeft.mpr m) (by simp))
    obtain ⟨k1,k2,k3⟩ := within L j
    have c1 := h _ _ (.start j a) (by rw [k1]; exact ne)
    have c2 := h _ _ (.middle j a) (by rw [k2]; exact ne)
    have c3 := h _ _ (.finish j a) (by rw [k3]; exact ne)
    rw [portVal] at f r
    have hv : wt (H:=H) s(site (A L j),site (B L j.symm)) = 6 := by
      simp [Gilbert.SixGraph.read,heavy,A,B,a.ne]
    rw [hv] at l
    have k (x : Y H) (j : H.Dart) (b : Bool) : wt s(x,Gilbert.SixGraph.inner j b) = 1 ∧ wt s(Gilbert.SixGraph.inner j b,x) = 1 := by
      cases x <;> simp [Gilbert.SixGraph.read,heavy,Gilbert.SixGraph.inner]
    rw [(k _ _ _).1] at c1 c2
    rw [(k _ _ _).2] at c3
    let u : Y H := site (A L j)
    have tri := fun x y => p.tri u (mem_univ _) x (mem_univ _) y (mem_univ _)
    linarith only [f,r,l,c1,c2,c3,tri (site (B L j)) (Gilbert.SixGraph.inner j false),tri (Gilbert.SixGraph.inner j false) (Gilbert.SixGraph.inner j true),
      tri (Gilbert.SixGraph.inner j true) (site (A L j.symm)),tri (site (A L j.symm)) (site (B L j.symm))]
  intro e m
  obtain ⟨a,b⟩ := mem_filter.mp m
  induction e using Sym2.ind with
  | _ u v =>
    have adj : H.Adj u v := mem_edgeFinset.mp a
    rcases lt_or_gt_of_ne adj.ne with k|k
    · exact oriented ⟨(u,v),adj⟩ k b
    · rw [Sym2.eq_swap] at b ⊢
      exact oriented ⟨(v,u),adj.symm⟩ k b

end Gilbert.SixLower
#print axioms Gilbert.SixLower.local_charge
#print axioms Gilbert.SixLower.strip_charge
