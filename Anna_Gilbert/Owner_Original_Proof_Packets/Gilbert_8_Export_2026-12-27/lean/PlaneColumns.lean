import PlaneChecks
import SixTags

/-! A single nonzero edge label is visible either in one rim segment,
in one port, or in one directed strand. -/
namespace Gilbert.PlaneColumns
open Gilbert.SixSite Gilbert.SixGraph Gilbert.PlaneParity Gilbert.PlaneRim Gilbert.PlaneChecks
open Gilbert.SixTags SimpleGraph
open scoped Classical

variable {V : Type} [LinearOrder V] {H : SimpleGraph V}
  {e : Sym2 (Y H)} (L : Layout H)

omit [LinearOrder V] in
lemma delta {e f : Sym2 (Y H)} (h : PlaneParity.single e f ≠ 0) : f=e := by
  by_contra a
  simp [PlaneParity.single,a] at h

lemma side_key (u : V) (i : X) (h : data (PlaneParity.single e) u i ≠ 0) :
    tag L e = .inr (.inl u) := by
  rw [← delta h]
  unfold side
  by_cases t : i.val < 6
  · let j : Fin 6 := ⟨i.val,t⟩
    rw [show i = j.castSucc from rfl,next_cast]
    exact private_edge _ _ _ _ (Or.inl (Or.inl rfl))
  · have l : i=6 := by apply Fin.ext; change i.val = 6; have := i.isLt; unfold X at *; omega
    rw [l,Sym2.eq_swap]
    exact private_edge _ _ _ _ (Or.inr rfl)

lemma short_key (d : H.Dart) (h : PlaneParity.single e (short L d) ≠ 0) :
    tag L e = .inl d := by rw [← delta h,port]

lemma strand_key (d : H.Dart) (h : strand L (PlaneParity.single e) d ≠ 0) :
    tag L e = .inr (.inr d.edge) ∧ (d.fst < d.snd ↔ wt e = 1) := by
  rw [strand] at h
  split at h
  · rename_i a
    obtain ⟨t,u,v⟩ := within L d
    by_cases i : s(site (B L d),mid d false) = e
    · rw [← i]; exact ⟨t,iff_of_true a (by simp [SixGraph.read,heavy,mid,SixGraph.inner])⟩
    by_cases j : s(mid d false,mid d true) = e
    · rw [← j]; exact ⟨u,iff_of_true a (by simp [SixGraph.read,heavy,mid,SixGraph.inner])⟩
    have k : s(mid d true,site (A L d.symm)) = e := by
      by_contra m
      simp [PlaneParity.single,i,j,m] at h
    rw [← k]; exact ⟨v,iff_of_true a (by simp [SixGraph.read,heavy,mid,SixGraph.inner])⟩
  · rename_i a
    rw [← delta h]
    have z := target L d.symm
    rw [Dart.edge_symm] at z
    refine ⟨z,iff_of_false a ?_⟩
    have n := d.adj.ne.symm
    norm_num [SixGraph.read,heavy,A,B,n]

lemma strand_unique {d f : H.Dart} (h : strand L (PlaneParity.single e) d ≠ 0)
    (k : strand L (PlaneParity.single e) f ≠ 0) : d=f := by
  obtain ⟨a,b⟩ := strand_key L d h
  obtain ⟨c,t⟩ := strand_key L f k
  have eq : d.edge = f.edge := Sum.inr.inj (Sum.inr.inj (a.symm.trans c))
  rcases (dart_edge_eq_iff _ _).mp eq with r|r
  · exact r
  · rw [r] at b
    have z : f.snd < f.fst ↔ f.fst < f.snd := b.trans t.symm
    rcases lt_or_gt_of_ne f.adj.ne with l|l
    · exact (l.not_gt (z.mpr l)).elim
    · exact (l.not_gt (z.mp l)).elim

omit [LinearOrder V] in
lemma rim_origin (i : Loc V) (h : border (PlaneParity.single e) i ≠ 0) :
    ∃ j : X, part j = i.2 ∧ data (PlaneParity.single e) i.1 j ≠ 0 := by
  by_contra! k
  exact h (scarce _ _ k)

omit [LinearOrder V] in
lemma rim_unique {i j : Loc V} (h : border (PlaneParity.single e) i ≠ 0)
    (k : border (PlaneParity.single e) j ≠ 0) : i=j := by
  obtain ⟨a,x,p⟩ := rim_origin i h
  obtain ⟨b,y,q⟩ := rim_origin j k
  obtain ⟨first,l⟩ := PlaneRim.unique _ _ _ _ ((delta p).trans (delta q).symm)
  exact Prod.ext first (x.symm.trans ((congrArg part l).trans y))

def ascend (d : H.Dart) := if d.fst < d.snd then d else d.symm

lemma ascend_eq (d : H.Dart) (a : d.fst < d.snd) :
    ascend d = d ∧ ascend d.symm = d := by
  exact ⟨if_pos a,if_neg (show ¬d.symm.fst < d.symm.snd from a.not_gt)⟩

end Gilbert.PlaneColumns
#print axioms Gilbert.PlaneColumns.strand_unique
