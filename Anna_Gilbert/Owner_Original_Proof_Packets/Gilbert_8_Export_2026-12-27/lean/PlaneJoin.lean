import PlaneChecks
namespace Gilbert.PlaneJoin
open Gilbert.SixSite Gilbert.SixGraph Gilbert.PlaneParity Gilbert.PlaneRim Gilbert.PlaneChecks
open SimpleGraph

variable {V : Type} [LinearOrder V] {H : SimpleGraph V} {L : Layout H}

def Local (L : Layout H) (w : Lab (Y H)) (p : V × X → Bit) :=
  (∀ v i, data w v i = p (v,i) + p (v,PlaneRim.next i)) ∧
  (∀ d, w (short L d) = p (A L d) + p (B L d))

def Across (L : Layout H) (w : Lab (Y H)) (p : V × X → Bit) :=
  ∀ d, strand L w d = p (B L d) + p (A L d.symm)

lemma collapse (a b c d : Bit) : (a+b)+(b+c)+(c+d) = a+d := by
  rw [add_assoc a b,cancel,add_assoc,cancel]

lemma split_mid {l m r x y : Bit} (h : l+m+r=x+y) : m = (x+l)+(y+r) := by
  have y' : y = (l+m+r)+x := by rw [h,sandwich]
  rw [y']
  calc
    _ = x+x+(l+l)+(r+r)+m := by simp [twice]
    _ = _ := by abel

theorem decompose (L : Layout H) (w : Lab (Y H)) :
    Gradient (graph L) w ↔ ∃ p, Local L w p ∧ Across L w p := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨fun x => g (site x),⟨fun v i => h _ _ (edge L v i),
      fun d => h _ _ (Or.inl (Edge.port d))⟩,?_⟩
    intro d
    rw [strand]
    split
    · rename_i a
      rw [h _ _ (Or.inl (.start d a)),h _ _ (Or.inl (.middle d a)),
        h _ _ (Or.inl (.finish d a))]
      exact collapse _ _ _ _
    · rename_i a
      have r : d.symm.fst < d.symm.snd := lt_of_le_of_ne (le_of_not_gt a) d.adj.ne.symm
      have z := h _ _ (Or.inl (Edge.globalH d.symm r))
      exact z.trans (add_comm _ _)
  · rintro ⟨p,⟨l,t⟩,g⟩
    let f : Y H → Bit
      | .inl a => p a
      | .inr (d,false) => p (B L d) + w s(site (B L d),mid d false)
      | .inr (d,true) => p (A L d.symm) + w s(mid d true,site (A L d.symm))
    have a : ∀ u v, Edge L u v → w s(u,v) = f u + f v := by
      intro u v e
      cases e with
      | chain v i =>
        have k := l v i.castSucc
        unfold data side at k
        rw [next_cast] at k
        exact k
      | localH v => rw [Sym2.eq_swap]; exact (l v 6).trans (add_comm _ _)
      | port d => exact t d
      | start d _ => exact (cancel _ _).symm
      | finish d _ => exact (sandwich _ _).symm
      | middle d h =>
        have k := g d
        rw [strand,if_pos h] at k
        exact split_mid k
      | globalH d h =>
        have k := g d.symm
        rw [strand,if_neg (show ¬ d.symm.fst < d.symm.snd from h.not_gt)] at k
        exact k.trans (add_comm _ _)
    refine ⟨f,?_⟩
    rintro u v (e|e)
    · exact a _ _ e
    · rw [Sym2.eq_swap]; exact (a _ _ e).trans (add_comm _ _)

omit [LinearOrder V] in
lemma local_iff (L : Layout H) (w : Lab (Y H)) :
    ((∀ v, sum7 (data w v) = 0) ∧ (∀ d, ear L w d = 0)) ↔ ∃ p, Local L w p := by
  constructor
  · rintro ⟨h,a⟩
    refine ⟨fun u => integrate (data w u.1) u.2,fun v i => steps _ (h v) i,?_⟩
    intro d
    exact (same.mp (a d)).trans ((full _ _ (steps _ (h d.fst))).2 (L.slot d))
  · rintro ⟨p,l,t⟩
    have c := fun v => full _ (fun i => p (v,i)) (l v)
    refine ⟨fun v => (c v).1,fun d => same.mpr ?_⟩
    exact (t d).trans ((c d.fst).2 (L.slot d)).symm

end Gilbert.PlaneJoin
#print axioms Gilbert.PlaneJoin.decompose
