import PlaneJoin
/-! Eliminating the local vertex labels leaves a cut-space problem
on the original graph. A shift has zero parity on each lifted face. -/
namespace Gilbert.PlaneKernel
open Gilbert.SixSite Gilbert.SixGraph Gilbert.PlaneParity Gilbert.PlaneRim
open Gilbert.PlaneChecks Gilbert.PlaneJoin SimpleGraph
open scoped Classical

variable {V C : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
   {L : Layout H} (P : Frame L C) (w : Lab (Y H)) (p : V × X → Bit)

noncomputable def residual := PlaneChecks.lift L w + shift P p

lemma link (d : H.Dart) : residual P w p (pos L d) =
    strand L w d + (p (B L d) + p (A L d.symm)) := by
  rw [residual,Pi.add_apply,used,shift,P.rev]; rfl

lemma blank (h : Local L w p) (i : Loc V) (m : i ∉ Set.range (pos L)) :
    residual P w p i = 0 := by
  rw [residual,Pi.add_apply,PlaneChecks.empty L w i m,shift,P.hole i m,same]
  rw [add_comm]
  exact (full _ (fun x => p (i.1,x)) (h.1 i.1)).2 i.2

lemma strip_formula (h : Local L w p) (d : H.Dart) (a : d.fst < d.snd) :
    strip L w d = residual P w p (pos L d) + residual P w p (pos L d.symm) := by
  rw [strip,if_pos a,link,link,h.2 d,h.2 d.symm]
  change _ = _ + (strand L w d.symm + (p (B L d.symm) + p (A L d)))
  abel

lemma symmetric (h : Local L w p) (t : ∀ d, strip L w d = 0) (d : H.Dart) :
    residual P w p (pos L d) = residual P w p (pos L d.symm) := by
  rcases lt_or_gt_of_ne d.adj.ne with a|a
  · exact same.mp ((strip_formula P w p h d a).symm.trans (t d))
  · exact (same.mp ((strip_formula P w p h d.symm a).symm.trans (t d.symm))).symm

lemma face (c : C) : check P.colour (residual P w p) c =
    check P.colour (PlaneChecks.lift L w) c := by
  rw [residual,add_check,zero_shift,add_zero]

lemma assemble (h : Local L w p) (t : ∀ d, strip L w d = 0)
    (a : ∀ c, check P.colour (PlaneChecks.lift L w) c = 0) :
    Gradient (graph L) w := by
  have ok := P.source (residual P w p) (symmetric P w p h t) (blank P w p h)
  obtain ⟨g,u⟩ := ok.mp (fun c => (face P w p c).trans (a c))
  apply (decompose L w).mpr
  let f := fun x : V × X => p x + g x.1
  have local_add (v : V) (i j : X) :
      f (v,i)+f (v,j) = p (v,i)+p (v,j) := by
    simp only [f]
    rw [add_add_add_comm,twice,add_zero]
  refine ⟨f,⟨fun v j => (h.1 v j).trans (local_add _ _ _).symm,
    fun d => (h.2 d).trans (local_add _ _ _).symm⟩,?_⟩
  intro d
  have x := u d
  rw [link] at x
  change _ = p (B L d)+g d.fst + (p (A L d.symm)+g d.snd)
  rw [add_add_add_comm,← x,add_comm (strand _ _ _),cancel]

theorem kernel (P : Frame L C) (w : Lab (Y H)) :
    (∀ r, test P w r = 0) ↔ Gradient (graph L) w := by
  constructor
  · intro k
    obtain ⟨p,h⟩ := (local_iff L w).mp ⟨fun v => k (cent v),fun d => k (flap d)⟩
    exact assemble P w p h (fun d => k (PlaneChecks.band d)) (fun c => k (outer c))
  · intro g
    obtain ⟨p,h,t⟩ := (decompose L w).mp g
    obtain ⟨a,b⟩ := (local_iff L w).mpr ⟨p,h⟩
    have z (i : Loc V) : residual P w p i = 0 := by
      by_cases m : i ∈ Set.range (pos L)
      · obtain ⟨d,rfl⟩ := m
        rw [link,t d,twice]
      · exact blank P w p h i m
    rintro (v|d|d|c)
    · exact a v
    · exact b d
    · change strip L w d = 0
      by_cases m : d.fst < d.snd
      · rw [strip_formula P w p h d m,z,z,add_zero]
      · exact if_neg m
    · change check P.colour (PlaneChecks.lift L w) c = 0
      rw [← face P w p c]
      unfold check
      exact Finset.sum_eq_zero fun i _ => by simp [z]

end Gilbert.PlaneKernel
#print axioms Gilbert.PlaneKernel.kernel
