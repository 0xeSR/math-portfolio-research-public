import SpielmanC24RankTwoRecovered
open Matrix Set MeasureTheory
open scoped InnerProductSpace
namespace C24Recovered
open SmoothedGaussian DiagonalGap

def closedEdgeWitness {ι : Type*} [Fintype ι] {N : ℕ}
    (F:E ι→Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (i j:Fin (N+1)) (b:Bool) (eps η:ℝ) :
    Set (E ι × BadWitness N) :=
  {p|‖p.2.2.2.1‖=1 ∧ ‖p.2.2.2.2‖=1 ∧ orientedPair p.2.2.2.1 i j b η ∧ |p.2.1-p.2.2.1|≤eps ∧
    applyMat (F p.1) p.2.2.2.1=p.2.1•p.2.2.2.1 ∧
    applyMat (minor (F p.1) i) p.2.2.2.2=p.2.2.1•p.2.2.2.2}

lemma closed_edge_witness {ι : Type*} [Fintype ι] {N : ℕ}
    (F:E ι→Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hF:Continuous F)
    (i j:Fin (N+1)) (b:Bool) (eps η:ℝ) : IsClosed (closedEdgeWitness F i j b eps η) := by
  let X := E ι × BadWitness N
  have hu:Continuous (fun p:X=>p.2.2.2.1):=by fun_prop
  have hw:Continuous (fun p:X=>p.2.2.2.2):=by fun_prop
  have hl:Continuous (fun p:X=>p.2.1):=by fun_prop
  have hν:Continuous (fun p:X=>p.2.2.1):=by fun_prop
  have h1:IsClosed {p:X|‖p.2.2.2.1‖=1}:=isClosed_eq hu.norm continuous_const
  have h2:IsClosed {p:X|‖p.2.2.2.2‖=1}:=isClosed_eq hw.norm continuous_const
  have hi:IsClosed {p:X|η≤p.2.2.2.1 i}:=isClosed_le continuous_const ((PiLp.continuous_apply _ _ i).comp hu)
  have hj:IsClosed {p:X|η ≤ (if b then p.2.2.2.1 j else -p.2.2.2.1 j)}:=by
    cases b
    · exact isClosed_le continuous_const (((PiLp.continuous_apply _ _ j).comp hu).neg)
    · exact isClosed_le continuous_const ((PiLp.continuous_apply _ _ j).comp hu)
  have h4:IsClosed {p:X | |p.2.1-p.2.2.1|≤eps}:=isClosed_le (hl.sub hν).abs continuous_const
  have h5:IsClosed {p:X|applyMat (F p.1) p.2.2.2.1=p.2.1•p.2.2.2.1}:=
    isClosed_eq (continuous_applyMat_joint _ _ (hF.comp continuous_fst) hu) (hl.smul hu)
  have hB:Continuous (fun g:E ι=>minor (F g) i):=hF.matrix_submatrix _ _
  have h6:IsClosed {p:X|applyMat (minor (F p.1) i) p.2.2.2.2=p.2.2.1•p.2.2.2.2}:=
    isClosed_eq (continuous_applyMat_joint _ _ (hB.comp continuous_fst) hw) (hν.smul hw)
  exact h1.inter (h2.inter ((hi.inter hj).inter (h4.inter (h5.inter h6))))

theorem measurable_edge_witness {ι : Type*} [Fintype ι] {N : ℕ}
    (F:E ι→Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hF:Continuous F)
    (i j:Fin (N+1)) (b:Bool) (eps η:ℝ) : MeasurableSet (edgeWitness F i j b eps η) := by
  have he:edgeWitness F i j b eps η=Prod.fst '' closedEdgeWitness F i j b eps η:=by
    ext g
    constructor
    · rintro ⟨l,ν,u,w,hh⟩
      exact ⟨(g,l,ν,u,w),hh,rfl⟩
    · rintro ⟨⟨g',l,ν,u,w⟩,hh,rfl⟩
      exact ⟨l,ν,u,w,hh⟩
  rw [he]
  exact measurableSet_fst_image_of_closed_proper _ (closed_edge_witness F hF i j b eps η)

#print axioms measurable_edge_witness
end C24Recovered
