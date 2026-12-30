import PlaneBasis
import CliqueDriver
/-! A dense two-weight output constructed by searching the seven rim
positions per vertex and at most five incidences per dart. -/
namespace Gilbert.PlaneMatrix
open Gilbert.SixSite Gilbert.SixGraph Gilbert.PlaneRim Gilbert.PlaneChecks
open Gilbert.PlaneParity Gilbert.PlaneBasis SimpleGraph Finset
variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
  (L : Layout H)

def hit (d : H.Dart) (e : Sym2 (Y H)) : Prop :=
  e = short L d ∨ d.fst < d.snd ∧
    (e = s(site (B L d),mid d false) ∨ e = s(mid d false,mid d true) ∨
    e = s(mid d true,site (A L d.symm)) ∨ e = s(site (A L d),site (B L d.symm)))

def search (e : Sym2 (Y H)) : Prop :=
  (∃ v i, e = side v i) ∨ ∃ d, hit L d e

set_option synthInstance.maxSize 512
instance decSearch (e : Sym2 (Y H)) : Decidable (search L e) := by
  letI dx : DecidableEq (Sym2 (Y H)) := inferInstance
  letI dh (d : H.Dart) : Decidable (hit L d e) := by unfold hit; infer_instance
  unfold search; infer_instance

omit [Fintype V] [DecidableRel H.Adj] in
lemma forward {a b : Y H} (h : Edge L a b) : search L s(a,b) := by
  cases h with
  | chain v i => exact Or.inl ⟨v,i.castSucc,by rw [side,next_cast]⟩
  | localH v => exact Or.inl ⟨v,6,Sym2.eq_swap⟩
  | port d => exact Or.inr ⟨d,Or.inl rfl⟩
  | start d h => exact Or.inr ⟨d,Or.inr ⟨h,Or.inl rfl⟩⟩
  | middle d h => exact Or.inr ⟨d,Or.inr ⟨h,Or.inr (Or.inl rfl)⟩⟩
  | finish d h => exact Or.inr ⟨d,Or.inr ⟨h,Or.inr (Or.inr (Or.inl rfl))⟩⟩
  | globalH d h => exact Or.inr ⟨d,Or.inr ⟨h,Or.inr (Or.inr (Or.inr rfl))⟩⟩

omit [Fintype V] [DecidableRel H.Adj] in
lemma reverse (e : Sym2 (Y H)) (h : search L e) : e ∈ (graph L).edgeSet := by
  rcases h with ⟨v,i,rfl⟩|⟨d,rfl|⟨a,rfl|rfl|rfl|rfl⟩⟩
  · exact edge L v i
  · exact Or.inl (Edge.port d)
  · exact Or.inl (Edge.start d a)
  · exact Or.inl (Edge.middle d a)
  · exact Or.inl (Edge.finish d a)
  · exact Or.inl (Edge.globalH d a)

def isHeavy (a b : Y H) : Decidable (heavy a b) := by
  rcases a with ⟨x,i⟩|x <;> rcases b with ⟨y,j⟩|y <;> unfold heavy <;> infer_instance

def cell (a b : Y H) : ℕ :=
  letI := isHeavy a b
  if search L s(a,b) then (if heavy a b then 6 else 1) else 0

def matrix := ((univ : Finset (Y H)) ×ˢ univ).map
  ⟨fun p => (p.1,p.2,cell L p.1 p.2),by
    intro a b h; have z := Prod.mk.inj h; exact Prod.ext z.1 (Prod.mk.inj z.2).1⟩

theorem represents : CliqueDriver.Represents (matrix L) (graph L) wt := by
  intro x y z
  have k : search L s(x,y) ↔ (graph L).Adj x y := by
    refine ⟨fun h => reverse L _ h,?_⟩
    rintro (e|e)
    · exact forward _ e
    · rw [Sym2.eq_swap]; exact forward _ e
  by_cases e : (graph L).Adj x y
  · have d := k.mpr e
    by_cases h : heavy x y <;> simp [matrix,cell,SixGraph.read,e,h,d,eq_comm]
    norm_cast
  · simp [matrix,cell,e,mt k.mp e,eq_comm]

def scans (H : SimpleGraph V) [DecidableRel H.Adj] :=
  (Fintype.card V)^2+(Fintype.card (Y H))^2*(7*Fintype.card V+5*Fintype.card H.Dart+1)
def bound (n : ℕ) := n^2+(13*n)^2*(7*n+5*(n*3)+1)

omit [LinearOrder V] in
theorem cost (L : Layout H) : scans H ≤ bound (Fintype.card V) := by
  have c := Fintype.card_le_of_injective (pos L) (position L)
  simp only [Loc,Slot,Fintype.card_prod,Fintype.card_fin] at c
  have k := SixLayout.size H L
  unfold scans bound
  gcongr

open scoped Classical in
theorem transfer {C : Type} (P : Frame L C) :
    CliqueDriver.Represents (matrix L) (graph L) wt ∧
    scans H ≤ bound (Fintype.card V) ∧ SimpleBasis (graph L) ∧
    (∀ e : Sym2 (Y H), wt e = 1 ∨ wt e = 6) ∧
    ∀ k io, GraphDecision.Repair (graph L) wt (H.edgeFinset.card+k) io ↔
      ∃ S, Bivalued.IsVC H S ∧ S.card ≤ k := by
  obtain ⟨h,_,r⟩ := planar_reduction P
  exact ⟨represents L,cost L,h,values,r⟩

end Gilbert.PlaneMatrix
#print axioms Gilbert.PlaneMatrix.transfer
