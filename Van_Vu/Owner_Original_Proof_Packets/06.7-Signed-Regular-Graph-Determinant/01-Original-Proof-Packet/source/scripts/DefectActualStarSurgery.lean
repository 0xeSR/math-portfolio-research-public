import scripts.DefectActualRegularSwitchLaw
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.SymmDiff
import Mathlib.Tactic
/-! Actual fixed-size multi-root star chart on labelled simple regular graphs.
Unordered old/new edges are toggled; swapping the old-new labels inverts
the operation. An arbitrary symmetric reject filter may check locality.
The exact graph fiber consists of ordered true neighbor bijections and iid
oriented remote edges, not conditional independence after acceptance. -/
noncomputable section
open scoped BigOperators Classical symmDiff
open Vu.DefectUniformGraphEndpoint Vu.DefectActualRegularSwitchLaw
namespace Vu.DefectActualStarSurgery
structure Marks (N d j : ℕ) where
  root : Fin j→Fin N
  n : Fin j→Fin d→Fin N
  a : Fin j→Fin d→Fin N
  b : Fin j→Fin d→Fin N
deriving Fintype
variable {N d j : ℕ}
def rev (m : Marks N d j) : Marks N d j:=⟨m.root,m.a,m.n,m.b⟩
theorem rev_rev (m : Marks N d j) : rev (rev m)=m := rfl

def cut (m : Marks N d j) : Set (Sym2 (Fin N)) := {e | ∃ i k,
  (e=s(m.root i,m.n i k) ∨ e=s(m.root i,m.a i k)) ∨
  (e=s(m.b i k,m.n i k) ∨ e=s(m.b i k,m.a i k))}
theorem cut_rev (m : Marks N d j) : cut (rev m)=cut m := by
  ext e
  simp only [cut,rev,Set.mem_setOf_eq]
  constructor <;> rintro ⟨i,k,h⟩ <;> exact ⟨i,k,by tauto⟩

def toggled (G : SimpleGraph (Fin N)) (m : Marks N d j) :
    SimpleGraph (Fin N):= G ∆ (SimpleGraph.fromEdgeSet (cut m))
theorem toggled_rev (G : SimpleGraph (Fin N)) (m : Marks N d j) :
    toggled (toggled G m) (rev m)=G := by simp [toggled,cut_rev,symmDiff_assoc]

def consistent (G : SimpleGraph (Fin N)) (m : Marks N d j) : Prop :=
  (∀ i, Function.Injective (m.n i) ∧ ∀ v,G.Adj (m.root i) v ↔ ∃ k,m.n i k=v) ∧
  ∀ i k,G.Adj (m.b i k) (m.a i k)
abbrev Raw (N d j : ℕ):=SimpleGraph (Fin N)×Marks N d j
def flip (w : Raw N d j) : Raw N d j:=⟨toggled w.1 w.2,rev w.2⟩
theorem flip_involutive : Function.Involutive (flip (N:=N) (d:=d) (j:=j)) := by
  rintro ⟨G,m⟩
  simp [flip,toggled_rev,rev_rev]
def valid (w : Raw N d j) : Prop:=w.1.IsRegularOfDegree d ∧ consistent w.1 w.2
abbrev AcceptedSpace (N d j : ℕ):={w : Raw N d j // valid w}

def starMove (q : Raw N d j→Prop) (s : AcceptedSpace N d j) : AcceptedSpace N d j :=
  if h : q s.val ∧ q (flip s.val) ∧ valid (flip s.val) then ⟨flip s.val,h.2.2⟩ else s
theorem starMove_involutive (q : Raw N d j→Prop) : Function.Involutive (starMove q) := by
  rintro ⟨w,hw⟩
  by_cases h : q w ∧ q (flip w) ∧ valid (flip w)
  · have hr : q (flip w) ∧ q (flip (flip w)) ∧ valid (flip (flip w)) :=
      ⟨h.2.1,by rw [flip_involutive w];exact h.1,by rw [flip_involutive w];exact hw⟩
    simp [starMove,h,hr,flip_involutive w,hw]
  · simp [starMove,h]
noncomputable def starEquiv (q : Raw N d j→Prop) : Equiv.Perm (AcceptedSpace N d j) :=
  (starMove_involutive q).toPerm _
theorem uniform_marked_stationary (q : Raw N d j→Prop) (F : AcceptedSpace N d j→ℂ) :
    (∑ s,F (starEquiv q s))=∑ s,F s := Equiv.sum_comp (starEquiv q) F

abbrev Fiber (g : RegularGraph N d) (j : ℕ) := {m : Marks N d j // consistent g.val m}
abbrev Coordinates (g : RegularGraph N d) (j : ℕ) :=
  Σ r : Fin j→Fin N, ((i:Fin j)→(Fin d ≃ g.val.neighborSet (r i))) ×
    (Fin j→Fin d→OrientedEdge g)

def pack (g : RegularGraph N d) (t : Coordinates g j) : Fiber g j :=
  ⟨⟨t.1,fun i k=>(t.2.1 i k).val,fun i k=>(t.2.2 i k).2.val,fun i k=>(t.2.2 i k).1⟩,by
    constructor
    · intro i
      constructor
      · intro k l hk
        exact (t.2.1 i).injective (Subtype.ext hk)
      · intro v
        constructor
        · intro hv
          exact ⟨(t.2.1 i).symm ⟨v,hv⟩,congrArg Subtype.val ((t.2.1 i).apply_symm_apply ⟨v,hv⟩)⟩
        · rintro ⟨k,rfl⟩
          exact (t.2.1 i k).property
    · intro i k
      exact (t.2.2 i k).2.property⟩

def localLabel (g : RegularGraph N d) (m : Fiber g j) (i : Fin j) :
    Fin d ≃ g.val.neighborSet (m.val.root i) :=
  Equiv.ofBijective (fun k=>⟨m.val.n i k,((m.property.1 i).2 _).2 ⟨k,rfl⟩⟩) ⟨
    fun _ _ h=>(m.property.1 i).1 (congrArg Subtype.val h),by
      intro v
      obtain ⟨k,hk⟩:=((m.property.1 i).2 v.val).1 v.property
      exact ⟨k,Subtype.ext hk⟩⟩
def unpack (g : RegularGraph N d) (m : Fiber g j) : Coordinates g j :=
  ⟨m.val.root,localLabel g m,fun i k=>⟨m.val.b i k,⟨m.val.a i k,m.property.2 i k⟩⟩⟩

theorem unpack_pack (g : RegularGraph N d) (t : Coordinates g j) :
    unpack g (pack g t)=t := by
  rcases t with ⟨r,L,E⟩
  let L' : (i:Fin j)→(Fin d ≃ g.val.neighborSet (r i)) := localLabel g (pack g ⟨r,L,E⟩)
  have hL : L'=L := by
    funext i
    apply Equiv.ext
    intro k
    apply Subtype.ext
    rfl
  exact congrArg (fun l => (⟨r,l,E⟩:Coordinates g j)) hL
theorem pack_unpack (g : RegularGraph N d) (m : Fiber g j) : pack g (unpack g m)=m := rfl
def coordinateEquiv (g : RegularGraph N d) (j : ℕ) : Coordinates g j ≃ Fiber g j :=
  ⟨pack g,unpack g,unpack_pack g,pack_unpack g⟩

/-- For every underlying graph the raw proposal fiber has exactly the
product count for j independent roots, independent neighbor orders, and
jd original iid oriented-edge draws; no acceptance conditioning. -/
theorem fiber_cardinality (g : RegularGraph N d) (j : ℕ) :
    Fintype.card (Fiber g j)=N^j*(d.factorial^j*(N*d)^(d*j)) := by
  rw [← Fintype.card_congr (coordinateEquiv g j)]
  have E (v : Fin N) : Fin d ≃ g.val.neighborSet v :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,g.property.degree_eq])
  have hc (v : Fin N) : Fintype.card (Fin d ≃ g.val.neighborSet v)=d.factorial := by
    rw [Fintype.card_equiv (E v),Fintype.card_fin]
  unfold Coordinates
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_pi,hc,Fintype.card_fun,
    Fintype.card_fin,Finset.prod_const,Finset.card_univ,orientedEdge_card,Finset.sum_const,
    nsmul_eq_mul,←pow_mul,SimpleGraph.card_neighborSet_eq_degree,g.property.degree_eq]
  norm_cast

abbrev SamplingCoordinates (N d j : ℕ) := Σ g : RegularGraph N d, Coordinates g j
noncomputable def actualChart (N d j : ℕ) : AcceptedSpace N d j ≃ SamplingCoordinates N d j where
  toFun s := ⟨⟨s.val.1,s.property.1⟩,unpack ⟨s.val.1,s.property.1⟩ ⟨s.val.2,s.property.2⟩⟩
  invFun s := ⟨⟨s.1.val,(pack s.1 s.2).val⟩,⟨s.1.property,(pack s.1 s.2).property⟩⟩
  left_inv s := by rcases s with ⟨⟨G,m⟩,hr,hm⟩; rfl
  right_inv s := by
    rcases s with ⟨⟨G,hr⟩,t⟩
    exact congrArg (fun u => (⟨⟨G,hr⟩,u⟩:SamplingCoordinates N d j))
      (unpack_pack ⟨G,hr⟩ t)

theorem coordinates_cardinality (g : RegularGraph N d) (j : ℕ) :
    Fintype.card (Coordinates g j)=N^j*(d.factorial^j*(N*d)^(d*j)) :=
  (Fintype.card_congr (coordinateEquiv g j)).trans (fiber_cardinality g j)

theorem sampling_cardinality (N d j : ℕ) : Fintype.card (SamplingCoordinates N d j)=
    Fintype.card (RegularGraph N d)*(N^j*(d.factorial^j*(N*d)^(d*j))) := by
  unfold SamplingCoordinates
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _g : RegularGraph N d, N^j*(d.factorial^j*(N*d)^(d*j)) :=
      Finset.sum_congr rfl (fun g _=>coordinates_cardinality g j)
    _ = _ := by simp

/-- Full finite graph disintegration at fixed size, before locality checks.
A coordinate is exactly j independently uniform roots, their independent
uniform neighbor bijections, and j*d independent uniform remote edges. -/
theorem exact_graph_mark_law (F : AcceptedSpace N d j→ℂ) :
    (𝔼 s,F s)=𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
      F ((actualChart N d j).symm ⟨g,t⟩) := by
  rw [Fintype.expect_equiv (actualChart N d j) F
    (fun s=>F ((actualChart N d j).symm s)) (by intro s;simp)]
  simp only [Fintype.expect_eq_sum_div_card,sampling_cardinality,Fintype.sum_sigma,coordinates_cardinality,
    Nat.cast_mul,Nat.cast_pow]
  simp_rw [←Finset.sum_div]
  simp only [div_div]
  congr 1
  ring

theorem uniform_expectation_stationary (q : Raw N d j→Prop) (F : AcceptedSpace N d j→ℂ) :
    (𝔼 s,F (starEquiv q s))=𝔼 s,F s := by
  simp only [Fintype.expect_eq_sum_div_card,uniform_marked_stationary]

theorem actual_graph_star_surgery (q : Raw N d j→Prop) (F : AcceptedSpace N d j→ℂ) :
    (𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
      F (starEquiv q ((actualChart N d j).symm ⟨g,t⟩)))=
      𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,F ((actualChart N d j).symm ⟨g,t⟩) := by
  rw [←exact_graph_mark_law (fun s=>F (starEquiv q s)),←exact_graph_mark_law F]
  exact uniform_expectation_stationary q F

#print axioms actual_graph_star_surgery
#print axioms toggled_rev
#print axioms uniform_marked_stationary
#print axioms coordinateEquiv
#print axioms fiber_cardinality
end Vu.DefectActualStarSurgery
