import scripts.DefectUniformGraphEndpoint
import LocalLaw.SimpleSwitching
import Vu.DefectReversiblePhaseStationarity
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

/-!
Kernel replay: Lean 4.19 clean SWITCH_LEAN_EXIT=0, twelve printed declarations standard axioms only.

# Actual regular graph and two independent uniformly marked oriented edges

Mark proposals by the actual ordered oriented edges. The switch equiv
retains both graph and marks, reverses the accepted switch with the new
oriented edges, and fixes inadmissible/rejected proposals. Equal graph
fibers yield exact graph-uniform, orientation-uniform, iid conditional
proposal averages. The symmetric rejection filter remains arbitrary.
-/
noncomputable section
open scoped BigOperators Classical
namespace Vu.DefectActualRegularSwitchLaw
open Vu.DefectUniformGraphEndpoint Vu.DefectReversiblePhaseStationarity

abbrev OrientedEdge {N d : ℕ} (g : RegularGraph N d) :=
  Σ a : Fin N, g.val.neighborSet a

abbrev RawProposal (N d : ℕ) :=
  RegularGraph N d × ((Fin N × Fin N) × (Fin N × Fin N))

abbrev Proposal (N d : ℕ) :=
  {s : RawProposal N d // s.1.val.Adj s.2.1.1 s.2.1.2 ∧
    s.1.val.Adj s.2.2.1 s.2.2.2}

abbrev SigmaProposal (N d : ℕ) :=
  Σ g : RegularGraph N d, OrientedEdge g × OrientedEdge g

def proposalEquiv (N d : ℕ) : Proposal N d ≃ SigmaProposal N d where
  toFun s := ⟨s.val.1,(⟨s.val.2.1.1,⟨s.val.2.1.2,s.property.1⟩⟩,
    ⟨s.val.2.2.1,⟨s.val.2.2.2,s.property.2⟩⟩)⟩
  invFun s := ⟨⟨s.1,((s.2.1.1,s.2.1.2.val),(s.2.2.1,s.2.2.2.val))⟩,
    ⟨s.2.1.2.property,s.2.2.2.property⟩⟩
  left_inv s := by rcases s with ⟨⟨g,⟨⟨a,b⟩,⟨c,e⟩⟩⟩,hab,hce⟩; rfl
  right_inv s := by rcases s with ⟨g,⟨⟨a,⟨b,hab⟩⟩,⟨c,⟨e,hce⟩⟩⟩⟩; rfl

theorem orientedEdge_card {N d : ℕ} (g : RegularGraph N d) :
    Fintype.card (OrientedEdge g)=N*d := by
  rw [Fintype.card_sigma]
  change (∑ a : Fin N, Fintype.card (g.val.neighborSet a))=N*d
  simp_rw [SimpleGraph.card_neighborSet_eq_degree,g.property.degree_eq]
  simp

/-- Explicit oriented-edge expectation, exactly the neighbor-sum
normalization used by the finite Ward covariance proof. -/
theorem orientedEdge_expect {N d : ℕ} (g : RegularGraph N d)
    (f : Fin N→Fin N→ℂ) :
    (𝔼 l : OrientedEdge g, f l.1 l.2.val)=
      (∑ a, ∑ b ∈ g.val.neighborFinset a, f a b)/(d:ℂ)/(N:ℂ) := by
  rw [Fintype.expect_eq_sum_div_card,orientedEdge_card,Fintype.sum_sigma,Nat.cast_mul]
  have H (a : Fin N) : (∑ b : g.val.neighborSet a, f a b.val)=
      ∑ b ∈ g.val.neighborFinset a, f a b := by
    apply Finset.sum_bij (fun b _ => b.val)
    · intro b _; exact (g.val.mem_neighborFinset a b.val).2 b.property
    · intro b _ b' _ hb; exact Subtype.ext hb
    · intro b hb; exact ⟨⟨b,(g.val.mem_neighborFinset a b).1 hb⟩,Finset.mem_univ _,rfl⟩
    · intro b _; rfl
  simp_rw [H]
  rw [div_div,mul_comm (d:ℂ) (N:ℂ)]

theorem sigmaProposal_card (N d : ℕ) :
    Fintype.card (SigmaProposal N d)=Fintype.card (RegularGraph N d)*(N*d)^2 := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod,orientedEdge_card]
  simp [pow_two]

theorem proposal_card (N d : ℕ) :
    Fintype.card (Proposal N d)=Fintype.card (RegularGraph N d)*(N*d)^2 :=
  (Fintype.card_congr (proposalEquiv N d)).trans (sigmaProposal_card N d)

def graphOf {N d : ℕ} (s : Proposal N d) : RegularGraph N d := s.val.1

def a {N d : ℕ} (s : Proposal N d) : Fin N := s.val.2.1.1
def b {N d : ℕ} (s : Proposal N d) : Fin N := s.val.2.1.2
def c {N d : ℕ} (s : Proposal N d) : Fin N := s.val.2.2.1
def e {N d : ℕ} (s : Proposal N d) : Fin N := s.val.2.2.2

def Admissible {N d : ℕ} (s : Proposal N d) : Prop :=
  LocalLaw.SimpleSwitchingAdmissible (graphOf s).val (a s) (b s) (c s) (e s)

def switchedGraph {N d : ℕ} (s : Proposal N d) (h : Admissible s) : RegularGraph N d :=
  ⟨LocalLaw.simpleSwitch (graphOf s).val (a s) (b s) (c s) (e s), h.regular (graphOf s).property⟩

def switchedProposal {N d : ℕ} (s : Proposal N d) (h : Admissible s) : Proposal N d :=
  ⟨⟨switchedGraph s h,((a s,e s),(c s,b s))⟩,
    ⟨(h.adj_a _).2 (Or.inr rfl),(h.adj_c _).2 (Or.inr rfl)⟩⟩

theorem switchedProposal_admissible {N d : ℕ} (s : Proposal N d) (h : Admissible s) :
    Admissible (switchedProposal s h) := h.inverse_admissible

theorem switchedGraph_back {N d : ℕ} (s : Proposal N d) (h : Admissible s) :
    switchedGraph (switchedProposal s h) (switchedProposal_admissible s h)=graphOf s :=
  Subtype.ext h.switch_inverse

theorem switchedProposal_back {N d : ℕ} (s : Proposal N d) (h : Admissible s) :
    switchedProposal (switchedProposal s h) (switchedProposal_admissible s h)=s := by
  apply Subtype.ext
  exact Prod.ext (switchedGraph_back s h) rfl

def rawFlip {N d : ℕ} (s : Proposal N d) : Proposal N d :=
  if h : Admissible s then switchedProposal s h else s

theorem rawFlip_involutive (N d : ℕ) : Function.Involutive (@rawFlip N d) := by
  intro s
  by_cases h : Admissible s
  · have hs : rawFlip s=switchedProposal s h := by unfold rawFlip;rw [dif_pos h]
    rw [hs,rawFlip,dif_pos (switchedProposal_admissible s h)]
    exact switchedProposal_back s h
  · simp [rawFlip,h]

/-- Applying a symmetric filter to an involutive accepted switch keeps
reversibility exactly, including all invalid/rejected proposals. -/
def restrictedFlip {Ω : Type*} (τ : Ω→Ω) (p : Ω→Prop) (s : Ω) : Ω :=
  if p s ∧ p (τ s) then τ s else s

theorem restrictedFlip_involutive {Ω : Type*} (τ : Ω→Ω)
    (hτ : Function.Involutive τ) (p : Ω→Prop) :
    Function.Involutive (restrictedFlip τ p) := by
  intro s
  by_cases h : p s ∧ p (τ s)
  · have hr : p (τ s) ∧ p (τ (τ s)) := ⟨h.2,by rw [hτ];exact h.1⟩
    simp [restrictedFlip,h,hr,hτ s]
  · simp [restrictedFlip,h]

def switchEquiv (N d : ℕ) (p : Proposal N d→Prop) : Equiv.Perm (Proposal N d) :=
  (restrictedFlip_involutive rawFlip (rawFlip_involutive N d) p).toPerm _

/-- The marked proposal law is uniform over actual graphs and two
conditionally iid uniform oriented edges, not merely an abstract
permutation law with unverified graph marginal. -/
theorem proposal_expect (N d : ℕ) [Nonempty (RegularGraph N d)] (f : Proposal N d→ℂ) :
    (𝔼 s, f s) = 𝔼 g : RegularGraph N d,
      𝔼 l : OrientedEdge g, 𝔼 r : OrientedEdge g,
        f ((proposalEquiv N d).symm ⟨g,(l,r)⟩) := by
  rw [Fintype.expect_equiv (proposalEquiv N d) f
    (fun s => f ((proposalEquiv N d).symm s)) (by intro s; simp)]
  simp only [Fintype.expect_eq_sum_div_card,sigmaProposal_card,Fintype.sum_sigma,
    Fintype.sum_prod_type,orientedEdge_card,Nat.cast_mul,Nat.cast_pow]
  simp_rw [←Finset.sum_div]
  simp only [div_div]
  congr 1
  ring

/-- Exact weighted stationarity on the actual regular graph switch law;
X may be the full centered, smoothed graph log determinant. -/
theorem switch_phase_stationarity (N d : ℕ) [Nonempty (Proposal N d)]
    (p : Proposal N d→Prop) (X : RegularGraph N d→ℝ) (u : ℝ) :
    0=((u:ℂ)*Complex.I)*weightedLinear (switchEquiv N d p) (fun s => X (graphOf s)) u-
      ((u:ℂ)^2/2)*weightedQuadratic (switchEquiv N d p) (fun s => X (graphOf s)) u+
      weightedRemainder (switchEquiv N d p) (fun s => X (graphOf s)) u :=
  finite_weighted_stationarity _ _ _

/-- Actual marked sample space conditioned on the initial graph being
in an arbitrary geometry class. The mark fiber stays exactly (N*d)^2. -/
abbrev GoodProposal {N d : ℕ} (p : RegularGraph N d→Prop) :=
  {s : Proposal N d // p (graphOf s)}

def goodProposalEquiv {N d : ℕ} (p : RegularGraph N d→Prop) :
    GoodProposal p ≃ Σ g : {g : RegularGraph N d // p g},
      OrientedEdge g.val × OrientedEdge g.val where
  toFun s := ⟨⟨graphOf s.val,s.property⟩,(proposalEquiv N d s.val).2⟩
  invFun s := ⟨(proposalEquiv N d).symm ⟨s.1.val,s.2⟩,s.1.property⟩
  left_inv s := by
    apply Subtype.ext
    exact (proposalEquiv N d).symm_apply_apply s.val
  right_inv s := by
    rcases s with ⟨⟨g,hg⟩,⟨⟨a,⟨b,hab⟩⟩,⟨c,⟨e,hce⟩⟩⟩⟩
    rfl

theorem goodProposal_card {N d : ℕ} (p : RegularGraph N d→Prop) :
    Fintype.card (GoodProposal p)=Fintype.card {g // p g}*(N*d)^2 := by
  rw [Fintype.card_congr (goodProposalEquiv p),Fintype.card_sigma]
  simp_rw [Fintype.card_prod,orientedEdge_card]
  simp [pow_two]

/-- Filtering simultaneously by both endpoint graph geometries preserves
membership in the initial geometry class, deterministically. -/
theorem restrictedFlip_preserves_good {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) (s : Proposal N d) (hs : p (graphOf s)) :
    p (graphOf (restrictedFlip rawFlip (fun w=>p (graphOf w) ∧ q w) s)) := by
  unfold restrictedFlip
  split
  · rename_i h
    exact h.2.1
  · exact hs

def goodFlip {N d : ℕ} (p : RegularGraph N d→Prop) (q : Proposal N d→Prop)
    (s : GoodProposal p) : GoodProposal p :=
  ⟨restrictedFlip rawFlip (fun w=>p (graphOf w) ∧ q w) s.val,
    restrictedFlip_preserves_good p q s.val s.property⟩

theorem goodFlip_involutive {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) : Function.Involutive (goodFlip p q) := by
  intro s
  apply Subtype.ext
  exact restrictedFlip_involutive rawFlip (rawFlip_involutive N d)
    (fun w=>p (graphOf w) ∧ q w) s.val

def goodSwitchEquiv {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) : Equiv.Perm (GoodProposal p) :=
  (goodFlip_involutive p q).toPerm _

set_option maxHeartbeats 900000 in
/-- Actual uniform marked conditional graph law has exactly iid oriented
edges given the uniformly selected good graph. -/
theorem goodProposal_expect {N d : ℕ} (p : RegularGraph N d→Prop)
    [Nonempty {g // p g}] (f : GoodProposal p→ℂ) :
    (𝔼 s, f s) = 𝔼 g : {g // p g},
       𝔼 l : OrientedEdge g.val, 𝔼 r : OrientedEdge g.val,
        f ((goodProposalEquiv p).symm ⟨g,(l,r)⟩) := by
  rw [Fintype.expect_equiv (goodProposalEquiv p) f
    (fun s=>f ((goodProposalEquiv p).symm s)) (by intro s;simp)]
  have hcard : Fintype.card (Σ g : {g // p g}, OrientedEdge g.val × OrientedEdge g.val)=
      Fintype.card {g // p g}*(N*d)^2 := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_prod,orientedEdge_card]
    simp [pow_two]
  simp only [Fintype.expect_eq_sum_div_card,hcard,Fintype.sum_sigma,
    Fintype.sum_prod_type,orientedEdge_card,Nat.cast_mul,Nat.cast_pow]
  simp_rw [←Finset.sum_div]
  simp only [div_div]
  congr 1
  ring

/-- Exact stationarity on the geometry-conditioned graph and iid-marked
proposal law. Admissibility and symmetric rejection are internal to the
involution, so no assertion of independent edges *after acceptance*. -/
theorem good_switch_phase_stationarity {N d : ℕ} (p : RegularGraph N d→Prop)
    (q : Proposal N d→Prop) [Nonempty (GoodProposal p)]
    (X : RegularGraph N d→ℝ) (u : ℝ) :
    0=((u:ℂ)*Complex.I)*weightedLinear (goodSwitchEquiv p q) (fun s => X (graphOf s.val)) u-
      ((u:ℂ)^2/2)*weightedQuadratic (goodSwitchEquiv p q) (fun s => X (graphOf s.val)) u+
      weightedRemainder (goodSwitchEquiv p q) (fun s => X (graphOf s.val)) u :=
  finite_weighted_stationarity _ _ _

#print axioms orientedEdge_card
#print axioms orientedEdge_expect
#print axioms proposal_card
#print axioms switchedProposal_back
#print axioms rawFlip_involutive
#print axioms restrictedFlip_involutive
#print axioms proposal_expect
#print axioms switch_phase_stationarity
#print axioms goodProposal_card
#print axioms goodFlip_involutive
#print axioms goodProposal_expect
#print axioms good_switch_phase_stationarity

end Vu.DefectActualRegularSwitchLaw
