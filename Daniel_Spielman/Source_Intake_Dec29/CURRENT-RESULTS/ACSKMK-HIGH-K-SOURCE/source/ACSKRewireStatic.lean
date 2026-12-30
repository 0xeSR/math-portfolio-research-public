import ACSKGraph
namespace ACSKGraph
open Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Swap every pair {j₀,jᵢ}, i>D, with the unused {h₀,jᵢ}. This is
an involution on *all* unordered pairs. It preserves the edge count,
does not touch u or v, and preserves all high degrees except j₀. -/
def rewirePair (D : ℕ) {N P : ℕ} (x y : V N P) : V N P :=
  match x,y with
  | .j i,.j l => if i.val=0 ∧ D<l.val then .h i else .j i
  | .h i,.j l => if i.val=0 ∧ D<l.val then .j i else .h i
  | x,_ => x

def rewireSym (D : ℕ) {N P : ℕ} : Sym2 (V N P) → Sym2 (V N P) :=
  Sym2.lift ⟨fun x y => s(rewirePair D x y,rewirePair D y x), fun x y => Sym2.eq_swap⟩

lemma rew_twice {N P : ℕ} (D : ℕ) (x y : V N P) :
  rewirePair D (rewirePair D x y) (rewirePair D y x)=x := by
  cases x <;> cases y <;> simp [rewirePair] <;> split_ifs <;> simp_all [rewirePair] <;> omega

lemma rew_involutive {N P : ℕ} (D : ℕ) : Function.Involutive (@rewireSym D N P) := by
  intro e
  induction e using Sym2.ind with
  | _ x y => change s(rewirePair D (rewirePair D x y) (rewirePair D y x),
                rewirePair D (rewirePair D y x) (rewirePair D x y))=s(x,y)
             rw [rew_twice,rew_twice]

lemma rew_diag {N P : ℕ} (D : ℕ) (x : V N P) : rewirePair D x x=x := by
  cases x <;> simp [rewirePair] <;> omega

def rewSupport {N q k P : ℕ} (hN : q+4*k<N) (D : ℕ) : SimpleGraph (V N P) :=
  SimpleGraph.fromEdgeSet (((edges N q k P hN).image (rewireSym D)):Set _)

theorem rew_edgeFinset {N q k P : ℕ} (hN : q+4*k<N) (D : ℕ) :
    (rewSupport hN (P:=P) D).edgeFinset=(edges N q k P hN).image (rewireSym D) := by
  ext e
  rw [SimpleGraph.mem_edgeFinset,rewSupport,SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    intro he
    change (rewireSym D (endpoint N q k P hN t)).IsDiag at he
    obtain ⟨x,hx⟩ := (Sym2.isDiag_iff_mem_range_diag _).mp he
    have hh := congrArg (rewireSym D) hx.symm
    change rewireSym D (rewireSym D _) = rewireSym D s(x,x) at hh
    rw [rew_involutive] at hh
    have hd : rewireSym D s(x,x)=s(x,x) := by change s(rewirePair D x x,rewirePair D x x)=_;rw [rew_diag]
    apply no_loop N q k P hN t
    first | rw [hh,hd];exact Sym2.mk_isDiag_iff.mpr rfl | rw [←hh,hd];exact Sym2.mk_isDiag_iff.mpr rfl

theorem rew_padded_edges (N q k D : ℕ) (h : 4*k+q+2≤N) :
    (rewSupport (P:=padding N q k) (show q+4*k<N by omega) D).edgeFinset.card=N*(N-1)+N := by
  rw [rew_edgeFinset,Finset.card_image_of_injective _ (rew_involutive D).injective,edges_card,padding];omega


#print axioms rew_padded_edges
end
end ACSKGraph
