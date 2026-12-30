import ACSKRewireStatic
namespace ACSKGraph
open Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
lemma rew_adj_edge {N q k P : ℕ} (hN : q+4*k<N) (D : ℕ) (e : E N q k P)
    (x y : V N P) (h : rewireSym D (endpoint N q k P hN e)=s(x,y)) :
    (rewSupport hN D).Adj x y := by
  have hm : s(x,y)∈(rewSupport hN D).edgeFinset := by
    rw [rew_edgeFinset (P:=P) hN D]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩,h⟩
  exact SimpleGraph.mem_edgeFinset.mp hm

theorem rew_connected {N q k P : ℕ} (hN : q+4*k<N) (hk : 0<k) (D : ℕ) (hD : 1≤D) :
    (rewSupport hN (P:=P) D).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨V.v,?_⟩
  let G := rewSupport hN (P:=P) D
  let an : Fin N := ⟨q+k,by omega⟩
  let zero : Fin N := ⟨0,by omega⟩
  let one : Fin N := ⟨1,by omega⟩
  have hA : G.Adj .v (.h an) := rew_adj_edge _ D
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨0,by omega⟩)))))) _ _ rfl
  have hJ : G.Adj .v (.j zero) := rew_adj_edge _ D
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) _ _ rfl
  have h1 : G.Adj (.j zero) (.j one) := by
    apply rew_adj_edge _ D (.inr (.inl ⟨s(zero,one),by simp [Sym2.mk_isDiag_iff,zero,one,Fin.ext_iff]⟩))
    change s(rewirePair D (V.j zero) (V.j one),rewirePair D (V.j one) (V.j zero))=_
    simp [rewirePair,zero,one,show ¬D<1 by omega]
  have reachH (i : Fin N) : G.Reachable .v (.h i) := by
    by_cases h : i=an
    · simpa [h] using hA.reachable
    · have ha : G.Adj (.h an) (.h i) := by
        apply rew_adj_edge _ D (.inl ⟨s(an,i),by simpa [Sym2.mk_isDiag_iff,ne_comm] using h⟩)
        rfl
      exact hA.reachable.trans ha.reachable
  intro z
  cases z with
  | v => exact SimpleGraph.Reachable.refl _
  | u => exact (rew_adj_edge hN (P:=P) D (.inr (.inr (.inr (.inr (.inl ()))))) .u .v rfl).symm.reachable
  | h i => exact reachH i
  | j i =>
    by_cases hi:i=zero
    · simpa [hi] using hJ.reachable
    by_cases h':i=one
    · simpa [h'] using hJ.reachable.trans h1.reachable
    have hj : G.Adj (.j one) (.j i) := by
      apply rew_adj_edge _ D (.inr (.inl ⟨s(one,i),by simpa [Sym2.mk_isDiag_iff,ne_comm] using h'⟩))
      change s(rewirePair D (V.j one) (V.j i),rewirePair D (V.j i) (V.j one))=_
      have hi0:i.val≠0 := fun hh=>hi (Fin.ext hh)
      simp [rewirePair,one,hi0]
    exact (hJ.reachable.trans h1.reachable).trans hj.reachable
  | pad i =>
    have hp : G.Adj (.h zero) (.pad i) := rew_adj_edge _ D
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ _ rfl
    exact (reachH _).trans hp.reachable

#print axioms rew_connected
end
end ACSKGraph
