import scripts.DefectActualMarkedStarGeometry
/-! Eliminate geometric acceptance assumptions from the real sampled
star move. Left endpoint labels are anchor centers, right endpoint
labels are distinct old neighbors; distinct anchor neighborhoods have
distance >1 after shifting either endpoint by one old edge. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarDegreeBalance Vu.DefectActualCommonStarGeometry
  Vu.DefectActualAnchorSeparation Vu.DefectActualMarkedStarGeometry
namespace Vu.DefectActualStarLabels
variable {N d j:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev Label:=Vu.DefectActualAnchorSeparation.I
def home (p:Port d j):Label d j:=if p.2.2 then .inr (p.1,p.2.1) else .inl p.1
def mate (p:Port d j):Port d j:=(p.1,p.2.1,!p.2.2)
theorem mate_mate(p:Port d j):mate (mate p)=p:=by rcases p with ⟨i,k,b⟩;cases b <;> rfl
theorem home_ne (p:Port d j):home p≠home (mate p):=by rcases p with ⟨i,k,b⟩;cases b <;> simp [home,mate]
variable (G:Graph N d) (t:Coordinates G j)
abbrev m:Marks N d j:=(pack G t).val
def left (p:Label d j):Fin N:=anchor G t p
def right (p:Port d j):Fin N:=r (m G t) p
theorem left_eq (p:Port d j):l (m G t) p=left G t (home p):=by rcases p with ⟨i,k,b⟩;cases b <;> rfl
theorem right_rev (p:Port d j):r (rev (m G t)) p=right G t (mate p):=by rcases p with ⟨i,k,b⟩;cases b <;> rfl
theorem adj (p:Port d j):G.val.Adj (left G t (home p)) (right G t p):=by
  rcases p with ⟨i,k,b⟩;cases b
  · exact (t.2.1 i k).property
  · exact (t.2.2 i k).2.property
theorem right_same_home (p q:Port d j) (hh:home p=home q) (hv:right G t p=right G t q):p=q:=by
  rcases p with ⟨i,k,b⟩;rcases q with ⟨i',k',b'⟩
  cases b <;> cases b' <;> simp only [home,Bool.false_eq_true,if_false,if_true,Sum.inl.injEq,Sum.inr.injEq,
    Prod.mk.injEq,reduceCtorEq] at hh
  · subst i';have hk:k=k':=(t.2.1 i).injective (Subtype.ext hv);subst k';rfl
  · obtain ⟨rfl,rfl⟩:=hh;rfl
variable (r₀:ℕ) (hf:far G t (4*r₀+5))
include hf in
theorem distal (u v:Label d j) (huv:u≠v) (x y:Fin N) (hx:G.val.edist (left G t u) x≤1)
    (hy:G.val.edist y (left G t v)≤1): (1:ℕ∞)<G.val.edist x y:=by
  have hh:((4*r₀+5:ℕ):ℕ∞)<G.val.edist (left G t u) (left G t v):=by
    apply lt_of_not_ge;intro h;exact hf u v ⟨Ne.symm huv,h⟩
  exact lt_of_le_of_lt (by exact_mod_cast (show 1≤4*r₀+1 by omega)) (shift_far G.val r₀ _ _ _ _ hx hy hh)
theorem far_ne {V:Type*} (H:SimpleGraph V) (x y:V) (h:(1:ℕ∞)<H.edist x y):x≠y:=by
  rintro rfl;rw [SimpleGraph.edist_self] at h;exact not_lt_of_ge zero_le_one h
include hf in
theorem left_right (u:Label d j) (p:Port d j):left G t u≠right G t p:=by
  by_cases hh:u=home p
  · rw [hh];exact (adj G t p).ne
  · exact far_ne _ _ _ (distal G t r₀ hf u (home p) hh _ _ (by simp)
      (SimpleGraph.edist_eq_one_iff_adj.mpr (adj G t p).symm).le)
include hf in
theorem right_inj:Function.Injective (right G t):=by
  intro p q hv
  by_cases hh:home p=home q
  · exact right_same_home G t p q hh hv
  · exact False.elim (far_ne _ _ _ (distal G t r₀ hf _ _ hh _ _ (SimpleGraph.edist_eq_one_iff_adj.mpr (adj G t p)).le
      (SimpleGraph.edist_eq_one_iff_adj.mpr (adj G t q).symm).le) hv)
include hf in
theorem left_inj:Function.Injective (left G t):=by
  intro u v hv;by_contra hh
  exact far_ne _ _ _ (distal G t r₀ hf u v hh _ _ (by simp) (by simp)) hv
#print axioms distal
#print axioms left_right
#print axioms right_inj
#print axioms left_inj
end Vu.DefectActualStarLabels
