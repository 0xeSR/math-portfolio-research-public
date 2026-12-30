import ACSKVGroups
import ACSKRewireStatic
namespace ACSKGraph
open ACSK Finset
noncomputable section
def rewGraph {N P : ℕ} (D : ℕ) (G : Graph (V N P)) : Graph (V N P) :=
  ⟨fun x y => G.weight (rewirePair D x y) (rewirePair D y x),
   fun x y => G.count (rewirePair D x y) (rewirePair D y x)⟩

lemma rew_fix_u {N P : ℕ} (D : ℕ) (x : V N P) :
    rewirePair D .u x=.u ∧ rewirePair D x .u=x := by cases x <;> exact ⟨rfl,rfl⟩
lemma rew_fix_v {N P : ℕ} (D : ℕ) (x : V N P) :
    rewirePair D .v x=.v ∧ rewirePair D x .v=x := by cases x <;> exact ⟨rfl,rfl⟩

lemma rew_u_groups {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) :
    grouped (rewGraph D (initialGraph N q k P hN M)) .u (uNeighbors N q k P hN) =
        uGS N q k P hN M := by
  apply List.map_congr_left
  intro y _; simp [rewGraph,(rew_fix_u D y).1,(rew_fix_u D y).2]

def rewPostU {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ)
    (z : List (ACSK.Group (V N P) × List (V N P))) : Graph (V N P) :=
  let G := rewGraph D (initialGraph N q k P hN M)
  updated G .u (recordFills k (total (grouped G .u (uNeighbors N q k P hN))) z)

lemma rew_v_row {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ)
    (z : List (ACSK.Group (V N P) × List (V N P))) (y : V N P) :
    (rewPostU hN M D z).weight .v y=(postU hN M z).weight .v y ∧
    (rewPostU hN M D z).count .v y=(postU hN M z).count .v y := by
  simp only [rewPostU,rew_u_groups,postU,updated]
  simp [rewGraph,(rew_fix_v D y).1,(rew_fix_v D y).2]

lemma same_row_groups {T : Type*} [Fintype T] (G H : Graph T) (v : T)
    (hw : G.weight v=H.weight v) (hc : G.count v=H.count v) :
    grouped G v (neigh G v)=grouped H v (neigh H v) := by
  simp [grouped,neigh,hw,hc]

lemma rew_v_groups {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ)
    (z : List (ACSK.Group (V N P) × List (V N P))) :
    grouped (rewPostU hN M D z) .v (neigh (rewPostU hN M D z) .v)=vGS hN M z := by
  exact same_row_groups _ _ _ (funext (fun y => (rew_v_row hN M D z y).1)) (funext (fun y => (rew_v_row hN M D z y).2))

#print axioms rew_padded_edges
#print axioms rew_v_groups
end
end ACSKGraph
