import GilbertColour
import R201Geodesic
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R201GraphTransfer
open R201BFS R201Metric R201Geodesic

noncomputable def geoOfSystem {n : Nat} (E : Fin n → Fin n → Prop) (conn : Connected E)
    (symm : ∀ u v, E u v → E v u)
    (P : ∀ x y, Geodesic (graphMetric E conn symm) x y) : GilbertColour.Geo n where
  d := distance E conn
  symm := distance_symm E conn symm
  diag := distance_refl E conn
  triangle := distance_triangle E conn
  path := fun x y i => (P x y).seq i.val
  start := fun x y => (P x y).start
  finish := fun x y => (P x y).finish
  along := by
    intro x y i
    exact side_distance_split (graphMetric E conn symm) x y (P x y) ((P x y).seq i.val)
      ⟨i.val,by change i.val ≤ distance E conn x y; have hi := i.isLt; omega,rfl⟩
  step := by
    intro x y i j hij
    change distance E conn ((P x y).seq i.val) ((P x y).seq j.val)≤1
    rw [←hij]
    exact (P x y).step i.val (by change i.val < distance E conn x y; have hj := j.isLt; omega)

theorem shell_iff_distance {n : Nat} (E : Fin n → Fin n → Prop) (conn : Connected E)
    (x y : Fin n) (k : Nat) :
    shell E (fun z=>z=x) k y ↔ distance E conn x y=k := by
  constructor
  · intro h
    exact R201Witness.shell_unique E (fun z=>z=x) (distance E conn x y) k y (distance_shell E conn x y) h
  · intro h
    rw [←h]
    exact distance_shell E conn x y

noncomputable def bfsSphereCount {n : Nat} (E : Fin n → Fin n → Prop) (x : Fin n) (k : Nat) : Nat :=
  GilbertColour.sumN (fun y=>GilbertColour.ind (shell E (fun z=>z=x) k y))

noncomputable def bfsFarCount {n : Nat} (E : Fin n → Fin n → Prop) (D : Nat) : Nat :=
  GilbertColour.edgeCount (fun x y => ¬ reach E x D y)

theorem sphere_count_eq {n : Nat} (E : Fin n → Fin n → Prop) (conn : Connected E)
    (symm : ∀ u v, E u v → E v u)
    (P : ∀ x y, Geodesic (graphMetric E conn symm) x y) (x : Fin n) (k : Nat) :
    GilbertColour.sphereCount (geoOfSystem E conn symm P) x k = bfsSphereCount E x k := by
  unfold GilbertColour.sphereCount bfsSphereCount
  congr 1
  funext y
  have he : ((geoOfSystem E conn symm P).d x y=k) = shell E (fun z=>z=x) k y :=
    propext (shell_iff_distance E conn x y k).symm
  rw [he]

theorem far_count_eq {n : Nat} (E : Fin n → Fin n → Prop) (conn : Connected E)
    (symm : ∀ u v, E u v → E v u)
    (P : ∀ x y, Geodesic (graphMetric E conn symm) x y) (D : Nat) :
    GilbertColour.farCount (geoOfSystem E conn symm P) D = bfsFarCount E D := by
  unfold GilbertColour.farCount bfsFarCount
  congr 1
  funext x y
  apply propext
  change D<distance E conn x y ↔ ¬reach E x D y
  rw [reach_iff_distance E conn x y D]
  omega

theorem graph_deterministic_mean_bounds {n : Nat} (E : Fin n → Fin n → Prop)
    (conn : Connected E) (symm : ∀ u v, E u v → E v u)
    (P : ∀ x y, Geodesic (graphMetric E conn symm) x y)
    (δ D H r : Nat) (g : Nat → Nat)
    (sphere : ∀ v k, bfsSphereCount E v k≤g k)
    (pairBudget : GilbertColour.spherePairBudget g D≤r*r)
    (diameter : ∀ x y, reach E x H y) :
    let G := geoOfSystem E conn symm P
    ((δ+1)*(n*n*n)≤GilbertColour.tripleSum (GilbertColour.minsize G)+(δ+1)*
      (3*n*bfsFarCount E D+r*(n*(n*((D+1)*GilbertColour.sphereBallBudget g δ))))) ∧
    ((δ+1)*(n*n*n)≤GilbertColour.tripleSum (GilbertColour.slimsize G)+(δ+1)*
      (3*n*bfsFarCount E D+r*(n*(n*((D+1)*GilbertColour.sphereBallBudget g (δ+1)))))) ∧
    (2*GilbertColour.tripleSum (GilbertColour.slimsize G)≤D*(n*n*n)+H*(3*n*bfsFarCount E D)) := by
  let G := geoOfSystem E conn symm P
  have hs : ∀ v k, GilbertColour.sphereCount G v k≤g k := by
    intro v k
    rw [sphere_count_eq E conn symm P]
    exact sphere v k
  have hH : ∀ x y, G.d x y≤H := by
    intro x y
    exact (reach_iff_distance E conn x y H).mp (diameter x y)
  have hf : GilbertColour.farCount G D = bfsFarCount E D := far_count_eq E conn symm P D
  have h1 := GilbertColour.minsize_mean_lower G δ D g r hs pairBudget
  have h2 := GilbertColour.slimsize_mean_lower G δ D g r hs pairBudget
  have h3 := GilbertColour.slimsize_mean_upper G D H hH
  rw [hf] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

#print axioms geoOfSystem
#print axioms shell_iff_distance
#print axioms sphere_count_eq
#print axioms far_count_eq
#print axioms graph_deterministic_mean_bounds
end R201GraphTransfer

