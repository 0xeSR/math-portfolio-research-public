import Q2GraphGlue
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2GraphWalk
open Q2GraphGlue
variable {V : Type}

inductive Walk (E : List (Edge V)) (w : Edge V→Nat) : V→V→Nat→Prop
| nil (u) : Walk E w u u 0
| step {u v : V} {n : Nat} (e : Edge V) :
    Walk E w u e.left n → e∈E → v=e.right → Walk E w u v (n+w e)
| back {u v : V} {n : Nat} (e : Edge V) :
    Walk E w u e.right n → e∈E → v=e.left → Walk E w u v (n+w e)

theorem append {E : List (Edge V)} {w : Edge V→Nat} {u v z : V} {n m : Nat}
    (p : Walk E w u v n) (q : Walk E w v z m) : Walk E w u z (n+m) := by
  induction q with
  | nil => simpa using p
  | step e _ he hz ih =>
    simpa [Nat.add_assoc] using Walk.step e ih he hz
  | back e _ he hz ih =>
    simpa [Nat.add_assoc] using Walk.back e ih he hz

theorem reverse {E : List (Edge V)} {w : Edge V→Nat} {u v : V} {n : Nat}
    (p : Walk E w u v n) : Walk E w v u n := by
  induction p with
  | nil => exact Walk.nil _
  | step e _ he hv ih =>
    subst hv
    have h := Walk.back (w:=w) e (Walk.nil e.right) he rfl
    have h' := append h ih
    simpa [Nat.add_comm] using h'
  | back e _ he hv ih =>
    subst hv
    have h := Walk.step (w:=w) e (Walk.nil e.left) he rfl
    have h' := append h ih
    simpa [Nat.add_comm] using h'

theorem zero_walk {E : List (Edge V)} {w : Edge V→Nat} (hp : ∀ e∈E,0<w e)
    {u v : V} {n : Nat} (p : Walk E w u v n) (hn : n=0) : u=v := by
  cases p with
  | nil => rfl
  | step e p he h => have hh := hp e he; omega
  | back e p he h => have hh := hp e he; omega

theorem exists_least (P : Nat→Prop) (hex : ∃ n,P n) :
    ∃ n,P n ∧ ∀ m,P m→n≤m := by
  classical
  obtain ⟨N,hN⟩ := hex
  have bounded (N : Nat) : (∃ n,n≤N ∧ P n) →
      ∃ n,P n ∧ ∀ m,P m→n≤m := by
    induction N with
    | zero =>
      rintro ⟨n,hn,hp⟩
      have he : n=0 := by omega
      subst n
      exact ⟨0,hp,fun m _ => Nat.zero_le _⟩
    | succ N ih =>
      intro h
      by_cases hb : ∃ n,n≤N ∧ P n
      · exact ih hb
      · obtain ⟨n,hn,hp⟩ := h
        have he : n=N+1 := by
          by_cases hn' : n≤N
          · exact False.elim (hb ⟨n,hn',hp⟩)
          · omega
        subst n
        refine ⟨N+1,hp,fun m hm => ?_⟩
        by_cases hmn : m≤N
        · exact False.elim (hb ⟨m,hmn,hm⟩)
        · omega
  exact bounded N ⟨N,Nat.le_refl _,hN⟩

def Capped (E : List (Edge V)) (w : Edge V→Nat) (H : Nat) (u v : V) (n : Nat) : Prop :=
  n=H ∨ Walk E w u v n

noncomputable def dist (E : List (Edge V)) (w : Edge V→Nat) (H : Nat) (u v : V) : Nat :=
  Classical.choose (exists_least (Capped E w H u v) ⟨H,Or.inl rfl⟩)

theorem dist_spec (E : List (Edge V)) (w : Edge V→Nat) (H : Nat) (u v : V) :
    Capped E w H u v (dist E w H u v) ∧
    ∀ n,Capped E w H u v n→dist E w H u v≤n :=
  Classical.choose_spec (exists_least (Capped E w H u v) ⟨H,Or.inl rfl⟩)

theorem dist_cap (E : List (Edge V)) (w : Edge V→Nat) (H : Nat) (u v : V) :
    dist E w H u v≤H :=
  (dist_spec E w H u v).2 H (Or.inl rfl)

theorem dist_refl (E : List (Edge V)) (w : Edge V→Nat) (H : Nat) (u : V) :
    dist E w H u u=0 := by
  have h := (dist_spec E w H u u).2 0 (Or.inr (Walk.nil u))
  omega

theorem cap_reverse {E : List (Edge V)} {w : Edge V→Nat} {H : Nat} {u v : V} {n : Nat}
    (h : Capped E w H u v n) : Capped E w H v u n := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (reverse h)

theorem dist_symm (E : List (Edge V)) (w : Edge V→Nat) (H : Nat) (u v : V) :
    dist E w H u v=dist E w H v u := by
  have h1 := (dist_spec E w H u v).2 _ (cap_reverse (dist_spec E w H v u).1)
  have h2 := (dist_spec E w H v u).2 _ (cap_reverse (dist_spec E w H u v).1)
  omega

theorem dist_tri (E : List (Edge V)) (w : Edge V→Nat) (H : Nat) (u v z : V) :
    dist E w H u z ≤ dist E w H u v+dist E w H v z := by
  rcases (dist_spec E w H u v).1 with h1|h1
  · have hh := dist_cap E w H u z
    omega
  · rcases (dist_spec E w H v z).1 with h2|h2
    · have hh := dist_cap E w H u z
      omega
    · exact (dist_spec E w H u z).2 _ (Or.inr (append h1 h2))

theorem dist_positive (E : List (Edge V)) (w : Edge V→Nat) (H : Nat)
    (hH : 0<H) (hp : ∀ e∈E,0<w e) (u v : V) (hne : u≠v) :
    0<dist E w H u v := by
  by_cases he : dist E w H u v=0
  · rcases (dist_spec E w H u v).1 with h|h
    · omega
    · exact False.elim (hne (zero_walk hp h he))
  · omega

def Consistent (E : List (Edge V)) (w : Edge V→Nat) : Prop :=
  ∀ e∈E, ∀ n, Walk E w e.left e.right n → w e≤n

theorem dist_edge (E : List (Edge V)) (w : Edge V→Nat) (H : Nat)
    (hH : ∀ e∈E,w e≤H) (hc : Consistent E w) (e : Edge V) (he : e∈E) :
    dist E w H e.left e.right=w e := by
  have p' := Walk.step (w:=w) e (Walk.nil e.left) he rfl
  have p : Walk E w e.left e.right (w e) := by simpa using p'
  have hu := (dist_spec E w H e.left e.right).2 _ (Or.inr p)
  have hl : w e≤dist E w H e.left e.right := by
    rcases (dist_spec E w H e.left e.right).1 with h|h
    · rw [h]
      exact hH e he
    · exact hc e he _ h
  omega

theorem nat_sum_bound (E : List (Edge V)) (w : Edge V→Nat) (e : Edge V) (he : e∈E) :
    w e≤(E.map w).sum := by
  induction E with
  | nil => simp at he
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp he with h|h
    · subst a; omega
    · have hh := ih h
      omega

theorem metric_of_weights (E : List (Edge V)) (w : Edge V→Nat)
    (hp : ∀ e∈E,0<w e) (hc : Consistent E w) :
    ∃ d : V→V→Int, PMetric d ∧ (∀ u v,u≠v→0<d u v) ∧
      ∀ e∈E,d e.left e.right=(w e:Int) := by
  let H := (E.map w).sum+1
  let d : V→V→Int := fun u v => (dist E w H u v:Int)
  have hH : ∀ e∈E,w e≤H := by
    intro e he
    have h := nat_sum_bound E w e he
    unfold H
    omega
  refine ⟨d,?_,?_,?_⟩
  · constructor
    · intro u v; unfold d; omega
    · intro u; simp [d,dist_refl]
    · intro u v; unfold d; rw [dist_symm]
    · intro u v z
      have h := dist_tri E w H u v z
      unfold d
      omega
  · intro u v huv
    have h := dist_positive E w H (by unfold H; omega) hp u v huv
    unfold d
    omega
  · intro e he
    simp [d,dist_edge E w H hH hc e he]

theorem metric_walk {E : List (Edge V)} {d : V→V→Int} (hd : PMetric d)
    {w : Edge V→Nat} (heq : ∀ e∈E,d e.left e.right=(w e:Int))
    {u v : V} {n : Nat} (p : Walk E w u v n) : d u v≤(n:Int) := by
  induction p with
  | nil => simp [hd.refl]
  | step e p he href ih =>
    subst href
    have ht := hd.triangle u e.left e.right
    have hh := heq e he
    omega
  | back e p he href ih =>
    subst href
    have ht := hd.triangle u e.right e.left
    have hh := heq e he
    have hs := hd.symm e.right e.left
    omega

def WeightRepair (io : Bool) (E : List (Edge V)) (budget : Nat) (w : Edge V→Nat) : Prop :=
  (∀ e∈E,0<w e) ∧ Consistent E w ∧
  (io=true → ∀ e∈E,e.weight≤(w e:Int)) ∧
  (E.map fun e => if (w e:Int)=e.weight then 0 else 1).sum≤budget

theorem cost_eq_weights (E : List (Edge V)) (w : Edge V→Nat) (d : V→V→Int)
    (h : ∀ e∈E,d e.left e.right=(w e:Int)) :
    totalCost E d=(E.map fun e => if (w e:Int)=e.weight then 0 else 1).sum := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    simp only [totalCost,List.map_cons,List.sum_cons,changeCost] at *
    rw [h e (by simp),ih (fun x hx=>h x (by simp [hx]))]

theorem graph_walk_metric_equiv (E : List (Edge V)) (io : Bool) (budget : Nat)
    (hne : ∀ e∈E,e.left≠e.right) :
    (∃ w : Edge V→Nat, WeightRepair io E budget w) ↔
    ∃ d : V→V→Int, PMetric d ∧ (∀ u v,u≠v→0<d u v) ∧ totalCost E d≤budget ∧ ModeOK io E d := by
  constructor
  · rintro ⟨w,hp,hc,hm,hcost⟩
    obtain ⟨d,hd,hpos,heq⟩ := metric_of_weights E w hp hc
    refine ⟨d,hd,hpos,?_,?_⟩
    · rw [cost_eq_weights E w d heq]; exact hcost
    · intro hi e he
      rw [heq e he]; exact hm hi e he
  · rintro ⟨d,hd,hpos,hcost,hm⟩
    let w : Edge V→Nat := fun e => (d e.left e.right).toNat
    have heq : ∀ e∈E,d e.left e.right=(w e:Int) := by
      intro e he
      exact (Int.toNat_of_nonneg (hd.nonneg _ _)).symm
    refine ⟨w,?_,?_,?_,?_⟩
    · intro e he
      have h := hpos _ _ (hne e he)
      have he' := heq e he
      omega
    · intro e he n p
      have hh := metric_walk hd heq p
      have he' := heq e he
      omega
    · intro hi e he
      rw [←heq e he]
      exact hm hi e he
    · rw [←cost_eq_weights E w d heq]
      exact hcost

theorem graph_run_iff_repair [DecidableEq V] {A : Fin 3→V}
    (p : GraphSchedule V A) (io : Bool) (budget : Nat)
    (hne : ∀ e∈p.edges,e.left≠e.right) :
    (∃ c t, c≤budget ∧ Reach (p.toSchedule io) c t) ↔
    ∃ w : Edge V→Nat, WeightRepair io p.edges budget w :=
  (run_budget_iff_metric p io budget hne).trans (graph_walk_metric_equiv p.edges io budget hne).symm

#print axioms exists_least
#print axioms dist_tri
#print axioms dist_positive
#print axioms dist_edge
#print axioms metric_of_weights
#print axioms graph_walk_metric_equiv
#print axioms graph_run_iff_repair
end Q2GraphWalk
