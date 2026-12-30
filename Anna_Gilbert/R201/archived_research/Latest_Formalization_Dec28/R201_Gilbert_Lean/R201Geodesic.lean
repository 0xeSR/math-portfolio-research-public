import R201Metric
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R201Geodesic
variable {V : Type}

structure Metric (V : Type) where
  d : V → V → Nat
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y+d y z

structure Geodesic (m : Metric V) (x y : V) where
  seq : Nat → V
  start : seq 0 = x
  finish : seq (m.d x y) = y
  step : ∀ k, k<m.d x y → m.d (seq k) (seq (k+1))≤1

def OnSide (m : Metric V) {x y : V} (P : Geodesic m x y) (c : V) : Prop :=
  ∃ k, k≤m.d x y ∧ P.seq k=c

def NearSide (m : Metric V) (δ : Nat) {x y : V} (P : Geodesic m x y) (c : V) : Prop :=
  ∃ k, k≤m.d x y ∧ m.d c (P.seq k)≤δ

theorem chain_bound (m : Metric V) (P : Nat → V) (l : Nat)
    (step : ∀ k, k<l → m.d (P k) (P (k+1))≤1) :
    ∀ a b, a≤b → b≤l → m.d (P a) (P b)≤b-a := by
  intro a b
  induction b with
  | zero =>
    intro hab _
    have ha : a=0 := by omega
    subst a
    simp [m.refl]
  | succ b ih =>
    intro hab hbl
    by_cases he : a=b+1
    · subst a; simp [m.refl]
    · have hab' : a≤b := by omega
      have hb := ih hab' (by omega)
      have hs := step b (by omega)
      have ht := m.triangle (P a) (P b) (P (b+1))
      omega

theorem geodesic_exact_sides (m : Metric V) (x y : V) (P : Geodesic m x y)
    (k : Nat) (hk : k≤m.d x y) :
    m.d x (P.seq k)=k ∧ m.d (P.seq k) y=m.d x y-k := by
  have hp := chain_bound m P.seq (m.d x y) P.step 0 k (by omega) hk
  have hs := chain_bound m P.seq (m.d x y) P.step k (m.d x y) hk (Nat.le_refl _)
  rw [P.start] at hp
  rw [P.finish] at hs
  have ht := m.triangle x (P.seq k) y
  omega

theorem side_distance_split (m : Metric V) (x y : V) (P : Geodesic m x y) (c : V)
    (hc : OnSide m P c) : m.d x c+m.d c y=m.d x y := by
  obtain ⟨k,hk,he⟩ := hc
  have h := geodesic_exact_sides m x y P k hk
  subst c
  omega

theorem side_start (m : Metric V) (x y : V) (P : Geodesic m x y) : OnSide m P x :=
  ⟨0,by omega,P.start⟩

theorem side_end (m : Metric V) (x y : V) (P : Geodesic m x y) : OnSide m P y :=
  ⟨m.d x y,Nat.le_refl _,P.finish⟩

theorem side_near_self (m : Metric V) (δ : Nat) (x y c : V) (P : Geodesic m x y)
    (h : OnSide m P c) : NearSide m δ P c := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,by rw [he,m.refl]; omega⟩

theorem near_mono (m : Metric V) {x y : V} (P : Geodesic m x y) (c : V)
    (δ ε : Nat) (hδε : δ≤ε) (h : NearSide m δ P c) : NearSide m ε P c := by
  obtain ⟨k,hk,hd⟩ := h
  exact ⟨k,hk,Nat.le_trans hd hδε⟩

theorem type_transition (l : Nat) (A B : Nat → Prop)
    (ha : A 0) (hb : B l) (cover : ∀ k, k≤l → A k ∨ B k) :
    ∃ k, k≤l ∧ A k ∧ (B k ∨ (k<l ∧ B (k+1))) := by
  induction l with
  | zero => exact ⟨0,by omega,ha,Or.inl hb⟩
  | succ l ih =>
    by_cases hl : B l
    · obtain ⟨k,hk,hA,hB⟩ := ih hl (fun k hk => cover k (by omega))
      refine ⟨k,by omega,hA,?_⟩
      rcases hB with h | ⟨hlt,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega,h⟩
    · have hc := cover l (by omega)
      have hA : A l := hc.resolve_right hl
      exact ⟨l,by omega,hA,Or.inr ⟨by omega,hb⟩⟩

theorem slimness_witness (m : Metric V) (x y z : V)
    (P : Geodesic m x y) (Q : Geodesic m x z) (R : Geodesic m y z) (δ : Nat)
    (thin : ∀ k, k≤m.d x y → NearSide m δ Q (P.seq k) ∨ NearSide m δ R (P.seq k)) :
    ∃ c, OnSide m P c ∧ NearSide m (δ+1) Q c ∧ NearSide m (δ+1) R c := by
  have hA : NearSide m δ Q (P.seq 0) := by
    rw [P.start]
    exact side_near_self m δ x z x Q (side_start m x z Q)
  have hB : NearSide m δ R (P.seq (m.d x y)) := by
    rw [P.finish]
    exact side_near_self m δ y z y R (side_start m y z R)
  obtain ⟨k,hk,hnearA,hcase⟩ := type_transition (m.d x y)
    (fun k=>NearSide m δ Q (P.seq k)) (fun k=>NearSide m δ R (P.seq k)) hA hB thin
  refine ⟨P.seq k,⟨k,hk,rfl⟩,near_mono m Q _ δ (δ+1) (by omega) hnearA,?_⟩
  rcases hcase with h | ⟨hlt,h⟩
  · exact near_mono m R _ δ (δ+1) (by omega) h
  · obtain ⟨j,hj,hd⟩ := h
    have ht := m.triangle (P.seq k) (P.seq (k+1)) (R.seq j)
    have hs := P.step k hlt
    exact ⟨j,hj,by omega⟩

theorem minsize_witness (m : Metric V) (x y z : V)
    (P : Geodesic m x y) (Q : Geodesic m x z) (R : Geodesic m y z) (δ : Nat)
    (h : ∃ a b c, OnSide m P a ∧ OnSide m Q b ∧ OnSide m R c ∧
      m.d a b≤δ ∧ m.d a c≤δ) :
    ∃ a, OnSide m P a ∧ NearSide m δ Q a ∧ NearSide m δ R a := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac⟩ := h
  obtain ⟨j,hj,hej⟩ := hb
  obtain ⟨k,hk,hek⟩ := hc
  exact ⟨a,ha,⟨j,hj,by simpa [hej] using hab⟩,⟨k,hk,by simpa [hek] using hac⟩⟩

theorem half_longest_side (m : Metric V) (x y z : V)
    (P : Geodesic m x y) (Q : Geodesic m x z) (R : Geodesic m y z) (c : V)
    (hc : OnSide m P c) :
    ∃ w, (OnSide m Q w ∨ OnSide m R w) ∧ 2*m.d c w≤m.d x y := by
  obtain ⟨k,hk,he⟩ := hc
  have h := geodesic_exact_sides m x y P k hk
  subst c
  by_cases hl : k≤m.d x y-k
  · refine ⟨x,Or.inl (side_start m x z Q),?_⟩
    rw [m.symm (P.seq k) x,h.1]
    omega
  · refine ⟨y,Or.inr (side_start m y z R),?_⟩
    rw [h.2]
    omega

noncomputable def graphMetric (E : V → V → Prop) (conn : R201Metric.Connected E)
    (symm : ∀ u v, E u v → E v u) : Metric V where
  d := R201Metric.distance E conn
  refl := R201Metric.distance_refl E conn
  symm := R201Metric.distance_symm E conn symm
  triangle := R201Metric.distance_triangle E conn

theorem graph_geodesic_exists (E : V → V → Prop) (conn : R201Metric.Connected E)
    (symm : ∀ u v, E u v → E v u) (x y : V) : Nonempty (Geodesic (graphMetric E conn symm) x y) := by
  obtain ⟨P,h0,he,hs⟩ := R201Metric.shortest_walk E conn x y
  exact ⟨⟨P,h0,he,hs⟩⟩

#print axioms chain_bound
#print axioms geodesic_exact_sides
#print axioms side_distance_split
#print axioms side_start
#print axioms side_end
#print axioms side_near_self
#print axioms near_mono
#print axioms type_transition
#print axioms slimness_witness
#print axioms minsize_witness
#print axioms half_longest_side
#print axioms graph_geodesic_exists
end R201Geodesic

