import SphereDecay

/-! Q6. Transfer from the four random-graph inputs stated in §2 to the
sharp slimness asymptotic, uniformly over the geodesic path system. -/
namespace Gilbert.GiantLimit
open Gilbert.TriangleMeans Gilbert.Fat Gilbert.SphereDecay Finset Filter Topology Real
open scoped Classical

structure Sample where
  N : ℕ
  G : SimpleGraph (Fin N)
  con : G.Connected

def Good (u γ C L ε : ℝ) (s : Sample) : Prop :=
  γ * exp (u*L) ≤ s.N ∧
  (∀ w r, ((univ.filter fun v => s.G.dist w v = r).card : ℝ) ≤ g u L r) ∧
  ∃ D B : ℕ, ∃ ρ : ℝ, ρ ≤ ε ∧ (D:ℝ) ≤ (1+ε)*L ∧ D ≤ B ∧ (B:ℝ) ≤ C*L ∧
    (∀ x y, s.G.dist x y ≤ B) ∧
    ((univ.filter fun e : Fin s.N × Fin s.N => D < s.G.dist e.1 e.2).card : ℝ)
      = ρ * (Fintype.card (Fin s.N) : ℝ)^2

def Conclusion (L η : ℝ) (s : Sample) : Prop :=
  ∀ Q : PathSystem s.G,
    (1/2-η)*L ≤ mean (MinsizeLE Q) ∧
    (1/2-η)*L ≤ mean (SlimLE Q) ∧ mean (SlimLE Q) ≤ (1/2+η)*L

lemma half_lower {L ε η z ρ a d : ℝ} (hl : 2 ≤ L) (he : 0 < ε)
    (hs : ε ≤ 1/4) (small : 3*ε ≤ η) (hd : (1/2-ε)*L ≤ d+1)
    (hr : ρ ≤ ε) (ha : a ≤ ε) (bound : (d+1)*(1-(3*ρ+a)) ≤ z) :
    (1/2-η)*L ≤ z := by
  have h : 0 ≤ L := by linarith
  calc
    _ ≤ (1/2-ε)*L*(1-4*ε) := by
      nlinarith [mul_le_mul_of_nonneg_right small h,mul_nonneg (sq_nonneg ε) h]
    _ ≤ (d+1)*(1-(3*ρ+a)) :=
      mul_le_mul hd (by linarith) (by linarith) (by nlinarith)
    _ ≤ _ := bound

theorem transfer {u γ C L ε η : ℝ} {s : Sample} (hu : 0 < u) (hg : 0 < γ) (hc : 0 < C)
    (hl : 2 ≤ L) (he : 0 < ε) (hs : ε ≤ 1/4) (small : (3+2*C)*ε ≤ η)
    (dec : err u ε γ L ≤ ε) (good : Good u γ C L ε s) : Conclusion L η s := by
  obtain ⟨size,sphere,D,B,ρ,hr,hd,db,hb,diam,far⟩ := good
  haveI : Nonempty (Fin s.N) := s.con.nonempty
  have l : 0 < L := by linarith
  let δ := ⌊(1/2-ε)*L⌋₊
  have fl : (δ:ℝ) ≤ (1/2-ε)*L := Nat.floor_le (by nlinarith)
  have fr : (1/2-ε)*L ≤ (δ:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have size' : γ * exp (u*L) ≤ (Fintype.card (Fin s.N):ℝ) := by simpa using size
  have sc : 3*ε ≤ η := by nlinarith
  intro Q
  obtain ⟨a,b⟩ := lower Q s.con sphere (fun _ => by unfold g; positivity) δ D ρ far
  have r := upper Q D B db diam ρ far
  refine ⟨half_lower hl he hs sc fr hr ((estimate hu he hs hg hl size' hd
    (r:=δ) (by linarith)).trans dec) a,
    half_lower hl he hs sc fr hr ((estimate hu he hs hg hl size' hd
    (r:=δ+1) (by push_cast; linarith)).trans dec) b,?_⟩
  have diff : 0 ≤ (B:ℝ)-D := sub_nonneg.mpr (by exact_mod_cast db)
  have d0 : 0 ≤ (D:ℝ) := by positivity
  have k := mul_le_mul_of_nonneg_right hr diff
  have t := mul_le_mul_of_nonneg_left (show (B:ℝ)-D ≤ C*L by linarith) he.le
  have u1 := mul_le_mul_of_nonneg_right small l.le
  linarith [mul_pos he l,mul_pos (mul_pos hc he) l]

structure Law where
  support : ℕ → Finset Sample
  mass : ℕ → Sample → ℝ
  nn : ∀ n s, 0 ≤ mass n s
  norm : ∀ n, ∑ s ∈ support n, mass n s = 1

def Whp (μ : Law) (P : ℕ → Sample → Prop) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n in atTop,
    (∑ s ∈ (μ.support n).filter (fun s => ¬ P n s), μ.mass n s) < ξ

lemma whp_mono {μ : Law} {P Q : ℕ → Sample → Prop} (a : Whp μ P)
    (b : ∀ᶠ n in atTop, ∀ s, P n s → Q n s) : Whp μ Q := by
  intro ξ h
  filter_upwards [a ξ h,b] with n p q
  apply lt_of_le_of_lt _ p
  apply sum_le_sum_of_subset_of_nonneg
  · intro s m
    obtain ⟨t,k⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨t,fun r => k (q s r)⟩
  · exact fun s _ _ => μ.nn n s

noncomputable def scale (u : ℝ) (n : ℕ) := log n / u

/-- Every fixed λ > 1 is covered by taking u = log λ. The input
hypothesis is the large-component, neighbourhood, distance and diameter
event, with constants γ and C independent of ε. -/
theorem limit (μ : Law) {u γ C : ℝ} (hu : 0 < u) (hg : 0 < γ) (hc : 0 < C)
    (inputs : ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → Whp μ (fun n => Good u γ C (scale u n) ε)) :
    ∀ η : ℝ, 0 < η → Whp μ (fun n => Conclusion (scale u n) η) := by
  intro η hp
  let ε := min (1/4) (η/(3+2*C))
  have ep : 0 < ε := by unfold ε; positivity
  have sm : ε ≤ 1/4 := min_le_left _ _
  have k : (3+2*C)*ε ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have big : Tendsto (scale u) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hu
  have vanish := (decay u ε γ hu ep).comp big
  apply whp_mono (inputs ε ep sm)
  filter_upwards [big.eventually (eventually_ge_atTop 2),vanish.eventually (gt_mem_nhds ep)] with n l e
  exact fun _ h => transfer hu hg hc l ep sm k (le_of_lt e) h

end Gilbert.GiantLimit
#print axioms Gilbert.GiantLimit.limit
