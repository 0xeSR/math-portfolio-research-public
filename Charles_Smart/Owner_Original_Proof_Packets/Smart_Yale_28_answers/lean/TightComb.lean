import Mathlib

/-! Sheffield–Smart tight extensions: on the infinite comb the real data g(b_k) = k have no tight extension.
Definitions as in arXiv 1006.1741, (1.2) and Definition 1.1, for arbitrary graphs and metric targets. -/

open scoped ENNReal
open Filter Topology

namespace TightComb

/-- largest difference to a neighbour -/
noncomputable def S {V M : Type*} [PseudoEMetricSpace M] (G : SimpleGraph V) (u : V → M) (x : V) : ℝ≥0∞ :=
  ⨆ y, ⨆ _ : G.Adj x y, edist (u x) (u y)

/-- `v` is tighter than `u` (`Y` is the boundary) -/
def Tighter {V M : Type*} [PseudoEMetricSpace M] (G : SimpleGraph V) (Y : Set V) (u v : V → M) : Prop :=
  (∀ y ∈ Y, v y = u y) ∧
  (⨆ x, ⨆ _ : x ∉ Y ∧ S G u x < S G v x, S G v x) < ⨆ x, ⨆ _ : x ∉ Y ∧ S G v x < S G u x, S G u x

def Tight {V M : Type*} [PseudoEMetricSpace M] (G : SimpleGraph V) (Y : Set V) (u : V → M) : Prop :=
  ∀ v, ¬ Tighter G Y u v

/-- the comb: `inl k` is x_k, `inr k` is b_k -/
def comb : SimpleGraph (ℕ ⊕ ℕ) where
  Adj a b := match a, b with
    | .inl i, .inl j => j = i + 1 ∨ i = j + 1
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
    | .inr _, .inr _ => False
  symm := ⟨by rintro (i|i) (j|j) h <;> simp_all <;> omega⟩
  loopless := ⟨by rintro (i|i) h <;> simp_all⟩

noncomputable def e (z : ℕ → ℝ) (k : ℕ) : ℝ := |1 + z (k+1) - z k|
noncomputable def p (z : ℕ → ℝ) : ℕ → ℝ | 0 => 0 | k+1 => e z k
noncomputable def s (z : ℕ → ℝ) (k : ℕ) : ℝ := max |z k| (max (e z k) (p z k))

noncomputable def ext (z : ℕ → ℝ) : ℕ ⊕ ℕ → ℝ | .inl k => k + z k | .inr k => k

lemma S_ext (z : ℕ → ℝ) (k : ℕ) : S comb (ext z) (.inl k) = ENNReal.ofReal (s z k) := by
  apply le_antisymm
  · refine iSup_le fun y => iSup_le fun h => ?_
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rcases y with j | j
    · rcases h with h | h
      · subst h
        refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
        rw [e, abs_sub_comm]; congr 1; simp only [ext]; push_cast; ring
      · subst h
        refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_right _ _))
        rw [p, e]; congr 1; simp only [ext]; push_cast; ring
    · have h' : k = j := h
      subst h'
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      congr 1; simp only [ext]; ring
  · have h1 : ENNReal.ofReal |z k| ≤ S comb (ext z) (.inl k) := by
      refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (Sum.inr k) (show comb.Adj (.inl k) (.inr k) from rfl) le_rfl)
      rw [edist_dist, Real.dist_eq]; congr 2; simp only [ext]; ring
    have h2 : ENNReal.ofReal (e z k) ≤ S comb (ext z) (.inl k) := by
      refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (Sum.inl (k+1)) (show comb.Adj (.inl k) (.inl (k+1)) from Or.inl rfl) le_rfl)
      rw [edist_dist, Real.dist_eq, e, abs_sub_comm]; congr 2; simp only [ext]; push_cast; ring
    have h3 : ENNReal.ofReal (p z k) ≤ S comb (ext z) (.inl k) := by
      cases k with
      | zero => simp [p]
      | succ k =>
        refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (Sum.inl k) (show comb.Adj (.inl (k+1)) (.inl k) from Or.inr rfl) le_rfl)
        rw [edist_dist, Real.dist_eq, p, e]; congr 2; simp only [ext]; push_cast; ring
    unfold s
    rcases max_choice |z k| (max (e z k) (p z k)) with h | h <;> rw [h]
    · exact h1
    · rcases max_choice (e z k) (p z k) with h | h <;> rw [h]
      · exact h2
      · exact h3

/-- criterion: all increased values are at most `c`, and some value larger than `c` decreases -/
lemma crit {z w : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ k, s z k < s w k → s w k ≤ c) {k : ℕ}
    (h2 : s w k < s z k) (h3 : c < s z k) : ¬ Tight comb (Set.range Sum.inr) (ext z) := by
  intro h
  refine h (ext w) ⟨?_, ?_⟩
  · rintro _ ⟨j, rfl⟩; rfl
  · refine lt_of_le_of_lt (b := ENNReal.ofReal c) ?_ ?_
    · refine iSup_le fun x => iSup_le fun hx => ?_
      rcases x with j | j
      · rw [S_ext, S_ext] at hx
        rw [S_ext]
        exact ENNReal.ofReal_le_ofReal (h1 j ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (le_trans (abs_nonneg _) (le_max_left _ _))).1 hx.2))
      · exact absurd ⟨j, rfl⟩ hx.1
    · refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (Sum.inl k) ⟨(by rintro ⟨j, hj⟩; cases hj), ?_⟩ le_rfl)
      · rw [S_ext]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).2 h3
      · rw [S_ext, S_ext]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).2 h2

lemma s_lt {z w : ℕ → ℝ} {k : ℕ} (h0 : |w k| < s z k) (h1 : e w k < s z k)
    (h2 : ∀ j, k = j + 1 → e w j < s z k) : s w k < s z k := by
  refine max_lt h0 (max_lt h1 ?_)
  cases k with
  | zero => exact lt_of_le_of_lt (abs_nonneg _) h0
  | succ k => exact h2 k rfl

lemma s_le {w : ℕ → ℝ} {k : ℕ} {c : ℝ} (h0 : |w k| ≤ c) (h1 : e w k ≤ c)
    (h2 : ∀ j, k = j + 1 → e w j ≤ c) : s w k ≤ c := by
  refine max_le h0 (max_le h1 ?_)
  cases k with
  | zero => exact le_trans (abs_nonneg _) h0
  | succ k => exact h2 k rfl

lemma z_le (z : ℕ → ℝ) (k : ℕ) : |z k| ≤ s z k := le_max_left _ _
lemma e_le (z : ℕ → ℝ) (k : ℕ) : e z k ≤ s z k := le_max_of_le_right (le_max_left _ _)
lemma e_le' (z : ℕ → ℝ) (k : ℕ) : e z k ≤ s z (k+1) := le_max_of_le_right (le_max_right _ _)

theorem main (z : ℕ → ℝ) : ¬ Tight comb (Set.range Sum.inr) (ext z) := by
  have pw : ∀ n : ℕ, 0 < (1/2:ℝ)^n ∧ (1/2:ℝ)^n ≤ 1 := fun n => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have ps : ∀ n : ℕ, (1/2:ℝ)^(n+1) = (1/2:ℝ)^n / 2 := fun n => by rw [pow_succ]; ring
  -- Case 1
  by_cases c1 : ∃ k, 1 < s z k
  · obtain ⟨k, hk⟩ := c1
    have hw : ∀ j, s (fun n : ℕ => 1/((n:ℝ)+2)) j ≤ 1 := by
      have he : ∀ j, e (fun n : ℕ => 1/((n:ℝ)+2)) j ≤ 1 := fun j => by
        have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
        have a1 : 1/((j:ℝ)+1+2) ≤ 1/((j:ℝ)+2) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have a2 : 1/((j:ℝ)+2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have a3 : 0 < 1/((j:ℝ)+1+2) := by positivity
        simp only [e]; push_cast; rw [abs_le]; constructor <;> linarith
      intro j
      refine s_le ?_ (he j) (fun i _ => he i)
      have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
      rw [abs_of_pos (by positivity), div_le_one (by linarith)]; linarith
    exact crit zero_le_one (fun j _ => hw j) (lt_of_le_of_lt (hw k) hk) hk
  push Not at c1
  have ha : ∀ k, |z k| ≤ 1 := fun k => le_trans (z_le z k) (c1 k)
  have hb : ∀ k, |1 + z (k+1) - z k| ≤ 1 := fun k => le_trans (e_le z k) (c1 k)
  have dec : ∀ k, z (k+1) ≤ z k := fun k => by have := (abs_le.1 (hb k)).2; linarith
  have anti : Antitone z := antitone_nat_of_succ_le dec
  -- Case 2
  by_cases c2 : ∀ k, z k = 1
  · have hs : ∀ k, 1 ≤ s z k := fun k => by have := z_le z k; rw [c2 k] at this; simpa using this
    have hlt : ∀ j, s (fun n => 1/2 + (1/2:ℝ)^n/4) j < s z j := by
      have he : ∀ j, e (fun n => 1/2 + (1/2:ℝ)^n/4) j < 1 := fun j => by
        have := pw j; simp only [e, ps]; rw [abs_lt]; constructor <;> linarith
      intro j
      refine s_lt (lt_of_lt_of_le ?_ (hs j)) (lt_of_lt_of_le (he j) (hs j)) (fun i _ => lt_of_lt_of_le (he i) (hs j))
      have := pw j; rw [abs_lt]; constructor <;> linarith
    exact crit le_rfl (fun j h => absurd h (hlt j).le.not_gt) (hlt 0) (lt_of_lt_of_le one_pos (hs 0))
  by_cases c3 : ∀ k, z k = -1
  · have hs : ∀ k, 1 ≤ s z k := fun k => by have := z_le z k; rw [c3 k] at this; simpa using this
    have hlt : ∀ j, s (fun n => -1 + (1/2:ℝ)^n/2) j < s z j := by
      have he : ∀ j, e (fun n => -1 + (1/2:ℝ)^n/2) j < 1 := fun j => by
        have := pw j; simp only [e, ps]; rw [abs_lt]; constructor <;> linarith
      intro j
      refine s_lt (lt_of_lt_of_le ?_ (hs j)) (lt_of_lt_of_le (he j) (hs j)) (fun i _ => lt_of_lt_of_le (he i) (hs j))
      have := pw j; rw [abs_lt]; constructor <;> linarith
    exact crit le_rfl (fun j h => absurd h (hlt j).le.not_gt) (hlt 0) (lt_of_lt_of_le one_pos (hs 0))
  push Not at c2 c3
  have bdd : BddBelow (Set.range z) := ⟨-1, by rintro _ ⟨k, rfl⟩; exact (abs_le.1 (ha k)).1⟩
  have lim : Tendsto z atTop (𝓝 (⨅ k, z k)) := tendsto_atTop_ciInf anti bdd
  set l := ⨅ k, z k with hl
  have lle : ∀ k, l ≤ z k := fun k => ciInf_le bdd k
  have l1 : -1 ≤ l := le_ciInf fun k => (abs_le.1 (ha k)).1
  rcases l1.lt_or_eq with l1 | l1
  · -- Case 3
    have l2 : l < 1 := by
      obtain ⟨k, hk⟩ := c2
      exact lt_of_le_of_lt (lle k) (lt_of_le_of_ne (abs_le.1 (ha k)).2 hk)
    obtain ⟨d, hd0, hd1, hd2, hd3⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧ 3*d ≤ 1 - l ∧ 3*d ≤ 1 + l := by
      refine ⟨min (1/8) (min ((1-l)/3) ((1+l)/3)), ?_, min_le_left _ _, ?_, ?_⟩
      · refine lt_min (by norm_num) (lt_min ?_ ?_) <;> linarith
      · have := (min_le_right (1/8:ℝ) (min ((1-l)/3) ((1+l)/3))).trans (min_le_left _ _); linarith
      · have := (min_le_right (1/8:ℝ) (min ((1-l)/3) ((1+l)/3))).trans (min_le_right _ _); linarith
    obtain ⟨K, hK⟩ := (lim.eventually (gt_mem_nhds (show l < l + d by linarith))).exists
    have hK' : ∀ k, K ≤ k → z k < l + d := fun k hk => lt_of_le_of_lt (anti hk) hK
    set w : ℕ → ℝ := fun k => z k - d * (1 - (1/2)^(k-K)) with hw
    have e1 : ∀ k, k < K → e w k = e z k := fun k hk => by
      have h1 : k - K = 0 := by omega
      have h2 : k + 1 - K = 0 := by omega
      simp only [e, hw, h1, h2, pow_zero]; congr 1; ring
    have e2 : ∀ k, K ≤ k → e w k < e z k ∧ 1 - d < e z k := fun k hk => by
      have h2 : k + 1 - K = (k - K) + 1 := by omega
      have := pw (k-K); have q := mul_pos hd0 this.1
      have r1 := hK' k hk; have r2 := lle (k+1); have r3 := dec k
      have q2 : d * (1/2:ℝ)^(k-K) ≤ d := by nlinarith
      simp only [e, hw, h2, ps]
      rw [abs_of_pos (a := 1 + z (k+1) - z k) (by linarith), abs_of_pos (by linarith)]
      constructor <;> linarith
    have hlt : ∀ k, K < k → s w k < s z k := fun k hk => by
      refine s_lt ?_ (lt_of_lt_of_le (e2 k hk.le).1 (e_le z k)) (fun j hj => ?_)
      · refine lt_of_lt_of_le ?_ (e_le z k)
        refine lt_of_le_of_lt ?_ (e2 k hk.le).2
        have := pw (k-K); have r1 := hK' k hk.le; have r2 := lle k
        have q := mul_pos hd0 this.1
        have q2 : d * (1/2:ℝ)^(k-K) ≤ d := by nlinarith
        simp only [hw]; rw [abs_le]; constructor <;> linarith
      · subst hj; exact lt_of_lt_of_le (e2 j (by omega)).1 (e_le' z j)
    have hle : ∀ k, s w k ≤ s z k := fun k => by
      rcases lt_or_ge K k with hk | hk
      · exact (hlt k hk).le
      · refine s_le ?_ ?_ (fun j hj => ?_)
        · have h1 : k - K = 0 := by omega
          simpa [hw, h1] using z_le z k
        · rcases hk.lt_or_eq with h | h
          · rw [e1 k h]; exact e_le z k
          · exact (e2 k h.ge).1.le.trans (e_le z k)
        · subst hj; rw [e1 j (by omega)]; exact e_le' z j
    refine crit le_rfl (fun j h => absurd h (hle j).not_gt) (hlt (K+1) (by omega)) ?_
    have := e2 (K+1) (by omega); have := e_le z (K+1); linarith
  · -- Case 4
    obtain ⟨K, hK1, hK2⟩ : ∃ K, z (K+1) < z K ∧ z (K+1) < 0 := by
      by_contra hcon
      push Not at hcon
      have hc : ∀ k, z (k+1) < 0 → z (k+1) = z k := fun k hk =>
        le_antisymm (dec k) (by by_contra h; exact absurd (hcon k (not_le.1 h)) (not_le.2 hk))
      obtain ⟨m, hm⟩ := (lim.eventually (gt_mem_nhds (show l < 0 by linarith))).exists
      have hconst : ∀ n, z (m+n) = z m := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [← ih]; exact hc (m+n) (lt_of_le_of_lt (anti (by omega)) hm)
      have hm1 : z m = -1 := by
        have : Tendsto (fun n => z (m+n)) atTop (𝓝 l) := by
          simpa [add_comm] using (tendsto_add_atTop_iff_nat m).2 lim
        simp only [hconst] at this
        rw [l1]; exact tendsto_nhds_unique tendsto_const_nhds this
      have hdown : ∀ n, ∀ k, k + n = m → z k = -1 := by
        intro n
        induction n with
        | zero => intro k hk; rw [← hm1]; congr 1
        | succ n ih =>
          intro k hk
          have := ih (k+1) (by omega)
          rw [← hc k (by rw [this]; norm_num), this]
      obtain ⟨k, hk⟩ := c3
      rcases le_total k m with h | h
      · exact hk (hdown (m-k) k (by omega))
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
        exact hk (by rw [hconst, hm1])
    obtain ⟨h, h0, h1, h2⟩ : ∃ h : ℝ, 0 < h ∧ h < z K - z (K+1) ∧ h < - z (K+1) := by
      refine ⟨min (z K - z (K+1)) (- z (K+1)) / 2, ?_, ?_, ?_⟩
      · have := lt_min (show 0 < z K - z (K+1) by linarith) (show 0 < - z (K+1) by linarith); linarith
      · have a := min_le_left (z K - z (K+1)) (- z (K+1)); linarith
      · have a := min_le_right (z K - z (K+1)) (- z (K+1)); linarith
    set w : ℕ → ℝ := fun k => if k ≤ K then z k else z k + h * (1/2)^(k-K-1) with hw
    have wl : ∀ k, k ≤ K → w k = z k := fun k hk => by simp [hw, hk]
    have wg : ∀ k, K < k → w k = z k + h * (1/2)^(k-K-1) := fun k hk => by simp [hw, not_le.2 hk]
    have lo : ∀ k, -1 ≤ z k := fun k => (abs_le.1 (ha k)).1
    have wneg : ∀ k, K < k → |w k| < |z k| ∧ w k < 0 := fun k hk => by
      have := pw (k-K-1); have q := mul_pos h0 this.1
      have q2 : h * (1/2:ℝ)^(k-K-1) ≤ h := by nlinarith
      have r := anti (show K+1 ≤ k from hk)
      rw [wg k hk, abs_of_neg (by linarith), abs_of_neg (by linarith)]
      constructor <;> linarith
    have e1 : ∀ k, k < K → e w k = e z k := fun k hk => by simp only [e]; rw [wl k hk.le, wl (k+1) hk]
    have e2 : ∀ k, K < k → e w k < e z k := fun k hk => by
      have h3 : k + 1 - K - 1 = (k - K - 1) + 1 := by omega
      have := pw (k-K-1); have q := mul_pos h0 this.1
      have q2 : h * (1/2:ℝ)^(k-K-1) ≤ h := by nlinarith
      have r := anti (show K+1 ≤ k from hk); have r1 := lo (k+1); have r2 := dec k
      simp only [e]; rw [wg k hk, wg (k+1) (by omega), h3, ps]
      rw [abs_of_pos (a := 1 + z (k+1) - z k) (by linarith), abs_of_pos (by linarith)]
      linarith
    have e3 : e w K < 1 := by
      simp only [e]; rw [wl K le_rfl, wg (K+1) (by omega)]
      have h3 : K + 1 - K - 1 = 0 := by omega
      have r1 := lo (K+1); have r2 := (abs_le.1 (ha K)).2
      rw [h3, pow_zero, abs_lt]; constructor <;> linarith
    have hlt : ∀ k, K + 1 < k → s w k < s z k := fun k hk => by
      refine s_lt (lt_of_lt_of_le (wneg k (by omega)).1 (z_le z k)) (lt_of_lt_of_le (e2 k (by omega)) (e_le z k)) (fun j hj => ?_)
      subst hj; exact lt_of_lt_of_le (e2 j (by omega)) (e_le' z j)
    have hinc : ∀ k, s z k < s w k → s w k ≤ e w K := fun k hk => by
      by_contra hcon
      push Not at hcon
      have : s w k ≤ s z k := by
        have hz : |w k| ≤ |z k| := by
          rcases le_or_gt k K with h | h
          · rw [wl k h]
          · exact (wneg k h).1.le
        have hE : ∀ i, e w i ≤ e z i ∨ i = K := fun i => by
          rcases lt_trichotomy i K with h | h | h
          · exact Or.inl (e1 i h).le
          · exact Or.inr h
          · exact Or.inl (e2 i h).le
        by_contra hc2
        push Not at hc2
        have h5 : s w k ≤ max (s z k) (e w K) := by
          refine s_le (hz.trans ((z_le z k).trans (le_max_left _ _))) ?_ (fun j hj => ?_)
          · rcases hE k with h | h
            · exact h.trans ((e_le z k).trans (le_max_left _ _))
            · rw [h]; exact le_max_right _ _
          · subst hj
            rcases hE j with h | h
            · exact h.trans ((e_le' z j).trans (le_max_left _ _))
            · rw [h]; exact le_max_right _ _
        rcases le_max_iff.1 h5 with h | h <;> linarith
      linarith
    -- a late vertex with a large value
    have ev : ∀ᶠ k in atTop, z k < - e w K := lim.eventually (gt_mem_nhds (by rw [← l1]; linarith))
    obtain ⟨k, hk1, hk2⟩ := (ev.and (eventually_gt_atTop (K+1))).exists
    refine crit (c := e w K) (abs_nonneg _) hinc (hlt k hk2) ?_
    have := z_le z k; have := neg_le_abs (z k); linarith

/-- The data `g (b_k) = k` on the comb have no tight extension. -/
theorem no_tight_extension :
    ¬ ∃ u : ℕ ⊕ ℕ → ℝ, (∀ k : ℕ, u (.inr k) = k) ∧ Tight comb (Set.range Sum.inr) u := by
  rintro ⟨u, hu, ht⟩
  have : u = ext (fun k => u (.inl k) - k) := by
    funext x; rcases x with k | k
    · simp [ext]
    · simp [ext, hu]
  rw [this] at ht
  exact main _ ht

end TightComb
#print axioms TightComb.no_tight_extension
