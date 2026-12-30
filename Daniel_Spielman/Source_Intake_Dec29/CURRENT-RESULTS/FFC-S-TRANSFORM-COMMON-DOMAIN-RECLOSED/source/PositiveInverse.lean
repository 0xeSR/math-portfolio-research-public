import PositiveSource
namespace RankTwo
open Finset Set
noncomputable section

private theorem zero_of_mean {k : ℕ} {a : A} (ha : Pos k a) (hz : a 1=0) :
    a=coeff (0,0) := by
  cases ha with
  | roots r hr =>
    have hsum : ∑ i,r i=0 := by
      change (∑ i,r i)/(k+2:ℕ)=0 at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    have hzero : ∀ i,r i=0 := fun i => le_antisymm (by
      have := single_le_sum (s:=univ) (f:=r) (fun j _ => hr j) (mem_univ i)
      linarith) (hr i)
    funext j
    rcases j with _|(_|(_|j))
    · rfl
    · simpa [coeff,rooted,hzero]
    · simp [rooted,coeff,hzero]
    · change (∑ s ∈ (univ : Finset (Fin (k+2))).powersetCard (j+3), ∏ i ∈ s,r i)/_=0
      apply (div_eq_zero_iff).mpr
      left
      apply sum_eq_zero; intro s hs
      have hcard := (mem_powersetCard.mp hs).2
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i,hi⟩ := hne
      exact prod_eq_zero hi (hzero i)
  | two p hm hb he =>
    have hd : 0 < C ((k:ℝ)+2) := by
      unfold C; apply div_pos; exact mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k]); norm_num
    change p.1=0 at hz
    rw [hz] at he
    simp only [mul_zero,zero_pow (by decide : (2:ℕ)≠0)] at he
    have hpb : p.2 = 0 := by
      apply le_antisymm _ hb
      by_contra! hpos
      nlinarith only [he,mul_pos hd hpos]
    have hpair : p=(0,0) := Prod.ext hz hpb
    rw [hpair]

private def rootMeanLevel {d : ℕ} (r : Fin d → ℝ) (x : ℝ) := (∑ i, r i/(x-r i))/(d:ℝ)

private theorem roots_inverse {d : ℕ} (hd : 0<d) (r : Fin d → ℝ) (hr : ∀ i,0≤r i)
    (hpos : 0 < ∑ i,r i) {w : ℝ} (hw : 0<w) :
    ∃ z, 0<z ∧ (∀ i,r i<z) ∧ rootMeanLevel r z=w ∧
      ∀ y, z≤y → rootMeanLevel r y=w → y≤z := by
  classical
  let dR : ℝ := d
  have hdR : 0<dR := by dsimp [dR]; exact_mod_cast hd
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image (s:=(Finset.univ:Finset (Fin d))) r
      ⟨⟨0,hd⟩,mem_univ _⟩
  let m := r j
  have hmax : ∀ i,r i ≤ m := fun i => hm i (mem_univ i)
  have hm0 : 0<m := by
    by_contra! hn
    have hsum := sum_nonpos (s:=univ) (f:=r) (fun i _ => (hmax i).trans hn)
    linarith
  let lo := m + m/(dR*w)
  let hi := m + m/w
  have hd1 : 1≤dR := by dsimp [dR]; exact_mod_cast (show 1≤d by omega)
  have hdw := mul_pos hdR hw
  have hlo : m<lo := lt_add_of_pos_right m (div_pos hm0 hdw)
  have hhi : m<hi := lt_add_of_pos_right m (div_pos hm0 hw)
  have hlh : lo≤hi := by
    dsimp [lo,hi]
    apply add_le_add_right
    exact div_le_div_of_nonneg_left hm0.le hw (by nlinarith only [mul_le_mul_of_nonneg_right hd1 hw.le])
  have hLo : w ≤ rootMeanLevel r lo := by
    apply (le_div_iff₀ hdR).mpr
    calc
      w*dR = r j/(lo-r j) := by change w*dR=m/(m+m/(dR*w)-m); field_simp [hm0.ne',hdR.ne',hw.ne']; ring
      _ ≤ _ := single_le_sum (s:=univ) (f:=fun i => r i/(lo-r i)) (fun i _ =>
        div_nonneg (hr i) (sub_pos.mpr ((hmax i).trans_lt hlo)).le) (mem_univ j)
  have hHi : rootMeanLevel r hi ≤ w := by
    apply (div_le_iff₀ hdR).mpr
    calc
      _ ≤ ∑ i:Fin d,w := by
        apply sum_le_sum; intro i _
        apply (div_le_iff₀ (sub_pos.mpr ((hmax i).trans_lt hhi))).mpr
        have he : w*(hi-m)=m := by dsimp [hi]; field_simp <;> ring
        nlinarith only [hmax i,he,mul_le_mul_of_nonneg_left (hmax i) hw.le]
      _ = w*dR := by simp [dR,mul_comm]
  have hcont : ContinuousOn (rootMeanLevel r) (Icc lo hi) := by
    unfold rootMeanLevel
    apply ContinuousOn.div_const
    apply continuousOn_finset_sum; intro i _
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro x hx
    exact (sub_pos.mpr (((hmax i).trans_lt hlo).trans_le hx.1)).ne'
  obtain ⟨z,hz,hlevel⟩ := intermediate_value_Icc' hlh hcont ⟨hHi,hLo⟩
  have zm : m<z := hlo.trans_le hz.1
  refine ⟨z,hm0.trans zm,fun i => (hmax i).trans_lt zm,hlevel,?_⟩
  intro y hy hyw
  by_contra! bad
  have hlt : (∑ i,r i/(y-r i)) < ∑ i,r i/(z-r i) := by
    apply sum_lt_sum
    · intro i _
      exact div_le_div_of_nonneg_left (hr i) (sub_pos.mpr ((hmax i).trans_lt zm)) (by linarith)
    · refine ⟨j,mem_univ j,?_⟩
      exact div_lt_div_of_pos_left hm0 (sub_pos.mpr zm) (by linarith)
  have q := div_lt_div_of_pos_right hlt hdR
  change rootMeanLevel r y < rootMeanLevel r z at q
  linarith

theorem pos_has_inverse {k : ℕ} {a : A} (ha : Pos k a) {w : ℝ} (hw : 0<w) :
    ∃ z, SourceN k a w z := by
  rcases (newton ha).2.1.eq_or_lt with hz|hm
  · exact ⟨0,Or.inl ⟨zero_of_mean ha hz.symm,rfl⟩⟩
  obtain ⟨r,hr,hf,hmean⟩ := pos_repr ha
  have hpos : 0 < ∑ i,r i := by
    rw [hmean] at hm
    exact (div_pos_iff_of_pos_right (by positivity)).mp hm
  obtain ⟨z,hz,ho,hlev,htop⟩ := roots_inverse (d:=k+2) (by omega) r hr hpos hw
  refine ⟨z,Or.inr ⟨hz,?_,?_,?_⟩⟩
  · intro y hy
    rw [hf]
    exact prod_ne_zero_iff.mpr (fun i _ => (sub_pos.mpr ((ho i).trans_le hy)).ne')
  · rw [trueMoment_as_sum r hf z ho]; simpa [rootMeanLevel] using hlev
  · intro y hy hyw
    apply htop y hy
    rw [trueMoment_as_sum r hf y (fun i => (ho i).trans_le hy)] at hyw
    simpa [rootMeanLevel] using hyw

#print axioms pos_has_inverse
end
end RankTwo
