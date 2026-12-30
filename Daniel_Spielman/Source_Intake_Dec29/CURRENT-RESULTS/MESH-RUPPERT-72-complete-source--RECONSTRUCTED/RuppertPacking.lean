import ChewPacking
open Metric Set MeasureTheory
open scoped BigOperators
namespace Ruppert72
abbrev E := Chew89.E

theorem two_disk_hole {N : ℕ} (R δ q : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hq : 0 ≤ q)
    (a b o : E) (c : Fin N → E)
    (hout : ∀ i, dist (c i) a ≤ R ∨ dist (c i) b ≤ R)
    (hin : ∀ i, δ+q ≤ dist (c i) o)
    (hsep : ∀ i j, i ≠ j → 2*δ ≤ dist (c i) (c j))
    (hhole : ball o q ⊆ ball a (R+δ) ∪ ball b (R+δ)) :
    (N:ℝ)*δ^2+q^2 ≤ 2*(R+δ)^2 := by
  classical
  let U : Set E := ⋃ i ∈ (Finset.univ : Finset (Fin N)), ball (c i) δ
  let B := ball o q
  let A := ball a (R+δ) ∪ ball b (R+δ)
  have hdisj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun i => ball (c i) δ) := by
    intro i _ j _ hij
    apply ball_disjoint_ball
    linarith [hsep i j hij]
  have hU : volume.real U = (N:ℝ)*(δ^2*Real.pi) := by
    unfold U
    rw [measureReal_biUnion_finset hdisj (fun _ _ => isOpen_ball.measurableSet)
      (fun i _ => Chew89.disk_finite (c i) _)]
    simp_rw [Chew89.disk_area _ hδ.le]
    simp
  have hUA : U ⊆ A := by
    intro z hz
    simp only [U, Finset.mem_univ, iUnion_true, mem_iUnion, mem_ball] at hz
    obtain ⟨i,hi⟩ := hz
    rcases hout i with ha|hb
    · left
      change dist z a < _
      linarith [dist_triangle z (c i) a]
    · right
      change dist z b < _
      linarith [dist_triangle z (c i) b]
  have hUB : Disjoint U B := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hb
    simp only [U, Finset.mem_univ, iUnion_true, mem_iUnion, mem_ball] at hz
    obtain ⟨i,hi⟩ := hz
    change dist z o < q at hb
    linarith [dist_triangle (c i) z o, dist_comm (c i) z, hin i]
  have haFin := Chew89.disk_finite a (R+δ)
  have hbFin := Chew89.disk_finite b (R+δ)
  have hBfin : volume B ≠ ⊤ := Chew89.disk_finite o _
  have hAfin : volume A ≠ ⊤ := (measure_union_lt_top (lt_top_iff_ne_top.mpr haFin) (lt_top_iff_ne_top.mpr hbFin)).ne
  have hUfin : volume U ≠ ⊤ := measure_ne_top_of_subset hUA hAfin
  have hBm : MeasurableSet B := isOpen_ball.measurableSet
  have hu := measureReal_union_add_inter hBm hUfin hBfin
  rw [hUB.inter_eq, measureReal_empty, add_zero] at hu
  have ha := measureReal_mono (μ := volume) (union_subset hUA hhole) hAfin
  have hau := measureReal_union_le (μ := volume) (ball a (R+δ)) (ball b (R+δ))
  rw [Chew89.disk_area _ (by linarith : 0 ≤ R+δ),Chew89.disk_area _ (by linarith : 0 ≤ R+δ)] at hau
  rw [hu,hU,show volume.real B = q^2*Real.pi from Chew89.disk_area _ hq] at ha
  have hfull : (N:ℝ)*(δ^2*Real.pi)+q^2*Real.pi ≤
      (R+δ)^2*Real.pi+(R+δ)^2*Real.pi := ha.trans hau
  have hfull' : ((N:ℝ)*δ^2+q^2)*Real.pi ≤ (2*(R+δ)^2)*Real.pi := by
    nlinarith only [hfull]
  exact (mul_le_mul_iff_of_pos_right Real.pi_pos).1 hfull'

theorem forbid72_large (R : ℝ) (hR : 0 < R) (a b o : E) (c : Fin 72 → E)
    (hout : ∀ i, dist (c i) a ≤ R ∨ dist (c i) b ≤ R)
    (hin : ∀ i, 3*R/4 ≤ dist (c i) o)
    (hsep : ∀ i j, i ≠ j → 3*R/8 ≤ dist (c i) (c j))
    (hhole : ball o (9*R/16) ⊆ ball a (R+3*R/16) ∪ ball b (R+3*R/16)) : False := by
  have h := two_disk_hole R (3*R/16) (9*R/16) hR (by linarith) (by linarith)
    a b o c hout (by intro i; linarith [hin i]) (by intro i j hij; linarith [hsep i j hij]) hhole
  norm_num at h
  nlinarith only [h,sq_pos_of_pos hR]

theorem forbid72_small (R : ℝ) (hR : 0 < R) (a b o : E) (c : Fin 72 → E)
    (hout : ∀ i, dist (c i) a ≤ R ∨ dist (c i) b ≤ R)
    (hin : ∀ i, R/2 ≤ dist (c i) o)
    (hsep : ∀ i j, i ≠ j → R/2 ≤ dist (c i) (c j))
    (hhole : ball o (R/4) ⊆ ball a (R+R/4) ∪ ball b (R+R/4)) : False := by
  have h := two_disk_hole R (R/4) (R/4) hR (by linarith) (by linarith)
    a b o c hout (by intro i; linarith [hin i]) (by intro i j hij; linarith [hsep i j hij]) hhole
  norm_num at h
  nlinarith only [h,sq_pos_of_pos hR]

#print axioms two_disk_hole
#print axioms forbid72_large
#print axioms forbid72_small
end Ruppert72
