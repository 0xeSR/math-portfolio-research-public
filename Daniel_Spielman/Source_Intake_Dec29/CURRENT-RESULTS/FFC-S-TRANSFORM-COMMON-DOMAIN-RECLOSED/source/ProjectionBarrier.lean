import ProjectionInterval
import BarrierKernel
import SourceMixed
open Finset RankTwo FFCPolar
namespace FFCProj
noncomputable section

theorem above_roots {m:ℕ}{a:RankTwo.A}{w z:ℝ}(g:Fin (m+2)→ℝ)
    (hf:∀ x,fromCoeffs (m+2) a x=∏i,(x-g i))
    (hn:∀y,z≤y→fromCoeffs (m+2) a y≠0):∀i,g i<z := by
  intro i;by_contra! hi
  have hx:=hn _ hi
  rw [hf] at hx;exact hx (prod_eq_zero (mem_univ i) (sub_self _))

theorem V_eq_moment {m:ℕ}(w:ℝ)(a:RankTwo.A)(y:ℝ)(hn:fromCoeffs (m+2) a y≠0):
   V (m+2) w a y=((m:ℝ)+2)*fromCoeffs (m+2) a y*(w-trueMoment m a y) := by
  rw [V_derivative,trueMoment];push_cast
  field_simp [hn,show (m:ℝ)+2≠0 by positivity];ring

theorem V_after_level {m:ℕ}{w Z y:ℝ}{a:RankTwo.A}
    (g:Fin (m+2)→ℝ)(hg:∀i,0≤g i)(hf:∀x,fromCoeffs (m+2) a x=∏i,(x-g i))
    (hn:∀x,Z≤x→fromCoeffs (m+2) a x≠0)(hl:trueMoment m a Z=w)
    (hr:∀x,Z≤x→trueMoment m a x=w→x≤Z)(hy:Z<y):
    0<V (m+2) w a y := by
  have hZ:=above_roots (w:=w) g hf hn
  have hY:=fun i=>(hZ i).trans hy
  have le:trueMoment m a y ≤ w := by
    rw [←hl,trueMoment_as_sum g hf y hY,trueMoment_as_sum g hf Z hZ]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum;intro i _
    exact div_le_div_of_nonneg_left (hg i) (sub_pos.mpr (hZ i)) (by linarith)
  have lt:trueMoment m a y<w := lt_of_le_of_ne le fun he=>(not_le_of_gt hy) (hr y hy.le he)
  have hp:0<fromCoeffs (m+2) a y := by rw [hf];exact prod_pos (fun i _=>sub_pos.mpr (hY i))
  rw [V_eq_moment _ _ _ hp.ne']
  exact mul_pos (mul_pos (by positivity) hp) (sub_pos.mpr lt)

theorem projection_V_positive {m:ℕ}(S T:Finset (Fin (m+2)))(hS:S.Nonempty)(hT:T.Nonempty)
    {w y:ℝ}(hw:0<w)
    (hy:(((m+2:ℕ):ℝ)*w+S.card)*(((m+2:ℕ):ℝ)*w+T.card)/
         (((m+2:ℕ):ℝ)^2*w*(1+w))<y):
  0<V (m+2) w (prodA (rooted (onesOn S)) (rooted (onesOn T))) y := by
  let d:=m+2
  let c:=prodA (rooted (onesOn S)) (rooted (onesOn T))
  have hc:Pos m c:=positive_positive_closed (Pos.roots _ (fun i=>(ones_bounds S i).1))
     (Pos.roots _ (fun i=>(ones_bounds T i).1))
  have hc1:0<c 1 := by
    dsimp [c,prodA]
    rw [rooted_ones_coeff S 1 (by omega),rooted_ones_coeff T 1 (by omega)]
    simp only [Nat.choose_one_right]
    exact mul_pos (div_pos (by exact_mod_cast card_pos.mpr hS) (by positivity))
                  (div_pos (by exact_mod_cast card_pos.mpr hT) (by positivity))
  obtain ⟨Z,hinv⟩:=pos_has_inverse hc hw
  rcases hinv with ⟨hz,_⟩|⟨hZ,hn,hl,hr⟩
  · rw [hz] at hc1;exact False.elim (lt_irrefl _ hc1)
  obtain ⟨g,hg,hg1,hf,he⟩:=projection_interval S T
  have hb:=above_roots (w:=w) g he hn
  have hs:0<1/Z:=one_div_pos.mpr hZ
  have hbar (i) : 0<1-(1/Z)*g i := by
    rw [one_div,←div_eq_inv_mul]
    exact sub_pos.mpr ((div_lt_one hZ).mpr (hb i))
  have hod (i): (1/Z)*g i/(1-(1/Z)*g i)=g i/(Z-g i) := by
    field_simp [hZ.ne',(sub_pos.mpr (hb i)).ne'] <;> ring
  have hlev:(∑i,(1/Z)*g i/(1-(1/Z)*g i))/(d:ℝ)=w := by
    simp_rw [hod];dsimp [d];push_cast
    exact (trueMoment_as_sum g he Z hb).symm.trans hl
  have hle:=projection_bound_actual (d:=d) (k:=S.card) (h:=T.card)
    (by dsimp [d];omega) (by simpa using S.card_le_univ) (by simpa using T.card_le_univ)
    g hg hg1 hf hs hw hbar hlev
  rw [one_div_one_div] at hle
  exact V_after_level g hg he hn hl hr (hle.trans_lt hy)
#print axioms projection_V_positive
end
end FFCProj
