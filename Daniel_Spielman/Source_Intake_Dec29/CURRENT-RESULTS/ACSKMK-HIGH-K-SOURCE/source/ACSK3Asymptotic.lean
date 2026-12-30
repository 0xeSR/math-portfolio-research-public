import ACAsymptotic
open Filter Asymptotics
namespace ACSK3Asymptotic

theorem prefix_lower (q:ℕ) (B x k:ℝ) (hB:0<B) (hx:0<Real.log x)
    (hk:0<k) (hupper:k≤B*(Real.log x)^2):
    (1/(14*B^4)^q)/(Real.log x)^(8*q) ≤ (1/(14*k^4))^q := by
  have hpow : k^4≤(B*(Real.log x)^2)^4:=pow_le_pow_left₀ hk.le hupper 4
  have hden : 14*k^4≤14*(B*(Real.log x)^2)^4:=mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hdenpos : 0<14*k^4:=by positivity
  have h := pow_le_pow_left₀ (by positivity :0≤1/(14*(B*(Real.log x)^2)^4))
    (one_div_le_one_div_of_le hdenpos hden) q
  convert h using 1
  rw [one_div_pow, div_eq_mul_inv]
  simp only [one_div]
  rw [← mul_inv]
  congr 1
  simp only [mul_pow, ← pow_mul]
  ring

/-- On graph sizes m=N², the probability lower bound with any fixed q is
eventually greater than every proposed inverse-polynomial failure tolerance.
This is the actual k(m) scale, not k chosen separately per N. -/
theorem failure_bound (q:ℕ) (B δ W:ℝ) (hB:0<B) (hδ:0<δ) (hW:0<W) :
    ∀ᶠ n:ℝ in atTop, ∀ k:ℝ, 0<k → k≤B*(Real.log (n^2))^2 →
      W/(n^2)^δ < (1/(14*k^4))^q := by
  let c:ℝ := 1/(14*(4*B)^4)^q
  have hc:0<c := by dsimp [c]; positivity
  have h:=ACAsymptotic.inverse_polylog_beats_poly_failure (8*(q:ℝ)) (2*δ) c W (by positivity) (by positivity) hc hW
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with n hn hn1
  intro k hk hupper
  have hn0:0<n:=by linarith
  have hlog:0<Real.log n:=Real.log_pos hn1
  have hupper':k≤(4*B)*(Real.log n)^2 := by
    rw [Real.log_pow] at hupper
    norm_num at hupper
    nlinarith only [hupper]
  have hpre:=prefix_lower q (4*B) n k (by positivity) hlog hk hupper'
  rw [show (n^2)^δ=n^(2*δ) by
    rw [←Real.rpow_two, ← Real.rpow_mul hn0.le]]
  have he:(Real.log n)^(8*(q:ℝ))=(Real.log n)^(8*q:ℕ) := by
    rw [←Real.rpow_natCast]
    push_cast
    rfl
  rw [he] at hn
  exact hn.trans_le hpre

/-- Every such k is eventually small compared to the clique size. -/
theorem sampling_sublinear (B:ℝ)(hB:0<B):
    ∀ᶠ n:ℝ in atTop, ∀ k:ℝ, k≤B*(Real.log (n^2))^2→100*k<n := by
  have h:=ACAsymptotic.log_power_eventually_lt_rpow 1 2 (1/(400*B)) zero_lt_one (by positivity)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with n hn hn1
  intro k hk
  rw [Real.rpow_two,Real.rpow_one] at hn
  rw [Real.log_pow] at hk
  norm_num at hk
  have h' := (lt_div_iff₀ (show 0 < 400*B by positivity)).mp (show (Real.log n)^2 < n/(400*B) by
    convert hn using 1 <;> ring)
  nlinarith only [hk,h']

/-- Lower Θ bound ensures fixed q fits before the forced pivots. -/
theorem sampling_eventually_large (a:ℝ)(ha:0<a) (q:ℕ):
    ∀ᶠ n:ℝ in atTop, ∀ k:ℝ, a*(Real.log (n^2))^2≤k→2*(q:ℝ)+3≤k := by
  let C:ℝ := Real.sqrt ((2*(q:ℝ)+3)/(4*a))
  have hC:0≤C:=Real.sqrt_nonneg _
  have hlog : ∀ᶠ n:ℝ in atTop, C≤Real.log n :=
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop C))
  filter_upwards [hlog,eventually_gt_atTop (1:ℝ)] with n hn hn1
  intro k hk
  have he:C^2=(2*(q:ℝ)+3)/(4*a):=Real.sq_sqrt (by positivity)
  have hh:C^2≤(Real.log n)^2 := pow_le_pow_left₀ hC hn 2
  have hcc:4*a*C^2=2*(q:ℝ)+3 := by rw [he]; field_simp
  rw [Real.log_pow] at hk
  norm_num at hk
  nlinarith only [hk,hcc, mul_le_mul_of_nonneg_left hh (show 0≤4*a by positivity)]

/-- Exact scalar endgame, with ordinary lower and upper Θ hypotheses declared.
No source-specific graph or probabilistic assertion appears as an assumption. -/
theorem eventual_parameters (k:ℕ→ℕ) (a B C δ W:ℝ) (ha:0<a)(hB:0<B)(hδ:0<δ)(hW:0<W)
    (hlo:∀ᶠ m:ℕ in atTop,a*(Real.log (m:ℝ))^2≤(k m:ℝ))
    (hhi:∀ᶠ m:ℕ in atTop,(k m:ℝ)≤B*(Real.log (m:ℝ))^2):
    ∃ q:ℕ, 0<q ∧ C<(q:ℝ)/13 ∧
      ∀ᶠ N:ℕ in atTop,
        2*q<k (N^2) ∧ 3≤k (N^2) ∧ 100*k (N^2)<N ∧
        W/((N:ℝ)^2)^δ < (1/(14*(k (N^2):ℝ)^4))^q := by
  obtain ⟨q,hq⟩:=exists_nat_gt (max (13*C) 0)
  have hq':0<(q:ℝ):=lt_of_le_of_lt (le_max_right _ _) hq
  have hqC:C<(q:ℝ)/13:=by linarith [lt_of_le_of_lt (le_max_left (13*C) 0) hq]
  have hm:Tendsto (fun N:ℕ=>N^2) atTop atTop:=tendsto_pow_atTop (by norm_num)
  have hl:=hm.eventually hlo
  have hh:=hm.eventually hhi
  have hN:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hsmall:=hN.eventually (sampling_sublinear B hB)
  have hlarge:=hN.eventually (sampling_eventually_large a ha q)
  have hf:=hN.eventually (failure_bound q B δ W hB hδ hW)
  refine ⟨q,by exact_mod_cast hq',hqC,?_⟩
  filter_upwards [hl,hh,hsmall,hlarge,hf] with N hL hH hS hG hF
  push_cast at hL hH
  have hG':2*(q:ℝ)+3≤(k (N^2):ℝ):=hG _ hL
  have hS':100*(k (N^2):ℝ)<(N:ℝ):=hS _ hH
  refine ⟨?_,?_,?_,hF _ (by linarith) hH⟩
  · exact_mod_cast (show 2*(q:ℝ)<(k (N^2):ℝ) by linarith)
  · exact_mod_cast (show (3:ℝ)≤(k (N^2):ℝ) by linarith)
  · exact_mod_cast hS'

#check eventual_parameters
#print axioms prefix_lower
#print axioms failure_bound
#print axioms sampling_sublinear
#print axioms sampling_eventually_large
#print axioms eventual_parameters
end ACSK3Asymptotic
