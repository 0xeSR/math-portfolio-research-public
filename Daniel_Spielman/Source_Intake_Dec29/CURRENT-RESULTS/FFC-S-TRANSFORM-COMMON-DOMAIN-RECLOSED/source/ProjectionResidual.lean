import Mathlib.Tactic
open Finset
namespace FFCProj
noncomputable section

/-- Explicit nonnegative error in the projection S-transform bound. -/
theorem projection_residual {d : ℕ} (hd : 0<d) (g : Fin d → ℝ)
    (h0 : ∀ i,0≤g i) (h1 : ∀ i,g i≤1) {s : ℝ}
    (hbar : ∀ i, 0<1-s*g i) :
    (∑ i, s*g i/(1-s*g i))/(d:ℝ) -
    (1-s)*((∑ i,s*g i/(1-s*g i)^2)/(d:ℝ)) =
      (∑ i,s^2*g i*(1-g i)/(1-s*g i)^2)/(d:ℝ) ∧
    0 ≤ (∑ i,s^2*g i*(1-g i)/(1-s*g i)^2)/(d:ℝ) := by
  constructor
  · rw [←mul_div_assoc,←sub_div,Finset.mul_sum,←Finset.sum_sub_distrib]
    congr 1
    apply sum_congr rfl; intro i _
    field_simp [(hbar i).ne'];ring
  · exact div_nonneg (sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (h0 i)) (sub_nonneg.mpr (h1 i)))
        (sq_nonneg _)) (Nat.cast_nonneg _)

theorem ode_transform {d k h s F F' F'' w D : ℝ}
    (hd : 0<d) (hs : 0<s) (hF : F≠0)
    (hlog : -s*F'=d*w*F)
    (hlog' : s^2*F''=F*(d^2*w^2+d*w-d*D))
    (ode : s*(1-s)*F''+(-d-(1-k-h)*s)*F'-k*h*F=0) :
    s*(d*w+k)*(d*w+h)/d - d*w*(1+w) = w-(1-s)*D := by
  apply (sub_eq_iff_eq_add).mpr
  apply (div_eq_iff hd.ne').mpr
  apply (mul_right_cancel₀ hF)
  linear_combination -(s*ode) + (1-s)*hlog' + (d+(1-k-h)*s)*hlog

/-- Applied at the inverse level of the unscaled positive projection pair,
the ODE residual bounds the precise source reciprocal transform. -/
theorem projection_bound {d : ℕ} (hd : 0<d) (g : Fin d → ℝ)
    (h0 : ∀ i,0≤g i) (h1 : ∀ i,g i≤1) {s w k h : ℝ}
    (hs : 0<s) (hw : 0<w) (hbar : ∀ i,0<1-s*g i)
    (hlev : (∑ i,s*g i/(1-s*g i))/(d:ℝ)=w)
    (hODE : s*((d:ℝ)*w+k)*((d:ℝ)*w+h)/d - d*w*(1+w)
      = w-(1-s)*((∑ i,s*g i/(1-s*g i)^2)/(d:ℝ))) :
    1/s ≤ (((d:ℝ)*w+k)*((d:ℝ)*w+h))/(d^2*w*(1+w)) := by
  have hres := projection_residual hd g h0 h1 hbar
  rw [hlev] at hres
  have hh : 0≤s*((d:ℝ)*w+k)*((d:ℝ)*w+h)/d-d*w*(1+w) := by linarith [hres.1,hres.2]
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hden : 0<(d:ℝ)^2*w*(1+w) := by positivity
  apply (div_le_div_iff₀ hs hden).mpr
  have aux := (le_div_iff₀ hd0).mp (sub_nonneg.mp hh)
  nlinarith only [aux]

#print axioms projection_residual
#print axioms ode_transform
#print axioms projection_bound
end
end FFCProj
