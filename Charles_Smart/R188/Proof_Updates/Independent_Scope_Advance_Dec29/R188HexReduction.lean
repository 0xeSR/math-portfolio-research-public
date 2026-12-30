import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace R188HexReduction
noncomputable section

/-- Squared radius comparison for a nonlargest parent in one of the two
sector directions. d=a+b+c+t, with t²=4(ab+bc+ca), is Descartes' relation. -/
theorem nonlargest_subtile_radius (a b c t d:ℝ)
    (ha:0≤a) (hb:0≤b) (hc:0≤c) (ht:0≤t)
    (hd:d=a+b+c+t) (hDesc:t^2=4*(a*b+b*c+c*a))
    (hn:a≤b+c) :
    0≤6*d-t-6*b ∧ 8*a*(3*d+2*(a+b)-c)≤(6*d-t-6*b)^2 := by
  constructor
  · linarith
  · subst d
    have h1:=mul_nonneg ha (sub_nonneg.mpr hn)
    nlinarith only [hDesc,h1,mul_nonneg ha hb,mul_nonneg ha hc,
      mul_nonneg ha ht,mul_nonneg hb hc,sq_nonneg c,mul_nonneg hc ht]

/-- Squared radius comparison for the third parent, irrespective of size. -/
theorem third_subtile_radius (a b c t d:ℝ)
    (ha:0≤a) (hb:0≤b) (hc:0≤c) (ht:0≤t)
    (hd:d=a+b+c+t) (hDesc:t^2=4*(a*b+b*c+c*a)) :
    0≤2*t+3*c ∧ 2*c*(3*d+2*(a+b)-c)≤(2*t+3*c)^2 :=by
  constructor
  · linarith
  · subst d
    nlinarith only [hDesc,mul_nonneg ha hb,mul_nonneg ha hc,
      mul_nonneg hb hc,sq_nonneg c,mul_nonneg hc ht]

/-- Largest-parent hex support. The coefficients are twice the exact
cross products of child-sector normals with the six doubled parent-hex
vertices after translation by the doubled subtile offset, in three sectors.
All terms lie in ±6d when e≥p+q+r. -/
def largestValues (e p q r:ℝ):List ℝ :=
  [2*e+6*p+10*q-2*r, 11*e+7*p+9*q-5*r,
   2*e+10*p+6*q-2*r, 11*e+9*p+7*q-5*r,
   -7*e+9*p+7*q+r, -7*e+7*p+9*q+r,
   -10*e-6*p-14*q+4*r, -10*e-8*p-6*q+4*r,
   8*e+4*p-2*r, -e-3*p+q+r, 8*e+6*p-8*q-2*r,
   -e+p-15*q+r,
   8*e+4*q-2*r, -e+p-3*q+r,
   -10*e-14*p-6*q+4*r, -10*e-6*p-8*q+4*r,
   -e-15*p+q+r, 8*e-8*p+6*q-2*r]

theorem largest_subtile_hex (e p q r d:ℝ)
    (hp:0≤p) (hq:0≤q) (hr:0≤r) (he:p+q+r≤e)
    (hd:d=2*(e+p+q)-r) :
    ∀ x∈largestValues e p q r, -6*d≤x ∧ x≤6*d :=by
  intro x hx
  simp only [largestValues,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    rw [h] <;> constructor <;> linarith

/-- Translate a missing centre one diagonal lattice step toward the patch.
With the hex support and ternary tail bound, this centre is strictly below
the finite arc for the same witness functional. -/
theorem missing_center_step (α β Kfin Klim px py x y:ℝ)
    (ha:0≤α) (hb:0≤β)
    (hTail:Klim-Kfin≤min α β/2)
    (hInside:α*x+β*y<Klim)
    (hHex:α*(px-x)+β*(py-y)≤max α β+min α β/2) :
    α*(px-1)+β*(py-1)<Kfin:=by
  rcases le_total α β with H|H
  · rw [min_eq_left H] at hTail hHex
    rw [max_eq_right H] at hHex
    linarith
  · rw [min_eq_right H] at hTail hHex
    rw [max_eq_left H] at hHex
    linarith

/-- Central unit-square patch: inward square centre using the exact
one-quarter support-tail bound. -/
theorem central_inward (α β Kfin Klim x y:ℝ)
    (ha:0≤α) (hb:0≤β) (hTail:Klim-Kfin≤(α+β)/4)
    (hInside:α*x+β*y<Klim) :
    α*(x-1/2)+β*(y-1/2)<Kfin :=by linarith

theorem central_junction_excluded (α β Kfin Klim p q:ℝ)
    (ha:0≤α) (hb:0≤β) (hTail:Klim-Kfin≤(α+β)/4)
    (hArc:Kfin≤α*p+β*q) :
    Klim≤α*(p+1/2)+β*(q+1/2):=by linarith

/-- For a normalized Descartes quadruple, the sum of parent curvatures
plus any one selected parent is at least one half the child curvature. -/
theorem parent_sum_plus (a b c t d:ℝ)
    (ha:0≤a) (hb:0≤b) (hc:0≤c) (ht:0≤t)
    (hd:d=a+b+c+t) (hDesc:t^2=4*(a*b+b*c+c*a)) :
    d≤2*(a+2*b+c):=by
  have hsq:(a+3*b+c)^2-t^2≥0:=by
    nlinarith only [hDesc,sq_nonneg (a-c),mul_nonneg hb ha,
      mul_nonneg hb hc,sq_nonneg b]
  by_contra! H
  have hn:0≤a+3*b+c:=by linarith
  have hlt:a+3*b+c<t:=by linarith
  have hpos:0<t+(a+3*b+c):=by linarith
  have Hbad:=mul_pos (sub_pos.mpr hlt) hpos
  nlinarith only [hsq,Hbad]

/-- A rotated base triple satisfying the two hex translates has coordinates
u,v≥0 with u≥b,v≥a,u+v≥S; Descartes gives S+a,S+b≥1/2.
This is enough for the stronger first-step subtractive-Euclidean tail. -/
theorem base_axis_triple_support (α β u v a b S:ℝ)
    (hα:0≤α) (hβ:0≤β) (hu:0≤u) (hv:0≤v)
    (hua:b≤u) (hvb:a≤v) (hS:S≤u+v)
    (hSa:1/2≤S+a) (hSb:1/2≤S+b) :
    min (min α β) |α-β|/2≤α*u+β*v:=by
  rcases le_total β α with h|h
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    let z:=min β (α-β)
    have hz:0≤z:=le_min hβ (sub_nonneg.mpr h)
    have hm:1/2≤u+v+u:=by linarith
    have h1:=mul_le_mul_of_nonneg_right (min_le_left β (α-β)) (add_nonneg hu hv)
    have h2:=mul_le_mul_of_nonneg_right (min_le_right β (α-β)) hu
    have h3:=mul_le_mul_of_nonneg_left hm hz
    change z/2≤α*u+β*v
    change z*(1/2)≤z*(u+v+u) at h3
    change z*(u+v)≤β*(u+v) at h1
    change z*u≤(α-β)*u at h2
    nlinarith only [h1,h2,h3]
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),show -(α-β)=β-α by ring]
    let z:=min α (β-α)
    have hz:0≤z:=le_min hα (sub_nonneg.mpr h)
    have hm:1/2≤u+v+v:=by linarith
    have h1:=mul_le_mul_of_nonneg_right (min_le_left α (β-α)) (add_nonneg hu hv)
    have h2:=mul_le_mul_of_nonneg_right (min_le_right α (β-α)) hv
    have h3:=mul_le_mul_of_nonneg_left hm hz
    change z/2≤α*u+β*v
    change z*(1/2)≤z*(u+v+v) at h3
    change z*(u+v)≤α*(u+v) at h1
    change z*v≤(β-α)*v at h2
    nlinarith only [h1,h2,h3]

#print axioms nonlargest_subtile_radius
#print axioms third_subtile_radius
#print axioms largest_subtile_hex
#print axioms missing_center_step
#print axioms central_inward
#print axioms central_junction_excluded
#print axioms parent_sum_plus
#print axioms base_axis_triple_support
end
end R188HexReduction
