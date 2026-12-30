import scripts.DefectActualStarBudget
import scripts.DefectActualCommonStarGeometry
/-! The actual simultaneous cut-root chart: old/remote anchor trees
have two units of radius buffer, and each pair of distinct anchors has
the separation needed for the exact-zero short pair reference. Uniform
in the entire band eta>=1/N, even as its lower endpoint tends to zero. -/
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
open Vu.DefectActualStarSurgery Vu.DefectActualStarWitness Vu.DefectUniformGraphEndpoint
  Vu.DefectActualCommonStarGeometry Vu.DefectActualLocalStarScale Vu.DefectActualStarBudget
namespace Vu.DefectActualCommonStarScale
def c₁ (d j : ℕ):ℝ:=((j+d*j:ℕ):ℝ)*(8*(d+1)*(d-1):ℕ)*(base d:ℝ)^2
def c₂ (d j : ℕ):ℝ:=((j+j*d:ℕ):ℝ)^2*((d+1:ℕ):ℝ)^5
def bad (N d j : ℕ) (γ η : ℝ):ℝ:=𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
  if avoids g (LocalLaw.nonTreeCenters g.val (radius d γ η+2)) t ∧ far g t (4*radius d γ η+5)
    then 0 else 1
theorem common_point (N d j K : ℕ) (γ η : ℝ) (hd : 3≤d) (hN : 0<N)
    [Nonempty (RegularGraph N d)] (hγ : 0≤γ) (hη : 0<η) (h1 : η≤1)
    (hK : 2*(radius d γ η+2)+1≤K) (hbudget : 2*K*LocalLaw.RegularGraph.patternSwitchSlack d K≤N*d):
    bad N d j γ η ≤ (c₁ d j+c₂ d j)*η^(-2*γ)/(N:ℝ):=by
  let r:=radius d γ η
  let A:ℝ:=(base d)^r
  have hr : A≤η^(-γ):=radius_bound d γ η hγ hη h1
  have hA : 1≤A:=one_le_pow₀ (by exact_mod_cast (show 1≤base d by have:=base_three d;omega))
  have h1' : A≤A^2:=by nlinarith
  have h2 : A^2≤η^(-2*γ):=by
    have he := pow_le_pow_left₀ (zero_le_one.trans hA) hr 2
    rw [←Real.rpow_mul_natCast hη.le] at he
    convert he using 2; push_cast; ring
  have hnear:=exponential d (r+2)
  have hnear' : ((2*(d+1)*(2*(r+2)+2)^2*(d-1)^(3*(r+2)+1):ℕ):ℝ)≤
      ((8*(d+1)*(d-1):ℕ):ℝ)*(base d:ℝ)^(r+2):=by exact_mod_cast hnear
  have hbase : (d+1)^4≤(base d)^2:=by
    unfold base
    have hs : 1≤(d+1)^2:=Nat.one_le_pow _ _ (by omega)
    nlinarith only [Nat.mul_le_mul_left ((d+1)^4) hs]
  have hfar : ((d+1:ℕ):ℝ)^(4*r+5)≤((d+1:ℕ):ℝ)^5*A^2:=by
    have hb : (((d+1:ℕ):ℝ)^4)^r≤(((base d:ℝ)^2)^r):=by exact_mod_cast Nat.pow_le_pow_left hbase r
    rw [pow_add]
    dsimp only [A]
    rw [pow_mul ((d+1:ℕ):ℝ) 4 r,←pow_mul (base d:ℝ) r 2, mul_comm r 2,pow_mul (base d:ℝ) 2 r]
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (mul_comm _ _)
  have h :=common_failure (N:=N) (d:=d) (j:=j) (r+2) (4*r+5) K hd hN hK hbudget
  refine h.trans ?_
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h3:=mul_le_mul_of_nonneg_left hnear' (Nat.cast_nonneg (j+d*j))
  have h4:=mul_le_mul_of_nonneg_left hfar (sq_nonneg ((j+j*d:ℕ):ℝ))
  rw [pow_add (base d:ℝ) r 2] at h3
  have h5 : 0≤c₁ d j:=by unfold c₁;positivity
  have h6 : 0≤c₂ d j:=by unfold c₂;positivity
  calc
    _≤c₁ d j*A+c₂ d j*A^2:=(add_le_add h3 h4).trans_eq (by dsimp [c₁,c₂,A];ring)
    _≤c₁ d j*η^(-2*γ)+c₂ d j*η^(-2*γ):=
      add_le_add (mul_le_mul_of_nonneg_left (h1'.trans h2) h5) (mul_le_mul_of_nonneg_left h2 h6)
    _=_:=by ring
theorem eventual_common_point (d j : ℕ) (γ : ℝ) (hd : 3≤d) (hγ : 0≤γ):
    ∀ᶠ N : ℕ in atTop,Nonempty (RegularGraph N d)→∀η:ℝ,1/(N:ℝ)≤η → η≤1 →
      bad N d j γ η ≤ (c₁ d j+c₂ d j)*η^(-2*γ)/(N:ℝ):=by
  let A:=LocalLaw.structuralRadiusCoefficient (base d+1) (4*γ)
  have hb:=LocalLaw.eventually_pattern_switching_budget d (2*A) 5 (show 0<d by omega)
    (mul_nonneg zero_le_two (coefpos d γ hγ)) (by norm_num)
  filter_upwards [hb,eventually_ge_atTop (1:ℕ)] with N hb hN
  intro hg η hη h1
  letI:=hg
  have hn : 0<N:=hN
  have hh :=actual_max_depth N d γ η hn hγ hη h1
  have hk:=cap_slope N d γ hγ hN
  have hbud:=hb (budget N d γ+4) (by
    push_cast
    change (budget N d γ:ℝ)+4≤2*A*Real.log (N:ℝ)+5
    change (budget N d γ:ℝ)≤2*A*Real.log (N:ℝ)+1 at hk
    linarith)
  exact common_point _ _ _ _ _ _ hd hn hγ
    ((one_div_pos.mpr (by exact_mod_cast hn)).trans_le hη) h1 (by omega) hbud
#print axioms common_point
#print axioms eventual_common_point
end Vu.DefectActualCommonStarScale
