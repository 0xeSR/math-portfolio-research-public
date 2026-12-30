import scripts.DefectActualRegularSwitchLaw
import Mathlib.Tactic
/-! Same-size stability for the actual graph cavity residual. The negative
tree-cavity multiplier at imaginary energy requires only a bottom adjacency
gap, available from the same published tree-conditioned rigidity input. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Vu.DefectActualNonbacktrackingCavity
open Vu.DefectUniformGraphEndpoint
variable {N d : ℕ} (g : RegularGraph N d)

def incoming (x : Fin N→Fin N→ℝ) (v : Fin N) : ℝ :=
  ∑ u ∈ g.val.neighborFinset v,x u v
def outgoing (x : Fin N→Fin N→ℝ) (v : Fin N) : ℝ :=
  ∑ u ∈ g.val.neighborFinset v,x v u
def vnorm2 (l : Fin N→ℝ) : ℝ := ∑ v,(l v)^2
def enorm2 (x : Fin N→Fin N→ℝ) : ℝ := ∑ v, ∑ u ∈ g.val.neighborFinset v,(x u v)^2
def nb (x : Fin N→Fin N→ℝ) (u v : Fin N) := incoming g x u - x v u

/-- Exact non-backtracking operator on an edge, equivalently the sum
over its directed predecessors excluding its reversal. -/
theorem nb_eq_erase (x : Fin N→Fin N→ℝ) (u v : Fin N) (h : g.val.Adj u v) :
    nb g x u v = ∑ w ∈ (g.val.neighborFinset u).erase v,x w u := by
  have hv := (g.val.mem_neighborFinset u v).2 h
  have hh := Finset.sum_erase_add (g.val.neighborFinset u) (fun w=>x w u) hv
  unfold nb incoming
  linarith

theorem edge_elimination (x r : Fin N→Fin N→ℝ) (t : ℝ)
    (he : ∀ u v, g.val.Adj u v → x u v + t*nb g x u v=r u v)
    (u v : Fin N) (h : g.val.Adj u v) :
    (1-t^2)*x u v=r u v+t*r v u-t*incoming g x u-t^2*incoming g x v := by
  have H := he u v h
  have H' := he v u h.symm
  unfold nb at H H'
  linear_combination H+t*H'

theorem vertex_elimination (x r : Fin N→Fin N→ℝ) (t : ℝ)
    (he : ∀ u v, g.val.Adj u v → x u v + t*nb g x u v=r u v) (v : Fin N) :
    (1+((d:ℝ)-1)*t^2)*incoming g x v+
        t*(∑ u ∈ g.val.neighborFinset v,incoming g x u)=incoming g r v+t*outgoing g r v := by
  have hh := Finset.sum_congr (s₁:=g.val.neighborFinset v) rfl
    (fun u hu=>edge_elimination g x r t he u v ((g.val.mem_neighborFinset v u).1 hu).symm)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree,g.property.degree_eq] at hh
  unfold incoming outgoing
  unfold incoming at hh
  linear_combination hh

/-- The spectral denominator stays bounded away from zero, including the
endpoint t=1/q, uniformly on the whole fluctuation transport band. -/
theorem positive_denominator {q t γ : ℝ} (hq : 2≤q) (ht : 0≤t) (hqt : q*t≤1)
    (hg : 0<γ) :
    min (1/4:ℝ) (γ/(2*q)) ≤ 1+t*(-(q+1)+γ)+q*t^2 := by
  have hqpos : 0<q := by linarith
  have ht1 : t≤1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) ht]
  have hfact : 1+t*(-(q+1)+γ)+q*t^2 = (1-t)*(1-q*t)+γ*t := by ring
  rw [hfact]
  by_cases hs : q*t ≤ 1/2
  · apply (min_le_left _ _).trans
    nlinarith [mul_le_mul (show (1/2:ℝ)≤1-t by linarith) (show (1/2:ℝ)≤1-q*t by linarith)
      (by norm_num) (by linarith), mul_nonneg hg.le ht]
  · apply (min_le_right _ _).trans
    have hh : γ/(2*q)≤γ*t := (div_le_iff₀ (by positivity)).2 (by
      nlinarith [mul_nonneg hg.le (show 0≤q*t-1/2 by linarith)])
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg (by linarith) (by linarith)))

/-- Rayleigh coercivity of the actual vertex equation, from a genuine weak
bottom adjacency gap for G, on the vector produced by the edge residual. -/
theorem vertex_energy (x r : Fin N→Fin N→ℝ) (t γ : ℝ) (ht : 0≤t)
    (he : ∀ u v, g.val.Adj u v → x u v+t*nb g x u v=r u v)
    (hg : ∀ l : Fin N→ℝ, (-(d:ℝ)+γ)*vnorm2 l ≤
      ∑ v, l v*(∑ u ∈ g.val.neighborFinset v,l u)) :
    (1+((d:ℝ)-1)*t^2+t*(-(d:ℝ)+γ))*vnorm2 (incoming g x) ≤
      ∑ v, incoming g x v*(incoming g r v+t*outgoing g r v) := by
  let l:=incoming g x
  have hh : (∑ v, l v*(incoming g r v+t*outgoing g r v)) =
      (1+((d:ℝ)-1)*t^2)*vnorm2 l+t*(∑ v, l v*(∑ u ∈ g.val.neighborFinset v,l u)) := by
    unfold vnorm2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [←vertex_elimination g x r t he v]
    change l v*((1+((d:ℝ)-1)*t^2)*l v+t*(∑ u ∈ g.val.neighborFinset v,l u))=_
    ring
  change _ ≤ ∑ v,l v*(incoming g r v+t*outgoing g r v)
  rw [hh]
  have h := mul_le_mul_of_nonneg_left (hg l) ht
  change _ ≤ (1+((d:ℝ)-1)*t^2)*vnorm2 l+t*_
  linarith only [h]

theorem neighbor_swap (f : Fin N→Fin N→ℝ) :
    (∑ v, ∑ u ∈ g.val.neighborFinset v,f v u)=∑ v, ∑ u ∈ g.val.neighborFinset v,f u v := by
  simp only [SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [g.val.adj_comm]

theorem neighbor_sum_sq (v : Fin N) (f : Fin N→ℝ) :
    (∑ u ∈ g.val.neighborFinset v,f u)^2≤(d:ℝ)*(∑ u ∈ g.val.neighborFinset v,(f u)^2) := by
  simpa [SimpleGraph.card_neighborFinset_eq_degree,g.property.degree_eq] using
    Finset.sum_mul_sq_le_sq_mul_sq (g.val.neighborFinset v) (fun _=>(1:ℝ)) f

theorem forcing_energy (r : Fin N→Fin N→ℝ) (t : ℝ) :
    vnorm2 (fun v=>incoming g r v+t*outgoing g r v) ≤
      2*(d:ℝ)*(1+t^2)*enorm2 g r := by
  have hp (v : Fin N) :
      (incoming g r v+t*outgoing g r v)^2 ≤
        2*(d:ℝ)*(∑ u ∈ g.val.neighborFinset v,(r u v)^2)+
        2*t^2*(d:ℝ)*(∑ u ∈ g.val.neighborFinset v,(r v u)^2) := by
    have h1:=neighbor_sum_sq g v (fun u=>r u v)
    have h2:=neighbor_sum_sq g v (fun u=>r v u)
    change (incoming g r v)^2 ≤ _ at h1
    change (outgoing g r v)^2 ≤ _ at h2
    have h3:=mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    nlinarith [sq_nonneg (incoming g r v-t*outgoing g r v)]
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>hp v)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at H
  rw [neighbor_swap g (fun v u=>(r v u)^2)] at H
  unfold vnorm2 enorm2
  nlinarith only [H]

theorem vertex_residual_norm (x r : Fin N→Fin N→ℝ) (t γ c : ℝ) (ht : 0≤t)
    (hc : 0<c) (hcD : c≤1+((d:ℝ)-1)*t^2+t*(-(d:ℝ)+γ))
    (he : ∀ u v, g.val.Adj u v → x u v+t*nb g x u v=r u v)
    (hg : ∀ l : Fin N→ℝ, (-(d:ℝ)+γ)*vnorm2 l ≤
      ∑ v,l v*(∑ u ∈ g.val.neighborFinset v,l u)) :
    c^2*vnorm2 (incoming g x) ≤ 2*(d:ℝ)*(1+t^2)*enorm2 g r := by
  let l:=incoming g x
  let k:Fin N→ℝ:=fun v=>incoming g r v+t*outgoing g r v
  have hL : 0≤vnorm2 l := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have h0 : c*vnorm2 l ≤ ∑ v,l v*k v :=
    (mul_le_mul_of_nonneg_right hcD hL).trans (vertex_energy g x r t γ ht he hg)
  have h1 (v : Fin N) : 2*c*(l v*k v) ≤ c^2*(l v)^2+(k v)^2 := by nlinarith [sq_nonneg (c*l v-k v)]
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>h1 v)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  have h2 : c^2*vnorm2 l ≤ vnorm2 k := by
    change 2*c*(∑ v,l v*k v)≤c^2*vnorm2 l+vnorm2 k at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left h0 hc.le]
  exact h2.trans (forcing_energy g r t)

theorem edge_residual_norm (x r : Fin N→Fin N→ℝ) (t : ℝ)
    (he : ∀ u v, g.val.Adj u v → x u v+t*nb g x u v=r u v) :
    (1-t^2)^2*enorm2 g x ≤
        4*((1+t^2)*enorm2 g r+(d:ℝ)*(t^2+t^4)*vnorm2 (incoming g x)) := by
  let l:=incoming g x
  have h4 (a b c d' : ℝ) : (a+b-c-d')^2 ≤ 4*(a^2+b^2+c^2+d'^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (a+d'),
      sq_nonneg (b+c),sq_nonneg (b+d'),sq_nonneg (c-d')]
  have hp (v u : Fin N) (hu : u∈g.val.neighborFinset v) :
      (1-t^2)^2*(x u v)^2 ≤ 4*(r u v)^2+(4*t^2)*(r v u)^2+
        (4*t^2)*(l u)^2+(4*t^4)*(l v)^2 := by
    have h:=edge_elimination g x r t he u v ((g.val.mem_neighborFinset v u).1 hu).symm
    change (1-t^2)*x u v = r u v+t*r v u-t*l u-t^2*l v at h
    rw [←mul_pow,h]
    nlinarith only [h4 (r u v) (t*r v u) (t*l u) (t^2*l v)]
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>Finset.sum_le_sum (fun u hu=>hp v u hu))
  have hL : (∑ v, ∑ u ∈ g.val.neighborFinset v,(l u)^2)=(d:ℝ)*vnorm2 l := by
    rw [neighbor_swap g (fun _ u=>(l u)^2)]
    simp [vnorm2,SimpleGraph.card_neighborFinset_eq_degree,g.property.degree_eq,Finset.mul_sum]
  have hL' : (∑ v, ∑ _u ∈ g.val.neighborFinset v,(l v)^2)=(d:ℝ)*vnorm2 l := by
    simp [vnorm2,SimpleGraph.card_neighborFinset_eq_degree,g.property.degree_eq,Finset.mul_sum]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  rw [neighbor_swap g (fun v u=>(r v u)^2),hL,hL'] at hh
  change (1-t^2)^2*enorm2 g x ≤ 4*((1+t^2)*enorm2 g r+(d:ℝ)*(t^2+t^4)*vnorm2 l)
  unfold enorm2
  nlinarith only [hh]

/-- Same-graph inverse controlling the actual directed-edge cavity field
from its residual with bottom-gap constants, no period or size recursion. -/
theorem nonbacktracking_inverse (x r : Fin N→Fin N→ℝ) (t γ c : ℝ) (ht : 0≤t)
    (hc : 0<c) (hcD : c≤1+((d:ℝ)-1)*t^2+t*(-(d:ℝ)+γ))
    (he : ∀ u v, g.val.Adj u v → x u v+t*nb g x u v=r u v)
    (hg : ∀ l : Fin N→ℝ, (-(d:ℝ)+γ)*vnorm2 l ≤
      ∑ v,l v*(∑ u ∈ g.val.neighborFinset v,l u)) :
    c^2*(1-t^2)^2*enorm2 g x ≤
      4*(1+t^2)*(c^2+2*(d:ℝ)^2*(t^2+t^4))*enorm2 g r := by
  have h1:=mul_le_mul_of_nonneg_left (edge_residual_norm g x r t he) (sq_nonneg c)
  have h2:=mul_le_mul_of_nonneg_left (vertex_residual_norm g x r t γ c ht hc hcD he hg)
    (show 0≤(4:ℝ)*(d:ℝ)*(t^2+t^4) by positivity)
  nlinarith only [h1,h2]

#print axioms neighbor_swap
#print axioms neighbor_sum_sq
#print axioms forcing_energy
#print axioms vertex_residual_norm
#print axioms edge_residual_norm
#print axioms nonbacktracking_inverse

#print axioms nb_eq_erase
#print axioms edge_elimination
#print axioms vertex_elimination
#print axioms positive_denominator
#print axioms vertex_energy
end Vu.DefectActualNonbacktrackingCavity
