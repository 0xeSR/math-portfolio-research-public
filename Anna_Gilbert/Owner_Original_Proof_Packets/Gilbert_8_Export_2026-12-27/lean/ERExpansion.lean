import ERForest
import ERWires
import ERWitness
/-! A uniform lower-growth tail using a forest witness and the forced
absence of every edge from an explored ball to the next exterior. -/
namespace Gilbert.ERExpansion
open Gilbert.ERLaw Gilbert.ERForest Gilbert.ERWires Gilbert.ERWitness
open Gilbert.ERTilt Finset Real
open scoped Classical

variable {n : ℕ}
structure Rate (lam θ : ℝ) where
  ρ : ℝ
  α : ℝ
  c : ℝ
  gt : 1 < θ
  above : θ < ρ
  below : ρ < lam
  ap : 0 < α
  cp : 0 < c
  eq : c = (1-α)*(lam-ρ)-θ*log (lam/ρ)

theorem rate {lam θ : ℝ} (a : 1 < θ) (b : θ < lam) : Nonempty (Rate lam θ) := by
  let ρ := (θ+lam)/2
  let α := (1-θ/ρ)/2
  have x : θ < ρ := by unfold ρ; linarith
  have y : ρ < lam := by unfold ρ; linarith
  have r : 0 < ρ := by linarith
  have g : 0 < α := by
    unfold α
    have u := (div_lt_one r).mpr x
    linarith
  refine ⟨⟨ρ,α,_,a,x,y,g,?_,rfl⟩⟩
  have l := Real.log_le_sub_one_of_pos (div_pos (r.trans y) r)
  have k := mul_le_mul_of_nonneg_left l (show 0 ≤ θ by linarith)
  have h : θ*(lam/ρ-1) = (θ/ρ)*(lam-ρ) := by field_simp
  rw [h] at k
  have z : θ/ρ < 1-α := by unfold α at *; linarith
  exact sub_pos.mpr (k.trans_lt (mul_lt_mul_of_pos_right z (sub_pos.mpr y)))

variable {lam θ : ℝ} (R : Rate lam θ) (A : Finset (Fin n)) (r : ℕ) (T : ℝ)

def slow (b : SampleSpace n) :=
  T ≤ ((grow b A r).card:ℝ) ∧ ((grow b A (r+1)).card:ℝ) ≤ R.α*n ∧
    ((grow b A (r+1)).card:ℝ) ≤ θ*(grow b A r).card

noncomputable def outside (b : SampleSpace n) := wires (grow b A r) (grow b A (r+1))ᶜ

lemma witness : Witness (slow R A r T) (fun b => (grow b A (r+1)).card) (outside A r) := by
  constructor
  · intro b _
    apply missing
    intro x mx y my g
    apply mem_compl.mp my
    rw [grow,mem_filter]
    exact ⟨mem_univ _,Or.inr ⟨x,mx,g.symm⟩⟩
  · intro b m
    obtain ⟨S,l,t,e⟩ := forest b A (r+1)
    refine ⟨S,l,t,?_⟩
    intro c h u
    have a := e c h u r (by omega)
    have b' := e c h u (r+1) le_rfl
    simpa only [slow,outside,a,b',and_true] using m

lemma missing_count (b : SampleSpace n) :
    ((grow b A r).card:ℝ)*((n:ℝ)-(grow b A (r+1)).card) ≤ (outside A r b).card := by
  let X := grow b A (r+1)
  have a : Disjoint (grow b A r) Xᶜ := disjoint_left.mpr (fun _ g h => mem_compl.mp h (inc b A r g))
  have h := many _ _ a
  have l : X.card ≤ n := (card_le_univ X).trans_eq (Fintype.card_fin n)
  rw [card_compl,Fintype.card_fin] at h
  have k : ((grow b A r).card:ℝ)*((n-X.card:ℕ):ℝ) ≤ (outside A r b).card := by exact_mod_cast h
  rwa [Nat.cast_sub l] at k

lemma numerical {n x y z : ℝ} (p : 0 < n) (u : 0 ≤ x) (a : T ≤ x)
    (b : y ≤ R.α*n) (h : y ≤ θ*x) (g : x*(n-y) ≤ z) :
    y*log ((lam/n)/(R.ρ/n)) - z*(lam/n-R.ρ/n) ≤ -(R.c*T) := by
  have r : 0 < R.ρ := zero_lt_one.trans (R.gt.trans R.above)
  have k := R.below
  have v := Real.log_nonneg ((one_le_div r).mpr k.le)
  have e := mul_le_mul_of_nonneg_right h v
  have f : x*((1-R.α)*n) ≤ z :=
    (mul_le_mul_of_nonneg_left (by linarith) u).trans g
  have l := mul_le_mul_of_nonneg_right f
    (sub_nonneg.mpr (div_le_div_of_nonneg_right k.le p.le))
  rw [show x*((1-R.α)*n)*(lam/n-R.ρ/n)=x*((1-R.α)*(lam-R.ρ)) by field_simp] at l
  have d := mul_le_mul_of_nonneg_left a R.cp.le
  rw [R.eq] at d ⊢
  rw [div_div_div_cancel_right₀ p.ne']
  linarith only [l,d,e]

theorem failure (big : lam ≤ n) : risk lam (slow R A r T) ≤ exp (-(R.c*T)) := by
  have r0 : 0 < R.ρ := zero_lt_one.trans (R.gt.trans R.above)
  have h := r0.trans R.below
  have n0 := h.trans_le big
  have eq := exact_parameter h big
  apply comparison (q:=R.ρ/n) (witness R A r T) (by positivity)
    (by rw [eq]; exact (div_lt_div_iff_of_pos_right n0).mpr R.below)
  rintro b ⟨l,a,d⟩
  rw [eq]
  exact numerical R T n0 (by positivity) l a d (missing_count A r b)

end Gilbert.ERExpansion
#print axioms Gilbert.ERExpansion.failure
