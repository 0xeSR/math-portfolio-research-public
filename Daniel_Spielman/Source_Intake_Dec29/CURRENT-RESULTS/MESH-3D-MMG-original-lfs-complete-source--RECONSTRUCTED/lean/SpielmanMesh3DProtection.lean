import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
open Finset
namespace Mesh3DProtection

abbrev V := EuclideanSpace ℝ (Fin 3)

def xPoint (x y : ℝ) : V := WithLp.toLp 2 ![x,y,0]

def edge (y : ℝ) : Set V := {v | ∃ x : ℝ, 0≤x ∧ x≤1 ∧ v=xPoint x y}

@[simp] theorem xPoint_first (x y : ℝ) : xPoint x y 0=x := rfl
@[simp] theorem xPoint_second (x y : ℝ) : xPoint x y 1=y := rfl

theorem across_dist (x d : ℝ) (hd : 0≤d) :
    ‖xPoint x d-xPoint x 0‖=d := by
  have h : xPoint x d-xPoint x 0=EuclideanSpace.single 1 d := by
    ext i
    fin_cases i <;> simp [xPoint,EuclideanSpace.single_apply]
  rw [h,EuclideanSpace.norm_single,Real.norm_of_nonneg hd]

/-- Protecting balls satisfying the two necessary source conditions:
each edge is covered (i); any ball meeting a face is centered in that
face (iv). All center-points are retained in output, as in §2.3. -/
def protective (d : ℝ) (P : Finset V) (radius : V→ℝ) : Prop :=
  (∀ c∈P, 0≤radius c) ∧
  (∀ y : ℝ, (y=0 ∨ y=d) → ∀ v∈edge y,∃ c∈P,‖v-c‖≤radius c) ∧
  (∀ y : ℝ, (y=0 ∨ y=d) → ∀ c∈P,∀ v∈edge y,‖v-c‖≤radius c→c∈edge y)

/-- A ball meeting the first edge has radius strictly less than the distance
between the parallel edges, independently of ball-selection choices. -/
theorem radius_small {d : ℝ} (hd : 0<d) {P : Finset V} {radius : V→ℝ}
    (hp : protective d P radius) {c v : V} (hc : c∈P)
    (hv : v∈edge 0) (hvc : ‖v-c‖≤radius c) : radius c<d := by
  obtain ⟨x,hx,hx1,hcx⟩ := hp.2.2 0 (Or.inl rfl) c hc v hv hvc
  by_contra! hlarge
  have hvd : xPoint x d ∈ edge d := ⟨x,hx,hx1,rfl⟩
  have hcball : ‖xPoint x d-c‖≤radius c := by
    simpa [hcx,across_dist x d hd.le] using hlarge
  obtain ⟨z,_,_,hcz⟩ := hp.2.2 d (Or.inr rfl) c hc (xPoint x d) hvd hcball
  have h := congrArg (fun w : V => w 1) (hcx.symm.trans hcz)
  simp at h
  linarith

/-- For fixed input geometry except separation d, a collection of protecting
balls must have arbitrarily many distinct centers. In fact, for
d=1/(4(N+1)), N+1 equally spaced samples cannot share a ball. -/
theorem many_centers (N : ℕ) (P : Finset V) (radius : V→ℝ)
    (hp : protective (1/(4*(N+1:ℝ))) P radius) : N+1≤P.card := by
  let d : ℝ := 1/(4*(N+1:ℝ))
  have hd : 0<d := by dsimp [d]; positivity
  let v (i : Fin (N+1)) : V := xPoint ((i:ℕ)/(N+1:ℝ)) 0
  have hve (i : Fin (N+1)) : v i∈edge 0 := by
    refine ⟨(i:ℕ)/(N+1:ℝ),by positivity,?_,rfl⟩
    apply (div_le_one (by positivity)).2
    exact_mod_cast i.isLt.le
  choose c hc hdist using fun i => hp.2.1 0 (Or.inl rfl) (v i) (hve i)
  have hcsmall (i : Fin (N+1)) := radius_small hd hp (hc i) (hve i) (hdist i)
  let f (i : Fin (N+1)) : {c // c∈P} := ⟨c i,hc i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq : c i=c j := congrArg Subtype.val hij
    by_contra hne
    have htri := norm_add_le (v i-c i) (c j-v j)
    rw [←heq,sub_add_sub_cancel,norm_sub_rev (c i) (v j)] at htri
    have ht : ‖v i-v j‖<2*d := by
      have hj := hdist j
      rw [←heq] at hj
      linarith [hdist i,hj,hcsmall i]
    have hcoord := PiLp.norm_apply_le (v i-v j) 0
    change ‖v i 0-v j 0‖≤‖v i-v j‖ at hcoord
    simp only [v,xPoint_first,Real.norm_eq_abs] at hcoord
    have hdiff : 1≤|((i:ℕ):ℝ)-((j:ℕ):ℝ)| := by
      rcases lt_or_gt_of_ne (show (i:ℕ)≠(j:ℕ) from fun h => hne (Fin.ext h)) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le : ((i:ℕ):ℝ) ≤ ((j:ℕ):ℝ)))]
        have hr : ((i:ℕ):ℝ)+1≤((j:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le : ((j:ℕ):ℝ) ≤ ((i:ℕ):ℝ)))]
        have hr : ((j:ℕ):ℝ)+1≤((i:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
    rw [←sub_div,abs_div,abs_of_pos (by positivity : 0<(N+1:ℝ))] at hcoord
    have hh := div_le_div_of_nonneg_right hdiff (by positivity : 0≤(N+1:ℝ))
    have hlt : 1/(N+1:ℝ)<2*d := lt_of_le_of_lt (hh.trans hcoord) ht
    dsimp [d] at hlt
    have hn : (N+1:ℝ)≠0 := by positivity
    field_simp at hlt
    linarith
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem no_input_size_cap (C : ℕ) :
    ∃ d>0, ∀ P : Finset V, ∀ radius : V→ℝ, protective d P radius → C<P.card := by
  refine ⟨1/(4*(C+1:ℝ)),by positivity,?_⟩
  intro P radius hp
  exact many_centers C P radius hp

#print axioms radius_small
#print axioms many_centers
#print axioms no_input_size_cap
end Mesh3DProtection
