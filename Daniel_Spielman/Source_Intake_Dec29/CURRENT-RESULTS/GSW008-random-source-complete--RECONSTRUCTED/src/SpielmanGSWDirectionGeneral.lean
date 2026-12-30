import SpielmanGSWProjectionPotential
open Finset Submodule
open scoped InnerProductSpace
namespace SpielmanGSWGeneral
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

def spanOf (b : Fin n → E) (A : Finset (Fin n)) : Submodule ℝ E :=
  Submodule.span ℝ (b '' (A : Set (Fin n)))

lemma spanOf_mono (b : Fin n → E) {A C : Finset (Fin n)} (h : A⊆C) :
    spanOf b A ≤ spanOf b C := Submodule.span_mono (Set.image_mono h)

lemma mem_spanOf (b : Fin n → E) {A : Finset (Fin n)} {i : Fin n} (hi : i∈A) :
    b i ∈ spanOf b A := Submodule.subset_span ⟨i,hi,rfl⟩

def disc (b : Fin n → E) (u : Fin n → ℝ) : E :=
  ∑ i, u i • b i

lemma disc_add (b : Fin n → E) (u v : Fin n → ℝ) :
    disc b (fun i => u i+v i)=disc b u+disc b v := by
  unfold disc
  simp [add_smul,Finset.sum_add_distrib]

lemma disc_sub (b : Fin n → E) (u v : Fin n → ℝ) :
    disc b (fun i => u i-v i)=disc b u-disc b v := by
  unfold disc
  simp [sub_smul,Finset.sum_sub_distrib]

lemma disc_smul (b : Fin n → E) (u : Fin n → ℝ) (a : ℝ) :
    disc b (fun i => a*u i)=a • disc b u := by
  unfold disc
  simp [mul_smul,Finset.smul_sum]

lemma disc_zero (b : Fin n → E) : disc b (fun _=>0) = 0 := by simp [disc]

lemma disc_mem (b : Fin n → E) (A : Finset (Fin n)) (u : Fin n → ℝ)
    (hu : ∀ i, i∉A → u i=0) : disc b u ∈ spanOf b A := by
  unfold disc
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i∈A
  · exact Submodule.smul_mem _ _ (mem_spanOf b hi)
  · simp [hu i hi]

def residual (b : Fin n → E) (A : Finset (Fin n)) (p : Fin n) : E :=
  b p-(spanOf b (A.erase p)).starProjection (b p)

lemma residual_mem (b : Fin n → E) {A : Finset (Fin n)} {p : Fin n} (hp : p∈A) :
    residual b A p ∈ spanOf b A := by
  unfold residual
  exact Submodule.sub_mem _ (mem_spanOf b hp)
    (spanOf_mono b (Finset.erase_subset _ _) (Submodule.starProjection_apply_mem _ _))

lemma residual_ortho (b : Fin n → E) (A : Finset (Fin n)) (p : Fin n) :
    residual b A p ∈ (spanOf b (A.erase p))ᗮ := Submodule.sub_starProjection_mem_orthogonal _

lemma residual_norm_le (b : Fin n → E) (A : Finset (Fin n)) (p : Fin n) :
    ‖residual b A p‖ ≤ ‖b p‖ := by
  rw [residual,← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ _

def DirectionValid (b : Fin n → E) (A : Finset (Fin n)) (p : Fin n) (u : Fin n → ℝ) : Prop :=
  u p=1 ∧ (∀ i, i∉A → u i=0) ∧ disc b u=residual b A p

lemma extend_coeff_sum (b : Fin n → E) (S : Finset (Fin n)) (c : S → ℝ) :
    (∑ i : Fin n, (if h:i∈S then c ⟨i,h⟩ else 0) • b i) = ∑ i : S, c i • b i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun i => i∈S)]
  have h1 : Finset.univ.filter (fun i : Fin n => i∈S)=S := by ext i; simp
  rw [h1]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i∉S),
      (if h:i∈S then c ⟨i,h⟩ else 0) • b i)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [(Finset.mem_filter.mp hi).2]
  rw [h2,add_zero]
  rw [← S.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hi]

theorem direction_exists (b : Fin n → E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A) :
    ∃ u, DirectionValid b A p u := by
  classical
  let S := A.erase p
  have hm : (spanOf b S).starProjection (b p) ∈ spanOf b S := Submodule.starProjection_apply_mem _ _
  obtain ⟨c,hc⟩ := (Fintype.mem_span_image_iff_exists_fun (R:=ℝ) (v:=b)
    (s:=(S : Set (Fin n)))).mp hm
  let u : Fin n → ℝ := fun i => (if i=p then 1 else 0) - (if h:i∈S then c ⟨i,h⟩ else 0)
  refine ⟨u,?_,?_,?_⟩
  · simp [u,S]
  · intro i hi
    have hip : i≠p := fun h => hi (h ▸ hp)
    simp [u,S,hi,hip]
  · unfold disc residual
    simp only [u,sub_smul,Finset.sum_sub_distrib]
    have h0 : (∑ i : Fin n, (if i=p then (1:ℝ) else 0) • b i)=b p := by
      simp [ite_smul]
    rw [h0,extend_coeff_sum]
    exact congrArg (fun x : E => b p-x) hc

/-- Actual direction selected by minimizing squared augmented discrepancy.
Its existence is established by the residual projection construction. -/
def direction (b : Fin n → E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A) : Fin n → ℝ :=
  Classical.choose (direction_exists b A p hp)

lemma direction_valid (b : Fin n → E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A) :
    DirectionValid b A p (direction b A p hp) := Classical.choose_spec (direction_exists b A p hp)

theorem direction_minimizes (b : Fin n → E) {A : Finset (Fin n)} {p : Fin n}
    {u : Fin n → ℝ} (hu : DirectionValid b A p u) (w : Fin n → ℝ)
    (hwp : w p=1) (hw : ∀ i, i∉A → w i=0) :
    ‖disc b u‖^2 ≤ ‖disc b w‖^2 := by
  let r := disc b (fun i => w i-u i)
  have hr : r ∈ spanOf b (A.erase p) := by
    apply disc_mem
    intro i hi
    by_cases hip : i=p
    · subst i
      simp [hwp,hu.1]
    · have hA : i∉A := fun hiA => hi (Finset.mem_erase.mpr ⟨hip,hiA⟩)
      simp [hw i hA,hu.2.1 i hA]
  have hor : ⟪r,disc b u⟫_ℝ=0 := by
    rw [hu.2.2]
    exact residual_ortho b A p _ hr
  have he : r+disc b u=disc b w := by
    unfold r
    rw [disc_sub,sub_add_cancel]
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hor
  rw [he] at hnorm
  nlinarith [sq_nonneg ‖r‖]

theorem direction_discrepancy_bound (b : Fin n → E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A)
    (V : Finset (Fin n)) (hAV : A⊆V) (v : E) (hb : ‖b p‖≤1) :
    ⟪disc b (direction b A p hp),v⟫_ℝ^2 ≤ energy (spanOf b V) v-energy (spanOf b (A.erase p)) v := by
  rw [(direction_valid b A p hp).2.2]
  exact direction_energy_bound (spanOf_mono b ((Finset.erase_subset _ _).trans hAV)) v _
    (spanOf_mono b hAV (residual_mem b hp)) (residual_ortho b A p)
    ((residual_norm_le b A p).trans hb)

#print axioms direction_exists
#print axioms direction_minimizes
#print axioms direction_discrepancy_bound
end
end SpielmanGSWGeneral
