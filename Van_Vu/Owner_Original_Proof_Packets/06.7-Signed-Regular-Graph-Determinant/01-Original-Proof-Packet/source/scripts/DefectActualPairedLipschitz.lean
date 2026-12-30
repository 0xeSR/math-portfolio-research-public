import scripts.DefectActualPairedCompletion
/-! Quantitative old-to-deleted stability with an explicit constant
independent of N, eta, and the particular marked vertices. Off-diagonal
and diagonal entries are treated with their actual (distinct) tree values. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualPairedCompletion
  Vu.DefectActualSimpleSwitchRatio Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualPairedLipschitz
variable {n N d : ℕ}
theorem tree_image (m h : ℂ) (ht : h*(1+m*h)=m):
    (T h*K₀ m h:M (I n))=h • 1:=by
  ext i j
  rw [T_mul]
  simp only [K₀,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap_eq_iff,swap_swap]
  by_cases he : i=j
  · subst j
    simp [swap_ne i,Ne.symm (swap_ne i)]
    linear_combination -ht
  · by_cases hs : i=Vu.DefectActualPairedEntryCap.swap j
    · subst i;simp [swap_ne j,Ne.symm (swap_ne j),swap_swap];ring
    · simp [he,hs,Vu.DefectActualPairedEntryCap.swap_eq_iff,swap_swap]
theorem literal_lipschitz (D K : M (I n)) (m h : ℂ) (ε : ℝ) (hn : n≤2)
    (hh : ‖h‖≤1) (hm : ‖m‖≤1) (ht : h*(1+m*h)=m) (hε : 0≤ε) (hc : ε≤1/16)
    (hD : D=K+K*Vu.DefectActualPairedEntryCap.J*D) (he : ∀i j,‖K i j-K₀ m h i j‖≤ε)
    (i j : I n) :
    ‖D i j-(h • (1:M (I n))) i j‖≤258*ε:=by
  let E:=K-K₀ m h
  let Z:=T h*E*Vu.DefectActualPairedEntryCap.J
  have hcap:=literal_cap D K m h hn hh hm ht hD (fun i j=>(he i j).trans hc)
  have hT:=precondition D K _ (T h) Vu.DefectActualPairedEntryCap.J hD (tree_precondition m h ht)
  have hd : D-h • (1:M (I n))=T h*E+Z*D:=by
    dsimp only [E,Z]
    rw [←tree_image m h ht]
    calc
      _=(T h*K+(T h*(K-K₀ m h)*Vu.DefectActualPairedEntryCap.J)*D)-T h*K₀ m h:=congrArg (·-T h*K₀ m h) hT
      _=T h*(K-K₀ m h)+(T h*(K-K₀ m h)*Vu.DefectActualPairedEntryCap.J)*D:=by
        simp only [Matrix.mul_sub];abel
  have hr (k l : I n) : ‖(T h*E : M (I n)) k l‖≤2*ε:=by
    rw [T_mul];refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hx:=mul_le_mul_of_nonneg_right hh (norm_nonneg (E (Vu.DefectActualPairedEntryCap.swap k) l))
    have h1 : ‖E k l‖≤ε:=he _ _
    have h2 : ‖E (Vu.DefectActualPairedEntryCap.swap k) l‖≤ε:=he _ _
    linarith
  have hz (k l : I n) : ‖Z k l‖≤2*ε:=by unfold Z;rw [mul_J];exact hr _ _
  have hs : ‖(Z*D) i j‖≤(Fintype.card (I n):ℝ)*(2*ε*32):=by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _:I n=>2*ε*32) ?_).trans_eq ?_)
    · intro k _;rw [norm_mul]
      exact mul_le_mul (hz i k) (hcap k j) (norm_nonneg _) (by positivity)
    · simp
  have hcard : (Fintype.card (I n):ℝ)≤4:=by
    simp only [I,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    exact_mod_cast (show n*2≤4 by omega)
  have h1:=mul_le_mul_of_nonneg_right hcard (show 0≤2*ε*32 by positivity)
  have hb:=congrArg (fun A:M (I n)=>A i j) hd
  change D i j-(h • (1:M (I n))) i j=(T h*E : M (I n)) i j+(Z*D) i j at hb
  rw [hb]
  refine (norm_add_le _ _).trans ?_
  linarith [hr i j]
theorem actual_cut_lipschitz (g : RegularGraph N d) (f : I n→Fin N) (η : ℝ) (hη : 0<η)
    (m h : ℂ) (ε : ℝ) (hn : n≤2) (hh : ‖h‖≤1) (hm : ‖m‖≤1)
    (ht : h*(1+m*h)=m) (hε : 0≤ε) (hc : ε≤1/16)
    (he : ∀ i j,‖(shifted g η)⁻¹ (f i) (f j)-K₀ m h i j‖≤ε) (i j : I n):
    ‖(shifted g η-bond f)⁻¹ (f i) (f j)-(if i=j then h else 0)‖≤258*ε:=by
  have hw:=literal_lipschitz (cut g f η) (old g f η) m h ε hn hh hm ht hε hc (cut_equation g f η hη)
    (by simpa only [old,Vu.DefectActualPairedCompletion.comp_apply] using he) i j
  simpa [cut,Vu.DefectActualPairedCompletion.comp_apply,Matrix.one_apply] using hw
#print axioms tree_image
#print axioms literal_lipschitz
#print axioms actual_cut_lipschitz
end Vu.DefectActualPairedLipschitz
