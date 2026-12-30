import QRRebuildSpectral
open Finset
namespace QRRebuild
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Data (ι : Type*) [Fintype ι] := E (ι×ι)

def op (g : Data ι) : E ι →ₗ[ℝ] E ι where
  toFun x := WithLp.toLp 2 (fun i=>∑ j,g (i,j)*x j)
  map_add' := by
    intro x y; ext i; change (∑ j,g (i,j)*(x j+y j))=(∑ j,g (i,j)*x j)+(∑ j,g (i,j)*y j)
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x; ext i; change (∑ j,g (i,j)*(c*x j))=c*(∑ j,g (i,j)*x j)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

@[simp] theorem op_apply (g : Data ι) (x : E ι) (i : ι) : (op g x) i=∑ j,g (i,j)*x j := rfl

theorem op_add (a b : Data ι) (x : E ι) : op (a+b) x=op a x+op b x := by
  ext i; simp [op_apply,PiLp.add_apply,add_mul,Finset.sum_add_distrib]

theorem op_smul (t : ℝ) (a : Data ι) (x : E ι) : op (t • a) x=t • op a x := by
  ext i; simp only [op_apply,PiLp.smul_apply,smul_eq_mul]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

def idData : Data ι := WithLp.toLp 2 (fun p=>if p.1=p.2 then 1 else 0)

theorem idData_norm_sq : ‖idData (ι:=ι)‖^2 = (Fintype.card ι:ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp [idData,ite_pow]

theorem op_id (x : E ι) : op idData x=x := by
  ext i; simp only [op_apply,idData,WithLp.ofLp_toLp,ite_mul,one_mul,zero_mul]; simp

def diagScale (ι : Type*) [Fintype ι] : ℝ := 1/Real.sqrt (Fintype.card ι:ℝ)
def idUnit : Data ι := diagScale ι • idData

theorem diagScale_pos [Nonempty ι] : 0<diagScale ι := by
  have hc : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold diagScale; positivity

theorem diagScale_le [Nonempty ι] : diagScale ι≤1 := by
  have hc : (1:ℝ)≤Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold diagScale
  have hs : 1≤Real.sqrt (Fintype.card ι:ℝ) := by simpa using Real.sqrt_le_sqrt hc
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem idUnit_norm [Nonempty ι] : ‖idUnit (ι:=ι)‖=1 := by
  have hn : ‖idData (ι:=ι)‖=Real.sqrt (Fintype.card ι:ℝ) := by
    have hs := Real.sq_sqrt (show (0:ℝ)≤Fintype.card ι by positivity)
    nlinarith [idData_norm_sq (ι:=ι),norm_nonneg (idData (ι:=ι)),Real.sqrt_nonneg (Fintype.card ι:ℝ)]
  unfold idUnit diagScale; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hn]; field_simp

theorem op_idUnit (x : E ι) : op (idUnit (ι:=ι)) x=diagScale ι • x := by simp [idUnit,op_smul,op_id]

def basisFirst (e0 : ι) : E ι := WithLp.toLp 2 (fun j=>if j=e0 then 1 else 0)

theorem basisFirst_norm (e0 : ι) : ‖basisFirst e0‖=1 := by
  have h : ‖basisFirst e0‖^2=1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [basisFirst,ite_pow]
  nlinarith [norm_nonneg (basisFirst e0)]

/-- The two opposite leading roots stay balanced in a thin identity-shift strip. -/
theorem shift_balanced (lam0 : ι→ℝ) (i j : ι) (hi : |lam0 i-1|≤1/16) (hj : |lam0 j+1|≤1/16)
    (hother : ∀ l,l≠i→l≠j→|lam0 l|≤1/2) (d t f : ℝ) (hd : 0<d) (hd1:d≤1)
    (hbal : d*f= -(lam0 i+lam0 j)/2) (N : ℕ) (ht : |t-f|≤1/(1000*(N+1:ℝ))) :
    let lam := fun l=>lam0 l+d*t
    let m := max (|lam i|) (|lam j|)
    (3/4:ℝ)≤lam i ∧ lam j≤ -3/4 ∧ 0<m ∧ (∀ l, |lam l|≤m) ∧
      m*(1-1/(8*(N+1:ℝ)))≤|lam i| ∧ m*(1-1/(8*(N+1:ℝ)))≤|lam j| := by
  have hN : 0<(N+1:ℝ) := by positivity
  have ht1 : |t-f|≤1/1000 := ht.trans (by apply one_div_le_one_div_of_le (by norm_num); nlinarith [Nat.cast_nonneg (α:=ℝ) N])
  have hdf : |d*f|≤1/16 := by
    rw [hbal,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hs := abs_add_le (lam0 i-1) (lam0 j+1)
    rw [show lam0 i-1+(lam0 j+1)=lam0 i+lam0 j by ring] at hs
    linarith
  have hdtf : |d*(t-f)|≤1/(1000*(N+1:ℝ)) := by
    rw [abs_mul,abs_of_pos hd]; exact (mul_le_mul_of_nonneg_left ht hd.le).trans (by nlinarith [show 0≤1/(1000*(N+1:ℝ)) by positivity])
  have hdt : |d*t|≤1/8 := by
    have hs := abs_add_le (d*f) (d*(t-f)); rw [show d*f+d*(t-f)=d*t by ring] at hs
    have hdtf' : |d*(t-f)|≤1/1000 := hdtf.trans (by apply one_div_le_one_div_of_le (by norm_num); nlinarith [Nat.cast_nonneg (α:=ℝ) N])
    linarith
  let lam := fun l=>lam0 l+d*t
  let m := max (|lam i|) (|lam j|)
  change (3/4:ℝ)≤lam i ∧ lam j≤ -3/4 ∧ 0<m ∧ (∀ l, |lam l|≤m) ∧
      m*(1-1/(8*(N+1:ℝ)))≤|lam i| ∧ m*(1-1/(8*(N+1:ℝ)))≤|lam j|
  have hli : (3/4:ℝ)≤lam i := by dsimp [lam]; linarith [(abs_le.mp hi).1,(abs_le.mp hdt).1]
  have hlj : lam j≤ -3/4 := by dsimp [lam]; linarith [(abs_le.mp hj).2,(abs_le.mp hdt).2]
  have hm : (3/4:ℝ)≤m := hli.trans ((le_abs_self _).trans (le_max_left _ _))
  have hmax : ∀ l, |lam l|≤m := by
    intro l; by_cases hli':l=i
    · subst l; exact le_max_left _ _
    by_cases hlj':l=j
    · subst l; exact le_max_right _ _
    have h := abs_add_le (lam0 l) (d*t)
    change |lam0 l+d*t|≤m
    linarith [hother l hli' hlj']
  have hs : |lam i+lam j|≤1/(500*(N+1:ℝ)) := by
    have he : lam i+lam j=2*(d*(t-f)) := by dsimp [lam]; linarith [hbal,show d*(t-f)=d*t-d*f by ring]
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*(1/(1000*(N+1:ℝ))) := mul_le_mul_of_nonneg_left hdtf (by norm_num)
      _ = _ := by field_simp <;> norm_num
  have hgap : |(|lam i|-|lam j|)|≤m/(8*(N+1:ℝ)) := by
    rw [abs_of_nonneg (by linarith : 0≤lam i),abs_of_nonpos (by linarith : lam j≤0),sub_neg_eq_add]
    apply hs.trans
    rw [show 1/(500*(N+1:ℝ))=(1/500)/(N+1:ℝ) by field_simp,show m/(8*(N+1:ℝ))=(m/8)/(N+1:ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  refine ⟨hli,hlj,by linarith,hmax,?_,?_⟩
  · have hleft : m-|lam i|≤|(|lam i|-|lam j|)| := by
      unfold m; rcases le_total |lam i| |lam j| with h|h
      · rw [max_eq_right h,abs_of_nonpos (by linarith : |lam i|-|lam j|≤0)]; linarith
      · rw [max_eq_left h,sub_self]; exact abs_nonneg _
    have hh := hleft.trans hgap
    rw [mul_sub,mul_one,mul_one_div]; linarith
  · have hright : m-|lam j|≤|(|lam i|-|lam j|)| := by
      unfold m; rcases le_total |lam i| |lam j| with h|h
      · rw [max_eq_right h,sub_self]; exact abs_nonneg _
      · rw [max_eq_left h]; exact le_abs_self _
    have hh := hright.trans hgap
    rw [mul_sub,mul_one,mul_one_div]; linarith

#print axioms idUnit_norm
#print axioms op_idUnit
#print axioms shift_balanced
end
end QRRebuild
