import SpielmanCL004Projection
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Conn (V : Type*) (d : ℕ) where
  w : V→V→ℝ
  nonneg : ∀ i j,0≤w i j
  symm : ∀ i j,w i j=w j i
  R : V→V→(E d ≃ₗᵢ[ℝ] E d)

def deg (G : Conn V d) (i : V) : ℝ := ∑ j,G.w i j
def vol (G : Conn V d) : ℝ := ∑ i,deg G i
def mass (G : Conn V d) (x : V→E d) : ℝ := ∑ i, deg G i*‖x i‖^2
def energy (G : Conn V d) (x : V→E d) : ℝ := ∑ i,∑ j,G.w i j*‖x i-G.R i j (x j)‖^2
def scalarEnergy (G : Conn V d) (f : V→ℝ) : ℝ := ∑ i,∑ j,G.w i j*(f i-f j)^2
def mean (G : Conn V d) (f : V→ℝ) : ℝ := (∑ i,deg G i*f i)/vol G
def variance (G : Conn V d) (f : V→ℝ) : ℝ := ∑ i,deg G i*(f i-mean G f)^2
def Poincare (G : Conn V d) (γ : ℝ) : Prop := ∀ f : V→ℝ, γ*variance G f≤scalarEnergy G f

lemma deg_nonneg (G : Conn V d) (i : V) : 0≤deg G i := sum_nonneg fun j _=>G.nonneg i j
lemma mass_nonneg (G : Conn V d) (x : V→E d) : 0≤mass G x := sum_nonneg fun i _=>mul_nonneg (deg_nonneg G i) (sq_nonneg _)
lemma energy_nonneg (G : Conn V d) (x : V→E d) : 0≤energy G x := sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (G.nonneg i j) (sq_nonneg _)

lemma edge_left_sum (G : Conn V d) (f : V→ℝ) :
    ∑ i,∑ j,G.w i j*f i = ∑ i,deg G i*f i := by
  simp [deg,sum_mul]

lemma edge_right_sum (G : Conn V d) (f : V→ℝ) :
    ∑ i,∑ j,G.w i j*f j = ∑ i,deg G i*f i := by
  rw [sum_comm]
  simp_rw [G.symm]
  exact edge_left_sum G f

lemma scalar_norm_energy (G : Conn V d) (x : V→E d) :
    scalarEnergy G (fun i=>‖x i‖)≤energy G x := by
  unfold scalarEnergy energy
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (G.nonneg i j)
  have h := abs_norm_sub_norm_le (x i) (G.R i j (x j))
  rw [LinearIsometryEquiv.norm_map] at h
  calc
    _ = |‖x i‖-‖x j‖|^2 := by rw [sq_abs]
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h 2

lemma mean_identity (G : Conn V d) (f : V→ℝ) (hvol:0<vol G) :
    ∑ i,deg G i*f i = vol G*mean G f := by
  unfold mean
  field_simp

lemma variance_identity (G : Conn V d) (f : V→ℝ) (hvol:0<vol G) :
    variance G f = (∑ i,deg G i*(f i)^2)-vol G*(mean G f)^2 := by
  unfold variance
  have he (i : V) : deg G i*(f i-mean G f)^2 = deg G i*(f i)^2
      -2*mean G f*(deg G i*f i)+deg G i*(mean G f)^2 := by ring
  simp_rw [he,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,mean_identity G f hvol]
  change _ = _
  unfold vol
  ring

lemma normalized_error (G : Conn V d) (x u : V→E d) (γ : ℝ) (hγ:0<γ)
    (hvol:0<vol G) (hp:Poincare G γ) (hm:mass G x=vol G)
    (hu:∀ i,‖u i‖=1) (hxu:∀ i,x i=‖x i‖ • u i) :
    ∑ i,deg G i*‖u i-x i‖^2 ≤ 2*energy G x/γ := by
  let f : V→ℝ := fun i=>‖x i‖
  let a := mean G f
  have ha0 : 0≤a := div_nonneg (sum_nonneg fun i _=>mul_nonneg (deg_nonneg G i) (norm_nonneg _)) hvol.le
  have hvar : variance G f=vol G*(1-a^2) := by
    rw [variance_identity G f hvol]
    change mass G x - vol G*a^2 = _
    rw [hm]; ring
  have hv0 : 0≤variance G f := sum_nonneg fun i _=>mul_nonneg (deg_nonneg G i) (sq_nonneg _)
  have ha1 : a≤1 := by
    have h : 0≤1-a^2 := nonneg_of_mul_nonneg_right (hvar ▸ hv0) hvol
    nlinarith
  have hdist (i : V) : ‖u i-x i‖^2=(1-f i)^2 := by
    rw [show u i-x i=(1-f i) • u i by rw [sub_smul,one_smul]; exact congrArg (u i-·) (hxu i)]
    rw [norm_smul,hu, mul_one,Real.norm_eq_abs,sq_abs]
  have he : (∑ i,deg G i*(1-f i)^2)=2*vol G*(1-a) := by
    have h (i : V) : deg G i*(1-f i)^2=deg G i-2*(deg G i*f i)+deg G i*(f i)^2 := by ring
    simp_rw [h,sum_add_distrib,sum_sub_distrib,←mul_sum,mean_identity G f hvol]
    change vol G-2*(vol G*a)+mass G x=_
    rw [hm]; ring
  have hh := (hp f).trans (scalar_norm_energy G x)
  simp_rw [hdist]
  rw [he]
  apply (le_div_iff₀ hγ).mpr
  have hsmall : 2*vol G*(1-a)≤2*variance G f := by
    rw [hvar]
    have hdiff : 0≤a*(1-a) := mul_nonneg ha0 (sub_nonneg.mpr ha1)
    nlinarith [mul_nonneg hvol.le hdiff]
  calc
    _ ≤ (2*variance G f)*γ := mul_le_mul_of_nonneg_right hsmall hγ.le
    _ ≤ _ := by linarith

lemma norm_three_sq (a b c : E d) :
    ‖a+b+c‖^2≤3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have h := (norm_add_le (a+b) c).trans (add_le_add_left (norm_add_le a b) _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)])

theorem normalization_energy (G : Conn V d) (x u : V→E d) (γ : ℝ) (hγ:0<γ)
    (hvol:0<vol G) (hp:Poincare G γ) (hm:mass G x=vol G)
    (hu:∀ i,‖u i‖=1) (hxu:∀ i,x i=‖x i‖ • u i) :
    energy G u≤(3+12/γ)*energy G x := by
  have h := normalized_error G x u γ hγ hvol hp hm hu hxu
  have hpw (i j : V) : ‖u i-G.R i j (u j)‖^2 ≤
      3*(‖u i-x i‖^2+‖x i-G.R i j (x j)‖^2+‖u j-x j‖^2) := by
    have he : u i-G.R i j (u j) =
        (u i-x i)+(x i-G.R i j (x j))+G.R i j (x j-u j) := by rw [map_sub]; abel
    rw [he]
    have h := norm_three_sq (u i-x i) (x i-G.R i j (x j)) (G.R i j (x j-u j))
    rw [LinearIsometryEquiv.norm_map,norm_sub_rev (x j) (u j)] at h
    exact h
  have hb : energy G u≤3*(2*∑ i,deg G i*‖u i-x i‖^2)+3*energy G x := by
    unfold energy
    calc
      _ ≤ ∑ i,∑ j,G.w i j*(3*(‖u i-x i‖^2+‖x i-G.R i j (x j)‖^2+‖u j-x j‖^2)) := by
        apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (hpw i j) (G.nonneg i j)
      _ = ∑ i,∑ j, (3*(G.w i j*‖u i-x i‖^2)+3*(G.w i j*‖x i-G.R i j (x j)‖^2)+3*(G.w i j*‖u j-x j‖^2)) := by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _
        ring
      _ = 3*(∑ i,∑ j,G.w i j*‖u i-x i‖^2)+3*(∑ i,∑ j,G.w i j*‖x i-G.R i j (x j)‖^2)+3*(∑ i,∑ j,G.w i j*‖u j-x j‖^2) := by
        simp only [sum_add_distrib,←mul_sum]
      _ = _ := by rw [edge_left_sum,edge_right_sum]; ring
  have h' : 3*(2*∑ i,deg G i*‖u i-x i‖^2)+3*energy G x ≤
      3*(2*(2*energy G x/γ))+3*energy G x := by gcongr
  refine hb.trans (h'.trans_eq ?_)
  ring

end
end CL004Recovery
#print axioms CL004Recovery.normalized_error
#print axioms CL004Recovery.normalization_energy
