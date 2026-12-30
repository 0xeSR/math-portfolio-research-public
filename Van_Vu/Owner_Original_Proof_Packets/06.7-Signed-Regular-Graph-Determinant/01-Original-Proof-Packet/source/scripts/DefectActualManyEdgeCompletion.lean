import scripts.DefectActualPairedLipschitz
import scripts.DefectActualRootInverseCap
/-! Simultaneous remote-edge deletion, for any fixed number of independent
marks, with deterministic stability from old-graph entries. Includes
the physical restriction to a punctured root set. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualPairedLipschitz
namespace Vu.DefectActualManyEdgeCompletion
variable {n N d : ℕ}
local notation "J₀" => Vu.DefectActualPairedEntryCap.J
theorem many_stability (D K : M (I n)) (m h : ℂ) (ε : ℝ) (hh : ‖h‖≤1)
    (ht : h*(1+m*h)=m) (_hε : 0≤ε) (hc : (Fintype.card (I n):ℝ)*(2*ε)≤1/2)
    (hD : D=K+K*J₀*D) (he : ∀i j,‖K i j-K₀ m h i j‖≤ε) (i j : I n) :
    ‖D i j-(h • (1:M (I n))) i j‖≤8*(Fintype.card (I n):ℝ)*ε:=by
  let E:=K-K₀ m h
  let Z:=T h*E*J₀
  let A:=h • (1:M (I n))
  have hT:=precondition D K _ (T h) J₀ hD (tree_precondition m h ht)
  have law : D-A=(T h*E+Z*A)+Z*(D-A):=by
    calc
      D-A=(T h*K+Z*D)-T h*K₀ m h:=by rw [tree_image m h ht]; exact congrArg (·-A) hT
      _=T h*E+Z*A+Z*(D-A):=by dsimp only [E];rw [Matrix.mul_sub,Matrix.mul_sub];abel
  have hr (k l : I n) : ‖(T h*E : M (I n)) k l‖≤2*ε:=by
    rw [T_mul];refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hx:=mul_le_mul_of_nonneg_right hh (norm_nonneg (E (Vu.DefectActualPairedEntryCap.swap k) l))
    have h1 : ‖E k l‖≤ε:=he _ _
    have h2 : ‖E (Vu.DefectActualPairedEntryCap.swap k) l‖≤ε:=he _ _
    linarith
  have hz (k l : I n) : ‖Z k l‖≤2*ε:=by unfold Z;rw [mul_J];exact hr _ _
  have hu (k : I n) : ‖(T h*E+Z*A : M (I n)) k j‖≤4*ε:=by
    simp only [A,Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hx:=mul_le_mul_of_nonneg_right hh (norm_nonneg (Z k j))
    linarith [hr k j,hz k j]
  exact (mass_bound (D-A) _ Z law i j (4*ε) (2*ε) hu hz hc).trans_eq (by ring)

section Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
def sel (f : I n→V) : Matrix V (I n) ℂ:=fun v i=>if v=f i then 1 else 0
def edges (f : I n→V) : M V:=((sel f)*J₀ : Matrix V (I n) ℂ)*(sel f).transpose
def box (f : I n→V) (A:M V):M (I n):=(sel f).transpose*A*(sel f)
theorem box_entry (f : I n→V) (A:M V) (i j:I n): box f A i j=A (f i) (f j):=by
  simp only [box,Matrix.mul_apply,Matrix.transpose_apply,sel,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one,Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem actual_equation (H:M V) (hH : H.IsHermitian) (z : ℂ) (hz : 0<z.im) (f : I n→V) :
    box f (green (H-edges f) z)=box f (green H z)+box f (green H z)*J₀*box f (green (H-edges f) z):=by
  have hm : (sel f)ᴴ=(sel f).transpose:=by ext i j;simp [Matrix.conjTranspose_apply,sel]
  have hJ : (J₀:M (I n)).IsHermitian:=by
    ext i j
    by_cases he : swap i=j
    · have hh : swap j=i:=by rw [←he,swap_swap]
      simp [Matrix.conjTranspose_apply,Vu.DefectActualPairedEntryCap.J,he,hh]
    · have hh : swap j≠i:=fun h=>he ((swap_eq_iff j i).mp h).symm
      simp [Matrix.conjTranspose_apply,Vu.DefectActualPairedEntryCap.J,he,hh]
  have hb : (edges f).IsHermitian:=by
    have hh:=isHermitian_mul_mul_conjTranspose (sel f) hJ
    rwa [hm] at hh
  have hs : spectralMatrix (H-edges f) z=spectralMatrix H z-edges f:=by unfold spectralMatrix;abel
  have he:=Vu.CompressedGreenUpdate.resolvent_left_explicit (spectralMatrix H z) (-edges f)
    (green H z) (green (H-edges f) z)
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (spectralMatrix_isUnit H hH z hz)))
    (by rw [←sub_eq_add_neg,←hs];exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (spectralMatrix_isUnit _ (hH.sub hb) z hz)))
  rw [Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add] at he
  simpa only [box,edges,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] using
    congrArg (fun A:M V=>(sel f).transpose*A*(sel f)) he

theorem actual_many_cut (H:M V) (hH : H.IsHermitian) (z : ℂ) (hz : 0<z.im) (f:I n→V)
    (m h : ℂ) (ε : ℝ) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m) (hε : 0≤ε)
    (hc : (Fintype.card (I n):ℝ)*(2*ε)≤1/2)
    (he : ∀i j,‖green H z (f i) (f j)-K₀ m h i j‖≤ε) (i j:I n):
    ‖green (H-edges f) z (f i) (f j)-(if i=j then h else 0)‖≤8*(Fintype.card (I n):ℝ)*ε:=by
  have hx:=many_stability _ _ m h ε hh ht hε hc (actual_equation H hH z hz f)
    (by simpa only [box_entry] using he) i j
  simpa [box_entry,Matrix.one_apply] using hx
end Physical
#print axioms many_stability
#print axioms actual_equation
#print axioms actual_many_cut
end Vu.DefectActualManyEdgeCompletion
