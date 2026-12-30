import SpielmanC24SpectrumRecovered
import SpielmanC24RankTwoRecovered
open Matrix Finset
open scoped InnerProductSpace
namespace C24Recovered
open SmoothedGaussian DiagonalGap
abbrev DIdx (m n:ℕ) := (Fin m ⊕ Fin n) ⊕ Fin 1

def dEquiv (m n:ℕ) : DIdx m n ≃ Fin (m+n+1) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv

def L {m n:ℕ} (i:Fin m) : Fin (m+n+1) := dEquiv m n (Sum.inl (Sum.inl i))
def R {m n:ℕ} (j:Fin n) : Fin (m+n+1) := dEquiv m n (Sum.inl (Sum.inr j))
def Z (m n:ℕ) (k:Fin 1) : Fin (m+n+1) := dEquiv m n (Sum.inr k)

lemma L_inj {m n:ℕ} : Function.Injective (L (n:=n) (m:=m)) := by intro i j h; exact Sum.inl.inj (Sum.inl.inj ((dEquiv m n).injective h))
lemma R_inj {m n:ℕ} : Function.Injective (R (m:=m) (n:=n)) := by intro i j h; exact Sum.inr.inj (Sum.inl.inj ((dEquiv m n).injective h))
lemma LR_ne {m n:ℕ} (i:Fin m) (j:Fin n) : L i≠R j := by intro h; cases Sum.inl.inj ((dEquiv m n).injective h)
lemma LZ_ne {m n:ℕ} (i:Fin m) (k:Fin 1) : L (n:=n) i≠Z m n k := by intro h; cases (dEquiv m n).injective h
lemma RZ_ne {m n:ℕ} (j:Fin n) (k:Fin 1) : R (m:=m) j≠Z m n k := by intro h; cases (dEquiv m n).injective h

@[simp] lemma dEquiv_symm_L (m n:ℕ)(i:Fin m) : (dEquiv m n).symm (L (n:=n) i)=Sum.inl (Sum.inl i):=(dEquiv m n).symm_apply_apply _
@[simp] lemma dEquiv_symm_R (m n:ℕ)(j:Fin n) : (dEquiv m n).symm (R (m:=m) j)=Sum.inl (Sum.inr j):=(dEquiv m n).symm_apply_apply _
@[simp] lemma dEquiv_symm_Z (m n:ℕ)(k:Fin 1) : (dEquiv m n).symm (Z m n k)=Sum.inr k:=(dEquiv m n).symm_apply_apply _

def rawD {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) : DIdx m n→DIdx m n→ℝ
  | Sum.inl (Sum.inl i),Sum.inl (Sum.inr j)=>A i j
  | Sum.inl (Sum.inr j),Sum.inl (Sum.inl i)=>A i j
  | _,_=>0

def dilation {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin (m+n+1)) (Fin (m+n+1)) ℝ :=
  fun i j=>rawD A ((dEquiv m n).symm i) ((dEquiv m n).symm j)

lemma dilation_symmetric {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) : (dilation A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,dilation]
  rcases h:(dEquiv m n).symm i with (a|z)
  · rcases a with (a|a) <;> rcases k:(dEquiv m n).symm j with (c|y) <;> (try rcases c with (c|c)) <;> rfl
  · rcases k:(dEquiv m n).symm j with (c|y) <;> (try rcases c with (c|c)) <;> rfl

lemma dLeft {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (z:W (m+n+1)) (i:Fin m) :
    applyMat (dilation A) z (L i)=∑ j:Fin n,A i j*z (R j) := by
  change (Matrix.toEuclideanCLM (n:=Fin (m+n+1)) (𝕜:=ℝ) (dilation A) z).ofLp (L i)=_
  rw [Matrix.ofLp_toEuclideanCLM]
  change (∑ k,dilation A (L i) k*z k)=_
  rw [←(dEquiv m n).sum_comp (fun k=>dilation A (L i) k*z k)]
  simp [Fintype.sum_sum_type,dilation,rawD,L,R,Z]

lemma dRight {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (z:W (m+n+1)) (j:Fin n) :
    applyMat (dilation A) z (R j)=∑ i:Fin m,A i j*z (L i) := by
  change (Matrix.toEuclideanCLM (n:=Fin (m+n+1)) (𝕜:=ℝ) (dilation A) z).ofLp (R j)=_
  rw [Matrix.ofLp_toEuclideanCLM]
  change (∑ k,dilation A (R j) k*z k)=_
  rw [←(dEquiv m n).sum_comp (fun k=>dilation A (R j) k*z k)]
  simp [Fintype.sum_sum_type,dilation,rawD,L,R,Z]

lemma dZero {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (z:W (m+n+1)) (k:Fin 1) :
    applyMat (dilation A) z (Z m n k)=0 := by
  change (Matrix.toEuclideanCLM (n:=Fin (m+n+1)) (𝕜:=ℝ) (dilation A) z).ofLp (Z m n k)=_
  rw [Matrix.ofLp_toEuclideanCLM]
  change (∑ j,dilation A (Z m n k) j*z j)=_
  rw [←(dEquiv m n).sum_comp (fun j=>dilation A (Z m n k) j*z j)]
  simp [Fintype.sum_sum_type,dilation,rawD,L,R,Z]

def dFamily {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (g:FlatRect m n) := dilation (perturbRect A g)

lemma continuous_dFamily {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) : Continuous (dFamily A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold dFamily dilation
  rcases h:(dEquiv m n).symm i with (a|z)
  · rcases a with (a|a) <;> rcases k:(dEquiv m n).symm j with (c|y) <;> (try rcases c with (c|c)) <;>
      simp only [rawD,perturbRect] <;> fun_prop
  · rcases k:(dEquiv m n).symm j with (c|y) <;> (try rcases c with (c|c)) <;>
      simp only [rawD,perturbRect] <;> fun_prop

lemma dFamily_entry_shift {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (g:FlatRect m n) (q:Fin m×Fin n) (t:ℝ) (i j:Fin (m+n+1)) :
    dFamily A (g+t•axis q) i j=dFamily A g i j+
      (if (i=L q.1 ∧ j=R q.2)∨(i=R q.2 ∧ j=L q.1) then t else 0) := by
  rcases q with ⟨q1,q2⟩
  obtain ⟨u,rfl⟩:=(dEquiv m n).surjective i
  obtain ⟨w,rfl⟩:=(dEquiv m n).surjective j
  rcases u with (u|u) <;> rcases w with (w|w) <;> try rcases u with (u|u) <;> try rcases w with (w|w) <;>
    simp [dFamily,dilation,rawD,L,R,Z,perturbRect,axis,Equiv.apply_eq_iff_eq,Prod.mk.injEq,PiLp.add_apply,PiLp.smul_apply] <;>
    split <;> simp_all <;> try ring
  all_goals aesop

lemma dFamily_minor_const {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (g:FlatRect m n) (q:Fin m×Fin n) (t:ℝ) :
    minor (dFamily A (g+t•axis q)) (L q.1)=minor (dFamily A g) (L q.1) := by
  ext i j
  change dFamily A (g+t•axis q) ((L q.1).succAbove i) ((L q.1).succAbove j)=_
  rw [dFamily_entry_shift]
  simp [minor,Fin.succAbove_ne]

lemma dFamily_action {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (g:FlatRect m n) (q:Fin m×Fin n) (t:ℝ) (u:W (m+n+1)) :
    applyMat (dFamily A (g+t•axis q)) u = applyMat (dFamily A g) u +
      (t*u (R q.2))•basisVec (L q.1)+(t*u (L q.1))•basisVec (R q.2) := by
  ext i
  change (Matrix.toEuclideanCLM (n:=Fin (m+n+1)) (𝕜:=ℝ) (dFamily A (g+t•axis q)) u).ofLp i =
    (Matrix.toEuclideanCLM (n:=Fin (m+n+1)) (𝕜:=ℝ) (dFamily A g) u).ofLp i +
      (t*u (R q.2))*basisVec (L q.1) i+(t*u (L q.1))*basisVec (R q.2) i
  rw [Matrix.ofLp_toEuclideanCLM,Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec,dotProduct,dFamily_entry_shift,add_mul,sum_add_distrib]
  by_cases hL:i=L q.1
  · subst i
    simp [basisVec,LR_ne]
  · by_cases hR:i=R q.2
    · subst i
      simp [basisVec,LR_ne,Ne.symm]
    · simp [basisVec,hL,hR]

#print axioms dilation_symmetric
#print axioms dFamily_action
#print axioms dFamily_minor_const
#print axioms continuous_dFamily
end C24Recovered
