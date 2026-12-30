import SpielmanC24DilationRecovered
import SpielmanC24SingularPairRecovered
open Matrix Finset
open scoped InnerProductSpace
namespace C24Recovered
open DiagonalGap
noncomputable section

def padPair {m n:ℕ}(x:W m)(y:W n): W (m+n+1) :=
  WithLp.toLp 2 (fun k=>
    match (dEquiv m n).symm k with
    | Sum.inl (Sum.inl i) => x i
    | Sum.inl (Sum.inr j) => y j
    | Sum.inr _ => 0)

@[simp] lemma pad_L {m n:ℕ}(x:W m)(y:W n)(i:Fin m):
    padPair x y (L i)=x i := by simp [padPair]
@[simp] lemma pad_R {m n:ℕ}(x:W m)(y:W n)(j:Fin n):
    padPair x y (R j)=y j := by simp [padPair]
@[simp] lemma pad_Z {m n:ℕ}(x:W m)(y:W n)(k:Fin 1):
    padPair x y (Z m n k)=0 := by simp [padPair]
lemma pad_inner {m n:ℕ}(x u:W m)(y v:W n):
    ⟪padPair x y,padPair u v⟫_ℝ=⟪x,u⟫_ℝ+⟪y,v⟫_ℝ:=by
  change (∑ k,padPair u v k * padPair x y k) = (∑ i,u i*x i)+∑ j,v j*y j
  rw [←(dEquiv m n).sum_comp (fun k=>padPair u v k*padPair x y k)]
  simp [Fintype.sum_sum_type,L,R,Z,padPair]

lemma pad_norm {m n:ℕ}(x:W m)(y:W n)(hx:‖x‖=1)(hy:‖y‖=1):
    ‖padPair x y‖=Real.sqrt 2 := by
  have h:=pad_inner x x y y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,hx,hy] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num)]
  nlinarith

def embSing {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m):W (m+n+1) :=
  (Real.sqrt 2)⁻¹ • padPair (leftSing A a) (rightSing A a)

lemma emb_norm {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m)(ha:0<singular A a):
    ‖embSing A a‖=1 := by
  unfold embSing
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by positivity)),
    pad_norm _ _ (left_norm A a) (right_norm A a ha)]
  exact inv_mul_cancel₀ (by positivity)

lemma emb_orth {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a b:Fin m)(hab:a≠b):
    ⟪embSing A a,embSing A b⟫_ℝ=0 := by
  simp [embSing,real_inner_smul_left,real_inner_smul_right,pad_inner,left_orth A a b hab,right_orth A a b hab]

lemma pad_eigen {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m)(ha:0<singular A a):
    applyMat (dilation A) (padPair (leftSing A a) (rightSing A a)) =
      singular A a • padPair (leftSing A a) (rightSing A a) := by
  ext k
  obtain ⟨j,rfl⟩ := (dEquiv m n).surjective k
  rcases j with (j|j)
  · rcases j with (i|i)
    · change applyMat (dilation A) (padPair (leftSing A a) (rightSing A a)) (L i) =
          singular A a * padPair (leftSing A a) (rightSing A a) (L i)
      rw [dLeft, pad_L]
      simp_rw [pad_R]
      exact pair_left A a ha i
    · change applyMat (dilation A) (padPair (leftSing A a) (rightSing A a)) (R i) =
          singular A a * padPair (leftSing A a) (rightSing A a) (R i)
      rw [dRight, pad_R]
      simp_rw [pad_L]
      exact pair_right A a ha i
  · change applyMat (dilation A) (padPair (leftSing A a) (rightSing A a)) (Z m n j) =
        singular A a * padPair (leftSing A a) (rightSing A a) (Z m n j)
    rw [dZero, pad_Z,mul_zero]

lemma emb_eigen {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m)(ha:0<singular A a):
    applyMat (dilation A) (embSing A a)=singular A a • embSing A a := by
  unfold embSing
  rw [map_smul,pad_eigen A a ha,smul_comm]

lemma emb_large {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m)(ha:0<singular A a):
    ∃ q:Fin m×Fin n, 1/(2*(m+n+1:ℝ))≤|embSing A a (L q.1)| ∧
      1/(2*(m+n+1:ℝ))≤|embSing A a (R q.2)| := by
  have hm:0<m:=Nat.zero_lt_of_lt a.isLt
  have hn:0<n:=by
    by_contra! hh
    have hz:n=0:=Nat.eq_zero_of_le_zero hh
    subst n
    have h:=right_norm A a ha
    have hnz:‖rightSing A a‖^2=0:=by rw [EuclideanSpace.real_norm_sq_eq]; simp
    rw [h] at hnz
    norm_num at hnz
  obtain ⟨i,hi⟩:=exists_large_coordinate hm (leftSing A a) (left_norm A a)
  obtain ⟨j,hj⟩:=exists_large_coordinate hn (rightSing A a) (right_norm A a ha)
  have hs:0<Real.sqrt 2:=by positivity
  have hs2:Real.sqrt 2≤2:=by nlinarith [Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)]
  have bound (k:ℕ)(hk:0<k)(hle:k≤m+n+1)(t:ℝ)(ht:1/(k:ℝ)≤|t|):
      1/(2*(m+n+1:ℝ)) ≤ (Real.sqrt 2)⁻¹*|t| :=by
    have hk' : (0:ℝ)<k := by exact_mod_cast hk
    have hle' : (k:ℝ)≤m+n+1:=by exact_mod_cast hle
    have h1 : 1/(2*(m+n+1:ℝ))≤1/(Real.sqrt 2*(k:ℝ)) :=by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hs2 hk'.le]
    refine h1.trans ?_
    rw [show 1/(Real.sqrt 2*(k:ℝ)) = (Real.sqrt 2)⁻¹*(1/(k:ℝ)) by field_simp [hs.ne',hk'.ne']]
    exact mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hs.le)
  refine ⟨(i,j),?_,?_⟩
  · change _ ≤ |(Real.sqrt 2)⁻¹ * padPair (leftSing A a) (rightSing A a) (L i)|
    rw [pad_L,abs_mul,abs_of_pos (inv_pos.mpr hs)]
    exact bound m hm (by omega) _ hi
  · change _ ≤ |(Real.sqrt 2)⁻¹ * padPair (leftSing A a) (rightSing A a) (R j)|
    rw [pad_R,abs_mul,abs_of_pos (inv_pos.mpr hs)]
    exact bound n hn (by omega) _ hj

theorem actual_embedding (m n:ℕ) (B:Matrix (Fin m) (Fin n) ℝ) (a b:Fin m) (hab:a≠b)
    (ha:0<singular B a) (hb:0<singular B b):
    ∃ u w:W (m+n+1), ‖u‖=1 ∧ ‖w‖=1 ∧ ⟪u,w⟫_ℝ=0 ∧
      applyMat (dilation B) u=singular B a•u ∧ applyMat (dilation B) w=singular B b•w ∧
      ∃ q:Fin m×Fin n,1/(2*(m+n+1:ℝ))≤|u (L q.1)| ∧
      1/(2*(m+n+1:ℝ))≤|u (R q.2)| := by
  exact ⟨embSing B a,embSing B b,emb_norm B a ha,emb_norm B b hb,emb_orth B a b hab,
    emb_eigen B a ha,emb_eigen B b hb,emb_large B a ha⟩
#print axioms actual_embedding
end
end C24Recovered
