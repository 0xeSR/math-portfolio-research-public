import CommonDomain
namespace RankTwo
noncomputable section

def trueMoment (k : ℕ) (a : A) (z : ℝ) :=
 z*deriv (fromCoeffs (k+2) a) z/(((k:ℝ)+2)*fromCoeffs (k+2) a z)-1

/-- An inverse level lies strictly to the right of every real zero, is on the
specified level of the actual logarithmic derivative, and is its rightmost solution.
The zero-root polynomial gets the conventional barrier value zero. -/
def SourceN (k : ℕ) (a : A) (w z : ℝ) :=
 (a=coeff (0,0) ∧ z=0) ∨
 (0<z ∧ (∀ y, z≤y → fromCoeffs (k+2) a y≠0) ∧ trueMoment k a z=w ∧
 ∀ y, z≤y → trueMoment k a y=w → y≤z)

def PairEstimate (k : ℕ) (w : ℝ) (a b : A) :=
 ∃ X Y Z : ℝ, SourceN k a w X ∧ SourceN k b w Y ∧ SourceN k (prodA a b) w Z ∧
 Z ≤ (w/(1+w))*X*Y

theorem liftUpper {k : ℕ} {p : Q} {w z : ℝ} (hm : 0<p.1) (hb : 4*p.2 ≤ p.1^2)
 (hz : UpperLevel (k+2) w p z) : SourceN k (coeff p) w z := by
  let d : ℝ := k+2
  have hd : 2≤d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hk : K d 1=d := by unfold K; ring
  have hl : L d 1=C d := by unfold L C; ring
  have hs : 0≤disc d 1 p := by
    unfold disc; rw [hk,hl]; unfold C
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ d*(d-1)/2 by
      apply div_nonneg (mul_nonneg (by linarith) (by linarith)); norm_num)
    have j := mul_nonneg (mul_nonneg (by linarith : 0 ≤ d) (by linarith : 0≤d+1)) (sq_nonneg p.1)
    nlinarith only [hh,j]
  have htop := (top_root hs).2
  rw [hk,hl] at htop
  have hlpos : 0 < S d 1 p := by unfold S; rw [hk]; exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hm) (Real.sqrt_nonneg _)) (by norm_num)
  have hzp : 0<z := hlpos.trans hz.1
  have outs : ∀ y, z≤y → cut d p y≠0 := by
    intro y hy he; have h := htop y he; linarith only [hz.1,hy,h]
  have fEq : fromCoeffs (k+2) (coeff p)=poly k p := funext (coeffs_actual k p)
  have mm : ∀ y, z≤y → trueMoment k (coeff p) y=moment d p y := by
    intro y hy; unfold trueMoment; rw [fEq]
    exact moment_eq_actual k p (hzp.trans_le hy).ne' (outs y hy)
  refine Or.inr ⟨hzp, ?_,(mm z le_rfl).trans hz.2.1,?_⟩
  · intro y hy; rw [fEq]; exact mul_ne_zero (pow_ne_zero _ (hzp.trans_le hy).ne') (outs y hy)
  · intro y hy hmy; exact hz.2.2 y (lt_of_lt_of_le hz.1 hy) ((mm y hy).symm.trans hmy)

theorem signedPair {k : ℕ} {w : ℝ} (hw : 0<w) {p q : Q} (hp : Mixed p) (hq : Mixed q) :
    PairEstimate k w (coeff p) (coeff q) := by
  have hd : 2 ≤ (k:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨X,Y,Z,hX,hY,hZ,lt⟩ := source_endpoint hd hw hp hq
  have p4 : 4*p.2 ≤ p.1^2 := by nlinarith [hp.2.1,sq_nonneg p.1]
  have q4 : 4*q.2 ≤ q.1^2 := by nlinarith [hq.2.1,sq_nonneg q.1]
  have b₁ : -p.2 ≤ p.1^2 /2 := by linarith [hp.2.2]
  have b₂ : -q.2 ≤ q.1^2 /2 := by linarith [hq.2.2]
  have bnd := mul_le_mul b₁ b₂ (neg_nonneg.mpr hq.2.1.le) (by positivity)
  have b4 : 4*(p.2*q.2)≤(p.1*q.1)^2 := by nlinarith
  have eq : prodA (coeff p) (coeff q) = coeff (conv p q) :=
    funext (fun j => (def14 p q j).symm)
  exact ⟨X,Y,Z,liftUpper hp.1 p4 hX,liftUpper hq.1 q4 hY,
    eq.symm ▸ liftUpper (mul_pos hp.1 hq.1) b4 hZ,lt.le⟩

/-- Complete dispatcher. Only earlier, one-nonnegative-input cases are assumed,
exactly as in Cohen–Maor Lemma 17; no assumption about a signed pair. -/
theorem common_estimate {k : ℕ} {w : ℝ} (hw : 0<w)
    (oneSide : ∀ a b, Common k a → Common k b → (Pos k a ∨ Pos k b) → PairEstimate k w a b)
    {a b : A} (ha : Common k a) (hb : Common k b) : PairEstimate k w a b := by
  rcases ha with h|⟨p,hp,rfl⟩
  · exact oneSide _ _ (Or.inl h) hb (Or.inl h)
  · rcases hb with h|⟨q,hq,rfl⟩
    · exact oneSide _ _ (Or.inr ⟨p,hp,rfl⟩) (Or.inl h) (Or.inr h)
    · exact signedPair hw hp hq

#print axioms common_estimate
#print axioms signedPair
end
end RankTwo
