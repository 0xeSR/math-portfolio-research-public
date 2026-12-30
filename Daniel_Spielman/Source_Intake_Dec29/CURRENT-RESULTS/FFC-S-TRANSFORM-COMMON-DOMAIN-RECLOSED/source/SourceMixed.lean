import PositiveInverse
namespace RankTwo
noncomputable section

theorem sourceN_rank {k : ℕ} {p : Q} {w : ℝ} (hw : 0<w)
   (hm : 0<p.1) (hb : 4*p.2≤p.1^2) :
   SourceN k (coeff p) w (S (k+2) (w/(1+w)) p/(w/(1+w))) := by
  let t := w/(1+w)
  have hd : 2≤(k:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have den : 0<1+w := by linarith
  have ht : 0<t := div_pos hw den
  have ht' : t<1 := (div_lt_one den).mpr (by linarith)
  have convW : t/(1-t)=w := by dsimp [t]; field_simp; ring
  apply liftUpper hm hb
  simpa only [IsInv,UpperLevel,convW] using actual_inverse hd ht ht' hm hb

theorem mixed_positive_actual {k : ℕ} {w : ℝ} (hw : 0<w)
    {p : Q} {a : A} (hp : Mixed p) (ha : Pos k a) :
    PairEstimate k w (coeff p) a := by
  let t:=w/(1+w)
  let d : ℝ := k+2
  have hd : 2≤d := by dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have den : 0<1+w := by linarith
  have ht : 0<t := div_pos hw den
  have hp4 : 4*p.2≤p.1^2 := by nlinarith [hp.2.1,sq_nonneg p.1]
  have invP := sourceN_rank (k:=k) hw hp.1 hp4
  have ⟨Y,invY⟩ := pos_has_inverse ha hw
  have meanY := SourceN_mean hw ha invY
  have ⟨ha0,hn,hc,hc2⟩ := newton ha
  have he : prodA (coeff p) a=coeff (p.1*a 1,p.2*a 2) := by
    funext j; rcases j with _|(_|(_|j)) <;> simp [prodA,coeff,ha0]
  have hS : 0≤S d t p := by
    have hK : 0<K d t := by unfold K; nlinarith [mul_nonneg (by linarith : 0≤d-1) ht.le]
    exact (mul_pos hK hp.1).le.trans (right_of hd ht hp).le
  rcases hn.eq_or_lt with hzero|hn'
  · have hz2 : a 2=0 := by rw [←hzero] at hc2; nlinarith
    have e0 : prodA (coeff p) a = coeff (0,0) := by rw [he,←hzero,hz2]; simp
    refine ⟨S d t p/t,Y,0,invP,invY,Or.inl ⟨e0,rfl⟩,?_⟩
    change 0≤t*(S d t p/t)*Y
    have hy : 0≤Y := by
      rcases invY with ⟨_,rfl⟩|⟨hh,_⟩
      · exact le_rfl
      · exact hh.le
    exact mul_nonneg (mul_nonneg ht.le (div_nonneg hS ht.le)) hy
  · let q : Q := (p.1*a 1,p.2*a 2)
    have hq1 : 0<q.1 := mul_pos hp.1 hn'
    have hq4 : 4*q.2≤q.1^2 := by
      have hneg := mul_nonpos_of_nonpos_of_nonneg hp.2.1.le hc
      dsimp [q]; nlinarith [sq_nonneg (p.1*a 1)]
    have invQ := sourceN_rank (k:=k) hw hq1 hq4
    refine ⟨S d t p/t,Y,S d t q/t,invP,invY,he.symm ▸ invQ,?_⟩
    change S d t q/t ≤ t*(S d t p/t)*Y
    have bound : S d t q ≤ (a 1)*S d t p :=
      FFCMean.signed_mixed_bound hd ht hp hn hc hc2
    have comp := mul_le_mul_of_nonneg_right meanY hS
    have h2 : S d t q ≤ (t*Y)*S d t p := bound.trans comp
    apply (div_le_iff₀ ht).mpr
    have ee : (t*(S d t p/t)*Y)*t=(t*Y)*S d t p := by field_simp
    rw [ee]; exact h2

theorem pairEstimate_comm {k w a b} (h : PairEstimate k w a b) : PairEstimate k w b a := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := h
  have he : prodA a b=prodA b a := funext (fun _ => mul_comm _ _)
  exact ⟨y,x,z,hy,hx,he ▸ hz,by nlinarith only [h]⟩

/-- The only prior bound still needed for the all-degree estimate is the
positive-positive theorem: no mixed-operand statement is assumed. -/
theorem common_estimate_pos_only {k : ℕ} {w : ℝ} (hw : 0<w)
    (positivePositive : ∀ a b, Pos k a → Pos k b → PairEstimate k w a b)
    {a b : A} (ha : Common k a) (hb : Common k b) : PairEstimate k w a b := by
  rcases ha with ha|⟨p,hp,rfl⟩ <;> rcases hb with hb|⟨q,hq,rfl⟩
  · exact positivePositive _ _ ha hb
  · exact pairEstimate_comm (mixed_positive_actual hw hq ha)
  · exact mixed_positive_actual hw hp hb
  · exact signedPair hw hp hq

#print axioms mixed_positive_actual
#print axioms common_estimate_pos_only
end
end RankTwo
