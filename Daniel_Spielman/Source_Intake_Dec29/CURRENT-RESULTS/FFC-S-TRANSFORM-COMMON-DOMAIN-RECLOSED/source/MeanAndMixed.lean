import SignedRankTwo
open scoped BigOperators
namespace FFCMean
noncomputable section
open RankTwo

/-- The normalized reciprocal transform of any nonnegative root list is
at least its mean. This is the exact inverse-moment convention in MSS. -/
theorem mean_le_transform {d:ℕ}(hd:0<d)(a:Fin d→ℝ)(z w:ℝ)
    (ha:∀i,0≤a i)(hz:∀ i,a i<z)(hw:0<w)
    (hlevel:(∑ i,a i/(z-a i))/(d:ℝ)=w):
    (∑ i,a i)/(d:ℝ)≤w*z/(1+w):=by
  let m:ℝ:=(∑ i,a i)/(d:ℝ)
  have hd0:0<(d:ℝ):=by exact_mod_cast hd
  have hsum : ∑ i,a i=(d:ℝ)*m:=by dsimp [m]; field_simp
  have hm0:0≤m:=div_nonneg (Finset.sum_nonneg (fun i _=>ha i)) hd0.le
  have hpos : 0 < (∑ i:Fin d,(z-a i)) :=Finset.sum_pos (fun i _=>sub_pos.mpr (hz i)) ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsum] at hpos
  have hzm:0<z-m:=by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd0.le h]
  have hz0:0<z:=by linarith
  have term (i:Fin d):
      m/(z-m)+z*(a i-m)/(z-m)^2≤a i/(z-a i):=by
    have he : a i/(z-a i) - m/(z-m) - z*(a i-m)/(z-m)^2 =
        z*(a i-m)^2/((z-a i)*(z-m)^2):=by
      field_simp [ne_of_gt (sub_pos.mpr (hz i)),ne_of_gt hzm];ring
    have hnn:0≤z*(a i-m)^2/((z-a i)*(z-m)^2):=div_nonneg (mul_nonneg hz0.le (sq_nonneg _)) (mul_nonneg (sub_pos.mpr (hz i)).le (sq_nonneg _))
    linarith
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>term i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_div,←Finset.mul_sum,Finset.sum_sub_distrib,hsum,sub_self,mul_zero,zero_div,add_zero] at hs
  have hlev:∑ i,a i/(z-a i)=w*(d:ℝ):=(div_eq_iff hd0.ne').mp hlevel
  rw [hlev] at hs
  have h1:m/(z-m)≤w:=by
    apply (mul_le_mul_iff_of_pos_left hd0).mp
    simpa [mul_comm] using hs
  have h2:= (div_le_iff₀ hzm).mp h1
  apply (le_div_iff₀ (by linarith : 0<1+w)).2
  change m*(1+w)≤w*z
  nlinarith

/-- The signed output rank-two transform is at most mean(q) times that of
the signed first factor when the other normalized pair is nonnegative. -/
theorem signed_mixed_bound {d t m b n c:ℝ}(hd:2≤d)(ht:0<t)
    (hp:Mixed (m,b))(hn:0≤n)(hc:0≤c)(hc2:c≤n^2):
    S d t (m*n,b*c)≤n*S d t (m,b):=by
  have hm:0<m:=hp.1
  have hb:b<0:=hp.2.1
  have hL:0≤L d t:=by unfold L; exact mul_nonneg (mul_nonneg ht.le (by linarith)) (by nlinarith [mul_nonneg (show 0≤d-2 by linarith) ht.le])
  have hprod:b*n^2≤b*c:=mul_le_mul_of_nonpos_left hc2 hb.le
  have hdisc:disc d t (m*n,b*c)≤n^2*disc d t (m,b):=by
    unfold disc
    simp only [Prod.fst,Prod.snd]
    nlinarith [mul_le_mul_of_nonneg_left hprod (show 0≤4*L d t by positivity)]
  have hbase:0≤disc d t (m,b):=by unfold disc; simp only [Prod.fst,Prod.snd];nlinarith [mul_nonpos_of_nonneg_of_nonpos hL hb.le,sq_nonneg (K d t*m)]
  have hs:=Real.sqrt_le_sqrt hdisc
  rw [Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq_eq_abs,abs_of_nonneg hn] at hs
  unfold S
  simp only [Prod.fst]
  nlinarith

#print axioms mean_le_transform
#print axioms signed_mixed_bound
end
end FFCMean
