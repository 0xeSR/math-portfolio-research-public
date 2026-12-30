import scripts.DefectActualMesoscopicAllRadiusGeometry
/-! Exponential-in-radius *numerical* majorant for the true geometry
failure and regular ball volumes, for a logarithmically growing degree. -/
noncomputable section
open GeneralizedBulk MeasureTheory Set GaussianWave.BS GaussianWave.BS.Lower
open scoped BigOperators Classical
open GeneralizedBulk.Graph GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicAllRadiusGeometry
namespace Vu.DefectActualMesoscopicGeometryGrowth
def K(m:ℕ):ℕ:=64*(m+3)^2
def tBound (R:ℕ):ℕ:=2*R+10
theorem ball(d r k t:ℕ)(hd:d≤k)(hk:2≤k)(hr:r<t):regularBallBound d r≤(k^t)^2:=by
 have hkt:1≤k:=by omega
 have ht:t≤k^t:=(Nat.lt_pow_self (show 1<k by omega)).le
 have he:∑ j∈Finset.range (r+1),d^j≤∑_j∈Finset.range (r+1),k^t:=by
   apply Finset.sum_le_sum;intro j hj;exact (Nat.pow_le_pow_left hd j).trans (Nat.pow_le_pow_right (by omega) (by have h:=Finset.mem_range.mp hj;omega))
 unfold regularBallBound;apply he.trans;rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_two];simp only [Nat.cast_id];exact Nat.mul_le_mul_right _ (by omega)
theorem mass_nonneg(d R L:ℕ):0≤shortCycleMassBound d R L:=by
 unfold shortCycleMassBound;apply Finset.sum_nonneg;intro j _
 exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)
theorem cap_nat(m R:ℕ):cutoff m R≤K m*tBound R:=by unfold cutoff K tBound;ring_nf;omega
theorem sqrt_cap (x y:ℝ)(hx:0≤x)(hy:1≤y)(hh:x≤y^2):x^(1/2:ℝ)≤y^5:=by
 apply (Real.rpow_le_rpow hx hh (by norm_num)).trans
 rw [←Real.rpow_natCast y 2,←Real.rpow_mul (zero_le_one.trans hy)]
 norm_num
 exact le_self_pow₀ hy (show (5:ℕ)≠0 by decide)
set_option maxHeartbeats 300000 in
theorem exp(m R:ℕ):
 let k:=K m;let t:=tBound R
 cost m R≤4*((k^t:ℕ):ℝ)^5 ∧ regularBallBound (m+2) R≤(k^t)^2:=by
 intro k t;let u:=k^t
 have hk:2≤k:=by dsimp [k,K];nlinarith only [Nat.zero_le m,Nat.zero_le (m^2)]
 have hd:m+2≤k:=by dsimp [k,K];nlinarith only [Nat.zero_le m,Nat.zero_le (m^2)]
 have h₂:2*(m+2)≤k:=by dsimp [k,K];nlinarith only [Nat.zero_le m,Nat.zero_le (m^2)]
 have hR:R+2<t:=by dsimp [t,tBound];omega
 have hT:2*(R+2)+3≤t:=by dsimp [t,tBound];omega
 have ht:t≤u:=(Nat.lt_pow_self (show 1<k by omega)).le
 have hu:1≤u:=by dsimp [u];exact Nat.one_le_pow _ _ (by omega)
 have L:=ball (m+2) (R+2) k t hd hk hR
 have hmass:shortCycleMassBound (m+2) (R+2) (2*(R+2))≤(u:ℝ)^5:=by
   unfold shortCycleMassBound
   have h(j:Fin (2*(R+2))):((j.val+3)*regularBallBound (m+2) (R+2):ℕ)*((2:ℝ)*(m+2:ℕ))^(j.val+3)≤(u:ℝ)^4:=by
     have hj:j.val+3≤t:=by have e:=j.isLt;omega
     have hpow:(2*(m+2))^(j.val+3)≤u:=(Nat.pow_le_pow_left h₂ _).trans (Nat.pow_le_pow_right (by omega) hj)
     have hs:((j.val+3)*regularBallBound (m+2) (R+2))*(2*(m+2))^(j.val+3)≤u^4:=by
       calc
         _≤(u*u^2)*u:=Nat.mul_le_mul (Nat.mul_le_mul (hj.trans ht) L) hpow
         _=_:=by ring
     exact_mod_cast hs
   apply (Finset.sum_le_sum (fun j _=>h j)).trans
   rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   have hz:((2*(R+2):ℕ):ℝ)≤u:=by exact_mod_cast (show 2*(R+2)≤u by omega)
   calc
     _≤(u:ℝ)*u^4:=mul_le_mul_of_nonneg_right hz (by positivity)
     _=_:=by ring
 have hm:0≤shortCycleMassBound (m+2) (R+2) (2*(R+2)):=mass_nonneg _ _ _
 have hc:cutoff m R≤k*t:=cap_nat m R
 have hkt:k≤u:=by dsimp [u];calc
      k=k^1:=by simp
      _≤_:=Nat.pow_le_pow_right (by omega) (by dsimp [t,tBound];omega)
 have h₂u:cutoff m R≤u^2:=by rw [pow_two];exact hc.trans (Nat.mul_le_mul hkt ht)
 have hu':1≤(u:ℝ):=by exact_mod_cast hu
 have hch:((cutoff m R:ℕ):ℝ)^(1/2:ℝ)≤(u:ℝ)^5:=sqrt_cap _ _ (Nat.cast_nonneg _) hu' (by exact_mod_cast h₂u)
 constructor
 · unfold cost geometryFailureConstant;rw [abs_of_nonneg hm]
   have hu5:1≤(u:ℝ)^5:=one_le_pow₀ hu'
   linarith only [hmass,hch,hu5]
 · exact ball (m+2) R k t hd hk (by omega)
#print axioms ball
#print axioms exp
end Vu.DefectActualMesoscopicGeometryGrowth
