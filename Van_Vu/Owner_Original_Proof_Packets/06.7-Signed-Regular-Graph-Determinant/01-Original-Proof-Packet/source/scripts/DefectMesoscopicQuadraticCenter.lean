import scripts.DefectMesoscopicInversionTest
/-! A complex centred determinant of a symmetric rank-two compression:
the mean error is quadratic with no absolute-value loss on its linear
terms. Combine this with the global bounded inversion test. -/
noncomputable section
open scoped BigOperators Classical
namespace Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectMesoscopicInversionTest
variable {S:Type*} [Fintype S] [Nonempty S]
def detₛ (x y z:ℂ):ℂ:=x^2-y*z
def energy (x y z a b c:ℂ):ℝ:=‖x-a‖^2+‖y-b‖^2+‖z-c‖^2
theorem diff (x y z a b c:ℂ) (M:ℝ) (_hM:0≤M)
    (hx:‖x‖≤M) (ha:‖a‖≤M) (hy:‖y‖≤M) (hc:‖c‖≤M):
    ‖detₛ x y z-detₛ a b c‖^2≤12*M^2*energy x y z a b c:=by
  have he:detₛ x y z-detₛ a b c=(x-a)*(x+a)-(y*(z-c)+(y-b)*c):=by unfold detₛ;ring
  have h₁:‖x-a‖*‖x+a‖≤‖x-a‖*(M+M):=mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add hx ha)) (norm_nonneg _)
  have h₂:‖y‖*‖z-c‖≤M*‖z-c‖:=mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have h₃:‖y-b‖*‖c‖≤‖y-b‖*M:=mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  have h₀:‖detₛ x y z-detₛ a b c‖≤M*(2*‖x-a‖+‖y-b‖+‖z-c‖):=by
    rw [he];apply (norm_sub_le ..).trans;apply (add_le_add_left (norm_add_le ..) _).trans
    rw [norm_mul,norm_mul,norm_mul];exact (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by ring)
  apply (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans
  rw [mul_pow];unfold energy
  have hh: (2*‖x-a‖+‖y-b‖+‖z-c‖)^2≤12*(‖x-a‖^2+‖y-b‖^2+‖z-c‖^2):=by
    nlinarith only [sq_nonneg (2*‖x-a‖-‖y-b‖),sq_nonneg (2*‖x-a‖-‖z-c‖),sq_nonneg (‖y-b‖-‖z-c‖),sq_nonneg ‖y-b‖,sq_nonneg ‖z-c‖]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg M)).trans_eq (by ring)
theorem mean (x y z:S→ℂ) (a b c:ℂ) (hx:(𝔼 i:S,x i)=a) (hy:(𝔼 i:S,y i)=b) (hz:(𝔼 i:S,z i)=c):
    ‖(𝔼 i:S,detₛ (x i) (y i) (z i))-detₛ a b c‖≤𝔼 i:S,energy (x i) (y i) (z i) a b c:=by
  have he(i:S):detₛ (x i) (y i) (z i)=((x i-a)^2-(y i-b)*(z i-c))+
      (2*a*x i-c*y i-b*z i)+(b*c-a^2):=by unfold detₛ;ring
  have h₁:(𝔼 i:S,detₛ (x i) (y i) (z i))-detₛ a b c=(𝔼 i:S,((x i-a)^2-(y i-b)*(z i-c))):=by
    simp_rw [he]
    simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,←Finset.mul_expect,Fintype.expect_const,hx,hy,hz,detₛ]
    ring
  rw [h₁];apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro i _
  apply (norm_sub_le ..).trans;rw [norm_pow,norm_mul];unfold energy
  nlinarith only [sq_nonneg (‖y i-b‖-‖z i-c‖),sq_nonneg ‖y i-b‖,sq_nonneg ‖z i-c‖]
theorem test_center (D:S→ℂ) (a:ℂ):
    ‖(𝔼 i:S,test (D i))-test a‖≤‖(𝔼 i:S,D i)-a‖+(𝔼 i:S,‖D i-a‖^2)+3/2*‖a-1‖^2:=by
  have he:(𝔼 i:S,test (D i))-test a=(𝔼 i:S,(test (D i)-(D i-1)))+((𝔼 i:S,D i)-a)-(test a-(a-1)):=by
    simp only [Finset.expect_sub_distrib,Fintype.expect_const];ring
  have h₁(i:S):‖test (D i)-(D i-1)‖≤‖D i-a‖^2+‖a-1‖^2:=by
    apply (remainder _).trans
    have hw:‖D i-1‖≤‖D i-a‖+‖a-1‖:=by simpa only [sub_add_sub_cancel] using norm_add_le (D i-a) (a-1)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hw 2,sq_nonneg (‖D i-a‖-‖a-1‖)]
  have h₂:= (RCLike.norm_expect_le (K:=ℝ) (s:=Finset.univ) (f:=fun i:S=>test (D i)-(D i-1))).trans (Finset.expect_le_expect (s:=Finset.univ) (fun i _=>h₁ i))
  simp only [Finset.expect_add_distrib,Fintype.expect_const] at h₂
  rw [he];apply (norm_sub_le ..).trans;apply (add_le_add_right (norm_add_le ..) _).trans
  linarith only [h₂,remainder a]
theorem actual (x y z:S→ℂ) (a b c:ℂ) (M:ℝ) (hM:0≤M)
    (hx:(𝔼 i:S,x i)=a) (hy:(𝔼 i:S,y i)=b) (hz:(𝔼 i:S,z i)=c)
    (h₁:∀i,‖x i‖≤M) (h₂:‖a‖≤M) (h₃:∀i,‖y i‖≤M) (h₄:‖c‖≤M):
    ‖(𝔼 i:S,test (detₛ (x i) (y i) (z i)))-test (detₛ a b c)‖≤
      (1+12*M^2)*(𝔼 i:S,energy (x i) (y i) (z i) a b c)+3/2*‖detₛ a b c-1‖^2:=by
  have hv:=Finset.expect_le_expect (s:=Finset.univ) (fun i _=>diff (x i) (y i) (z i) a b c M hM (h₁ i) h₂ (h₃ i) h₄)
  rw [←Finset.mul_expect] at hv
  apply (test_center _ _).trans
  exact (add_le_add_right (add_le_add (mean x y z a b c hx hy hz) hv) _).trans_eq (by ring)
#print axioms diff
#print axioms mean
#print axioms test_center
#print axioms actual
end Vu.DefectMesoscopicQuadraticCenter
