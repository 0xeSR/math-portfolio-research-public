import scripts.DefectActualMesoscopicCenteredQuotients
/-! The potentially unbounded numerator coordinate times an inverse-free
test remains first-order Lipschitz in the three inputs with a polynomial
in the CENTER only. Uses neither fourth moments nor random input caps. -/
noncomputable section
open scoped ComplexConjugate Classical BigOperators
open Vu.DefectActualMesoscopicQuotientTaylor Vu.DefectMesoscopicQuadraticCenter
namespace Vu.DefectActualMesoscopicMixedPoint
def radius(x y z a b c:ℂ):ℝ:=Real.sqrt (energy x y z a b c)
theorem sqrad(x y z a b c:ℂ):radius x y z a b c^2=energy x y z a b c:=by
 unfold radius;apply Real.sq_sqrt;unfold energy;positivity
theorem coords(x y z a b c:ℂ):let r:=radius x y z a b c
 ‖x-a‖≤r ∧‖y-b‖≤r ∧‖z-c‖≤r:=by
 intro r;have hr:0≤r:=Real.sqrt_nonneg _;have hs:=sqrad x y z a b c
 change r^2=_ at hs;unfold energy at hs
 constructor
 · nlinarith only [hs,hr,sq_nonneg ‖y-b‖,sq_nonneg ‖z-c‖]
 constructor
 · nlinarith only [hs,hr,sq_nonneg ‖x-a‖,sq_nonneg ‖z-c‖]
 · nlinarith only [hs,hr,sq_nonneg ‖x-a‖,sq_nonneg ‖y-b‖]
theorem diff {f:ℂ→ℂ}{L:ℂ→ℂ→ℂ}(F:jet f L 2 10 46)(a b c x y z:ℂ)(M:ℝ)(hM:0≤M)(ha:‖a‖≤M)(hb:‖b‖≤M)(hc:‖c‖≤M):
 ‖f (detₛ x y z)-f (detₛ a b c)‖≤40*(1+M)*radius x y z a b c:=by
 let r:=radius x y z a b c
 have hr:0≤r:=Real.sqrt_nonneg _
 have hs:=sqrad x y z a b c;change r^2=_ at hs
 have h:=coords x y z a b c
 by_cases hh:r≤1
 · have hu:‖x‖≤1+M:=
     calc _=‖x-a+a‖:=by rw [sub_add_cancel]
          _≤‖x-a‖+‖a‖:=norm_add_le _ _
          _≤1+M:=add_le_add (h.1.trans hh) ha
   have hv:‖y‖≤1+M:=
     calc _=‖y-b+b‖:=by rw [sub_add_cancel]
          _≤‖y-b‖+‖b‖:=norm_add_le _ _
          _≤1+M:=add_le_add (h.2.1.trans hh) hb
   have hd:=Vu.DefectMesoscopicQuadraticCenter.diff x y z a b c (1+M) (by positivity) hu (by linarith only [ha]) hv (by linarith only [hc])
   rw [←hs] at hd
   have h₁:‖detₛ x y z-detₛ a b c‖≤4*(1+M)*r:=by
     have he:12*(1+M)^2*r^2≤(4*(1+M)*r)^2:=by nlinarith only [sq_nonneg ((1+M)*r)]
     exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hd.trans he)
   have hl:=F.lip (detₛ x y z) (detₛ a b c);change _≤40*(1+M)*r
   linarith only [hl,h₁]
 · have hh':1≤r:=(lt_of_not_ge hh).le
   have hd:‖f (detₛ x y z)-f (detₛ a b c)‖≤4:=(norm_sub_le ..).trans (by linarith only [F.cap (detₛ x y z),F.cap (detₛ a b c)])
   change _≤40*(1+M)*r;nlinarith only [hd,hh',mul_nonneg hM hr]
theorem weighted {f:ℂ→ℂ}{L:ℂ→ℂ→ℂ}(F:jet f L 2 10 46)(a b c x y z u v:ℂ)(M:ℝ)(hM:0≤M)(ha:‖a‖≤M)(hb:‖b‖≤M)(hc:‖c‖≤M)(hv:‖v‖≤M)(hu:‖u-v‖≤radius x y z a b c):
 ‖f (detₛ x y z)*u-f (detₛ a b c)*v‖≤(2+40*M*(1+M))*radius x y z a b c:=by
 rw [show f (detₛ x y z)*u-f (detₛ a b c)*v=f (detₛ x y z)*(u-v)+(f (detₛ x y z)-f (detₛ a b c))*v by ring]
 apply (norm_add_le _ _).trans;rw [norm_mul,norm_mul]
 have h₁:=mul_le_mul (F.cap (detₛ x y z)) hu (norm_nonneg _) (show 0≤(2:ℝ) by norm_num)
 have hd:=diff F a b c x y z M hM ha hb hc
 have h₂:=mul_le_mul hd hv (norm_nonneg _) ((norm_nonneg _).trans hd)
 nlinarith only [h₁,h₂]
#print axioms diff
#print axioms weighted
end Vu.DefectActualMesoscopicMixedPoint
