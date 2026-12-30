import R141Stein
namespace R141SteinMain
open Lean.Grind R141Admissible R141L2 R141Standardize R141Wasserstein R141PoissonCovariance R141Stein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem poincare_integral_bound {Ω X:Type}(P:Expectation Ω K)(Q:Expectation X K)
 (U:Ω→K)(DU:X→Ω→K)(H:X→K)(hH:Q.valid H)
 (hDU:Q.valid (fun z=>second P (DU z)))
 (mass B:K)(hm:0≤mass)
 (hPoincare:sdSq P U≤mass*Q.E (fun z=>second P (DU z)))
 -- Minkowski and the product-difference estimate from R141Stein:
 (hpoint:∀z,second P (DU z)≤(3*H z)*(3*H z))
 (hnorm:mass*Q.E (square H)≤B*B):sdSq P U≤(3*B)*(3*B):=by
 have hs:=Q.mul _ _ hH hH
 have hq:=Q.monotone (fun z=>second P (DU z))
   (fun z=>9*(H z*H z)) hDU (Q.scale 9 _ hs) (fun z=>by have hh:=hpoint z;grind)
 rw[Q.linear_scale _ _ hs] at hq
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hq hm
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hnorm (show 0≤(9:K) by grind)
 unfold square at h2
 grind
theorem stein_covariance_error {Ω:Type}(P:Expectation Ω K)(gp U:Ω→K)
 (hgp:P.valid gp)(hU:P.valid U)(C S:K)(hC:0≤C)(hS:0≤S)
 (hmean:P.E U=1)(hgp2:second P gp≤C*C)(hU2:sdSq P U≤S*S):
 P.E gp-cross P gp U≤C*S∧-(C*S)≤P.E gp-cross P gp U:=by
 have hv:=domain_sub P.toDomain (fun _=>1) U (P.const 1) hU
 have hsec:second P (fun ω=>1-U ω)=sdSq P U:=by
   unfold second sdSq centered square
   rw[hmean]
   congr 1;funext ω;unfold square;grind
 have hh:=cross_bound P gp (fun ω=>1-U ω) hgp hv C S hC hS hgp2 (by rwa[hsec])
 have he:cross P gp (fun ω=>1-U ω)=P.E gp-cross P gp U:=by
   unfold cross
   have he:(fun ω=>gp ω*(1-U ω))=(fun ω=>gp ω-gp ω*U ω):=by funext ω;grind
   rw[he,E_sub P _ _ hgp (P.mul _ _ hgp hU)]
 rw[he] at hh;exact hh
theorem remainder_integral_bound {Ω X:Type}(P:Expectation Ω K)(Q:Expectation X K)
 (D T R:X→Ω→K)(A Pow:X→K)(C mass:K)(hC:0≤C)(hm:0≤mass)
 (hD:∀x,P.valid (D x))(hT:∀x,P.valid (T x))(hR:∀x,P.valid (R x))
 (hA:∀x,0≤A x)
 (hD4:∀x,fourth P (D x)≤(A x*A x)*(A x*A x))
 (hT4:∀x,fourth P (T x)≤(A x*A x)*(A x*A x))
 (hR2:∀x ω,R x ω*R x ω≤(C*C)*(D x ω*D x ω))
 (hR4:∀x ω,R x ω*R x ω≤(C*C)*((D x ω*D x ω)*(D x ω*D x ω)))
 -- For Pow(x)=A(x)^p, these two inequalities are the classical real-power
 -- monotonicity on 0≤A≤1 and A≥1, for 2≤p≤3.
 (hp:∀x,(A x≤1→A x*A x*A x≤Pow x)∧(1≤A x→A x*A x≤Pow x))
 (hPow:Q.valid Pow)(hCross:Q.valid (fun x=>cross P (R x) (T x))):
 mass*Q.E (fun x=>cross P (R x) (T x))≤C*(mass*Q.E Pow)∧
 -(C*(mass*Q.E Pow))≤mass*Q.E (fun x=>cross P (R x) (T x)):=by
 have hb:∀x,cross P (R x) (T x)≤C*Pow x ∧ -(C*Pow x)≤cross P (R x) (T x):=by
   intro x
   have hh:=remainder_cross P (D x) (T x) (R x) (hD x) (hT x) (hR x)
      (A x) C (hA x) hC (hD4 x) (hT4 x) (hR2 x) (hR4 x)
   by_cases ha:A x≤1
   · have hh2:=OrderedRing.mul_le_mul_of_nonneg_left ((hp x).1 ha) hC
     exact ⟨by have h:=hh.2.1;grind,by have h:=hh.2.2;grind⟩
   · have hh2:=OrderedRing.mul_le_mul_of_nonneg_left ((hp x).2 (by grind)) hC
     exact ⟨by have h:=hh.1.1;grind,by have h:=hh.1.2;grind⟩
 have hu:=Q.monotone _ _ hCross (Q.scale C _ hPow) (fun x=>(hb x).1)
 have hl:=Q.monotone (fun x=>-C*Pow x) _ (Q.scale (-C) _ hPow) hCross (fun x=>by have hh:=(hb x).2;grind)
 rw[Q.linear_scale _ _ hPow] at hu hl
 have hu1:=OrderedRing.mul_le_mul_of_nonneg_left hu hm
 have hl1:=OrderedRing.mul_le_mul_of_nonneg_left hl hm
 grind
theorem stein_test_bound {Ω X:Type}(P:Expectation Ω K)(Q:Expectation X K)
 (gp U:Ω→K)(D T R:X→Ω→K)(A Pow:X→K)(C S mass:K)
 (hC:0≤C)(hS:0≤S)(hm:0≤mass)
 (hgp:P.valid gp)(hU:P.valid U)(hmean:P.E U=1)
 (hgp2:second P gp≤C*C)(hU2:sdSq P U≤S*S)
 (hD:∀x,P.valid (D x))(hT:∀x,P.valid (T x))(hR:∀x,P.valid (R x))
 (hA:∀x,0≤A x)
 (hD4:∀x,fourth P (D x)≤(A x*A x)*(A x*A x))
 (hT4:∀x,fourth P (T x)≤(A x*A x)*(A x*A x))
 (hR2:∀x ω,R x ω*R x ω≤(C*C)*(D x ω*D x ω))
 (hR4:∀x ω,R x ω*R x ω≤(C*C)*((D x ω*D x ω)*(D x ω*D x ω)))
 (hp:∀x,(A x≤1→A x*A x*A x≤Pow x)∧(1≤A x→A x*A x≤Pow x))
 (hPow:Q.valid Pow)(hCross:Q.valid (fun x=>cross P (R x) (T x)))
 (error:K)
 -- Stein differential equation, covariance-Mehler identity and Fubini:
 (hSteinTaylor:error=P.E gp-cross P gp U-mass*Q.E (fun x=>cross P (R x) (T x))):
 error≤C*(S+mass*Q.E Pow)∧-(C*(S+mass*Q.E Pow))≤error:=by
 have h1:=stein_covariance_error P gp U hgp hU C S hC hS hmean hgp2 hU2
 have h2:=remainder_integral_bound P Q D T R A Pow C mass hC hm hD hT hR hA hD4 hT4 hR2 hR4 hp hPow hCross
 grind
end R141SteinMain
#print axioms R141SteinMain.poincare_integral_bound
#print axioms R141SteinMain.stein_covariance_error
#print axioms R141SteinMain.remainder_integral_bound
#print axioms R141SteinMain.stein_test_bound
