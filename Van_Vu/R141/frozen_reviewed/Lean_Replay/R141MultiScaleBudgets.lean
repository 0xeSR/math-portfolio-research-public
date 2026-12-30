
import R141DyadicNormBudgets
import R141ActualHullNormal
namespace R141MultiScaleBudgets
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141WeightedNorm R141DyadicEnvelopeBudgets R141DyadicNormBudgets R141PositiveRoots R141RationalMoments R141ActualHullNormal R141CapSupport
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem pPow_add_upper (sup:SupExists (K:=K))(d:Nat)(a b:K)(ha:0≤a)(hb:0≤b):
 pPow sup d (a+b)≤pPow sup d 2*(pPow sup d a+pPow sup d b):=by
 by_cases h:a≤b
 · have hM:=pPow_mono sup d (a+b) (2*b) (by grind) (by grind)
   rw[pPow_mul sup d _ _ (by grind) hb] at hM
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show pPow sup d b≤pPow sup d a+pPow sup d b by have h:=pPow_nonneg sup d a ha;grind) (pPow_nonneg sup d 2 (by grind))
   exact Std.le_trans hM h2
 · have hM:=pPow_mono sup d (a+b) (2*a) (by grind) (by grind)
   rw[pPow_mul sup d _ _ (by grind) ha] at hM
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show pPow sup d a≤pPow sup d a+pPow sup d b by have h:=pPow_nonneg sup d b hb;grind) (pPow_nonneg sup d 2 (by grind))
   exact Std.le_trans hM h2
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem volume_const {X:Type}(P:Volume X K)(a:K):
 P.I (fun _=>a)=a*P.I (fun _=>1):=by
 have h:=P.linear_scale a (fun _=>1) (P.const 1)
 have e:(fun _:X=>a*1)=(fun _=>a):=by funext x;grind
 rwa[e] at h
theorem energy_sum_scale_bound {X:Type}(P:Volume X K){n:Nat}
 (N:Fin n→X→K)(theta:Fin n→K)(hN:∀i,P.valid (N i))(hTheta:∀i,0≤theta i)
 (T H:K)(hT:0≤T)(hH:0≤H)
 (hDecay:∀i,theta i≤T*power ((2:K)⁻¹) (4*i.val))
 (hE:∀i,energy P (fun _=>1) (N i)≤(H*power (2:K) i.val)*(H*power (2:K) i.val)):
 energy P (fun _=>1) (fun x=>sumV (fun i=>theta i*N i x))≤(2*T*H)*(2*T*H):=by
 have hTH:0≤T*H:=OrderedRing.mul_nonneg hT hH
 have hBound:∀i,energy P (fun _=>1) (fun x=>theta i*N i x)≤(T*H*power ((2:K)⁻¹) i.val)*(T*H*power ((2:K)⁻¹) i.val):=by
   intro i
   rw[energy_scale_eq P _ _ (P.const 1) (hN i)]
   let b:=H*power (2:K) i.val
   have hb:0≤b:=OrderedRing.mul_nonneg hH (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by grind) _))
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (hDecay i) hb
   have he:4*i.val=i.val+3*i.val:=by omega
   rw[he,power_add] at h1
   have hProd:=power_product (2:K) ((2:K)⁻¹) i.val
   rw[show (2:K)*(2:K)⁻¹=1 by grind,power_one] at hProd
   have he:T*(power ((2:K)⁻¹) i.val*power ((2:K)⁻¹) (3*i.val))*b=T*H*power ((2:K)⁻¹) (3*i.val):=by
     unfold b
     calc
       _=(power (2:K) i.val*power ((2:K)⁻¹) i.val)*(T*H*power ((2:K)⁻¹) (3*i.val)):=by grind
       _=_:=by rw[←hProd];grind
   rw[he] at h1
   have h2:=power_index_antitone ((2:K)⁻¹) (by grind) (by grind) i.val (3*i.val) (by omega)
   have h:=Std.le_trans h1 (OrderedRing.mul_le_mul_of_nonneg_left h2 hTH)
   have hc:0≤theta i*b:=OrderedRing.mul_nonneg (hTheta i) hb
   have hd:0≤T*H*power ((2:K)⁻¹) i.val:=OrderedRing.mul_nonneg hTH (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by grind) _))
   have hS1:=OrderedRing.mul_le_mul_of_nonneg_right h hc
   have hS2:=OrderedRing.mul_le_mul_of_nonneg_left h hd
   have hS:=Std.le_trans hS1 hS2
   have hE' :=OrderedRing.mul_le_mul_of_nonneg_left (hE i) (sq_nonneg (theta i))
   unfold sq at hE'
   have he:theta i*theta i*(H*power (2:K) i.val*(H*power (2:K) i.val))=theta i*b*(theta i*b):=by unfold b;grind
   rw[he] at hE'
   exact Std.le_trans hE' hS
 have h:=integrated_norm_dyadic P (fun _=>1) (P.const 1) (fun _=>by grind) (fun i x=>theta i*N i x) (fun i=>P.scale _ _ (hN i)) (T*H) hTH hBound
 grind
theorem integral_sum_scale_bound {X:Type}(P:Volume X K){n:Nat}
 (N:Fin n→X→K)(theta:Fin n→K)(hN:∀i,P.valid (N i))(_hTheta:∀i,0≤theta i)
 (T H:K)(hT:0≤T)(hH:0≤H)
 (hDecay:∀i,theta i≤T*power ((2:K)⁻¹) (4*i.val))
 (hE:∀i,0≤P.I (N i)∧P.I (N i)≤H*power (2:K) (2*i.val)):
 P.I (fun x=>sumV (fun i=>theta i*N i x))≤2*T*H:=by
 have hTH:0≤T*H:=OrderedRing.mul_nonneg hT hH
 have hBound:∀i,P.I (fun x=>theta i*N i x)≤T*H*power ((2:K)⁻¹) i.val:=by
   intro i
   rw[P.linear_scale _ _ (hN i)]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (hDecay i) (hE i).1
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hE i).2 (OrderedRing.mul_nonneg hT (Std.le_of_lt (R141PoissonAnalytic.power_positive ((2:K)⁻¹) (by grind) (4*i.val))))
   have h:=Std.le_trans h1 h2
   have he:4*i.val=2*i.val+2*i.val:=by omega
   rw[he,power_add] at h
   have hProd:=power_product (2:K) ((2:K)⁻¹) (2*i.val)
   rw[show (2:K)*(2:K)⁻¹=1 by grind,power_one] at hProd
   have he:T*(power ((2:K)⁻¹) (2*i.val)*power ((2:K)⁻¹) (2*i.val))*(H*power (2:K) (2*i.val))=
      T*H*power ((2:K)⁻¹) (2*i.val):=by
     calc
       _=(power (2:K) (2*i.val)*power ((2:K)⁻¹) (2*i.val))*(T*H*power ((2:K)⁻¹) (2*i.val)):=by grind
       _=_:=by rw[←hProd];grind
   rw[he] at h
   have h2:=power_index_antitone ((2:K)⁻¹) (by grind) (by grind) i.val (2*i.val) (by omega)
   exact Std.le_trans h (OrderedRing.mul_le_mul_of_nonneg_left h2 hTH)
 have h:=integrated_linear_dyadic P (fun i x=>theta i*N i x) (fun i=>P.scale _ _ (hN i)) (T*H) hTH hBound
 grind
end R141MultiScaleBudgets
#print axioms R141MultiScaleBudgets.energy_sum_scale_bound
#print axioms R141MultiScaleBudgets.integral_sum_scale_bound

namespace R141MultiScaleBudgets
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141WeightedNorm R141DyadicEnvelopeBudgets R141DyadicNormBudgets R141PositiveRoots R141RationalMoments R141ActualHullNormal R141CapSupport
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem multiscale_first_moments (sup:SupExists (K:=K)){X:Type}(P:Volume X K)(d n:Nat)
 (N:Fin n→X→K)(theta:Fin n→K)(hNv:∀i,P.valid (N i))(hN0:∀i x,0≤N i x)(hTheta:∀i,0≤theta i)
 (hpN:∀i,P.valid (fun x=>pPow sup d (N i x)))
 (hpSum:P.valid (fun x=>pPow sup d (sumV (fun i=>theta i*N i x))))
 (t lam V T Ttop K1 K2 Kp eps:K)(ht:0<t)(ht1:t≤1)(hLam:0≤lam)(hLT:lam*t=1)(hMass:P.I (fun _=>1)=lam)
 (hV:1≤V)(hT:0≤T)(hTtop:0≤Ttop)(hK1:0≤K1)(hK2:0≤K2)(hKp:0≤Kp)(hEps:0≤eps)(hEpsSmall:eps≤Ttop*t*t)
 (hDecay:∀i,theta i≤T*t*power ((2:K)⁻¹) (4*i.val))
 (hL1:∀i,P.I (N i)≤K1*V*power (2:K) (2*i.val))
 (hL2:∀i,P.I (fun x=>N i x*N i x)≤K2*K2*V*power (2:K) (2*i.val))
 (hLp:∀i,P.I (fun x=>pPow sup d (N i x))≤Kp*V*power (2:K) (2*i.val))
 (a:X→K)(hAv:P.valid a)(ha:∀x,0≤a x)(hpA:P.valid (fun x=>pPow sup d (a x)))
 (hA:∀x,a x≤eps+sumV (fun i=>theta i*N i x)):
 let C1:=Ttop+2*T*K1
 let C2:=Ttop+2*T*K2
 let Cp:=pPow sup d 2*(pPow sup d Ttop+2*pPow sup d 2*pPow sup d T*Kp)
 P.I a≤C1*t*V∧
 P.I (fun x=>a x*a x)≤(C2*t)*(C2*t)*V∧
 P.I (fun x=>pPow sup d (a x))≤Cp*pPow sup d t*V:=by
 dsimp
 let f:=fun x=>sumV (fun i=>theta i*N i x)
 let R:=posRoot sup 2 V
 have hR:0<R:=(root_spec sup 2 (by omega) V (by grind)).1
 have hR2:R*R=V:=(root_two_square sup V (by grind)).2
 have hF:P.valid f:=finite_sum_valid P.toDomain _ (fun i=>P.scale _ _ (hNv i))
 have hF0:∀x,0≤f x:=fun x=>nonneg_sum _ (fun i=>OrderedRing.mul_nonneg (hTheta i) (hN0 i x))
 have hTop:0≤Ttop*t:=OrderedRing.mul_nonneg hTtop (by grind)
 have hTv:0≤T*t:=OrderedRing.mul_nonneg hT (by grind)
 have hMassE:P.I (fun _=>eps)=eps*lam:=by rw[volume_const,hMass]
 have hTop1:eps*lam≤Ttop*t*V:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hEpsSmall hLam
   have he:Ttop*t*t*lam=Ttop*t:=by grind
   rw[he] at h
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hV hTop
   grind
 have hL1':∀i,0≤P.I (N i)∧P.I (N i)≤(K1*V)*power (2:K) (2*i.val):=by
   intro i
   have h:=P.monotone (fun _=>0) _ (P.const 0) (hNv i) (hN0 i)
   rw[I_zero] at h
   exact ⟨h,hL1 i⟩
 have hI1:=integral_sum_scale_bound P N theta hNv hTheta (T*t) (K1*V) hTv (OrderedRing.mul_nonneg hK1 (by grind)) hDecay hL1'
 have hA1:=P.monotone _ _ hAv (P.add _ _ (P.const eps) hF) hA
 rw[P.linear_add _ _ (P.const eps) hF,hMassE] at hA1
 constructor
 · grind
 have hL2':∀i,energy P (fun _=>1) (N i)≤(K2*R*power (2:K) i.val)*(K2*R*power (2:K) i.val):=by
   intro i
   have h:=hL2 i
   have he:power (2:K) (2*i.val)=power (2:K) i.val*power (2:K) i.val:=by rw[show 2*i.val=i.val+i.val by omega,power_add]
   rw[he,←hR2] at h
   have he2:energy P (fun _=>1) (N i)=P.I (fun x=>N i x*N i x):=by unfold energy;congr 1;funext x;grind
   rw[he2]
   grind
 have hL2f:=energy_sum_scale_bound P N theta hNv hTheta (T*t) (K2*R) hTv (OrderedRing.mul_nonneg hK2 (by grind)) hDecay hL2'
 have hEps2:energy P (fun _=>1) (fun _=>eps)≤(Ttop*t*R)*(Ttop*t*R):=by
   unfold energy
   have he:(fun _:X=>(1:K)*(eps*eps))=(fun _=>eps*eps):=by funext x;grind
   rw[he,volume_const,hMass]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hEpsSmall hEps
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hEpsSmall (OrderedRing.mul_nonneg hTop (Std.le_of_lt ht))
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans h1 h2) hLam
   have he:Ttop*t*t*(Ttop*t*t)*lam=Ttop*t*(Ttop*t)*t:=by grind
   rw[he] at h3
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left (show t≤V by grind) (sq_nonneg (Ttop*t))
   unfold sq at h4
   rw[←hR2] at h4
   grind
 have hAdd2:=weighted_triangle P (fun _=>1) (fun _=>eps) f (P.const 1) (P.const eps) hF (fun _=>by grind)
    (Ttop*t*R) (2*(T*t)*(K2*R)) (OrderedRing.mul_nonneg hTop (Std.le_of_lt hR)) (by have h:=OrderedRing.mul_nonneg hTv (OrderedRing.mul_nonneg hK2 (Std.le_of_lt hR));grind) hEps2 hL2f
 have hA2:energy P (fun _=>1) a≤energy P (fun _=>1) (fun x=>eps+f x):=by
   unfold energy
   apply P.monotone _ _ (P.mul _ _ (P.const 1) (P.mul _ _ hAv hAv)) (P.mul _ _ (P.const 1) (P.mul _ _ (P.add _ _ (P.const eps) hF) (P.add _ _ (P.const eps) hF)))
   intro x
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (hA x) (ha x)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hA x) (show 0≤eps+f x by have h:=hF0 x;grind)
   grind
 have hA2':P.I (fun x=>a x*a x)≤(Ttop+2*T*K2)*t*((Ttop+2*T*K2)*t)*V:=by
   have h:=Std.le_trans hA2 hAdd2
   have e:energy P (fun _=>1) a=P.I (fun x=>a x*a x):=by unfold energy;congr 1;funext x;grind
   rw[e] at h
   rw[←hR2]
   grind
 refine ⟨hA2',?_⟩
 have hLpF:=integrated_p_envelope sup P d n N theta hN0 hTheta hpN hpSum (T*t) Kp V hTv hKp (by grind) hDecay hLp
 have hEpsP:P.I (fun _=>pPow sup d eps)≤pPow sup d Ttop*pPow sup d t*V:=by
   rw[volume_const,hMass]
   have h1:=pPow_mono sup d eps (Ttop*t*t) hEps hEpsSmall
   rw[pPow_mul sup d _ _ hTop (by grind),pPow_mul sup d _ _ hTtop (by grind)] at h1
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 hLam
   have htP:pPow sup d t≤t:=by
     have h:=pPow_small_le_square sup d t (by grind) ht1
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left ht1 (show 0≤t by grind)
     grind
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right htP hLam
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left (show pPow sup d t*lam≤1 by grind) (OrderedRing.mul_nonneg (pPow_nonneg sup d Ttop hTtop) (pPow_nonneg sup d t (by grind)))
   have h5:=OrderedRing.mul_le_mul_of_nonneg_left hV (OrderedRing.mul_nonneg (pPow_nonneg sup d Ttop hTtop) (pPow_nonneg sup d t (by grind)))
   grind
 have hPt:∀x,pPow sup d (a x)≤pPow sup d 2*(pPow sup d eps+pPow sup d (f x)):=fun x=>
   Std.le_trans (pPow_mono sup d _ _ (ha x) (hA x)) (pPow_add_upper sup d eps (f x) hEps (hF0 x))
 have hAddP:=P.monotone _ _ hpA (P.scale _ _ (P.add _ _ (P.const _) hpSum)) hPt
 rw[P.linear_scale _ _ (P.add _ _ (P.const _) hpSum),P.linear_add _ _ (P.const _) hpSum] at hAddP
 rw[pPow_mul sup d T t hT (by grind)] at hLpF
 have hCf:=OrderedRing.mul_le_mul_of_nonneg_left (show P.I (fun _=>pPow sup d eps)+P.I (fun x=>pPow sup d (f x))≤
   pPow sup d Ttop*pPow sup d t*V+2*pPow sup d 2*(pPow sup d T*pPow sup d t)*Kp*V by grind) (pPow_nonneg sup d 2 (by grind))
 grind
end R141MultiScaleBudgets
#print axioms R141MultiScaleBudgets.multiscale_first_moments

namespace R141MultiScaleBudgets
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141WeightedNorm R141DyadicEnvelopeBudgets R141DyadicNormBudgets R141PositiveRoots R141RationalMoments R141ActualHullNormal R141CapSupport R141Gram
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem actual_kernel_row_domination {X:Type}(P:Volume X K){n:Nat}(m:Fin n→Nat)
 (D:(i:Fin n)→Fin (m i)→X→Prop)(hD:∀i j,P.valid (indicator (D i j)))
 (theta:Fin n→K)(eps:K)(a:X→K)(ha:P.valid a)(hA0:∀x,0≤a x)(b:X→X→K)(hB:∀y,P.valid (fun x=>a x*b x y))
 (hBound:∀x y,b x y≤eps+sumV (fun i=>theta i*sumV (fun j=>indicator (D i j) x*indicator (D i j) y))):
 ∀y,P.I (fun x=>a x*b x y)≤eps*P.I a+
   sumV (fun i=>theta i*synthesize (fun j=>indicator (D i j)) (analysis P (fun _=>1) a (fun j=>indicator (D i j))) y):=by
 intro y
 let F:(i:Fin n)→Fin (m i)→X→K:=fun i j x=>indicator (D i j) x*a x
 have hF:∀i j,P.valid (F i j):=fun i j=>P.mul _ _ (hD i j) ha
 let G:Fin n→X→K:=fun i x=>theta i*sumV (fun j=>indicator (D i j) y*F i j x)
 have hG:∀i,P.valid (G i):=fun i=>P.scale _ _ (finite_sum_valid P.toDomain _ (fun j=>P.scale _ _ (hF i j)))
 have hGS:=finite_sum_valid P.toDomain _ hG
 have hEq:∀x, a x*(eps+sumV (fun i=>theta i*sumV (fun j=>indicator (D i j) x*indicator (D i j) y)))=
     eps*a x+sumV (fun i=>G i x):=by
   intro x
   have he:a x*sumV (fun i=>theta i*sumV (fun j=>indicator (D i j) x*indicator (D i j) y))=sumV (fun i=>G i x):=by
     rw[←sumV_scale]
     congr 1;funext i
     unfold G F
     have he:(fun j=>indicator (K:=K) (D i j) y*(indicator (D i j) x*a x))=
       (fun j=>a x*(indicator (D i j) x*indicator (D i j) y)):=by funext j;grind
     rw[he,sumV_scale]
     grind
   grind
 have hP:=P.monotone _ _ (hB y) (P.add _ _ (P.scale eps _ ha) hGS) (fun x=>by rw[←hEq];exact OrderedRing.mul_le_mul_of_nonneg_left (hBound x y) (hA0 x))
 rw[P.linear_add _ _ (P.scale eps _ ha) hGS,P.linear_scale _ _ ha,finite_sum_integral P _ hG] at hP
 have he:(fun i=>P.I (G i))=(fun i=>theta i*synthesize (fun j=>indicator (D i j)) (analysis P (fun _=>1) a (fun j=>indicator (D i j))) y):=by
   funext i
   unfold G synthesize analysis bilinear
   rw[P.linear_scale _ _ (finite_sum_valid P.toDomain _ (fun j=>P.scale _ _ (hF i j))),
      finite_sum_integral P _ (fun j=>P.scale _ _ (hF i j))]
   congr 1;congr 1;funext j
   rw[P.linear_scale _ _ (hF i j)]
   have he:(fun x=>1*(indicator (K:=K) (D i j) x*a x))=F i j:=by funext x;unfold F;grind
   rw[he]
   grind
 rw[he] at hP
 exact hP
theorem multiscale_kernel_row_moment (sup:SupExists (K:=K)){X:Type}(P:Volume X K)(d n:Nat)
 (m:Fin n→Nat)(D:(i:Fin n)→Fin (m i)→X→Prop)(hD:∀i j,P.valid (indicator (D i j)))
 (hpN:∀i,P.valid (fun x=>pPow sup d (countSet (K:=K) (D i) x)))
 (t lam V T Ttop K1 K2 C M H eps:K)(ht:0<t)(hV:1≤V)(hVU:V≤lam)(hLam:0≤lam)(hLT:lam*t=1)(hMass:P.I (fun _=>1)=lam)
 (hT:0≤T)(hTtop:0≤Ttop)(hK1:0≤K1)(hK2:0≤K2)(hC:0≤C)(hM:0≤M)(hH:0<H)(heps:0≤eps)(hepsB:eps≤Ttop*t*t)
 (hm:∀i,(m i:K)≤H*V*power (2:K) i.val)
 (hVol:∀i j,vol P (D i j)≤C*power (2:K) i.val)
 (hMom:∀i,P.I (fun x=>pPow sup d (countSet (D i) x))≤M*(m i:K)*power (2:K) i.val)
 (theta:Fin n→K)(hTheta:∀i,0≤theta i)(hDecay:∀i,theta i≤T*t*power ((2:K)⁻¹) (4*i.val))
 (a:X→K)(ha:P.valid a)(hA0:∀x,0≤a x)
 (hA1:P.I a≤K1*t*V)(hA2:P.I (fun x=>a x*a x)≤(K2*t)*(K2*t)*V)
 (b:X→X→K)(hB0:∀x y,0≤b x y)(hB:∀y,P.valid (fun x=>a x*b x y))
 (hRow:P.valid (fun y=>P.I (fun x=>a x*b x y)))
 (hBound:∀x y,b x y≤eps+sumV (fun i=>theta i*sumV (fun j=>indicator (D i j) x*indicator (D i j) y))):
 let C0:=Ttop*K1+2*T*(C+M)*pRoot sup d H*K2
 P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y))≤
 (C0*t*t)*(C0*t*t)*V*(pRoot sup d V*pRoot sup d V):=by
 dsimp
 let R:=posRoot sup 2 V
 let p:=pRoot sup d V
 let ph:=pRoot sup d H
 have hr:0<R:=(root_spec sup 2 (by omega) V (by grind)).1
 have hr2:R*R=V:=(root_two_square sup V (by grind)).2
 have hp:0<p:=pRoot_positive sup d V (by grind)
 have hph:0<ph:=pRoot_positive sup d H hH
 have hp1:1≤p:=by
   have h:=pRoot_mono sup d (1:K) V (by grind) hV
   have h1:pRoot sup d (1:K)=1:=by
     unfold pRoot
     rw[root_eq sup _ (by omega) 1 1 (by grind) (power_one _),power_one]
   rw[h1] at h;exact h
 let op:=fun i=>synthesize (fun j=>indicator (D i j)) (analysis P (fun _=>1) a (fun j=>indicator (D i j)))
 let g:=fun y=>sumV (fun i=>theta i*op i y)
 have hOp:∀i,P.valid (op i):=fun i=>synthesize_valid P _ (hD i) _
 have hg:P.valid g:=finite_sum_valid P.toDomain _ (fun i=>P.scale _ _ (hOp i))
 have hA2':energy P (fun _=>1) a≤(K2*t*R)*(K2*t*R):=by
   have h:=hA2
   rw[←hr2] at h
   have he:energy P (fun _=>1) a=P.I (fun x=>a x*a x):=by unfold energy;congr 1;funext x;grind
   rw[he]
   grind
 have hVol':∀i j,vol P (D i j)≤C*((1:K)*power (2:K) i.val):=by intro i j;have h:=hVol i j;grind
 have hMom':∀i,P.I (fun x=>pPow sup d (countSet (D i) x))≤M*(m i:K)*((1:K)*power (2:K) i.val):=by intro i;have h:=hMom i;grind
 have hg0:=dyadic_gram_operator sup P d n m D hD hpN 1 C M (H*V) (T*t) (by grind) hC hM (OrderedRing.mul_pos hH (by grind)) (OrderedRing.mul_nonneg hT (by grind)) hm hVol' hMom' theta hTheta hDecay a ha (K2*t*R) (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hK2 (by grind)) (by grind)) hA2'
 let C1:=2*T*(C+M)*ph*K2
 have hC1:0≤C1:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hT) (by grind)) (Std.le_of_lt hph)) hK2
 have hgB:energy P (fun _=>1) g≤(C1*t*t*R*p)*(C1*t*t*R*p):=by
   dsimp at hg0
   rw[pRoot_mul sup d H V hH (by grind)] at hg0
   change energy P (fun _=>1) g≤_ at hg0
   unfold C1 ph p
   grind
 have hAi0:0≤P.I a:=by
   have h:=P.monotone (fun _=>0) _ (P.const _) ha hA0
   rwa[I_zero] at h
 let c:=eps*P.I a
 have hc:0≤c:=OrderedRing.mul_nonneg heps hAi0
 have hC0:0≤Ttop*K1:=OrderedRing.mul_nonneg hTtop hK1
 have hcB:c≤Ttop*K1*t*t*t*V:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hepsB hAi0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hA1 (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hTtop (Std.le_of_lt ht)) (Std.le_of_lt ht))
   unfold c
   grind
 have hcE:energy P (fun _=>1) (fun _=>c)≤(Ttop*K1*t*t*R*p)*(Ttop*K1*t*t*R*p):=by
   unfold energy
   have he:(fun _:X=>(1:K)*(c*c))=(fun _=>c*c):=by funext x;grind
   rw[he,volume_const,hMass]
   have hB:0≤Ttop*K1*t*t*t*V:=by have h:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC0 (Std.le_of_lt ht)) (Std.le_of_lt ht)) (Std.le_of_lt ht)) (show 0≤V by grind);exact h
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hcB hc
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hcB hB
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans h1 h2) hLam
   have hTV:=OrderedRing.mul_le_mul_of_nonneg_left hVU (Std.le_of_lt ht)
   have hTv: t*V≤1:=by grind
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left hTv (sq_nonneg (Ttop*K1*t*t*R))
   unfold sq at h4
   have hEq:(Ttop*K1*t*t*t*V)*(Ttop*K1*t*t*t*V)*lam=(Ttop*K1*t*t*R)*(Ttop*K1*t*t*R)*(t*V):=by grind
   rw[hEq] at h3
   have hpSq:1≤p*p:=by have h:=OrderedRing.mul_le_mul_of_nonneg_right hp1 (Std.le_of_lt hp);grind
   have h5:=OrderedRing.mul_le_mul_of_nonneg_left hpSq (sq_nonneg (Ttop*K1*t*t*R))
   unfold sq at h5
   grind
 let row:=fun y=>P.I (fun x=>a x*b x y)
 have hRow0:∀y,0≤row y:=by
   intro y;have h:=P.monotone (fun _=>0) _ (P.const 0) (hB y) (fun x=>OrderedRing.mul_nonneg (hA0 x) (hB0 x y))
   rwa[I_zero] at h
 have hPt:=actual_kernel_row_domination P m D hD theta eps a ha hA0 b hB hBound
 have hDom:energy P (fun _=>1) row≤energy P (fun _=>1) (fun y=>c+g y):=by
   unfold energy
   apply P.monotone _ _ (P.mul _ _ (P.const _) (P.mul _ _ hRow hRow)) (P.mul _ _ (P.const _) (P.mul _ _ (P.add _ _ (P.const c) hg) (P.add _ _ (P.const c) hg)))
   intro y
   have h:row y≤c+g y:=hPt y
   have h0:=hRow0 y
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right h h0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤c+g y by grind)
   grind
 have hConst0:0≤Ttop*K1*t*t*R*p:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC0 (by grind)) (by grind)) (by grind)) (by grind)
 have hG00:0≤C1*t*t*R*p:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC1 (by grind)) (by grind)) (by grind)) (by grind)
 have hTri:=weighted_triangle P (fun _=>1) (fun _=>c) g (P.const 1) (P.const c) hg (fun _=>by grind)
   (Ttop*K1*t*t*R*p) (C1*t*t*R*p) hConst0 hG00 hcE hgB
 have h:=Std.le_trans hDom hTri
 have he:energy P (fun _=>1) row=P.I (fun y=>row y*row y):=by unfold energy;congr 1;funext y;grind
 rw[he] at h
 have hEq:(Ttop*K1*t*t*R*p+C1*t*t*R*p)*(Ttop*K1*t*t*R*p+C1*t*t*R*p)=((Ttop*K1+C1)*t*t)*((Ttop*K1+C1)*t*t)*(R*R)*(p*p):=by grind
 rw[hEq,hr2] at h
 exact h
end R141MultiScaleBudgets
#print axioms R141MultiScaleBudgets.multiscale_kernel_row_moment

