import R141PoissonCoupledPoincare
import R141Stein
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance R141Stein R141Wasserstein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem sum_second_norm {Ω:Type}(P:Expectation Ω K){m:Nat}(f:Fin m→Ω→K)(a:Fin m→K)
 (hf:∀i,P.valid (f i))(ha:∀i,0≤a i)(h:∀i,second P (f i)≤a i*a i):
 second P (fun z=>R141Polar.sumV (fun i=>f i z))≤R141Polar.sumV a*R141Polar.sumV a:=by
 induction m with
 |zero=>
   change second P (fun _=>0)≤0*0
   unfold second square
   have he:(fun _:Ω=>(0:K)*0)=(fun _=>0):=by funext z;grind
   rw[he,E_const P];grind
 |succ m ih=>
   simp only[R141Polar.sumV]
   have hPrev:=ih (fun i=>f i.castSucc) (fun i=>a i.castSucc) (fun i=>hf i.castSucc) (fun i=>ha i.castSucc) (fun i=>h i.castSucc)
   have hNon:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>a i.castSucc) (fun i=>ha i.castSucc)
   rw[R141Packing.sum_zero] at hNon
   exact triangle_second P _ _ (finite_sum_valid P.toDomain _ (fun i=>hf i.castSucc)) (hf (Fin.last m))
     _ _ hNon (ha (Fin.last m)) hPrev (h (Fin.last m))
theorem weighted_sum_second_norm {Ω:Type}(P:Expectation Ω K){m:Nat}(p a:Fin m→K)(f:Fin m→Ω→K)
 (hp0:∀i,0≤p i)(ha:∀i,0≤a i)(hf:∀i,P.valid (f i))(h:∀i,second P (f i)≤a i*a i):
 second P (fun z=>R141Polar.sumV (fun i=>p i*f i z))≤
   R141Polar.sumV (fun i=>p i*a i)*R141Polar.sumV (fun i=>p i*a i):=by
 apply sum_second_norm P _ _ (fun i=>P.scale _ _ (hf i)) (fun i=>OrderedRing.mul_nonneg (hp0 i) (ha i))
 intro i
 have hScale:=P.linear_scale (p i*p i) (square (f i)) (P.mul _ _ (hf i) (hf i))
 have he:square (fun z=>p i*f i z)=(fun z=>(p i*p i)*square (f i) z):=by funext z;unfold square;grind
 unfold second at *
 rw[he,hScale]
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left (h i) (sq_nonneg (p i))
 unfold sq at hh;grind
theorem fourth_marginal_left {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u:K)(hu:0≤u)(huL:u≤L)(H:S→K)(hH:UniformlyBounded H):
 fourth (coupledExpectation sup p ins (s,s) hp hp0 L u hu huL) (fun z=>H z.1)=
 fourth (markedExpectation sup p ins s hp hp0 L (by grind)) H:=by
 have hsq:=ub_mul H H hH hH
 have h4:=ub_mul _ _ hsq hsq
 obtain ⟨M,hM,h4⟩:=h4
 exact marked_marginal_left sup p ins s hp hp0 hIns L u M hu huL hM (fun z=>(H z*H z)*(H z*H z)) h4
theorem fourth_marginal_right {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u:K)(hu:0≤u)(huL:u≤L)(H:S→K)(hH:UniformlyBounded H):
 fourth (coupledExpectation sup p ins (s,s) hp hp0 L u hu huL) (fun z=>H z.2)=
 fourth (markedExpectation sup p ins s hp hp0 L (by grind)) H:=by
 have hsq:=ub_mul H H hH hH
 have h4:=ub_mul _ _ hsq hsq
 obtain ⟨M,hM,h4⟩:=h4
 exact marked_marginal_right sup p ins s hp hp0 hIns L u M hu huL hM (fun z=>(H z*H z)*(H z*H z)) h4
def secondAdd {S:Type}{m:Nat}(ins:S→Fin m→S)(G:S→K)(i j:Fin m)(z:S):K:=addOne ins (addOne ins G i) j z
def secondOrderBudget {m:Nat}(p A:Fin m→K)(B:Fin m→Fin m→K)(j:Fin m):K:=
 R141Polar.sumV (fun i=>p i*(2*A i*B i j+B i j*B i j))
theorem second_order_budget_nonneg {m:Nat}(p A:Fin m→K)(B:Fin m→Fin m→K)(hp:∀i,0≤p i)(hA:∀i,0≤A i)(hB:∀i j,0≤B i j)(j:Fin m):
 0≤secondOrderBudget p A B j:=by
 unfold secondOrderBudget
 have h:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>p i*(2*A i*B i j+B i j*B i j)) (fun i=>by
   have h1:=OrderedRing.mul_nonneg (hA i) (hB i j)
   have h2:=OrderedRing.mul_nonneg (hB i j) (hB i j)
   have hh:=OrderedRing.mul_nonneg (show 0≤(2:K) by grind) h1
   exact OrderedRing.mul_nonneg (hp i) (by grind))
 rwa[R141Packing.sum_zero] at h
end R141PoissonMarked
#print axioms R141PoissonMarked.weighted_sum_second_norm
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance R141Stein R141Wasserstein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def selectedAction {S:Type}{m:Nat}(ins:S→Fin m→S)(l r:Bool)(z:S×S)(i:Fin m):S×S:=
 (if l then ins z.1 i else z.1,if r then ins z.2 i else z.2)
theorem mark_cross_second_action {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u:K)(hu:0≤u)(huL:u≤L)(G:S→K)(hG:UniformlyBounded G)(A:Fin m→K)(B:Fin m→Fin m→K)
 (hA:∀i,0≤A i)(hB:∀i j,0≤B i j)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L (by grind)) (addOne ins G i)≤(A i*A i)*(A i*A i))
 (hBf:∀i j,fourth (markedExpectation sup p ins s hp hp0 L (by grind)) (secondAdd ins G i j)≤(B i j*B i j)*(B i j*B i j))
 (l r:Bool)(j:Fin m):
 second (coupledExpectation sup p ins (s,s) hp hp0 L u hu huL)
   (addOne (selectedAction ins l r) (markCross p ins G) j)≤
 secondOrderBudget p A B j*secondOrderBudget p A B j:=by
 let P:=coupledExpectation sup p ins (s,s) hp hp0 L u hu huL
 let D:=addOne ins G
 let E:=fun i=>secondAdd ins G i j
 let f:=fun i (z:S×S)=>D i z.1
 let g:=fun i (z:S×S)=>D i z.2
 let df:=fun i (z:S×S)=>if l then E i z.1 else 0
 let dg:=fun i (z:S×S)=>if r then E i z.2 else 0
 have hD:∀i,UniformlyBounded (D i):=fun i=>addOne_ub ins G hG i
 have hE:∀i,UniformlyBounded (E i):=fun i=>addOne_ub ins (D i) (hD i) j
 have hf:∀i,P.valid (f i):=by
   intro i;obtain ⟨M,hM,h⟩:=hD i;exact ⟨M,hM,fun z=>h z.1⟩
 have hg:∀i,P.valid (g i):=by
   intro i;obtain ⟨M,hM,h⟩:=hD i;exact ⟨M,hM,fun z=>h z.2⟩
 have hdf:∀i,P.valid (df i):=by
   intro i;obtain ⟨M,hM,h⟩:=hE i
   refine ⟨M,hM,?_⟩;intro z;unfold df;split
   · exact h z.1
   · unfold bounded;grind
 have hdg:∀i,P.valid (dg i):=by
   intro i;obtain ⟨M,hM,h⟩:=hE i
   refine ⟨M,hM,?_⟩;intro z;unfold dg;split
   · exact h z.2
   · unfold bounded;grind
 have hff:∀i,fourth P (f i)≤(A i*A i)*(A i*A i):=by
   intro i;unfold P f
   rw[fourth_marginal_left sup p ins s hp hp0 hIns L u hu huL (D i) (hD i)]
   exact hAf i
 have hgg:∀i,fourth P (g i)≤(A i*A i)*(A i*A i):=by
   intro i;unfold P g
   rw[fourth_marginal_right sup p ins s hp hp0 hIns L u hu huL (D i) (hD i)]
   exact hAf i
 have hddf:∀i,fourth P (df i)≤(B i j*B i j)*(B i j*B i j):=by
   intro i
   cases l with
   |false=>
     have he:df i=(fun _=>0):=rfl
     rw[he]
     unfold fourth second square
     have he:(fun _:S×S=>(0:K)*0*(0*0))=(fun _=>0):=by funext z;grind
     rw[he,E_const P]
     exact sq_nonneg (B i j*B i j)
   |true=>
     unfold P df
     have he:(fun z:S×S=>if true then E i z.1 else 0)=(fun z:S×S=>E i z.1):=rfl
     rw[he,fourth_marginal_left sup p ins s hp hp0 hIns L u hu huL (E i) (hE i)]
     exact hBf i j
 have hddg:∀i,fourth P (dg i)≤(B i j*B i j)*(B i j*B i j):=by
   intro i
   cases r with
   |false=>
     have he:dg i=(fun _=>0):=rfl
     rw[he]
     unfold fourth second square
     have he:(fun _:S×S=>(0:K)*0*(0*0))=(fun _=>0):=by funext z;grind
     rw[he,E_const P]
     exact sq_nonneg (B i j*B i j)
   |true=>
     unfold P dg
     have he:(fun z:S×S=>if true then E i z.2 else 0)=(fun z:S×S=>E i z.2):=rfl
     rw[he,fourth_marginal_right sup p ins s hp hp0 hIns L u hu huL (E i) (hE i)]
     exact hBf i j
 let q:=fun i=>2*A i*B i j+B i j*B i j
 let F:=fun i z=>(f i z+df i z)*(g i z+dg i z)-f i z*g i z
 have hF:∀i,P.valid (F i):=fun i=>domain_sub P.toDomain _ _
   (P.mul _ _ (P.add _ _ (hf i) (hdf i)) (P.add _ _ (hg i) (hdg i))) (P.mul _ _ (hf i) (hg i))
 have hq:∀i,0≤q i:=by
   intro i
   have h1:=OrderedRing.mul_nonneg (hA i) (hB i j)
   have h2:=OrderedRing.mul_nonneg (hB i j) (hB i j)
   have h3:=OrderedRing.mul_nonneg (show 0≤(2:K) by grind) h1
   unfold q;grind
 have hL2:∀i,second P (F i)≤q i*q i:=fun i=>product_diff_second P (f i) (g i) (df i) (dg i) (hf i) (hg i) (hdf i) (hdg i)
   (A i) (B i j) (hA i) (hB i j) (hff i) (hgg i) (hddf i) (hddg i)
 have h:=weighted_sum_second_norm P p q F hp0 hq hF hL2
 have he:addOne (selectedAction ins l r) (markCross p ins G) j=(fun z=>R141Polar.sumV (fun i=>p i*F i z)):=by
   funext z
   unfold addOne markCross
   have hsub:∀(a b:Fin m→K),R141Polar.sumV (fun i=>a i-b i)=R141Polar.sumV a-R141Polar.sumV b:=by
     intro a b
     have hh:(fun i=>a i-b i)=(fun i=>a i+(-1)*b i):=by funext i;grind
     rw[hh,R141Polar.sumV_add,R141Polar.sumV_scale];grind
   rw[←hsub]
   congr 1;funext i
   unfold F f g df dg E D secondAdd addOne selectedAction
   cases l <;> cases r <;> simp <;> grind
 rw[he]
 exact h
end R141PoissonMarked
#print axioms R141PoissonMarked.mark_cross_second_action
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance R141Stein R141Wasserstein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expected_mark_energy {S:Type}{m:Nat}(P:Expectation S K)(p:Fin m→K)(a:S→Fin m→S)(f:S→K)
 (h:∀i,P.valid (addOne a f i)):
 P.E (markEnergy p a f)=R141Polar.sumV (fun i=>p i*second P (addOne a f i)):=by
 let F:=fun i z=>p i*(addOne a f i z*addOne a f i z)
 have hF:∀i,P.valid (F i):=fun i=>P.scale _ _ (P.mul _ _ (h i) (h i))
 have he:=expectation_finite_sum P F hF
 have hE:(fun i=>P.E (F i))=(fun i=>p i*second P (addOne a f i)):=funext (fun i=>P.linear_scale _ _ (P.mul _ _ (h i) (h i)))
 rw[hE] at he
 exact he
theorem mark_cross_second_variance {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u:K)(hu:0≤u)(huL:u≤L)(G:S→K)(hG:UniformlyBounded G)(A:Fin m→K)(B:Fin m→Fin m→K)
 (hA:∀i,0≤A i)(hB:∀i j,0≤B i j)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L (by grind)) (addOne ins G i)≤(A i*A i)*(A i*A i))
 (hBf:∀i j,fourth (markedExpectation sup p ins s hp hp0 L (by grind)) (secondAdd ins G i j)≤(B i j*B i j)*(B i j*B i j)):
 sdSq (coupledExpectation sup p ins (s,s) hp hp0 L u hu huL) (markCross p ins G)≤
 2*L*R141Polar.sumV (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j)):=by
 let P:=coupledExpectation sup p ins (s,s) hp hp0 L u hu huL
 let U:=markCross p ins G
 obtain ⟨M,hM,hG0⟩:=hG
 have hUb:UniformlyBounded U:=⟨(2*M)*(2*M),OrderedRing.mul_nonneg (by grind) (by grind),mark_cross_bound p ins hp hp0 G M hM hG0⟩
 have hUV:P.valid U:=hUb
 have hUbG:UniformlyBounded G:=⟨M,hM,hG0⟩
 let Q:=R141Polar.sumV (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))
 have hQ:0≤Q:=by
   have h:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))
     (fun j=>OrderedRing.mul_nonneg (hp0 j) (sq_nonneg _))
   rw[R141Packing.sum_zero] at h
   exact h
 have hE:∀l r:Bool,P.E (markEnergy p (selectedAction ins l r) U)≤Q:=by
   intro l r
   rw[expected_mark_energy P p _ U (fun j=>addOne_ub _ U hUb j)]
   unfold Q
   apply R141Packing.sum_le
   intro j
   exact OrderedRing.mul_le_mul_of_nonneg_left
     (mark_cross_second_action sup p ins s hp hp0 hIns L u hu huL G hUbG A B hA hB hAf hBf l r j) (hp0 j)
 have hLeft:=hE true false
 have hRight:=hE false true
 have hShared:=hE true true
 change P.E (markEnergy p (leftAction ins) U)≤Q at hLeft
 change P.E (markEnergy p (rightAction ins) U)≤Q at hRight
 change P.E (markEnergy p (sharedAction ins) U)≤Q at hShared
 obtain ⟨N,hN,hU⟩:=hUb
 have hPC:=coupled_poincare_three sup p ins (s,s) hp hp0 hIns L u N hu huL hN U hU
 have h1:P.valid (markEnergy p (rightAction ins) U):=kernelEnergy_ub p _ hp hp0 U ⟨N,hN,hU⟩
 have h2:P.valid (markEnergy p (leftAction ins) U):=kernelEnergy_ub p _ hp hp0 U ⟨N,hN,hU⟩
 have h3:P.valid (markEnergy p (sharedAction ins) U):=kernelEnergy_ub p _ hp hp0 U ⟨N,hN,hU⟩
 change second P U-P.E U*P.E U≤P.E (fun z=>(L-u)*markEnergy p (rightAction ins) U z+
   (L-u)*markEnergy p (leftAction ins) U z+u*markEnergy p (sharedAction ins) U z) at hPC
 rw[P.linear_add _ _ (P.add _ _ (P.scale _ _ h1) (P.scale _ _ h2)) (P.scale _ _ h3),
    P.linear_add _ _ (P.scale _ _ h1) (P.scale _ _ h2),P.linear_scale _ _ h1,P.linear_scale _ _ h2,P.linear_scale _ _ h3] at hPC
 rw[center_second P U hUV]
 have hA1:=OrderedRing.mul_le_mul_of_nonneg_left hLeft (show 0≤L-u by grind)
 have hA2:=OrderedRing.mul_le_mul_of_nonneg_left hRight (show 0≤L-u by grind)
 have hA3:=OrderedRing.mul_le_mul_of_nonneg_left hShared hu
 have hA4:=OrderedRing.mul_nonneg hu hQ
 change second P U-P.E U*P.E U≤2*L*Q
 grind
end R141PoissonMarked
#print axioms R141PoissonMarked.mark_cross_second_variance
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance R141Stein R141Wasserstein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def markCrossPair {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(H G:S→K)(z:S×S):K:=
 R141Polar.sumV (fun i=>p i*(addOne ins H i z.1*addOne ins G i z.2))
theorem coupled_stein_integrand_bound {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u C S0:K)(hu:0≤u)(huL:u≤L)(hC:0≤C)(hS:0≤S0)
 (G H J:S→K)(hG:UniformlyBounded G)(hH:UniformlyBounded H)(hJ:∀z,bounded C (J z))
 (A Pow:Fin m→K)(hA:∀i,0≤A i)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L (by grind)) (addOne ins G i)≤(A i*A i)*(A i*A i))
 (hPow:∀i,(A i≤1→A i*A i*A i≤Pow i)∧(1≤A i→A i*A i≤Pow i))
 (hR2:∀i z,(addOne ins H i z-J z*addOne ins G i z)*(addOne ins H i z-J z*addOne ins G i z)≤
    (C*C)*(addOne ins G i z*addOne ins G i z))
 (hR4:∀i z,(addOne ins H i z-J z*addOne ins G i z)*(addOne ins H i z-J z*addOne ins G i z)≤
    (C*C)*((addOne ins G i z*addOne ins G i z)*(addOne ins G i z*addOne ins G i z)))
 (hVar:sdSq (coupledExpectation sup p ins (s,s) hp hp0 L u hu huL) (markCross p ins G)≤S0*S0):
 Bound (C*(S0+R141Polar.sumV (fun i=>p i*Pow i)))
  (markedSingle sup p ins s L J*markedCoupled sup p ins (s,s) L u (markCross p ins G)-
   markedCoupled sup p ins (s,s) L u (markCrossPair p ins H G)):=by
 let P:=coupledExpectation sup p ins (s,s) hp hp0 L u hu huL
 let U:=markCross p ins G
 let V:=markCrossPair p ins H G
 let gp:=fun z:S×S=>J z.1
 let D:=addOne ins G
 let R:=fun i z=>addOne ins H i z-J z*D i z
 let F:=fun i (z:S×S)=>R i z.1*D i z.2
 have hD:∀i,UniformlyBounded (D i):=fun i=>addOne_ub ins G hG i
 have hJ0:UniformlyBounded J:=⟨C,hC,hJ⟩
 have hR:∀i,UniformlyBounded (R i):=by
   intro i
   obtain ⟨M,hM,h1⟩:=addOne_ub ins H hH i
   obtain ⟨N,hN,h2⟩:=ub_mul J (D i) hJ0 (hD i)
   exact ⟨M+N,by grind,fun z=>bound_sub _ _ _ _ (h1 z) (h2 z)⟩
 have hUb:UniformlyBounded U:=by
   obtain ⟨M,hM,hG⟩:=hG
   exact ⟨(2*M)*(2*M),OrderedRing.mul_nonneg (by grind) (by grind),mark_cross_bound p ins hp hp0 G M hM hG⟩
 have hgp:P.valid gp:=⟨C,hC,fun z=>hJ z.1⟩
 have hU:P.valid U:=hUb
 have hgp2:second P gp≤C*C:=by
   unfold second
   have h:=P.monotone (square gp) (fun _=>C*C) (P.mul _ _ hgp hgp) (P.const _)
     (fun z=> (bound_product _ _ _ _ hC hC (hJ z.1) (hJ z.1)).2)
   rwa[E_const P] at h
 have hCov:=cross_bound P gp (centered P U) hgp (center_valid P U hU) C S0 hC hS hgp2 hVar
 have hCovEq:cross P gp (centered P U)=P.E (fun z=>gp z*U z)-P.E gp*P.E U:=by
   unfold cross centered
   have he:(fun z=>gp z*(U z-P.E U))=(fun z=>gp z*U z-(P.E U)*gp z):=by funext z;grind
   rw[he,E_sub P _ _ (P.mul _ _ hgp hU) (P.scale _ _ hgp),P.linear_scale _ _ hgp];grind
 rw[hCovEq] at hCov
 have hf:∀i,P.valid (F i):=by
   intro i
   obtain ⟨M,hM,h1⟩:=hR i
   obtain ⟨N,hN,h2⟩:=hD i
   exact ⟨M*N,OrderedRing.mul_nonneg hM hN,fun z=>bound_product _ _ _ _ hM hN (h1 z.1) (h2 z.2)⟩
 have hRem:∀i,Bound (C*Pow i) (P.E (F i)):=by
   intro i
   obtain ⟨M,hM,hD1⟩:=hD i
   obtain ⟨N,hN,hR1⟩:=hR i
   let d:=fun z:S×S=>D i z.1
   let t:=fun z:S×S=>D i z.2
   let r:=fun z:S×S=>R i z.1
   have hd:P.valid d:=⟨M,hM,fun z=>hD1 z.1⟩
   have ht:P.valid t:=⟨M,hM,fun z=>hD1 z.2⟩
   have hr:P.valid r:=⟨N,hN,fun z=>hR1 z.1⟩
   have hD4:fourth P d≤(A i*A i)*(A i*A i):=by
     unfold P d
     rw[fourth_marginal_left sup p ins s hp hp0 hIns L u hu huL (D i) (hD i)]
     exact hAf i
   have hT4:fourth P t≤(A i*A i)*(A i*A i):=by
     unfold P t
     rw[fourth_marginal_right sup p ins s hp hp0 hIns L u hu huL (D i) (hD i)]
     exact hAf i
   have h:=remainder_cross P d t r hd ht hr (A i) C (hA i) hC hD4 hT4 (fun z=>hR2 i z.1) (fun z=>hR4 i z.1)
   change Bound (C*Pow i) (cross P r t)
   unfold Bound
   by_cases hAi:A i≤1
   · have hM:=OrderedRing.mul_le_mul_of_nonneg_left ((hPow i).1 hAi) hC
     have h1:=h.2.1;have h2:=h.2.2;grind
   · have hM:=OrderedRing.mul_le_mul_of_nonneg_left ((hPow i).2 (by grind)) hC
     have h1:=h.1.1;have h2:=h.1.2;grind
 let Rem:=fun z=>R141Polar.sumV (fun i=>p i*F i z)
 have hRvalid:P.valid Rem:=finite_sum_valid P.toDomain _ (fun i=>P.scale _ _ (hf i))
 have hREq:P.E Rem=R141Polar.sumV (fun i=>p i*P.E (F i)):=by
   unfold Rem
   rw[expectation_finite_sum P _ (fun i=>P.scale _ _ (hf i))]
   congr 1;funext i;exact P.linear_scale _ _ (hf i)
 have hRB:Bound (C*R141Polar.sumV (fun i=>p i*Pow i)) (P.E Rem):=by
   rw[hREq]
   have hlo:=R141Packing.sum_le (fun i=>p i*(-(C*Pow i))) (fun i=>p i*P.E (F i))
      (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hRem i).1 (hp0 i))
   have hhi:=R141Packing.sum_le (fun i=>p i*P.E (F i)) (fun i=>p i*(C*Pow i))
      (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hRem i).2 (hp0 i))
   have he:(fun i=>p i*(-(C*Pow i)))=(fun i=>(-C)*(p i*Pow i)):=by funext i;grind
   have he2:(fun i=>p i*(C*Pow i))=(fun i=>C*(p i*Pow i)):=by funext i;grind
   rw[he,R141Polar.sumV_scale] at hlo;rw[he2,R141Polar.sumV_scale] at hhi
   unfold Bound;grind
 have hV:V=(fun z=>gp z*U z+Rem z):=by
   funext z
   unfold V markCrossPair U markCross Rem
   rw[←R141Polar.sumV_scale,←R141Polar.sumV_add]
   congr 1;funext i
   unfold gp F R D addOne
   grind
 have hVE:P.E V=P.E (fun z=>gp z*U z)+P.E Rem:=by rw[hV,P.linear_add _ _ (P.mul _ _ hgp hU) hRvalid]
 have hMean:P.E gp=markedSingle sup p ins s L J:=marked_marginal_left sup p ins s hp hp0 hIns L u C hu huL hC J hJ
 change Bound (C*(S0+R141Polar.sumV (fun i=>p i*Pow i))) (markedSingle sup p ins s L J*P.E U-P.E V)
 rw[←hMean,hVE]
 unfold Bound at *
 grind
end R141PoissonMarked
#print axioms R141PoissonMarked.coupled_stein_integrand_bound
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance R141Stein R141Wasserstein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem left_sums_linear (F G:K→K)(L c:K)(n:Nat):
 leftSums (fun u=>c*F u-G u) L n=c*leftSums F L n-leftSums G L n:=by
 unfold leftSums
 let h:=L/((n+1:Nat):K)
 have he:(fun j:Nat=>h*(c*F ((j:K)*h)-G ((j:K)*h)))=(fun j:Nat=>c*(h*F ((j:K)*h))-h*G ((j:K)*h)):=by funext j;grind
 change series (fun j:Nat=>h*(c*F ((j:K)*h)-G ((j:K)*h))) (n+1)=
   c*series (fun j:Nat=>h*F ((j:K)*h)) (n+1)-series (fun j:Nat=>h*G ((j:K)*h)) (n+1)
 rw[he,series_sub,series_scale]
theorem finite_marked_second_order_stein {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L C S0:K)(hL:0≤L)(hC:0≤C)(hS:0≤S0)
 (G H J:S→K)(hG:UniformlyBounded G)(hH:UniformlyBounded H)(hJ:∀z,bounded C (J z))
 (hMean:markedSingle sup p ins s L G=0)(hSecond:markedSingle sup p ins s L (fun z=>G z*G z)=1)
 (A Pow:Fin m→K)(B:Fin m→Fin m→K)(hA:∀i,0≤A i)(hB:∀i j,0≤B i j)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L hL) (addOne ins G i)≤(A i*A i)*(A i*A i))
 (hBf:∀i j,fourth (markedExpectation sup p ins s hp hp0 L hL) (secondAdd ins G i j)≤(B i j*B i j)*(B i j*B i j))
 (hPow:∀i,(A i≤1→A i*A i*A i≤Pow i)∧(1≤A i→A i*A i≤Pow i))
 (hR2:∀i z,(addOne ins H i z-J z*addOne ins G i z)*(addOne ins H i z-J z*addOne ins G i z)≤
    (C*C)*(addOne ins G i z*addOne ins G i z))
 (hR4:∀i z,(addOne ins H i z-J z*addOne ins G i z)*(addOne ins H i z-J z*addOne ins G i z)≤
    (C*C)*((addOne ins G i z*addOne ins G i z)*(addOne ins G i z*addOne ins G i z)))
 (hBudget:2*L*R141Polar.sumV (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))≤S0*S0):
 Bound (L*C*(S0+R141Polar.sumV (fun i=>p i*Pow i)))
   (markedSingle sup p ins s L J-markedSingle sup p ins s L (fun z=>H z*G z)):=by
 let U:=fun u=>markedCoupled sup p ins (s,s) L u (markCross p ins G)
 let V:=fun u=>markedCoupled sup p ins (s,s) L u (markCrossPair p ins H G)
 let c:=markedSingle sup p ins s L J
 let F:=fun u=>c*U u-V u
 let E:=C*(S0+R141Polar.sumV (fun i=>p i*Pow i))
 have hPoint:∀u,0≤u→u≤L→Bound E (F u):=by
   intro u hu huL
   have hVar:=mark_cross_second_variance sup p ins s hp hp0 hIns L u hu huL G hG A B hA hB hAf hBf
   exact coupled_stein_integrand_bound sup p ins s hp hp0 hIns L u C S0 hu huL hC hS G H J hG hH hJ A Pow hA hAf hPow hR2 hR4 (by grind)
 obtain ⟨M,hM,hG0⟩:=hG
 obtain ⟨N,hN,hH0⟩:=hH
 have hU:=finite_marked_poisson_covariance sup p ins s hp hp0 hIns L M hL hM G G hG0 hG0
 rw[hMean,hSecond] at hU
 have he:(1:K)-0*0=1:=by grind
 rw[he] at hU
 have hUconv:Conv (leftSums U L) 1:=hU
 have hV:=finite_marked_poisson_covariance sup p ins s hp hp0 hIns L (M+N) hL (by grind) H G
   (fun z=>bound_relax _ _ _ (hH0 z) (by grind)) (fun z=>bound_relax _ _ _ (hG0 z) (by grind))
 rw[hMean] at hV
 have he2:markedSingle sup p ins s L (fun z=>H z*G z)-markedSingle sup p ins s L H*0=
    markedSingle sup p ins s L (fun z=>H z*G z):=by grind
 rw[he2] at hV
 have hVconv:Conv (leftSums V L) (markedSingle sup p ins s L (fun z=>H z*G z)):=hV
 have hc:=conv_sub _ _ _ _ (conv_mul (fun _=>c) _ c 1 (conv_const c) hUconv) hVconv
 have hEq:(fun n=>c*leftSums U L n-leftSums V L n)=leftSums F L:=funext (fun n=>(left_sums_linear U V L c n).symm)
 rw[hEq] at hc
 have hc1:c*1=c:=by grind
 rw[hc1] at hc
 have hPos:=riemann_upper F L _ E hL (fun u hu huL=>(hPoint u hu huL).2) hc
 have hNeg:=riemann_lower F L _ (-E) hL (fun u hu huL=>(hPoint u hu huL).1) hc
 unfold E c Bound at *
 grind
end R141PoissonMarked
#print axioms R141PoissonMarked.finite_marked_second_order_stein
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance R141Stein R141Wasserstein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
-- Exact finite-mark second-order Stein test inequality. The scalar test
-- identity and Taylor inequalities are explicit: the Gaussian Stein
-- differential equation/library realization is deliberately not asserted.
theorem finite_marked_normal_test {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L C S0:K)(hL:0≤L)(hC:0≤C)(hS:0≤S0)
 (G H J test:S→K)(target:K)(hG:UniformlyBounded G)(hH:UniformlyBounded H)(hJ:∀z,bounded C (J z))(hTest:UniformlyBounded test)
 (hStein:∀z,test z-target=J z-H z*G z)
 (hMean:markedSingle sup p ins s L G=0)(hSecond:markedSingle sup p ins s L (fun z=>G z*G z)=1)
 (A Pow:Fin m→K)(B:Fin m→Fin m→K)(hA:∀i,0≤A i)(hB:∀i j,0≤B i j)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L hL) (addOne ins G i)≤(A i*A i)*(A i*A i))
 (hBf:∀i j,fourth (markedExpectation sup p ins s hp hp0 L hL) (secondAdd ins G i j)≤(B i j*B i j)*(B i j*B i j))
 (hPow:∀i,(A i≤1→A i*A i*A i≤Pow i)∧(1≤A i→A i*A i≤Pow i))
 (hR2:∀i z,(addOne ins H i z-J z*addOne ins G i z)*(addOne ins H i z-J z*addOne ins G i z)≤
    (C*C)*(addOne ins G i z*addOne ins G i z))
 (hR4:∀i z,(addOne ins H i z-J z*addOne ins G i z)*(addOne ins H i z-J z*addOne ins G i z)≤
    (C*C)*((addOne ins G i z*addOne ins G i z)*(addOne ins G i z*addOne ins G i z)))
 (hBudget:2*L*R141Polar.sumV (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))≤S0*S0):
 Bound (L*C*(S0+R141Polar.sumV (fun i=>p i*Pow i)))
   (markedSingle sup p ins s L test-target):=by
 have h:=finite_marked_second_order_stein sup p ins s hp hp0 hIns L C S0 hL hC hS G H J hG hH hJ hMean hSecond
   A Pow B hA hB hAf hBf hPow hR2 hR4 hBudget
 let P:=markedExpectation sup p ins s hp hp0 L hL
 have hv:P.valid J:=⟨C,hC,hJ⟩
 have he:(fun z=>test z-target)=(fun z=>J z-H z*G z):=funext hStein
 have hEq:=congrArg P.E he
 rw[E_sub P _ _ hTest (P.const target),E_const P,E_sub P _ _ hv (P.mul _ _ hH hG)] at hEq
 change markedSingle sup p ins s L test-target=markedSingle sup p ins s L J-markedSingle sup p ins s L (fun z=>H z*G z) at hEq
 rw[hEq]
 exact h
end R141PoissonMarked
#print axioms R141PoissonMarked.finite_marked_normal_test
