import R141PoissonFiniteLimitTransfer
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def countMomentPoly (lam:K)(n:Nat):K:=series (fun k=>((k:Nat):K)*weight lam k) n
def countFactorialSecondPoly (lam:K)(n:Nat):K:=series (fun k=>((k:Nat):K)*(((k:Nat):K)-1)*weight lam k) n
theorem first_moment_shift (lam:K)(n:Nat):
 countMomentPoly lam (n+1)=lam*poissonPoly lam (fun _=>1) n:=by
 unfold countMomentPoly poissonPoly
 rw[series_shift]
 have he:(fun k=>((k+1:Nat):K)*weight lam (k+1))=(fun k=>lam*(weight lam k*1)):=by
   funext k
   have h:=weight_recur lam k;grind
 rw[he,series_scale]
 have h0:((0:Nat):K)*weight lam 0=0:=by grind
 rw[h0];grind
theorem second_factorial_moment_shift (lam:K)(n:Nat):
 countFactorialSecondPoly lam (n+2)=lam*lam*poissonPoly lam (fun _=>1) n:=by
 unfold countFactorialSecondPoly poissonPoly
 rw[series_shift,series_shift]
 have he:(fun k=>((k+2:Nat):K)*(((k+2:Nat):K)-1)*weight lam (k+2))=(fun k=>(lam*lam)*(weight lam k*1)):=by
   funext k
   have h1:=weight_recur lam (k+1)
   have h2:=weight_recur lam k
   have hc:((k+2:Nat):K)-1=((k+1:Nat):K):=by grind
   rw[hc]
   have hEq:((k+2:Nat):K)*((k+1:Nat):K)*weight lam (k+2)=((k+1:Nat):K)*(((k+2:Nat):K)*weight lam (k+2)):=by grind
   rw[hEq,h1]
   have hE:((k+1:Nat):K)*(lam*weight lam (k+1))=lam*(((k+1:Nat):K)*weight lam (k+1)):=by grind
   rw[hE,h2];grind
 have hfun:(fun i=>((i+1+1:Nat):K)*(((i+1+1:Nat):K)-1)*weight lam (i+1+1))=
   (fun k=>((k+2:Nat):K)*(((k+2:Nat):K)-1)*weight lam (k+2)):=by funext k;rfl
 rw[hfun,he,series_scale]
 grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem conv_from_tail_shift (f:Nat→K)(a:K)(shift:Nat)(h:Conv (fun n=>f (n+shift)) a):Conv f a:=by
 intro eps he
 obtain ⟨N,hN⟩:=h eps he
 refine ⟨N+shift,?_⟩
 intro n hn
 have hh:=hN (n-shift) (by omega)
 have hE:n-shift+shift=n:=by omega
 change Bound eps (f (n-shift+shift)-a) at hh
 rwa[hE] at hh
theorem poisson_count_moments (sup:SupExists (K:=K))(lam:K)(hlam:0≤lam):
 Conv (fun n=>countMomentPoly lam n/SeriesValue sup lam (fun _=>1)) lam∧
 Conv (fun n=>countFactorialSecondPoly lam n/SeriesValue sup lam (fun _=>1)) (lam*lam):=by
 let E:=SeriesValue sup lam (fun _=>1)
 have hE:1≤E:=partition_ge_one sup lam hlam
 have hc:=Field.mul_inv_cancel (show E≠0 by grind)
 have hC:=series_value_conv sup lam 1 hlam (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
 have h1:Conv (fun n=>countMomentPoly lam (n+1)) (lam*E):=by
   have h:=conv_mul (fun _=>lam) _ lam E (conv_const _) hC
   have he:(fun n=>lam*poissonPoly lam (fun _=>1) n)=(fun n=>countMomentPoly lam (n+1)):=funext (fun n=>(first_moment_shift lam n).symm)
   rwa[he] at h
 have h2:Conv (fun n=>countFactorialSecondPoly lam (n+2)) ((lam*lam)*E):=by
   have h:=conv_mul (fun _=>lam*lam) _ _ E (conv_const _) hC
   have he:(fun n=>(lam*lam)*poissonPoly lam (fun _=>1) n)=(fun n=>countFactorialSecondPoly lam (n+2)):=funext (fun n=>(second_factorial_moment_shift lam n).symm)
   rwa[he] at h
 have ha:=conv_from_tail_shift _ _ 1 h1
 have hb:=conv_from_tail_shift _ _ 2 h2
 have hA:=conv_mul _ (fun _=>E⁻¹) _ _ ha (conv_const _)
 have hB:=conv_mul _ (fun _=>E⁻¹) _ _ hb (conv_const _)
 have he1:(lam*E)*E⁻¹=lam:=by grind
 have he2:((lam*lam)*E)*E⁻¹=lam*lam:=by grind
 have hEq1:(fun n=>countMomentPoly lam n*E⁻¹)=(fun n=>countMomentPoly lam n/E):=by funext n;grind
 have hEq2:(fun n=>countFactorialSecondPoly lam n*E⁻¹)=(fun n=>countFactorialSecondPoly lam n/E):=by funext n;grind
 rw[he1,hEq1] at hA;rw[he2,hEq2] at hB
 exact ⟨hA,hB⟩
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.poisson_count_moments
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def atZero (k:Nat):K:=if k=0 then 1 else 0
theorem poisson_zero_mass (sup:SupExists (K:=K))(lam:K)(hlam:0≤lam):
 PoissonExpectation sup lam (atZero (K:=K))=(SeriesValue sup lam (fun _=>1))⁻¹:=by
 have h:∀n,poissonPoly lam (atZero (K:=K)) (n+1)=1:=by
   intro n;induction n with
   |zero=>unfold poissonPoly series;change (0:K)+weight lam 0*atZero 0=1;unfold weight atZero;grind
   |succ n ih=>
     unfold poissonPoly at *
     rw[series_succ,ih]
     unfold atZero
     rw[if_neg (by omega)];grind
 have hConv:=series_value_conv sup lam 1 hlam (by grind) (atZero (K:=K)) (fun k=>by unfold atZero bounded;split <;> grind)
 have hC:=conv_reindex_ge _ _ hConv (fun n=>n+1) (fun n=>by omega)
 have he:(fun n=>poissonPoly lam (atZero (K:=K)) (n+1))=(fun _=>1):=funext h
 rw[he] at hC
 have hE:=conv_unique _ _ _ hC (conv_const (1:K))
 unfold PoissonExpectation
 rw[hE];grind
theorem poisson_partition_add (sup:SupExists (K:=K))(a b:K)(ha:0≤a)(hb:0≤b):
 SeriesValue sup (a+b) (fun _=>1)=SeriesValue sup a (fun _=>1)*SeriesValue sup b (fun _=>1):=by
 let L:=a+b
 let f:=fun i j (k:Nat)=>atZero (K:=K) (i+j)
 have hf:∀i j k,bounded 1 (f i j k):=by intro i j k;unfold f atZero bounded;split <;> grind
 have hDiff:∀i j k,sharedDiffRange f i j k=0:=by
   intro i j k
   unfold sharedDiffRange f
   have h:i+1+j=i+(j+1):=by omega
   rw[h];grind
 have h1:=shared_triple_zero_diff_constant sup L a 1 ha (by unfold L;grind) (by grind) f hf hDiff
 have h2:=shared_triple_zero_diff_constant sup L L 1 (by unfold L;grind) (Std.le_refl _) (by grind) f hf hDiff
 have he:sharedTripleRange sup L a f=sharedTripleRange sup L L f:=h1.trans h2.symm
 have hL:0≤L:=by unfold L;grind
 have hAt:∀i,bounded 1 (atZero (K:=K) i):=by
   intro i;unfold atZero bounded;split <;> grind
 have hLeft:sharedTripleRange sup L a f=PoissonExpectation sup a (atZero (K:=K))*PoissonExpectation sup b (atZero (K:=K)):=by
   unfold sharedTripleRange
   have hRate:L-a=b:=by unfold L;grind
   rw[hRate]
   have hE:∀i j,PoissonExpectation sup b (f i j)=atZero (K:=K) (i+j):=fun i j=>poisson_expectation_const sup b _ hb
   have he:(fun i=>PoissonExpectation sup b (fun j=>PoissonExpectation sup b (f i j)))=
      (fun i=>atZero (K:=K) i*PoissonExpectation sup b (atZero (K:=K))) :=by
     funext i
     have hInner:(fun j=>PoissonExpectation sup b (f i j))=(fun j=>atZero (K:=K) (i+j)):=funext (hE i)
     rw[hInner]
     have hProd:(fun j=>atZero (K:=K) (i+j))=(fun j=>atZero (K:=K) i*atZero (K:=K) j):=by
       funext j;unfold atZero;by_cases hi:i=0 <;> by_cases hj:j=0 <;> simp [hi,hj] <;> grind
     rw[hProd,poisson_expectation_scale sup b 1 _ hb (by grind) _ hAt]
   rw[he]
   have hh:(fun i=>atZero (K:=K) i*PoissonExpectation sup b (atZero (K:=K)))=(fun i=>PoissonExpectation sup b (atZero (K:=K))*atZero (K:=K) i):=by funext i;grind
   rw[hh,poisson_expectation_scale sup a 1 _ ha (by grind) _ hAt];grind
 have hRight:sharedTripleRange sup L L f=PoissonExpectation sup L (atZero (K:=K)):=by
   unfold sharedTripleRange
   rw[show L-L=0 by grind]
   have hE:(fun i=>PoissonExpectation sup 0 (fun j=>PoissonExpectation sup 0 (f i j)))=(atZero (K:=K)):=by
     funext i
     have h1:(fun j=>PoissonExpectation sup 0 (f i j))=(fun j=>atZero (K:=K) (i+j)):=by
       funext j;exact poisson_expectation_const sup 0 _ (by grind)
     rw[h1,poisson_expectation_zero sup 1 (by grind) _ (fun j=>hAt (i+j))]
     rfl
   rw[hE]
 rw[hLeft,hRight,poisson_zero_mass sup a ha,poisson_zero_mass sup b hb,poisson_zero_mass sup L hL] at he
 let A:=SeriesValue sup a (fun _=>1)
 let B:=SeriesValue sup b (fun _=>1)
 let C:=SeriesValue sup L (fun _=>1)
 have hA:1≤A:=partition_ge_one sup a ha
 have hB:1≤B:=partition_ge_one sup b hb
 have hC:1≤C:=partition_ge_one sup L hL
 have hAc:=Field.mul_inv_cancel (show A≠0 by grind)
 have hBc:=Field.mul_inv_cancel (show B≠0 by grind)
 have hCc:=Field.mul_inv_cancel (show C≠0 by grind)
 change A⁻¹*B⁻¹=C⁻¹ at he
 change C=A*B
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_weight_thin (q lam:K)(n:Nat):weight lam n*power q n=weight (q*lam) n:=by
 induction n with
 |zero=>unfold weight power;grind
 |succ n ih=>
   simp only[weight,power]
   calc
     _=(weight lam n*power q n)*(q*lam)*((n+1:Nat):K)⁻¹:=by grind
     _=_:=by rw[ih]
theorem poisson_pgf_half (sup:SupExists (K:=K))(lam:K)(hlam:0≤lam):
 PoissonExpectation sup lam (fun k=>power ((2:K)⁻¹) k)=
    (SeriesValue sup ((2:K)⁻¹*lam) (fun _=>1))/SeriesValue sup lam (fun _=>1):=by
 have hq:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hqcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hq1:(2:K)⁻¹≤1:=by grind
 have hone:∀k, power (1:K) k=1:=by
   intro k;induction k with
   |zero=>rfl
   |succ k ih=>simp only[power,ih];grind
 have hzero:∀k,0≤power ((2:K)⁻¹) k:=by
   intro k;induction k with
   |zero=>unfold power;grind
   |succ k ih=>simp only[power];exact OrderedRing.mul_nonneg hq ih
 have hφ:∀k,bounded 1 (power ((2:K)⁻¹) k):=by
   intro k
   have hu:=power_monotone (2:K)⁻¹ 1 hq hq1 k
   rw[hone k] at hu
   have h0:=hzero k
   unfold bounded;grind
 have h1:=series_value_conv sup lam 1 hlam (by grind) _ hφ
 have h2:=series_value_conv sup ((2:K)⁻¹*lam) 1 (OrderedRing.mul_nonneg hq hlam) (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
 have he:poissonPoly lam (fun k=>power ((2:K)⁻¹) k)=poissonPoly ((2:K)⁻¹*lam) (fun _=>1):=by
   funext n;unfold poissonPoly
   congr 1;funext k
   have hh:=power_weight_thin ((2:K)⁻¹) lam k
   grind
 rw[he] at h1
 have hh:=conv_unique _ _ _ h1 h2
 unfold PoissonExpectation
 rw[hh]
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.poisson_partition_add
#print axioms R141PoissonAnalytic.poisson_pgf_half
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem power_positive (x:K)(hx:0<x)(n:Nat):0<power x n:=by
 induction n with
 |zero=>unfold power;grind
 |succ n ih=>simp only[power];exact OrderedRing.mul_pos hx ih
theorem power_steps_monotone (x:K)(hx:1≤x):MonotoneSeq (power x):=by
 apply steps_monotone
 intro n
 have hp:=power_positive x (by grind) n
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hx (Std.le_of_lt hp)
 simp only[power];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_product (a b:K)(n:Nat):power (a*b) n=power a n*power b n:=by
 induction n with
 |zero=>unfold power;grind
 |succ n ih=>simp only[power,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_one (n:Nat):power (1:K) n=1:=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only[power,ih];grind
theorem partition_one_lower (sup:SupExists (K:=K)):
 (5:K)*(2:K)⁻¹≤SeriesValue sup 1 (fun _=>1):=by
 have h:=partition_partial_le sup (1:K) (by grind) 3
 have he:poissonPoly (K:=K) 1 (fun _=>1) 3=5*(2:K)⁻¹:=by
   unfold poissonPoly
   rw[series_succ,series_succ,series_succ]
   have h1:weight (1:K) 1=1:=weight_one 1
   have h2:weight (1:K) 2=(2:K)⁻¹:=by
     have h:=weight_recur (1:K) 1
     rw[h1] at h
     have he:((2:Nat):K)=(2:K):=by grind
     rw[he] at h
     have hc:2*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
     grind
   rw[h1,h2]
   have h0:series (fun k=>weight (1:K) k*1) 0=0:=rfl
   rw[h0]
   simp only[weight]
   have hc:2*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 rwa[he] at h
theorem partition_nat_power (sup:SupExists (K:=K))(n:Nat):
 SeriesValue sup (n:K) (fun _=>1)=power (SeriesValue sup 1 (fun _=>1)) n:=by
 induction n with
 |zero=>
   have h:=poisson_expectation_zero sup 1 (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
   -- Direct zero sum normalizing constant.
   have hC:=series_value_conv sup (0:K) 1 (by grind) (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
   have hP:∀n,poissonPoly (0:K) (fun _=>1) (n+1)=1:=by
     intro n;induction n with
     |zero=>unfold poissonPoly series;change (0:K)+weight 0 0*1=1;unfold weight;grind
     |succ n ih=>unfold poissonPoly at *;rw[series_succ,ih,poisson_series_zero_weight];grind
   have h1:=conv_reindex_ge _ _ hC (fun n=>n+1) (fun n=>by omega)
   rw[show (fun n=>poissonPoly (0:K) (fun _=>1) (n+1))=(fun _=>1) from funext hP] at h1
   have he:=conv_unique _ _ _ h1 (conv_const (1:K))
   have hz:((0:Nat):K)=0:=by grind
   rw[hz,he];rfl
 |succ n ih=>
   have he:((n+1:Nat):K)=(n:K)+1:=by grind
   rw[he,poisson_partition_add sup (n:K) 1 (nat_nonnegative n) (by grind),ih]
   simp only[power];grind
theorem half_count_lower_tail (sup:SupExists (K:=K))(n:Nat):
 PoissonExpectation sup (n:K) (fun j=>if 2*j<n then 1 else 0)≤
 (2:K)*power (4*(5:K)⁻¹) (n/2):=by
 let m:=n/2
 let c:=(n+1)/2
 let q:K:=(2:K)⁻¹
 let rate:K:=(n:K)
 have hRate0:0≤rate:=nat_nonnegative n
 have hq:0<q:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hqc:2*q=1:=Field.mul_inv_cancel (by grind)
 let F:Nat→K:=fun j=>if 2*j<n then 1 else 0
 let G:Nat→K:=fun j=>power (2:K) c*power q j
 have hF:∀j,bounded 1 (F j):=by intro j;unfold F bounded;split <;> grind
 have hq1:q≤1:=by grind
 have hG:∀j,bounded (power 2 c) (G j):=by
   intro j
   have hp:=power_monotone q 1 (Std.le_of_lt hq) hq1 j
   rw[power_one] at hp
   have hpos:=power_positive q hq j
   have hp2:=power_positive (2:K) (by grind) c
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hp (Std.le_of_lt hp2)
   have hn:=OrderedRing.mul_nonneg (Std.le_of_lt hp2) (Std.le_of_lt hpos)
   unfold G bounded;grind
 have hPoint:∀j,F j≤G j:=by
   intro j;unfold F G
   split
   · next hj=>
     have hjc:j≤c:=by unfold c;omega
     have h2:=power_steps_monotone (2:K) (by grind) j c hjc
     have hMul:=OrderedRing.mul_le_mul_of_nonneg_right h2 (Std.le_of_lt (power_positive q hq j))
     have he:power (2:K) j*power q j=1:=by rw[←power_product,hqc,power_one]
     rw[he] at hMul;exact hMul
   · exact OrderedRing.mul_nonneg (Std.le_of_lt (power_positive 2 (by grind) c)) (Std.le_of_lt (power_positive q hq j))
 have hP:=poisson_expectation_mono sup rate (1+power 2 c) hRate0 (by have h:=power_positive (2:K) (by grind) c;grind) F G
   (fun j=>bound_relax _ _ _ (hF j) (by have h:=power_positive (2:K) (by grind) c;grind))
   (fun j=>bound_relax _ _ _ (hG j) (by grind)) hPoint
 unfold G at hP
 have hqBound:∀j,bounded 1 (power q j):=by
   intro j
   have hp:=power_monotone q 1 (Std.le_of_lt hq) hq1 j
   rw[power_one] at hp
   have h0:=power_positive q hq j
   unfold bounded;grind
 rw[poisson_expectation_scale sup rate 1 (power 2 c) hRate0 (by grind) _ hqBound,poisson_pgf_half sup rate hRate0] at hP
 let Z:=SeriesValue sup (q*rate) (fun _=>1)
 have hHalf:0≤q*rate:=OrderedRing.mul_nonneg (Std.le_of_lt hq) hRate0
 have hSum:q*rate+q*rate=rate:=by grind
 have hPart:=poisson_partition_add sup (q*rate) (q*rate) hHalf hHalf
 rw[hSum] at hPart
 have hZ:1≤Z:=partition_ge_one sup _ hHalf
 have hZc:=Field.mul_inv_cancel (show Z≠0 by grind)
 change PoissonExpectation sup rate F≤power 2 c*(Z/SeriesValue sup rate (fun _=>1)) at hP
 rw[hPart] at hP
 have hInv:Z/(Z*Z)=Z⁻¹:=by
   have hZZ:Z*Z≠0:=by grind
   have hcZZ:=Field.mul_inv_cancel hZZ
   grind
 change PoissonExpectation sup rate F≤power 2 c*(Z/(Z*Z)) at hP
 rw[hInv] at hP
 have hnm:2*m≤n:=by unfold m;omega
 have hCast:=nat_le (K:=K) hnm
 have hEq:((2*m:Nat):K)=2*(m:K):=by grind
 rw[hEq] at hCast
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hCast (Std.le_of_lt hq)
 have hRate:(m:K)≤q*rate:=by unfold rate;grind
 have hZ' := partition_mono sup (m:K) (q*rate) (nat_nonnegative m) hRate
 rw[partition_nat_power sup m] at hZ'
 let H:K:=5*q
 have hH:0<H:=OrderedRing.mul_pos (by grind) hq
 have hH1:H≤SeriesValue sup 1 (fun _=>1):=partition_one_lower sup
 have hHpow:=power_monotone H (SeriesValue sup 1 (fun _=>1)) (Std.le_of_lt hH) hH1 m
 have hPZ:power H m≤Z:=by grind
 have hPpos:=power_positive H hH m
 have hInvP:Z⁻¹≤(power H m)⁻¹:=by
   have hi:0≤Z⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hj:0≤(power H m)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hPpos)
   have hcP:=Field.mul_inv_cancel (show power H m≠0 by grind)
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hPZ hi
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right h hj
   have he1:(power H m*Z⁻¹)*(power H m)⁻¹=Z⁻¹:=by calc
     _=(power H m*(power H m)⁻¹)*Z⁻¹:=by grind
     _=_:=by rw[hcP];grind
   have he2:Z*Z⁻¹*(power H m)⁻¹=(power H m)⁻¹:=by rw[hZc];grind
   rw[he1,he2] at h2
   exact h2
 have hcCases:c=m∨c=m+1:=by unfold c m;omega
 have hTwo:power (2:K) c≤2*power 2 m:=by
   rcases hcCases with h|h
   · rw[h]
     have hp:=power_positive (2:K) (by grind) m
     grind
   · rw[h];exact Std.le_refl _
 have hMul1:=OrderedRing.mul_le_mul_of_nonneg_left hInvP (Std.le_of_lt (power_positive (2:K) (by grind) c))
 have hMul2:=OrderedRing.mul_le_mul_of_nonneg_right hTwo (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hPpos))
 let r:K:=4*(5:K)⁻¹
 have hHR:H*r=2:=by
   have hc5:(5:K)*(5:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   unfold H r;grind
 have hEq2:power H m*power r m=power (2:K) m:=by rw[←power_product,hHR]
 have hcP:=Field.mul_inv_cancel (show power H m≠0 by grind)
 have hRat:2*power 2 m*(power H m)⁻¹=2*power r m:=by grind
 change PoissonExpectation sup rate F≤2*power r m
 grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.half_count_lower_tail
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def countCenteredPoly (lam:K)(n:Nat):K:=series (fun k=>weight lam k*(((k:K)-lam)*((k:K)-lam))) n
noncomputable def countAbsPoly (lam:K)(n:Nat):K:=series (fun k=>weight lam k*mag ((k:K)-lam)) n
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem series_add (a b:Nat→K)(n:Nat):series (fun k=>a k+b k) n=series a n+series b n:=by
 unfold series;rw[R141Polar.sumV_add]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem center_count_poly_identity (lam:K)(n:Nat):
 countCenteredPoly lam n=countFactorialSecondPoly lam n+(1-2*lam)*countMomentPoly lam n+lam*lam*poissonPoly lam (fun _=>1) n:=by
 unfold countCenteredPoly countFactorialSecondPoly countMomentPoly poissonPoly
 rw[←series_scale,←series_scale,←series_add,←series_add]
 congr 1;funext k;grind
theorem poisson_count_variance (sup:SupExists (K:=K))(lam:K)(hlam:0≤lam):
 Conv (fun n=>countCenteredPoly lam n/SeriesValue sup lam (fun _=>1)) lam:=by
 let E:=SeriesValue sup lam (fun _=>1)
 have hE:1≤E:=partition_ge_one sup lam hlam
 have hc:=Field.mul_inv_cancel (show E≠0 by grind)
 have hMom:=poisson_count_moments sup lam hlam
 have hP:=series_value_conv sup lam 1 hlam (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
 have hP0:=conv_mul _ (fun _=>E⁻¹) _ _ hP (conv_const _)
 have hEq:(fun n=>poissonPoly lam (fun _=>1) n*E⁻¹)=(fun n=>poissonPoly lam (fun _=>1) n/E):=by funext n;grind
 rw[hc,hEq] at hP0
 have h:=conv_add _ _ _ _ (conv_add _ _ _ _ hMom.2 (conv_mul (fun _=>1-2*lam) _ _ _ (conv_const _) hMom.1))
   (conv_mul (fun _=>lam*lam) _ _ _ (conv_const _) hP0)
 have he:(fun n=>countFactorialSecondPoly lam n/E+(1-2*lam)*(countMomentPoly lam n/E)+
      (lam*lam)*(poissonPoly lam (fun _=>1) n/E))=(fun n=>countCenteredPoly lam n/E):=by
   funext n;rw[center_count_poly_identity];grind
 have hS:lam*lam+(1-2*lam)*lam+lam*lam*1=lam:=by grind
 rw[he,hS] at h
 exact h
theorem count_abs_limit (sup:SupExists (K:=K))(lam:K)(hlam:0≤lam):
 ∃a:K,Conv (countAbsPoly lam) a∧0≤a:=by
 let E:=SeriesValue sup lam (fun _=>1)
 have hE:1≤E:=partition_ge_one sup lam hlam
 have hMono:MonotoneSeq (countAbsPoly lam):=by
   apply steps_monotone
   intro n
   unfold countAbsPoly
   rw[series_succ]
   have h:=OrderedRing.mul_nonneg (weight_nonneg lam hlam n) (mag_nonneg ((n:K)-lam))
   grind
 have hBound:∀n,countAbsPoly lam n≤(lam+lam)*E:=by
   intro n
   have hN:∀k:Nat,mag ((k:K)-lam)≤(k:K)+lam:=by
     intro k;apply mag_le;unfold Bound;have h:=nat_nonnegative (K:=K) k;grind
   have h1:=R141Packing.sum_le (fun i:Fin n=>weight lam i.val*mag ((i.val:K)-lam))
      (fun i=>weight lam i.val*((i.val:K)+lam))
      (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hN i.val) (weight_nonneg lam hlam i.val))
   have he:(fun i:Fin n=>weight lam i.val*((i.val:K)+lam))=(fun i=>((i.val:K)*weight lam i.val)+lam*(weight lam i.val*1)):=by funext i;grind
   rw[he,R141Polar.sumV_add,R141Polar.sumV_scale] at h1
   have hMoment:countMomentPoly lam n≤lam*E:=by
     cases n with
     |zero=>change (0:K)≤lam*E;exact OrderedRing.mul_nonneg hlam (by grind)
     |succ n=>rw[first_moment_shift];exact OrderedRing.mul_le_mul_of_nonneg_left (partition_partial_le sup lam hlam n) hlam
   have hPart:=OrderedRing.mul_le_mul_of_nonneg_left (partition_partial_le sup lam hlam n) hlam
   change countAbsPoly lam n≤countMomentPoly lam n+lam*poissonPoly lam (fun _=>1) n at h1
   grind
 obtain ⟨a,ha⟩:=monotone_converges sup _ hMono ⟨(lam+lam)*E,hBound⟩
 have h0:∀n,0≤countAbsPoly lam n:=by intro n;have h:=hMono 0 n (by omega);change (0:K)≤_ at h;exact h
 exact ⟨a,ha,conv_le (fun _=>0) _ _ _ (conv_const _) ha h0⟩
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.poisson_count_variance
#print axioms R141PoissonAnalytic.count_abs_limit
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem finite_weighted_cauchy {n:Nat}(w a:Fin n→K)(hw:∀i,0≤w i)(hW:0<R141Polar.sumV w):
 (R141Polar.sumV (fun i=>w i*a i))*(R141Polar.sumV (fun i=>w i*a i))≤
 R141Polar.sumV w*R141Polar.sumV (fun i=>w i*(a i*a i)):=by
 let A:=R141Polar.sumV (fun i=>w i*a i)
 let B:=R141Polar.sumV w
 let C:=R141Polar.sumV (fun i=>w i*(a i*a i))
 have h:=R141Packing.sum_le (fun _:Fin n=>(0:K)) (fun i=>w i*((B*a i-A)*(B*a i-A))) (fun i=>by
    apply OrderedRing.mul_nonneg (hw i)
    rw[←mag_sq]
    exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _))
 rw[R141Packing.sum_zero] at h
 have he:(fun i=>w i*((B*a i-A)*(B*a i-A)))=(fun i=>(B*B)*(w i*(a i*a i))+(-2*B*A)*(w i*a i)+(A*A)*w i):=by funext i;grind
 rw[he,R141Polar.sumV_add,R141Polar.sumV_add,R141Polar.sumV_scale,R141Polar.sumV_scale,R141Polar.sumV_scale] at h
 change 0≤B*B*C+(-2*B*A)*A+(A*A)*B at h
 have hE:B*B*C+(-2*B*A)*A+(A*A)*B=B*(B*C-A*A):=by grind
 rw[hE] at h
 have h1:0≤B*C-A*A:=(Field.IsOrdered.mul_le_mul_iff_of_pos_left hW (a:=0) (b:=B*C-A*A)).1 (by grind)
 change A*A≤B*C
 grind
theorem partition_partial_ge_one (lam:K)(hlam:0≤lam)(n:Nat):1≤poissonPoly lam (fun _=>1) (n+1):=by
 induction n with
 |zero=>unfold poissonPoly series;change (1:K)≤0+weight lam 0*1;unfold weight;grind
 |succ n ih=>unfold poissonPoly at *;rw[series_succ];have h:=weight_nonneg lam hlam (n+1);grind
theorem count_abs_partial_cauchy (sup:SupExists (K:=K))(lam:K)(hlam:0≤lam)(n:Nat):
 (countAbsPoly lam n/SeriesValue sup lam (fun _=>1))*(countAbsPoly lam n/SeriesValue sup lam (fun _=>1))≤
 countCenteredPoly lam n/SeriesValue sup lam (fun _=>1):=by
 cases n with
 |zero=>
   change ((0:K)/SeriesValue sup lam (fun _=>1))*((0:K)/SeriesValue sup lam (fun _=>1))≤(0:K)/SeriesValue sup lam (fun _=>1)
   grind
 |succ n=>
   let E:=SeriesValue sup lam (fun _=>1)
   let A:=countAbsPoly lam (n+1)
   let B:=poissonPoly lam (fun _=>1) (n+1)
   let C:=countCenteredPoly lam (n+1)
   have hE:1≤E:=partition_ge_one sup lam hlam
   have hB:1≤B:=partition_partial_ge_one lam hlam n
   have hBE:B≤E:=partition_partial_le sup lam hlam (n+1)
   let w:=fun i:Fin (n+1)=>weight lam i.val
   let a:=fun i:Fin (n+1)=>mag ((i.val:K)-lam)
   have hw:∀i,0≤w i:=fun i=>weight_nonneg lam hlam i.val
   have hwB:R141Polar.sumV w=B:=by
     unfold w B poissonPoly series
     congr 1;funext i;grind
   have haA:R141Polar.sumV (fun i=>w i*a i)=A:=rfl
   have hC:R141Polar.sumV (fun i=>w i*(a i*a i))=C:=by
     unfold C countCenteredPoly series w a
     congr 1;funext i;rw[mag_sq]
   have h:=finite_weighted_cauchy w a hw (by rw[hwB];grind)
   rw[haA,hwB,hC] at h
   have hC0:0≤C:=by
     rw[←hC]
     have h:=R141Packing.sum_le (fun _:Fin (n+1)=>(0:K)) (fun i=>w i*(a i*a i)) (fun i=>OrderedRing.mul_nonneg (hw i)
        (OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)))
     rwa[R141Packing.sum_zero] at h
   have hEC:=OrderedRing.mul_le_mul_of_nonneg_right hBE hC0
   have hAi:A*A≤E*C:=by grind
   have hI:0≤E⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hc:=Field.mul_inv_cancel (show E≠0 by grind)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hAi hI
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 hI
   have he1:(A*A*E⁻¹)*E⁻¹=A/E*(A/E):=by grind
   have he2:(E*C*E⁻¹)*E⁻¹=C/E:=by calc
     _=(E*E⁻¹)*C*E⁻¹:=by grind
     _=_:=by rw[hc];grind
   rw[he1,he2] at h2
   exact h2
theorem poisson_count_absolute_deviation (sup:SupExists (K:=K))(lam:K)(hlam:0≤lam):
 ∃a:K,0≤a∧a*a≤lam∧Conv (fun n=>countAbsPoly lam n/SeriesValue sup lam (fun _=>1)) a:=by
 obtain ⟨a,ha,hA⟩:=count_abs_limit sup lam hlam
 let E:=SeriesValue sup lam (fun _=>1)
 have hE:1≤E:=partition_ge_one sup lam hlam
 have hI:0≤E⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hA0:0≤a*E⁻¹:=OrderedRing.mul_nonneg hA hI
 have hConv:=conv_mul _ (fun _=>E⁻¹) a _ ha (conv_const _)
 have he:(fun n=>countAbsPoly lam n*E⁻¹)=(fun n=>countAbsPoly lam n/E):=by funext n;grind
 rw[he] at hConv
 have hSq:=conv_mul _ _ _ _ hConv hConv
 have hB:=conv_le _ _ _ _ hSq (poisson_count_variance sup lam hlam) (count_abs_partial_cauchy sup lam hlam)
 exact ⟨a*E⁻¹,hA0,hB,hConv⟩
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.poisson_count_absolute_deviation
