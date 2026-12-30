import R141Determinant
namespace R141PoissonSeries
open Lean.Grind R141Polar R141Packing R141Determinant
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def weight (lam:K):Nat→K
 | 0=>1
 | n+1=>weight lam n*lam*(((n+1:Nat):K)⁻¹)
-- Formal polynomial derivative from product and constant rules.
def derivWeight (lam:K):Nat→K
 |0=>0
 |n+1=>(derivWeight lam n*lam+weight lam n)*(((n+1:Nat):K)⁻¹)
theorem cast_succ_positive (n:Nat):0<((n+1:Nat):K):=by grind
theorem cast_succ_nonzero (n:Nat):((n+1:Nat):K)≠0:=by have h:=cast_succ_positive (K:=K) n;grind
theorem deriv_weight (lam:K)(n:Nat):derivWeight lam (n+1)=weight lam n:=by
 induction n with
 |zero=>
   have h:((1:Nat):K)=(1:K):=by grind
   simp only[derivWeight,weight,h]
   grind
 |succ n ih=>
   simp only[derivWeight] at *
   -- The IH is derivWeight lam (n+1) = weight lam n; restore the
   -- recursive equation without unfolding the first occurrence.
   change (derivWeight lam (n+1)*lam+weight lam (n+1))*(((n+2:Nat):K)⁻¹)=weight lam (n+1)
   have hrec:weight lam (n+1)=weight lam n*lam*(((n+1:Nat):K)⁻¹):=rfl
   have hnk:=Field.mul_inv_cancel (cast_succ_nonzero (K:=K) n)
   have hn2:=Field.mul_inv_cancel (cast_succ_nonzero (K:=K) (n+1))
   have hcast:((n+2:Nat):K)=((n+1:Nat):K)+1:=by grind
   have h1:weight lam n*lam=weight lam (n+1)*((n+1:Nat):K):=by rw[hrec];grind
   have ih2:derivWeight lam (n+1)=weight lam n:=ih
   rw[ih2,h1]
   grind
def series (a:Nat→K)(n:Nat):K:=sumV (fun i:Fin n=>a i.val)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem series_succ (a:Nat→K)(n:Nat):series a (n+1)=series a n+a n:=rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem series_shift (a:Nat→K)(n:Nat):series a (n+1)=a 0+series (fun i=>a (i+1)) n:=by
 induction n with
 |zero=>simp[series,sumV];grind
 |succ n ih=>
   change series a (n+1)+a (n+1)=a 0+(series (fun i=>a (i+1)) n+a (n+1))
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem series_sub (a b:Nat→K)(n:Nat):series (fun k=>a k-b k) n=series a n-series b n:=by
 have h:(fun i:Fin n=>a i.val-b i.val)=(fun i=>a i.val+(-1)*b i.val):=by funext i;grind
 unfold series;rw[h,sumV_add,sumV_scale];grind
def poissonPoly (lam:K)(φ:Nat→K)(n:Nat):K:=series (fun k=>weight lam k*φ k) n
def poissonDerivativePoly (lam:K)(φ:Nat→K)(n:Nat):K:=series (fun k=>derivWeight lam k*φ k) n
theorem truncated_shift_derivative (lam:K)(φ:Nat→K)(n:Nat):
 poissonDerivativePoly lam φ (n+1)=poissonPoly lam (fun k=>φ (k+1)) n:=by
 unfold poissonDerivativePoly poissonPoly
 rw[series_shift]
 have h:(fun k=>derivWeight lam (k+1)*φ (k+1))=(fun k=>weight lam k*φ (k+1)):=by funext k;rw[deriv_weight]
 rw[h]
 simp only[derivWeight]
 grind
-- The derivative after multiplying by the Poisson exponential factor,
-- after removing that common factor, is the finite forward-difference
-- expectation minus a single explicitly displayed terminal term.
theorem truncated_forward_difference (lam:K)(φ:Nat→K)(n:Nat):
 poissonDerivativePoly lam φ (n+1)-poissonPoly lam φ (n+1)=
 poissonPoly lam (fun k=>φ (k+1)-φ k) n-weight lam n*φ n:=by
 rw[truncated_shift_derivative]
 unfold poissonPoly
 rw[series_succ]
 have he:(fun k=>weight lam k*(φ (k+1)-φ k))=(fun k=>weight lam k*φ (k+1)-weight lam k*φ k):=by funext k;grind
 rw[he,series_sub];grind
theorem weight_nonneg (lam:K)(hlam:0≤lam)(n:Nat):0≤weight lam n:=by
 induction n with
 |zero=>unfold weight;grind
 |succ n ih=>
   simp only[weight]
   have hn:=cast_succ_positive (K:=K) n
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ih hlam) (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
theorem tail_ratio_half (lam:K)(hlam:0≤lam)(n:Nat)(h:2*lam≤((n+1:Nat):K)):
 2*weight lam (n+1)≤weight lam n:=by
 have hn:=cast_succ_positive (K:=K) n
 have hi:0≤(((n+1:Nat):K)⁻¹):=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h hi
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 (weight_nonneg lam hlam n)
 have hc:=Field.mul_inv_cancel (cast_succ_nonzero (K:=K) n)
 rw[hc] at h2; simp only[weight];grind

theorem tail_geometric (lam:K)(hlam:0≤lam)(N:Nat)(hN:2*lam≤((N+1:Nat):K))(k:Nat):
 weight lam (N+k)≤weight lam N*power ((2:K)⁻¹) k:=by
 induction k with
 |zero=>simp[power];grind
 |succ k ih=>
   have hc:((N+k+1:Nat):K)=((N+1:Nat):K)+(k:K):=by grind
   have hkn:0≤(k:K):=by grind
   have hr:=tail_ratio_half lam hlam (N+k) (by grind)
   have he:((2:K)⁻¹)*2=1:=by have hh:=Field.mul_inv_cancel (show (2:K)≠0 by grind);grind
   have hpos:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hr hpos
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left ih hpos
   change weight lam (N+k+1)≤weight lam N*power ((2:K)⁻¹) (k+1)
   simp only[power];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_eq_powN (a:K)(n:Nat):power a n=R141Dyadic.powN a n:=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only[power,R141Dyadic.powN,ih];grind

theorem finite_tail_bound (lam:K)(hlam:0≤lam)(N m:Nat)(hN:2*lam≤((N+1:Nat):K)):
 series (fun k=>weight lam (N+k)) m≤2*weight lam N:=by
 let q:K:=(2:K)⁻¹
 have hq0:0≤q:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hq1:2*q=1:=Field.mul_inv_cancel (by grind)
 have hq2:q<1:=by grind
 have hgeom:=R141Dyadic.geom_bound q hq0 hq2 m
 have hqinv:(1-q)⁻¹=2:=by
   have hcan:=Field.mul_inv_cancel (show 1-q≠0 by grind)
   have h1:2*(1-q)=1:=by grind
   grind
 rw[hqinv] at hgeom
 have hN0:=weight_nonneg lam hlam N
 have hh:=sum_le (fun i:Fin m=>weight lam (N+i.val)) (fun i=>weight lam N*power q i.val)
    (fun i=>tail_geometric lam hlam N hN i.val)
 rw[sumV_scale] at hh
 have he:(fun i:Fin m=>power q i.val)=(fun i=>R141Dyadic.powN q i.val):=by funext i;exact power_eq_powN q i.val
 rw[he] at hh
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hgeom hN0
 unfold series
 grind

theorem weighted_tail_bound (lam M:K)(hlam:0≤lam)(hM:0≤M)(N m:Nat)
 (hN:2*lam≤((N+1:Nat):K))(φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 bounded (2*weight lam N*M) (series (fun k=>weight lam (N+k)*φ (N+k)) m):=by
 have hb:=finite_tail_bound lam hlam N m hN
 have hpoint:∀k, -(weight lam (N+k)*M)≤weight lam (N+k)*φ (N+k)∧
      weight lam (N+k)*φ (N+k)≤weight lam (N+k)*M:=by
   intro k
   have hn:=weight_nonneg lam hlam (N+k)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (hφ (N+k)).1 hn
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hφ (N+k)).2 hn
   exact ⟨by grind,h2⟩
 have hhi:=sum_le (fun i:Fin m=>weight lam (N+i.val)*φ (N+i.val)) (fun i=>weight lam (N+i.val)*M)
   (fun i=>(hpoint i.val).2)
 have hlo:=sum_le (fun i:Fin m=> -(weight lam (N+i.val)*M)) (fun i=>weight lam (N+i.val)*φ (N+i.val))
   (fun i=>(hpoint i.val).1)
 have he1:(fun i:Fin m=>weight lam (N+i.val)*M)=(fun i=>M*weight lam (N+i.val)):=by funext i;grind
 have he2:(fun i:Fin m=> -(weight lam (N+i.val)*M))=(fun i=>-M*weight lam (N+i.val)):=by funext i;grind
 rw[he1,sumV_scale] at hhi
 rw[he2,sumV_scale] at hlo
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hb hM
 unfold series at *
 unfold bounded
 grind

theorem weight_monotone (a b:K)(ha:0≤a)(hab:a≤b)(n:Nat):
 weight a n≤weight b n:=by
 induction n with
 |zero=>simp only[weight];grind
 |succ n ih=>
   have hB:0≤b:=by grind
   have hi:=Field.IsOrdered.inv_nonneg_iff.mpr (show 0≤((n+1:Nat):K) by grind)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right ih ha
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hab (weight_nonneg b hB n)
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show weight a n*a≤weight b n*b by grind) hi
   exact h3

theorem uniform_weighted_tail (lam L M:K)(hlam:0≤lam)(hLL:lam≤L)(hM:0≤M)(N m:Nat)
 (hN:2*L≤((N+1:Nat):K))(φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 bounded (2*weight L N*M) (series (fun k=>weight lam (N+k)*φ (N+k)) m):=by
 have hh:=weighted_tail_bound lam M hlam hM N m (by grind) φ hφ
 have h1:=weight_monotone lam L hlam hLL N
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 hM
 unfold bounded at *
 grind

-- Formal derivative terms have the same bounded tail, shifted one index.
theorem uniform_derivative_tail (lam L M:K)(hlam:0≤lam)(hLL:lam≤L)(hM:0≤M)(N m:Nat)
 (hN:2*L≤((N+1:Nat):K))(φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 bounded (2*weight L N*M) (series (fun k=>derivWeight lam (N+k+1)*φ (N+k+1)) m):=by
 have he:(fun k=>derivWeight lam (N+k+1)*φ (N+k+1))=(fun k=>weight lam (N+k)*φ (N+k+1)):=by
   funext k;rw[deriv_weight]
 rw[he]
 exact uniform_weighted_tail lam L M hlam hLL hM N m hN (fun k=>φ (k+1)) (fun k=>hφ (k+1))

-- Factorial as a field product; this recursively encodes n!, independent of
-- the existence of a library real-number instance.
def factorialCast : Nat→K
 |0=>1
 |n+1=>((n+1:Nat):K)*factorialCast n
theorem factorial_cast_positive (n:Nat):0<factorialCast (K:=K) n:=by
 induction n with
 |zero=>unfold factorialCast;grind
 |succ n ih=>simp only[factorialCast];exact OrderedRing.mul_pos (cast_succ_positive n) ih
theorem weight_factorial (lam:K)(n:Nat):
 weight lam n*factorialCast n=power lam n:=by
 induction n with
 |zero=>simp only[weight,factorialCast,power];grind
 |succ n ih=>
   simp only[weight,factorialCast,power]
   have hc:=Field.mul_inv_cancel (cast_succ_nonzero (K:=K) n)
   grind
-- Exact disjoint-cell probability for one point in each prescribed cell
-- and zero in the rest, with Poisson independence and the exp law explicit.
def poissonMass (E:K→K)(lam:K)(n:Nat):K:=E (-lam)*weight lam n
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem poisson_zero (E:K→K)(lam:K):poissonMass E lam 0=E (-lam):=by unfold poissonMass weight;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem poisson_one (E:K→K)(lam:K):poissonMass E lam 1=E (-lam)*lam:=by
 unfold poissonMass
 simp only[weight]
 have h:((1:Nat):K)=(1:K):=by grind
 rw[h];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prodV_mul {n:Nat}(a b:V (K:=K) n):
 prodV (fun i=>a i*b i)=prodV a*prodV b:=by
 induction n with
 |zero=>simp only[prodV];grind
 |succ n ih=>simp only[prodV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem exp_sumV (E:K→K)(h0:E 0=1)(hadd:∀x y,E (x+y)=E x*E y)
 {n:Nat}(a:V (K:=K) n):E (sumV a)=prodV (fun i=>E (a i)):=by
 -- Fold by the last element for sumV and first for prodV; use recursive
 -- reindexing to align the two sums via series_shift.
 induction n with
 |zero=>simp only[sumV,prodV,h0]
 |succ n ih=>
   have he:sumV a=a 0+sumV (fun i:Fin n=>a i.succ):=by
     let f:Nat→K:=fun k=>if h:k<n+1 then a ⟨k,h⟩ else 0
     have h1:series f (n+1)=sumV a:=by
       unfold series;congr 1;funext i;unfold f;rw[dif_pos i.isLt]
     have h2:series (fun k=>f (k+1)) n=sumV (fun i:Fin n=>a i.succ):=by
       unfold series;congr 1;funext i
       change f (i.val+1)=a i.succ
       unfold f
       rw[dif_pos (by have hi:=i.isLt;omega)]
       congr 1
     have h3:f 0=a 0:=by
       unfold f;rw[dif_pos (by omega)]
       congr 1
     have hh:=series_shift f n
     rw[h1,h2,h3] at hh
     exact hh
   rw[he,hadd,ih]
   rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem poisson_disjoint_exact (E:K→K)(h0:E 0=1)(hadd:∀x y,E (x+y)=E x*E y)
 {n:Nat}(lam:V (K:=K) n)(rest:K):
 poissonMass E rest 0*prodV (fun i=>poissonMass E (lam i) 1)=
 E (-(rest+sumV lam))*prodV lam:=by
 rw[poisson_zero]
 have h:(fun i=>poissonMass E (lam i) 1)=(fun i=>E (-lam i)*lam i):=by funext i;rw[poisson_one]
 rw[h,prodV_mul,←exp_sumV E h0 hadd]
 have hAssoc:E (-rest)*(E (sumV (fun i=> -lam i))*prodV lam)=(E (-rest)*E (sumV (fun i=> -lam i)))*prodV lam:=by grind
 rw[hAssoc,←hadd]
 have he:sumV (fun i=> -lam i)= -sumV lam:=by
   have h1:(fun i=> -lam i)=(fun i=> (-1)*lam i):=by funext i;grind
   rw[h1,sumV_scale];grind
 rw[he]
 have he2: -rest+(-sumV lam)= -(rest+sumV lam):=by grind
 rw[he2]

theorem product_nonnegative {n:Nat}(a:V (K:=K) n)(ha:∀i,0≤a i):0≤prodV a:=by
 induction n with
 |zero=>unfold prodV;grind
 |succ n ih=>
   simp only[prodV]
   exact OrderedRing.mul_nonneg (ha 0) (ih _ (fun i=>ha i.succ))
theorem product_monotone {n:Nat}(a b:V (K:=K) n)
 (ha:∀i,0≤a i)(hab:∀i,a i≤b i):prodV a≤prodV b:=by
 induction n with
 |zero=>simp only[prodV];grind
 |succ n ih=>
   simp only[prodV]
   have hp:=ih _ _ (fun i=>ha i.succ) (fun i=>hab i.succ)
   have hpa:=product_nonnegative (fun i:Fin n=>a i.succ) (fun i=>ha i.succ)
   have hb:0≤b 0:=by have h1:=ha 0;have h2:=hab 0;grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (hab 0) hpa
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hp hb
   grind

theorem poisson_disjoint_lower (E:K→K)(h0:E 0=1)(hadd:∀x y,E (x+y)=E x*E y)
 {n:Nat}(lam:V (K:=K) n)(rest c e:K)(hc:0≤c)(he:0≤e)
 (hRates:∀i,c≤lam i)(hExp:e≤E (-(rest+sumV lam))):
 e*power c n≤poissonMass E rest 0*prodV (fun i=>poissonMass E (lam i) 1):=by
 rw[poisson_disjoint_exact E h0 hadd]
 have h:=product_monotone (fun _:Fin n=>c) lam (fun _=>hc) hRates
 rw[prod_constant] at h
 have hpos:=product_nonnegative lam (fun i=>by have hh:=hRates i;grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left h he
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hExp hpos
 grind

theorem power_monotone (x y:K)(hx:0≤x)(hxy:x≤y)(n:Nat):power x n≤power y n:=by
 have h:=product_monotone (fun _:Fin n=>x) (fun _=>y) (fun _=>hx) (fun _=>hxy)
 rw[prod_constant,prod_constant] at h
 exact h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem exp_multiple (E:K→K)(h0:E 0=1)(hadd:∀x y,E (x+y)=E x*E y)(x:K)(n:Nat):
 power (E x) n=E ((n:K)*x):=by
 induction n with
 |zero=>
   unfold power
   have h:((0:Nat):K)=0:=by grind
   rw[h]
   have he:(0:K)*x=0:=by grind
   rw[he,h0]
 |succ n ih=>
   simp only[power,ih]
   have he:(((n+1:Nat):K)*x)=x+(n:K)*x:=by grind
   rw[he,hadd]
theorem binomial_empty_bound (E:K→K)(h0:E 0=1)(hadd:∀x y,E (x+y)=E x*E y)
 (v:K)(_hv:0≤v)(hv1:v≤1)(hE:1-v≤E (-v))(n:Nat):
 power (1-v) n≤E (-((n:K)*v)):=by
 have h:=power_monotone (1-v) (E (-v)) (by grind) hE n
 rw[exp_multiple E h0 hadd] at h
 have he:(n:K)*(-v)= -((n:K)*v):=by grind
 rwa[he] at h
end R141PoissonSeries
#print axioms R141PoissonSeries.cast_succ_positive
#print axioms R141PoissonSeries.cast_succ_nonzero
#print axioms R141PoissonSeries.deriv_weight
#print axioms R141PoissonSeries.series_succ
#print axioms R141PoissonSeries.series_shift
#print axioms R141PoissonSeries.series_sub
#print axioms R141PoissonSeries.truncated_shift_derivative
#print axioms R141PoissonSeries.truncated_forward_difference
#print axioms R141PoissonSeries.weight_nonneg
#print axioms R141PoissonSeries.tail_ratio_half
#print axioms R141PoissonSeries.tail_geometric

#print axioms R141PoissonSeries.power_eq_powN
#print axioms R141PoissonSeries.finite_tail_bound
#print axioms R141PoissonSeries.weighted_tail_bound
#print axioms R141PoissonSeries.weight_monotone
#print axioms R141PoissonSeries.uniform_weighted_tail
#print axioms R141PoissonSeries.uniform_derivative_tail

#print axioms R141PoissonSeries.factorial_cast_positive
#print axioms R141PoissonSeries.weight_factorial
#print axioms R141PoissonSeries.poisson_zero
#print axioms R141PoissonSeries.poisson_one
#print axioms R141PoissonSeries.prodV_mul
#print axioms R141PoissonSeries.exp_sumV
#print axioms R141PoissonSeries.poisson_disjoint_exact

#print axioms R141PoissonSeries.product_nonnegative
#print axioms R141PoissonSeries.product_monotone
#print axioms R141PoissonSeries.poisson_disjoint_lower
#print axioms R141PoissonSeries.power_monotone
#print axioms R141PoissonSeries.exp_multiple
#print axioms R141PoissonSeries.binomial_empty_bound
