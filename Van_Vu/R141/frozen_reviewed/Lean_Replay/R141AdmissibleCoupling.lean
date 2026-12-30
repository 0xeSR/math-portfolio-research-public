import R141Admissible
namespace R141AdmissibleCoupling
open Lean.Grind R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def distance (n j:Nat):Nat:=if n≤j then j-n else n-j
def tail (cutoff j:Nat):K:=if j<cutoff then 1 else 0
def diffSecond {Ω:Type}(P:Expectation Ω K)(F:Nat→Ω→K)(n j:Nat):K:=
 P.E (fun ω=>(F n ω-F j ω)*(F n ω-F j ω))
theorem nat_nonneg (n:Nat):0≤(n:K):=by
 induction n with
 | zero=>grind
 | succ n ih=>
   have he:((n+1:Nat):K)=(n:K)+1:=by grind
   rw[he];grind
theorem interval_square_bound (a b:K)(ha:0≤a)(ha':a≤1)(hb:0≤b)(hb':b≤1):
 (a-b)*(a-b)≤1:=by
 have h1:a-b≤1:=by grind
 have h2:-(a-b)≤1:=by grind
 by_cases h:0≤a-b
 · have hx:=OrderedRing.mul_le_mul_of_nonneg_left h1 h
   grind
 · have hx:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤-(a-b) by grind)
   have he:-(a-b)*(-(a-b))=(a-b)*(a-b):=by grind
   rw[he] at hx;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diffSecond_symm {Ω:Type}(P:Expectation Ω K)(F:Nat→Ω→K)(n j:Nat):
 diffSecond P F n j=diffSecond P F j n:=by
 unfold diffSecond
 congr 1;funext ω;grind
theorem diffSecond_le_one {Ω:Type}(P:Expectation Ω K)
 (F:Nat→Ω→K)(hvalid:∀i,P.valid (F i))(hF:∀i ω,0≤F i ω∧F i ω≤1)(n j:Nat):diffSecond P F n j≤1:=by
 unfold diffSecond
 have hv:=domain_sub P.toDomain _ _ (hvalid n) (hvalid j)
 have hh:=P.monotone (fun ω=>(F n ω-F j ω)*(F n ω-F j ω)) (fun _=>1) (P.mul _ _ hv hv) (P.const 1)
     (fun ω=>interval_square_bound _ _ (hF n ω).1 (hF n ω).2 (hF j ω).1 (hF j ω).2)
 rwa[E_const P] at hh
theorem diffSecond_interval {Ω:Type}(P:Expectation Ω K)
 (F:Nat→Ω→K)(hvalid:∀i,P.valid (F i))(cutoff n j:Nat)(hn:cutoff≤n)(hj:cutoff≤j)(d b:K)
 (hd:∀i,cutoff≤i→P.E (fun ω=>increment F i ω*increment F i ω)≤d)
 (hb:∀i l,cutoff≤i→i<l→P.E (fun ω=>increment F i ω*increment F l ω)≤b):
 diffSecond P F n j≤(distance n j:K)*d+(distance n j:K)*((distance n j:K)-1)*b:=by
 by_cases h:n≤j
 · unfold distance;rw[if_pos h]
   have hh:=fixed_count_difference P F hvalid n (j-n) d b
      (fun i hi _=>hd i (by omega)) (fun i l hi hl _=>hb i l (by omega) hl)
   have he:n+(j-n)=j:=by omega
   rw[he] at hh
   exact hh
 · unfold distance;rw[if_neg h,diffSecond_symm]
   have hh:=fixed_count_difference P F hvalid j (n-j) d b
      (fun i hi _=>hd i (by omega)) (fun i l hi hl _=>hb i l (by omega) hl)
   have he:j+(n-j)=n:=by omega
   rw[he] at hh
   exact hh
theorem diffSecond_global {Ω:Type}(P:Expectation Ω K)
 (F:Nat→Ω→K)(hvalid:∀i,P.valid (F i))(hF:∀i ω,0≤F i ω∧F i ω≤1)(cutoff n j:Nat)(hn:cutoff≤n)(d b:K)(hdd:0≤d)(hbb:0≤b)
 (hd:∀i,cutoff≤i→P.E (fun ω=>increment F i ω*increment F i ω)≤d)
 (hb:∀i l,cutoff≤i→i<l→P.E (fun ω=>increment F i ω*increment F l ω)≤b):
 diffSecond P F n j≤(distance n j:K)*d+(distance n j:K)*(distance n j:K)*b+tail cutoff j:=by
 have hd0:=nat_nonneg (K:=K) (distance n j)
 have h1:=OrderedRing.mul_nonneg hd0 hdd
 have h2:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hd0 hd0) hbb
 unfold tail
 by_cases hj:j<cutoff
 · rw[if_pos hj]
   have hh:=diffSecond_le_one P F hvalid hF n j
   grind
 · rw[if_neg hj]
   have hh:=diffSecond_interval P F hvalid cutoff n j hn (by omega) d b hd hb
   have h3:=OrderedRing.mul_nonneg hd0 hbb
   have he:(distance n j:K)*((distance n j:K)-1)*b=(distance n j:K)*(distance n j:K)*b-(distance n j:K)*b:=by grind
   rw[he] at hh
   grind
theorem random_count_second_moment {Ω:Type}
 (P:Expectation Ω K)(PC:Expectation Nat K)
 
 
 (F:Nat→Ω→K)(hvalid:∀i,P.valid (F i))(hF:∀i ω,0≤F i ω∧F i ω≤1)(cutoff n:Nat)(hn:cutoff≤n)
 (d b:K)(hdd:0≤d)(hbb:0≤b)
 (hd:∀i,cutoff≤i→P.E (fun ω=>increment F i ω*increment F i ω)≤d)
 (hb:∀i l,cutoff≤i→i<l→P.E (fun ω=>increment F i ω*increment F l ω)≤b)
 (hvC:PC.valid (diffSecond P F n))(hL:PC.valid (fun j=>(distance n j:K)))(hT:PC.valid (tail cutoff))
 (M1 M2 ε:K)(h1:PC.E (fun j=>(distance n j:K))≤M1)
 (h2:PC.E (fun j=>(distance n j:K)*(distance n j:K))≤M2)
 (ht:PC.E (tail cutoff)≤ε):
 PC.E (diffSecond P F n)≤d*M1+b*M2+ε:=by
 have hsq:=PC.mul _ _ hL hL
 have hprod1:=PC.scale d _ hL
 have hprod2:=PC.scale b _ hsq
 have hsum:=PC.add _ _ hprod1 hprod2
 have hevalid:PC.valid (fun j=>(distance n j:K)*d+(distance n j:K)*(distance n j:K)*b+tail cutoff j):=by
   have h:=PC.add _ _ hsum hT
   have he:(fun j=>d*(distance n j:K)+b*((distance n j:K)*(distance n j:K))+tail cutoff j)=(fun j=>(distance n j:K)*d+(distance n j:K)*(distance n j:K)*b+tail cutoff j):=by funext j;grind
   rwa[he] at h
 have hglobal:=PC.monotone (diffSecond P F n)
   (fun j=>(distance n j:K)*d+(distance n j:K)*(distance n j:K)*b+tail cutoff j)
   hvC hevalid (fun j=>diffSecond_global P F hvalid hF cutoff n j hn d b hdd hbb hd hb)
 have he:(fun j=>(distance n j:K)*d+(distance n j:K)*(distance n j:K)*b+tail cutoff j)=
    fun j=>d*(distance n j:K)+b*((distance n j:K)*(distance n j:K))+tail cutoff j:=by funext j;grind
 rw[he,PC.linear_add _ _ hsum hT,PC.linear_add _ _ hprod1 hprod2,PC.linear_scale _ _ hL,PC.linear_scale _ _ hsq] at hglobal
 have hp1:=OrderedRing.mul_le_mul_of_nonneg_left h1 hdd
 have hp2:=OrderedRing.mul_le_mul_of_nonneg_left h2 hbb
 grind
end R141AdmissibleCoupling
#print axioms R141AdmissibleCoupling.nat_nonneg
#print axioms R141AdmissibleCoupling.interval_square_bound
#print axioms R141AdmissibleCoupling.diffSecond_symm
#print axioms R141AdmissibleCoupling.diffSecond_le_one
#print axioms R141AdmissibleCoupling.diffSecond_interval
#print axioms R141AdmissibleCoupling.diffSecond_global
#print axioms R141AdmissibleCoupling.random_count_second_moment
