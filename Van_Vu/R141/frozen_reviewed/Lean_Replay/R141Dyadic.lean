import R141WeightedNorm
namespace R141Dyadic
open Lean.Grind R141Polar R141Packing R141WeightedNorm R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def powN (r:K):Nat→K
 |0=>1
 |n+1=>powN r n*r
theorem pow_nonneg (r:K)(h:0≤r)(n:Nat):0≤powN r n:=by
 induction n with |zero=>change (0:K)≤1;grind |succ n ih=>exact OrderedRing.mul_nonneg ih h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem geom_identity (r:K)(n:Nat):
 (1-r)*sumV (fun i:Fin n=>powN r i.val)=1-powN r n:=by
 induction n with
 | zero=>simp[sumV,powN];grind
 | succ n ih=>
   simp only[sumV,powN]
   change (1-r)*(sumV (fun i:Fin n=>powN r i.val)+powN r n)=1-powN r n*r
   grind
theorem geom_nonnegative (r:K)(hr:0≤r)(n:Nat):0≤sumV (fun i:Fin n=>powN r i.val):=by
 have hh:=sum_le (fun _:Fin n=>(0:K)) (fun i=>powN r i.val) (fun i=>pow_nonneg r hr i.val)
 rwa[sum_zero] at hh
theorem geom_bound (r:K)(hr:0≤r)(hr1:r<1)(n:Nat):
 sumV (fun i:Fin n=>powN r i.val)≤(1-r)⁻¹:=by
 have he:=geom_identity r n
 have hp:=pow_nonneg r hr n
 have hpos:0<1-r:=by grind
 have he1:sumV (fun i:Fin n=>powN r i.val)≤1*(1-r)⁻¹:=by
   apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hpos).2
   grind
 grind
theorem two_dyadic_energy {Ω:Type}(P:Volume Ω K)(w:Ω→K)(hw:P.valid w)(hn:∀x,0≤w x)
 {n m:Nat}(F:Fin n→Fin m→Ω→K)(hF:∀i j,P.valid (F i j))
 (A r:K)(hA:0≤A)(hr:0≤r)(hr1:r<1)
 (hE:∀i j,energy P w (F i j)≤(A*powN r i.val*powN r j.val)*(A*powN r i.val*powN r j.val)):
 energy P w (fun x=>sumV (fun i=>sumV (fun j=>F i j x)))≤
  (A*(1-r)⁻¹*(1-r)⁻¹)*(A*(1-r)⁻¹*(1-r)⁻¹):=by
 let s:=sumV (fun j:Fin m=>powN r j.val)
 let t:=sumV (fun i:Fin n=>powN r i.val)
 have hs:0≤s:=geom_nonnegative r hr m
 have ht:0≤t:=geom_nonnegative r hr n
 have hb:0≤(1-r)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hsB:s≤(1-r)⁻¹:=geom_bound r hr hr1 m
 have htB:t≤(1-r)⁻¹:=geom_bound r hr hr1 n
 have hrow:∀i:Fin n,energy P w (fun x=>sumV (fun j:Fin m=>F i j x))≤
     (A*powN r i.val*s)*(A*powN r i.val*s):=by
   intro i
   have h1:=weighted_sum_energy P w hw hn (F i) (hF i) (fun j=>A*powN r i.val*powN r j.val)
     (fun j=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hA (pow_nonneg r hr i.val)) (pow_nonneg r hr j.val)) (hE i)
   rw[sumV_scale] at h1
   exact h1
 have hsum:=weighted_sum_energy P w hw hn (fun i x=>sumV (fun j=>F i j x))
    (fun i=>finite_sum_valid P.toDomain (F i) (hF i)) (fun i=>A*powN r i.val*s)
    (fun i=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hA (pow_nonneg r hr i.val)) hs) hrow
 have he:(fun i:Fin n=>A*powN r i.val*s)=(fun i=> (A*s)*powN r i.val):=by funext i;grind
 rw[he,sumV_scale] at hsum
 have hAs:0≤A*s:=OrderedRing.mul_nonneg hA hs
 have hi:=OrderedRing.mul_le_mul_of_nonneg_left hsB hA
 have hi2:=OrderedRing.mul_le_mul_of_nonneg_right hi ht
 have hi3:=OrderedRing.mul_le_mul_of_nonneg_left htB (OrderedRing.mul_nonneg hA hb)
 have hbound:(A*s)*t≤A*(1-r)⁻¹*(1-r)⁻¹:=by grind
 have h0:0≤(A*s)*t:=OrderedRing.mul_nonneg hAs ht
 have hmax:0≤A*(1-r)⁻¹*(1-r)⁻¹:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hA hb) hb
 have hsq1:=OrderedRing.mul_le_mul_of_nonneg_right hbound h0
 have hsq2:=OrderedRing.mul_le_mul_of_nonneg_left hbound hmax
 have he1:(A*(1-r)⁻¹*(1-r)⁻¹)*((A*s)*t)=((A*s)*t)*(A*(1-r)⁻¹*(1-r)⁻¹):=by grind
 rw[he1] at hsq2
 change energy P w (fun x=>sumV (fun i=>sumV (fun j=>F i j x)))≤_ at hsum
 change energy P w (fun x=>sumV (fun i=>sumV (fun j=>F i j x)))≤((A*s)*t)*((A*s)*t) at hsum
 grind
def finiteVolume (n:Nat):Volume (Fin n) K where
 valid:=fun _=>True
 const:=fun _=>True.intro
 add:=fun _ _ _ _=>True.intro
 scale:=fun _ _ _=>True.intro
 mul:=fun _ _ _ _=>True.intro
 I:=sumV
 linear_add:=fun f g _ _=>sumV_add f g
 linear_scale:=fun a f _=>sumV_scale a f
 monotone:=fun f g _ _ h=>sum_le f g h
theorem active_count_cauchy {n:Nat}(f:V (K:=K) n)(S:Fin n→Prop)(hzero:∀i,¬S i→f i=0):
 sumV f*sumV f≤sumV (fun i=>f i*f i)*sumV (indicator S):=by
 let P:=finiteVolume (K:=K) n
 have h:=weighted_cauchy P (fun _=>1) f (indicator S) True.intro True.intro True.intro (fun _=>by grind)
 have he:bilinear P (fun _=>1) f (indicator S)=sumV f:=by
   change sumV (fun i=>(1:K)*(f i*indicator S i))=sumV f
   congr 1;funext i
   classical
   by_cases hi:S i
   · rw[ind_eq_one _ _ hi];grind
   · rw[ind_eq_zero _ _ hi,hzero i hi];grind
 have hf:energy P (fun _=>1) f=sumV (fun i=>f i*f i):=by
   change sumV (fun i=>(1:K)*(f i*f i))=sumV (fun i=>f i*f i)
   congr 1;funext i;grind
 have hm:energy P (fun _=>1) (indicator S)=sumV (indicator S):=by
   change sumV (fun i=>(1:K)*(indicator S i*indicator S i))=sumV (indicator S)
   congr 1;funext i
   classical
   by_cases hi:S i
   · rw[ind_eq_one _ _ hi];grind
   · rw[ind_eq_zero _ _ hi];grind
 rw[he,hf,hm] at h
 exact h
theorem width_group_absorption {n:Nat}(f:V (K:=K) n)(S:Fin n→Prop)
 (hzero:∀i,¬S i→f i=0)(r C:K)(hr:0≤r)(_hC:0≤C)
 (hcount:sumV (indicator S)≤C*r):
 r*(sumV f*sumV f)≤C*(r*r)*sumV (fun i=>f i*f i):=by
 have hh:=active_count_cauchy f S hzero
 have hpos:0≤sumV (fun i=>f i*f i):=by
   have hh:=sum_le (fun _:Fin n=>(0:K)) (fun i=>f i*f i) (fun i=>sq_nonneg (f i))
   rwa[sum_zero] at hh
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hcount hpos
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hh hr
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h1 hr
 grind
-- This is precisely the required monotone-convergence interface for an
-- increasing sequence of truncated nonnegative integrals.
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem monotone_integral_bound (part:Nat→K)(full B:K)
 (hlimit:∀b,(∀N,part N≤b)→full≤b)(hB:∀N,part N≤B):full≤B:=hlimit B hB
end R141Dyadic
#print axioms R141Dyadic.pow_nonneg
#print axioms R141Dyadic.geom_identity
#print axioms R141Dyadic.geom_nonnegative
#print axioms R141Dyadic.geom_bound
#print axioms R141Dyadic.two_dyadic_energy
#print axioms R141Dyadic.active_count_cauchy
#print axioms R141Dyadic.width_group_absorption
#print axioms R141Dyadic.monotone_integral_bound
