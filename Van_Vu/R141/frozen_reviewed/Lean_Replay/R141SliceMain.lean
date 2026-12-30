import R141Dyadic
namespace R141SliceMain
open Lean.Grind R141Polar R141Packing R141WeightedNorm R141Dyadic R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_mul_left {n:Nat}(a:K)(f:V (K:=K) n):sumV (fun i=>a*f i)=a*sumV f:=sumV_scale a f
theorem finite_layer_energy {Ω:Type}(P:Volume Ω K)(w v N:Ω→K)
 (hw:P.valid w)(hv:P.valid v)(hN:P.valid N)
 (_hw0:∀x,0≤w x)(hv0:∀x,0≤v x)(hN0:∀x,0≤N x)
 {B:Nat}(F:Fin B→Ω→K)(hF:∀i,P.valid (F i))(hF0:∀i x,0≤F i x)
 (hcover:∀x,N x≤sumV (fun i=>F i x))
 (C A:K)(hC:0≤C)(_hA:0≤A)
 (hweight:∀x,0<N x→w x≤C*v x)
 (m:V (K:=K) B)(Ntot:K)(hm:sumV m=Ntot)
 (hsub:∀i,energy P v (F i)≤A*m i):
 energy P w N≤C*(B:K)*A*Ntot:=by
 have hB:0≤(B:K):=R141AdmissibleCoupling.nat_nonneg B
 have hpoint:∀x,w x*(N x*N x)≤(C*(B:K))*sumV (fun i=>v x*(F i x*F i x)):=by
   intro x
   have hsum:0≤sumV (fun i=>F i x):=by
     have hh:=sum_le (fun _:Fin B=>(0:K)) (fun i=>F i x) (fun i=>hF0 i x)
     rwa[sum_zero] at hh
   have hsum2:0≤sumV (fun i=>F i x*F i x):=by
     have hh:=sum_le (fun _:Fin B=>(0:K)) (fun i=>F i x*F i x) (fun i=>sq_nonneg (F i x))
     rwa[sum_zero] at hh
   have hactive:=active_count_cauchy (fun i=>F i x) (fun _=>True) (fun i hi=>False.elim (hi True.intro))
   have hind:(indicator (K:=K) (fun _:Fin B=>True))=(fun _=>1):=by funext i;exact ind_eq_one _ _ True.intro
   rw[hind,sum_const] at hactive
   have hactive':sumV (fun i=>F i x)*sumV (fun i=>F i x)≤(B:K)*sumV (fun i=>F i x*F i x):=by
     have he:sumV (fun i=>F i x*F i x)*((B:K)*1)=(B:K)*sumV (fun i=>F i x*F i x):=by grind
     rwa[he] at hactive
   rw[sumV_scale]
   by_cases hp:0<N x
   · have hN1:=OrderedRing.mul_le_mul_of_nonneg_left (hcover x) (hN0 x)
     have hN2:=OrderedRing.mul_le_mul_of_nonneg_right (hcover x) hsum
     have hN3:N x*N x≤sumV (fun i=>F i x)*sumV (fun i=>F i x):=by grind
     have hW:=OrderedRing.mul_le_mul_of_nonneg_right (hweight x hp) (sq_nonneg (N x))
     unfold sq at hW
     have hc0:=OrderedRing.mul_nonneg hC (hv0 x)
     have hN4:=OrderedRing.mul_le_mul_of_nonneg_left hN3 hc0
     have hN5:=OrderedRing.mul_le_mul_of_nonneg_left hactive' hc0
     have he:C*v x*((B:K)*sumV (fun i=>F i x*F i x))=
       C*(B:K)*(v x*sumV (fun i=>F i x*F i x)):=by grind
     rw[he] at hN5
     grind
   · have he:N x=0:=by have hh:=hN0 x;grind
     rw[he]
     have hh:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC hB) (OrderedRing.mul_nonneg (hv0 x) hsum2)
     grind
 have hterm:∀i:Fin B,P.valid (fun x=>v x*(F i x*F i x)):=fun i=>P.mul _ _ hv (P.mul _ _ (hF i) (hF i))
 have hsum:=finite_sum_valid P.toDomain _ hterm
 have hupper:=P.monotone _ _ (P.mul _ _ hw (P.mul _ _ hN hN)) (P.scale (C*(B:K)) _ hsum) hpoint
 rw[P.linear_scale _ _ hsum,finite_sum_integral P _ hterm] at hupper
 have hsum2:=sum_le (fun i=>energy P v (F i)) (fun i=>A*m i) hsub
 rw[sumV_scale,hm] at hsum2
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hsum2 (OrderedRing.mul_nonneg hC hB)
 unfold energy at hmul ⊢
 grind
theorem integrate_slice_count {Z:Type}(P:Volume Z K)(slice count:Z→K)
 (hs:P.valid slice)(hc:P.valid count)
 (A B W:K)(hA:0≤A)(_hB:0≤B)
 (hpoint:∀z,slice z≤A*count z)(hcount:P.I count≤B*W):
 P.I slice≤A*B*W:=by
 have h1:=P.monotone _ _ hs (P.scale A _ hc) hpoint
 rw[P.linear_scale _ _ hc] at h1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hcount hA
 grind
theorem width_groups_energy {Ω:Type}(P:Volume Ω K)(w:Ω→K)(hw:P.valid w)(hw0:∀x,0≤w x)
 {n:Nat}(F:Fin n→Ω→K)(hF:∀i,P.valid (F i))
 (S:Ω→Fin n→Prop)(hzero:∀x i,¬S x i→F i x=0)
 (C:K)(hC:0≤C)(hcount:∀x,sumV (indicator (S x))≤C*w x)
 (B:V (K:=K) n)(hB:∀i,energy P (fun x=>w x*w x) (F i)≤B i):
 energy P w (fun x=>sumV (fun i=>F i x))≤C*sumV B:=by
 have hsum:=finite_sum_valid P.toDomain F hF
 have hw2:=P.mul _ _ hw hw
 have hterms:∀i:Fin n,P.valid (fun x=>(w x*w x)*(F i x*F i x)):=fun i=>P.mul _ _ hw2 (P.mul _ _ (hF i) (hF i))
 have hsum2:=finite_sum_valid P.toDomain _ hterms
 have hpt:∀x,w x*(sumV (fun i=>F i x)*sumV (fun i=>F i x))≤C*sumV (fun i=>(w x*w x)*(F i x*F i x)):=by
   intro x;rw[sumV_scale]
   have hh:=width_group_absorption (fun i=>F i x) (S x) (hzero x) (w x) C (hw0 x) hC (hcount x)
   grind
 have hh:=P.monotone _ _ (P.mul _ _ hw (P.mul _ _ hsum hsum)) (P.scale C _ hsum2) hpt
 rw[P.linear_scale _ _ hsum2,finite_sum_integral P _ hterms] at hh
 have hbound:=sum_le (fun i=>energy P (fun x=>w x*w x) (F i)) B hB
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hbound hC
 unfold energy at hmul ⊢
 grind
end R141SliceMain
#print axioms R141SliceMain.sum_mul_left
#print axioms R141SliceMain.finite_layer_energy
#print axioms R141SliceMain.integrate_slice_count
#print axioms R141SliceMain.width_groups_energy
