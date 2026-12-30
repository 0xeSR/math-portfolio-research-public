
import R141WeightedDyadicSummation
import R141ConeComparison
namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def Interval (l u:K)(t:K):Prop:=l≤t∧t≤u
structure VerticalVolume (P:Volume K K) where
 interval_valid:∀l u,P.valid (indicator (Interval l u))
 interval_volume:∀l u,l≤u→vol P (Interval l u)≤u-l
theorem vertical_class_count_bound {m:Nat}(P:Volume K K)(V:VerticalVolume P)
 (selected:Fin m→K→Prop)(hSel:∀i,P.valid (indicator (selected i)))
 (lo hi:Fin m→K)(δ W:K)(hδ:0≤δ)(hW:0≤W)
 (hEnds:∀i z,selected i z→Interval (lo i) (lo i+δ*W) z∨Interval (hi i-δ*W) (hi i) z):
 P.I (countSet (K:=K) selected)≤2*(m:K)*δ*W:=by
 let c:=δ*W
 have hc:0≤c:=OrderedRing.mul_nonneg hδ hW
 have hiBound:∀i,vol P (selected i)≤2*c:=by
   intro i
   let A:=Interval (lo i) (lo i+c)
   let B:=Interval (hi i-c) (hi i)
   have hAv:=V.interval_valid (lo i) (lo i+c)
   have hBv:=V.interval_valid (hi i-c) (hi i)
   have h1:=P.monotone (indicator (selected i)) (fun z=>indicator A z+indicator B z)
     (hSel i) (P.add _ _ hAv hBv) (by
       intro z
       classical
       by_cases h:selected i z
       · rw[ind_eq_one _ _ h]
         rcases hEnds i z h with hA|hB
         · have hA':A z:=hA
           rw[ind_eq_one _ _ hA']
           have hh:=ind_pos (K:=K) B z;grind
         · have hB':B z:=hB
           rw[ind_eq_one _ _ hB']
           have hh:=ind_pos (K:=K) A z;grind
       · rw[ind_eq_zero _ _ h]
         have hA:=ind_pos (K:=K) A z
         have hB:=ind_pos (K:=K) B z;grind)
   rw[P.linear_add _ _ hAv hBv] at h1
   have hAV:=V.interval_volume (lo i) (lo i+c) (by grind)
   have hBV:=V.interval_volume (hi i-c) (hi i) (by grind)
   change vol P (selected i)≤vol P A+vol P B at h1
   change vol P A≤lo i+c-lo i at hAV
   change vol P B≤hi i-(hi i-c) at hBV
   grind
 unfold countSet
 rw[finite_sum_integral P _ hSel]
 have h:=R141Packing.sum_le (fun i=>vol P (selected i)) (fun _=>2*c) hiBound
 rw[sum_const] at h
 unfold vol c at h
 grind

theorem nearer_end_interval {m:Nat}(lo hi:Fin m→K)(δ W:K)(_hδ:0≤δ)(_hW:0≤W)
 (selected:Fin m→K→Prop)
 (h:∀i z,selected i z→lo i≤z∧z≤hi i∧(z-lo i≤δ*W∨hi i-z≤δ*W)):
 ∀i z,selected i z→Interval (lo i) (lo i+δ*W) z∨Interval (hi i-δ*W) (hi i) z:=by
 intro i z hz
 have hh:=h i z hz
 unfold Interval
 grind
theorem axis_width_class_count {m:Nat}(P:Volume K K)(V:VerticalVolume P)
 (selected:Fin m→K→Prop)(hSel:∀i,P.valid (indicator (selected i)))
 (lo hi:Fin m→K)(δ W:K)(hδ:0≤δ)(hW:0≤W)
 (h:∀i z,selected i z→lo i≤z∧z≤hi i∧(z-lo i≤δ*W∨hi i-z≤δ*W)):
 P.I (countSet (K:=K) selected)≤2*(m:K)*δ*W:=
 vertical_class_count_bound P V selected hSel lo hi δ W hδ hW (nearer_end_interval lo hi δ W hδ hW selected h)
end R141WeightedDyadic
#print axioms R141WeightedDyadic.axis_width_class_count

namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure FiberIntegral {d:Nat}(P:Volume (V (K:=K) (d+1)) K)(Q:Volume K K)(R:K→Volume (V (K:=K) d) K)
 (f:V (K:=K) (d+1)→K) where
 valid:P.valid f
 fiber_valid:∀z,(R z).valid (fun x=>f (joinV z x))
 section_valid:Q.valid (fun z=>(R z).I (fun x=>f (joinV z x)))
 fubini:P.I f=Q.I (fun z=>(R z).I (fun x=>f (joinV z x)))

theorem integrate_coarse_class (sup:SupExists (K:=K)){d m:Nat}(P:Volume (V (K:=K) (d+1)) K)
 (Q:Volume K K)(VV:VerticalVolume Q)(R:K→Volume (V (K:=K) d) K)
 (w F:V (K:=K) (d+1)→K)(fib:FiberIntegral P Q R (fun x=>w x*(F x*F x)))
 (selected:Fin m→K→Prop)(hSel:∀i,Q.valid (indicator (selected i)))
 (lo hi:Fin m→K)(W s C:K)(hW:0<W)(hs:0<s)(hC:0≤C)
 (n i j:Nat)(hn:0<n)
 (hEnds:∀l z,selected l z→lo l≤z∧z≤hi l∧(z-lo l≤coarseScale (K:=K) n i*W∨hi l-z≤coarseScale (K:=K) n i*W))
 (hSlice:∀z,
    energy (R z) (fun x=>w (joinV z x)) (fun x=>F (joinV z x))≤
      C*(power (posRoot sup n (coarseScale n i*coarseScale n j)) (n-1))⁻¹*
      (power (posRoot sup (denom n) (coarseScale n i*coarseScale n j)) 2)⁻¹*
      (coarseScale n j*s*W⁻¹)*countSet selected z):
 energy P w F≤(2*C*(m:K)*s)*classFactor sup n i j:=by
 let δ:=coarseScale (K:=K) n i
 let r:=coarseScale (K:=K) n j
 let x:=δ*r
 let u:K:=(power (posRoot sup n x) (n-1))⁻¹
 let v:K:=(power (posRoot sup (denom n) x) 2)⁻¹
 let a:=r*s*W⁻¹
 let c:=C*u*v*a
 have hδ:0<δ:=coarse_positive n i
 have hr:0<r:=coarse_positive n j
 have hx:0<x:=OrderedRing.mul_pos hδ hr
 have hU:0<u:=Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (root_spec sup n hn x hx).1 _)
 have hV:0<v:=Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (root_spec sup (denom n) (denom_pos n) x hx).1 _)
 have hA:0<a:=OrderedRing.mul_pos (OrderedRing.mul_pos hr hs) (Field.IsOrdered.inv_pos_iff.mpr hW)
 have hc:0≤c:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC (by grind)) (by grind)) (by grind)
 have hCountV:Q.valid (countSet (K:=K) selected):=finite_sum_valid Q.toDomain _ hSel
 have hPoint:∀z,(R z).I (fun y=>w (joinV z y)*(F (joinV z y)*F (joinV z y)))≤c*countSet selected z:=hSlice
 have h:=Q.monotone _ _ fib.section_valid (Q.scale c _ hCountV) hPoint
 rw[Q.linear_scale _ _ hCountV] at h
 have hCount:=axis_width_class_count Q VV selected hSel lo hi δ W (by grind) (by grind) hEnds
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hCount hc
 have hB:=Std.le_trans h hMul
 rw[←fib.fubini] at hB
 have hWne:W≠0:=by grind
 have he:c*(2*(m:K)*δ*W)=(2*C*(m:K)*s)*classFactor sup n i j:=by unfold c a classFactor u v x δ r;grind
 rw[he] at hB
 exact hB
end R141WeightedDyadic
#print axioms R141WeightedDyadic.integrate_coarse_class

namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def natCount : (n:Nat)→(Fin n→Prop)→Nat
 |0,_=>0
 |n+1,p=>natCount n (fun i=>p i.castSucc)+(open Classical in if p (Fin.last n) then 1 else 0)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem nat_count_cast {n:Nat}(p:Fin n→Prop):
 (natCount n p:K)=sumV (fun i=>indicator (K:=K) (fun _:Unit=>p i) ()):=by
 classical
 induction n with
 |zero=>unfold natCount sumV;grind
 |succ n ih=>
   simp only[natCount,sumV]
   by_cases h:p (Fin.last n)
   · rw[if_pos h,ind_eq_one (fun _:Unit=>p (Fin.last n)) () h]
     have e:((natCount n (fun i=>p i.castSucc)+1:Nat):K)=(natCount n (fun i=>p i.castSucc):K)+1:=by grind
     rw[e,ih]
   · rw[if_neg h,ind_eq_zero (fun _:Unit=>p (Fin.last n)) () h]
     have e:((natCount n (fun i=>p i.castSucc)+0:Nat):K)=(natCount n (fun i=>p i.castSucc):K)+0:=by grind
     rw[e,ih]
noncomputable def assignmentLoad {m n:Nat}(assign:Fin m→Fin n)(j:Fin n):Nat:=natCount m (fun i=>assign i=j)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem assignment_load_total {m n:Nat}(assign:Fin m→Fin n):
 sumV (fun j=>(assignmentLoad assign j:K))=(m:K):=by
 unfold assignmentLoad
 have e:(fun j:Fin n=>(natCount m (fun i=>assign i=j):K))=
   (fun j:Fin n=>sumV (fun i=>indicator (K:=K) (fun _:Unit=>assign i=j) ())):=by funext j;rw[nat_count_cast]
 rw[e,sumV_swap]
 have he:(fun i:Fin m=>sumV (fun j:Fin n=>indicator (K:=K) (fun _:Unit=>assign i=j) ()))=(fun _=>1):=by
   funext i
   have h:(fun j:Fin n=>indicator (K:=K) (fun _:Unit=>assign i=j) ())=unitV (assign i):=by
     funext j;unfold unitV
     by_cases hj:j=assign i
     · rw[if_pos hj];exact ind_eq_one _ _ hj.symm
     · rw[if_neg hj];exact ind_eq_zero _ _ (fun h=>hj h.symm)
   rw[h,unit_vector_sum]
 rw[he,sum_const];grind
theorem assignment_cover_weighted {Ω:Type}{m n:Nat}(D:Fin m→Ω→Prop)(E:Fin n→Ω→Prop)(assign:Fin m→Fin n)
 (hCover:∀i x,D i x→E (assign i) x)(x:Ω):
 countSet (K:=K) D x≤sumV (fun j=>(assignmentLoad assign j:K)*indicator (E j) x):=by
 unfold countSet
 have h:=R141Packing.sum_le (fun i=>indicator (K:=K) (D i) x) (fun i=>indicator (E (assign i)) x) (by
   intro i
   classical
   by_cases hi:D i x
   · rw[ind_eq_one _ _ hi,ind_eq_one _ _ (hCover i x hi)];grind
   · rw[ind_eq_zero _ _ hi];exact ind_pos _ x)
 have hEq:sumV (fun i=>indicator (K:=K) (E (assign i)) x)=sumV (fun j=>(assignmentLoad assign j:K)*indicator (E j) x):=by
   have he:(fun i:Fin m=>indicator (K:=K) (E (assign i)) x)=
       (fun i:Fin m=>sumV (fun j:Fin n=>indicator (fun _:Unit=>assign i=j) ()*indicator (E j) x)):=by
     funext i
     have hI:(fun j:Fin n=>indicator (K:=K) (fun _:Unit=>assign i=j) ())=unitV (assign i):=by
       funext j;unfold unitV
       by_cases hj:j=assign i
       · rw[if_pos hj];exact ind_eq_one _ _ hj.symm
       · rw[if_neg hj];exact ind_eq_zero _ _ (fun h=>hj h.symm)
     have ee:(fun j:Fin n=>indicator (K:=K) (fun _:Unit=>assign i=j) ()*indicator (E j) x)=
        (fun j=>unitV (assign i) j*indicator (E j) x):=by funext j;rw[←hI]
     rw[ee,unit_sum]
   rw[he,sumV_swap]
   congr 1;funext j
   unfold assignmentLoad
   rw[nat_count_cast]
   have e:(fun i:Fin m=>indicator (K:=K) (fun _:Unit=>assign i=j) ()*indicator (E j) x)=
      (fun i=>indicator (E j) x*indicator (fun _:Unit=>assign i=j) ()):=by funext i;grind
   rw[e,sumV_scale];grind
 rwa[hEq] at h

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem assignment_load_partition {m n k:Nat}(assign:Fin m→Fin n)(test:Fin m→Fin k)(j:Fin n):
 (assignmentLoad assign j:K)=sumV (fun q:Fin k=>sumV (fun i=>indicator (K:=K) (fun _:Unit=>assign i=j∧test i=q) ())):=by
 unfold assignmentLoad
 rw[nat_count_cast,sumV_swap]
 congr 1;funext i
 classical
 by_cases hi:assign i=j
 · have e:(fun q:Fin k=>indicator (K:=K) (fun _:Unit=>assign i=j∧test i=q) ())=unitV (test i):=by
     funext q;unfold unitV
     by_cases hq:q=test i
     · rw[if_pos hq];exact ind_eq_one _ _ ⟨hi,hq.symm⟩
     · rw[if_neg hq];exact ind_eq_zero _ _ (fun h=>hq h.2.symm)
   rw[e,unit_vector_sum,ind_eq_one (fun _:Unit=>assign i=j) () hi]
 · have e:(fun q:Fin k=>indicator (K:=K) (fun _:Unit=>assign i=j∧test i=q) ())=(fun _=>0):=by
     funext q;exact ind_eq_zero _ _ (fun h=>hi h.1)
   rw[e,sum_zero,ind_eq_zero (fun _:Unit=>assign i=j) () hi]
theorem assignment_load_from_tests {Ω:Type}{m n k:Nat}(D:Fin m→Ω→Prop)(assign:Fin m→Fin n)(test:Fin m→Fin k)
 (z:Fin n→Fin k→Ω)(hTest:∀i,D i (z (assign i) (test i)))(U:K)(hU:0≤U)
 (hPolar:∀j q,(∃i,assign i=j∧test i=q)→countSet (K:=K) D (z j q)≤U):
 ∀j,(assignmentLoad assign j:K)≤(k:K)*U:=by
 intro j
 rw[assignment_load_partition assign test j]
 have hB:∀q:Fin k,sumV (fun i=>indicator (K:=K) (fun _:Unit=>assign i=j∧test i=q) ())≤U:=by
   intro q
   classical
   by_cases h:∃i,assign i=j∧test i=q
   · have hm:=hPolar j q h
     have hsub:=R141Packing.sum_le
       (fun i=>indicator (K:=K) (fun _:Unit=>assign i=j∧test i=q) ())
       (fun i=>indicator (D i) (z j q)) (by
         intro i
         by_cases hi:assign i=j∧test i=q
         · have hz:=hTest i
           rw[hi.1,hi.2] at hz
           rw[ind_eq_one (fun _:Unit=>assign i=j∧test i=q) () hi,ind_eq_one _ _ hz];grind
         · rw[ind_eq_zero (fun _:Unit=>assign i=j∧test i=q) () hi];exact ind_pos _ _)
     exact Std.le_trans hsub hm
   · have e:(fun i:Fin m=>indicator (K:=K) (fun _:Unit=>assign i=j∧test i=q) ())=(fun _=>0):=by
       funext i;exact ind_eq_zero _ _ (fun hi=>h ⟨i,hi⟩)
     rw[e,sum_zero];exact hU
 have h:=R141Packing.sum_le _ (fun _:Fin k=>U) hB
 rwa[sum_const] at h

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem natural_load_max {n:Nat}(load:Fin n→Nat)(x:K)(hx:0≤x)(hl:∀j,(load j:K)≤x):
 ∃B:Nat,(∀j,load j≤B)∧(B:K)≤x:=by
 induction n with
 |zero=>exact ⟨0,fun j=>Fin.elim0 j,by grind⟩
 |succ n ih=>
   obtain ⟨B,hB,hxB⟩:=ih (fun j=>load j.castSucc) (fun j=>hl j.castSucc)
   let C:=max B (load (Fin.last n))
   have hNat:∀j,load j≤C:=by
     intro j
     refine Fin.lastCases ?_ (fun i=>?_) j
     · unfold C;omega
     · have h:=hB i;unfold C;omega
   have hC:(C:K)≤x:=by
     unfold C
     by_cases h:B≤load (Fin.last n)
     · rw[Nat.max_eq_right h];exact hl _
     · rw[Nat.max_eq_left (by omega)];exact hxB
   exact ⟨C,hNat,hC⟩
end R141WeightedDyadic
#print axioms R141WeightedDyadic.assignment_cover_weighted
#print axioms R141WeightedDyadic.assignment_load_from_tests

namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem layer_valid {Ω:Type}{n:Nat}(P:Volume Ω K)(E:Fin n→Ω→Prop)(hE:∀i,P.valid (indicator (E i)))(load:Fin n→Nat)(k:Nat):
 P.valid (layer (K:=K) E load k):=by
 unfold layer countSet
 apply finite_sum_valid P.toDomain
 intro i
 classical
 by_cases h:k<load i
 · have e:(fun x=>k<load i∧E i x)=E i:=by funext x;apply propext;grind
   change P.valid (indicator (fun x=>k<load i∧E i x))
   rw[e];exact hE i
 · have e:indicator (K:=K) (fun x=>k<load i∧E i x)=(fun _=>0):=by funext x;exact ind_eq_zero _ _ (fun hh=>h hh.1)
   rw[e];exact P.const 0
theorem assigned_net_energy {Ω:Type}{m n k:Nat}(P:Volume Ω K)(w v:Ω→K)
 (hw:P.valid w)(hv:P.valid v)(hw0:∀x,0≤w x)(hv0:∀x,0≤v x)
 (D:Fin m→Ω→Prop)(E:Fin n→Ω→Prop)(hD:∀i,P.valid (indicator (D i)))(hE:∀j,P.valid (indicator (E j)))
 (assign:Fin m→Fin n)(test:Fin m→Fin k)(z:Fin n→Fin k→Ω)
 (hCover:∀i x,D i x→E (assign i) x)(hTest:∀i,D i (z (assign i) (test i)))
 (U C A:K)(hU:0≤U)(hC:0≤C)(hA:0≤A)
 (hPolar:∀j q,(∃i,assign i=j∧test i=q)→countSet (K:=K) D (z j q)≤U)
 (hWeight:∀x,0<countSet (K:=K) D x→w x≤C*v x)
 (hSub:∀l:Nat,energy P v (layer E (assignmentLoad assign) l)≤A*layerMass (assignmentLoad assign) l):
 energy P w (countSet D)≤C*(k:K)*U*A*(m:K):=by
 let load:=assignmentLoad assign
 have hLoad:=assignment_load_from_tests D assign test z hTest U hU hPolar
 have hK:0≤(k:K):=R141AdmissibleCoupling.nat_nonneg k
 have hKU:0≤(k:K)*U:=OrderedRing.mul_nonneg hK hU
 obtain ⟨B,hB,hBC⟩:=natural_load_max load ((k:K)*U) hKU hLoad
 have hN:P.valid (countSet (K:=K) D):=finite_sum_valid P.toDomain _ hD
 have hN0:∀x,0≤countSet (K:=K) D x:=by
   intro x;unfold countSet
   have h:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>indicator (D i) x) (fun i=>ind_pos _ _)
   rwa[sum_zero] at h
 have h:=weighted_layers_from_loads (B:=B) P w v (countSet D) hw hv hN hw0 hv0 hN0 E load hB
   (fun l=>layer_valid P E hE load l.val) (assignment_cover_weighted D E assign hCover)
   C A hC hA hWeight (fun l=>hSub l.val)
 have he:sumV (fun i=>(load i:K))=(m:K):=assignment_load_total assign
 rw[he] at h
 have hMA:=OrderedRing.mul_nonneg hA (R141AdmissibleCoupling.nat_nonneg m)
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hBC (OrderedRing.mul_nonneg hC hMA)
 grind
end R141WeightedDyadic
#print axioms R141WeightedDyadic.assigned_net_energy

namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem coarse_slice_net_bound (sup:SupExists (K:=K)){Ω:Type}{m n k:Nat}(P:Volume Ω K)
 (d i j:Nat)(hd:0<d)(X Y:Ω→K)(hX:∀x,0<X x)(hY:∀x,0<Y x)
 (w v:Ω→K)(hW:∀x,w x=power (posRoot sup (denom d) (X x)) 2)
 (hV:∀x,v x=posRoot sup (denom (d-1)) (Y x))
 (hw:P.valid w)(hv:P.valid v)
 (D:Fin m→Ω→Prop)(E:Fin n→Ω→Prop)(hD:∀i,P.valid (indicator (D i)))(hE:∀j,P.valid (indicator (E j)))
 (assign:Fin m→Fin n)(test:Fin m→Fin k)(z:Fin n→Fin k→Ω)
 (hCover:∀i x,D i x→E (assign i) x)(hTest:∀i,D i (z (assign i) (test i)))
 (G H A a:K)(hG:0<G)(hH:0<H)(hA:0≤A)(ha:0≤a)
 (hLift:∀x,0<countSet (K:=K) D x→X x≤G*(coarseScale d i*coarseScale d j)⁻¹*(Y x*Y x))
 (hPolarPower:∀p q,(∃l,assign l=p∧test l=q)→
    power (countSet (K:=K) D (z p q)) d≤H*(power (coarseScale d i*coarseScale d j) (d-1))⁻¹)
 (hSub:∀l:Nat,energy P v (layer E (assignmentLoad assign) l)≤A*a*layerMass (assignmentLoad assign) l):
 energy P w (countSet D)≤
 (power (posRoot sup (denom d) G) 2*(k:K)*posRoot sup d H*A)*
 (power (posRoot sup d (coarseScale d i*coarseScale d j)) (d-1))⁻¹*
 (power (posRoot sup (denom d) (coarseScale d i*coarseScale d j)) 2)⁻¹*a*(m:K):=by
 let x:=coarseScale (K:=K) d i*coarseScale d j
 let u:=posRoot sup d H*(power (posRoot sup d x) (d-1))⁻¹
 let c:=power (posRoot sup (denom d) G) 2*(power (posRoot sup (denom d) x) 2)⁻¹
 have hx:0<x:=OrderedRing.mul_pos (coarse_positive d i) (coarse_positive d j)
 have hC1:=root_spec sup (denom d) (denom_pos d) G hG
 have hC2:=root_spec sup (denom d) (denom_pos d) x hx
 have hU1:=root_spec sup d hd H hH
 have hU2:=root_spec sup d hd x hx
 have hc:0<c:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ hC1.1 _) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ hC2.1 _))
 have hu:0<u:=OrderedRing.mul_pos hU1.1 (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ hU2.1 _))
 have hw0:∀x,0≤w x:=by
   intro x;rw[hW]
   exact Std.le_of_lt (R141PoissonAnalytic.power_positive _ (root_spec sup (denom d) (denom_pos d) _ (hX x)).1 _)
 have hv0:∀x,0≤v x:=by intro x;rw[hV];exact Std.le_of_lt (root_spec sup (denom (d-1)) (denom_pos _) _ (hY x)).1
 have hWeight:∀y,0<countSet (K:=K) D y→w y≤c*v y:=by
   intro y hy
   rw[hW,hV]
   exact slice_weight_comparison sup d hd (X y) G x (Y y) (hX y) hG hx (hY y) (hLift y hy)
 have hPolar:∀p q,(∃l,assign l=p∧test l=q)→countSet (K:=K) D (z p q)≤u:=by
   intro p q hp
   have h:=hPolarPower p q hp
   have hN:0≤countSet (K:=K) D (z p q):=by
     unfold countSet
     have h:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>indicator (D i) (z p q)) (fun i=>ind_pos _ _)
     rwa[sum_zero] at h
   exact polar_root_load sup d hd _ H x hN hH hx h
 have h:=assigned_net_energy P w v hw hv hw0 hv0 D E hD hE assign test z hCover hTest u c (A*a)
    (by grind) (by grind) (OrderedRing.mul_nonneg hA ha) hPolar hWeight hSub
 have he:c*(k:K)*u*(A*a)*(m:K)=
   (power (posRoot sup (denom d) G) 2*(k:K)*posRoot sup d H*A)*
   (power (posRoot sup d x) (d-1))⁻¹*(power (posRoot sup (denom d) x) 2)⁻¹*a*(m:K):=by unfold c u;grind
 rw[he] at h
 exact h
end R141WeightedDyadic
#print axioms R141WeightedDyadic.coarse_slice_net_bound

