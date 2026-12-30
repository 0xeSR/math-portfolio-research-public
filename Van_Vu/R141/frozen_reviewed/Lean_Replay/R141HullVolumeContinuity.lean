import R141PoissonFiniteLimitTransfer
import R141HullLocalization
namespace R141HullContinuity
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def CoordNear {d:Nat}(eps:K)(x y:V (K:=K) d):Prop:=∀i,Bound eps (x i-y i)
def Box {d:Nat}(R:K)(A:V (K:=K) d→Prop):Prop:=∀x,A x→∀i,Bound R (x i)
def TupleSet {d n:Nat}(xs:Fin n→V (K:=K) d)(x:V (K:=K) d):Prop:=∃i,xs i=x
theorem convex_mix_near {d:Nat}(eps θ:K)(x y z w:V (K:=K) d)(hθ:0≤θ)(hθ1:θ≤1)
 (h1:CoordNear eps x z)(h2:CoordNear eps y w):CoordNear eps (mix θ x y) (mix θ z w):=by
 intro i
 have ha:=h1 i;have hb:=h2 i
 have hL1:=OrderedRing.mul_le_mul_of_nonneg_left ha.1 hθ
 have hU1:=OrderedRing.mul_le_mul_of_nonneg_left ha.2 hθ
 have hL2:=OrderedRing.mul_le_mul_of_nonneg_left hb.1 (show 0≤1-θ by grind)
 have hU2:=OrderedRing.mul_le_mul_of_nonneg_left hb.2 (show 0≤1-θ by grind)
 unfold mix Bound at *
 grind
theorem hull_near {d n:Nat}(eps:K)(xs ys:Fin n→V (K:=K) d)(h:∀i,CoordNear eps (xs i) (ys i))
 (x:V (K:=K) d)(hx:Hull (TupleSet xs) x):∃y,Hull (TupleSet ys) y∧CoordNear eps x y:=by
 induction hx with
 |base hX=>obtain ⟨i,rfl⟩:=hX;exact ⟨ys i,.base ⟨i,rfl⟩,h i⟩
 |@convex p q θ hθ hθ1 hp hq ih1 ih2=>
   obtain ⟨r,hr,hpr⟩:=ih1
   obtain ⟨s,hs,hqs⟩:=ih2
   exact ⟨mix θ r s,.convex hθ hθ1 hr hs,convex_mix_near eps θ p q r s hθ hθ1 hpr hqs⟩
theorem near_symm {d:Nat}(eps:K)(x y:V (K:=K) d)(h:CoordNear eps x y):CoordNear eps y x:=by
 intro i;have hh:=h i;unfold Bound at *;grind
theorem hull_box {d:Nat}(R:K)(A:V (K:=K) d→Prop)(h:Box R A):Box R (Hull A):=by
 intro x hx
 induction hx with
 |base hx=>exact h _ hx
 |@convex p q θ hθ hθ1 hp hq ih1 ih2=>
   intro i
   have hP:=ih1 i
   have hQ:=ih2 i
   have hL1:=OrderedRing.mul_le_mul_of_nonneg_left hP.1 hθ
   have hU1:=OrderedRing.mul_le_mul_of_nonneg_left hP.2 hθ
   have hL2:=OrderedRing.mul_le_mul_of_nonneg_left hQ.1 (show 0≤1-θ by grind)
   have hU2:=OrderedRing.mul_le_mul_of_nonneg_left hQ.2 (show 0≤1-θ by grind)
   unfold mix Bound at *
   grind
def Expand {d:Nat}(A:V (K:=K) d→Prop)(eps:K)(i:Fin d)(x:V (K:=K) d):Prop:=
 ∃p,A p∧(∀j,j≠i→x j=p j)∧Bound eps (x i-p i)
theorem expand_convex {d:Nat}(A:V (K:=K) d→Prop)(eps:K)(i:Fin d)(hA:Convex A):Convex (Expand A eps i):=by
 intro x y θ hθ hθ1 hx hy
 obtain ⟨p,hp,hxp,hnear⟩:=hx
 obtain ⟨q,hq,hyq,hnear'⟩:=hy
 refine ⟨mix θ p q,hA p q θ hθ hθ1 hp hq,?_,?_⟩
 · intro j hj;unfold mix;rw[hxp j hj,hyq j hj]
 · have hL1:=OrderedRing.mul_le_mul_of_nonneg_left hnear.1 hθ
   have hU1:=OrderedRing.mul_le_mul_of_nonneg_left hnear.2 hθ
   have hL2:=OrderedRing.mul_le_mul_of_nonneg_left hnear'.1 (show 0≤1-θ by grind)
   have hU2:=OrderedRing.mul_le_mul_of_nonneg_left hnear'.2 (show 0≤1-θ by grind)
   unfold mix Bound at *;grind
theorem expand_box {d:Nat}(A:V (K:=K) d→Prop)(R eps:K)(heps:0≤eps)(i:Fin d)(hA:Box R A):Box (R+eps) (Expand A eps i):=by
 intro x hx j
 obtain ⟨p,hp,hxp,he⟩:=hx
 have hh:=hA p hp j
 by_cases hj:j=i
 · subst j;unfold Bound at *;grind
 · rw[hxp j hj]
   unfold Bound at *;grind
def ExpandPrefix {d:Nat}(A:V (K:=K) d→Prop)(eps:K):Nat→(V (K:=K) d→Prop)
 |0=>A
 |k+1=>if hk:k<d then Expand (ExpandPrefix A eps k) eps ⟨k,hk⟩ else ExpandPrefix A eps k
theorem expand_prefix_convex {d:Nat}(A:V (K:=K) d→Prop)(eps:K)(hA:Convex A)(k:Nat):Convex (ExpandPrefix A eps k):=by
 induction k with
 |zero=>exact hA
 |succ k ih=>unfold ExpandPrefix;split;exact expand_convex _ _ _ ih;exact ih
theorem expand_prefix_box {d:Nat}(A:V (K:=K) d→Prop)(R eps:K)(heps:0≤eps)(hA:Box R A)(k:Nat):
 Box (R+(k:K)*eps) (ExpandPrefix A eps k):=by
 induction k with
 |zero=>
   have he:R+((0:Nat):K)*eps=R:=by grind
   rwa[he]
 |succ k ih=>
   unfold ExpandPrefix
   split
   · next hk =>
     have hh:=expand_box _ _ eps heps ⟨k,hk⟩ ih
     have he:R+(k:K)*eps+eps=R+((k+1:Nat):K)*eps:=by grind
     rwa[he] at hh
   · intro x hx i;have hh:=ih x hx i;unfold Bound at *;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expand_all_near {d:Nat}(A:V (K:=K) d→Prop)(eps:K)(p x:V (K:=K) d)(hp:A p)(h:CoordNear eps x p):
 ExpandPrefix A eps d x:=by
 classical
 let u:=fun (k:Nat) (i:Fin d)=>if i.val<k then x i else p i
 have hU:∀k,k≤d→ExpandPrefix A eps k (u k):=by
   intro k;induction k with
   |zero=>
     intro hk
     have he:u 0=p:=by funext i;unfold u;rw[if_neg (by omega)]
     rw[he];exact hp
   |succ k ih=>
     intro hk
     have hk':k<d:=by omega
     unfold ExpandPrefix
     rw[dif_pos hk']
     refine ⟨u k,ih (by omega),?_,?_⟩
     · intro j hj
       unfold u
       have hneq:j.val≠k:=by intro he;apply hj;exact Fin.ext he
       by_cases hj':j.val<k
       · rw[if_pos hj',if_pos (by omega)]
       · rw[if_neg hj',if_neg (by omega)]
     · change Bound eps (u (k+1) ⟨k,hk'⟩-u k ⟨k,hk'⟩)
       unfold u
       dsimp only
       rw[if_pos (by omega),if_neg (by omega)]
       exact h ⟨k,hk'⟩
 have hEq:u d=x:=by funext i;unfold u;rw[if_pos i.isLt]
 rw[←hEq]
 exact hU d (by omega)
end R141HullContinuity
#print axioms R141HullContinuity.hull_near
#print axioms R141HullContinuity.expand_all_near
namespace R141HullContinuity
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def RangeSpec (S:K→Prop)(a b:K):Prop:=
 (∀x,S x→a≤x∧x≤b)∧(∀eps,0<eps→∃x,S x∧x≤a+eps)∧(∀eps,0<eps→∃x,S x∧b-eps≤x)
theorem range_exists (sup:SupExists (K:=K))(S:K→Prop)(hNe:∃x,S x)(R:K)(hB:∀x,S x→Bound R x):
 ∃ab:K×K,RangeSpec S ab.1 ab.2:=by
 obtain ⟨a,ha,haN⟩:=inf_exists sup S hNe ⟨-R,fun x hx=>(hB x hx).1⟩
 obtain ⟨b,hb,hbN⟩:=sup S hNe ⟨R,fun x hx=>(hB x hx).2⟩
 exact ⟨(a,b),fun x hx=>⟨ha x hx,hb x hx⟩,haN,hbN⟩
noncomputable def spanLength (S:K→Prop):K:=open Classical in
 if h:∃ab:K×K,RangeSpec S ab.1 ab.2 then (Classical.choose h).2-(Classical.choose h).1 else 0
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem span_range (S:K→Prop)(h:∃ab:K×K,RangeSpec S ab.1 ab.2):
 ∃a b,RangeSpec S a b∧spanLength S=b-a:=by
 unfold spanLength;rw[dif_pos h]
 exact ⟨(Classical.choose h).1,(Classical.choose h).2,Classical.choose_spec h,rfl⟩
theorem span_empty (S:K→Prop)(h:∀x,¬S x):spanLength S=0:=by
 unfold spanLength
 rw[dif_neg (by intro h';obtain ⟨ab,hs⟩:=h';obtain ⟨x,hx,_⟩:=hs.2.1 1 (by grind);exact h x hx)]
theorem range_upper_of_bound (S:K→Prop)(a b B:K)(h:RangeSpec S a b)(hB:∀x,S x→x≤B):b≤B:=by
 by_cases h':b≤B
 · exact h'
 · let e:K:=(b-B)*(2:K)⁻¹
   have he:0<e:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
   have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   obtain ⟨x,hx,hNear⟩:=h.2.2 e he
   have h1:=hB x hx
   unfold e at *
   grind
theorem range_lower_of_bound (S:K→Prop)(a b A:K)(h:RangeSpec S a b)(hA:∀x,S x→A≤x):A≤a:=by
 by_cases h':A≤a
 · exact h'
 · let e:K:=(A-a)*(2:K)⁻¹
   have he:0<e:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
   have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   obtain ⟨x,hx,hNear⟩:=h.2.1 e he
   have h1:=hA x hx
   unfold e at *
   grind
def Dilate1 (S:K→Prop)(eps:K)(x:K):Prop:=∃y,S y∧Bound eps (x-y)
theorem span_dilate_bound (sup:SupExists (K:=K))(S:K→Prop)(R eps:K)(heps:0≤eps)(hB:∀x,S x→Bound R x):
 spanLength (Dilate1 S eps)≤spanLength S+2*eps:=by
 classical
 by_cases h:∃x,S x
 · obtain ⟨a,b,h0,hS⟩:=span_range S (range_exists sup S h R hB)
   have hNe:∃x,Dilate1 S eps x:=by
     obtain ⟨x,hx⟩:=h
     exact ⟨x,x,hx,by unfold Bound;grind⟩
   have hB':∀x,Dilate1 S eps x→Bound (R+eps) x:=by
     intro x hx;obtain ⟨y,hy,hxy⟩:=hx
     have hY:=hB y hy
     unfold Bound at *;grind
   obtain ⟨c,d,h1,hD⟩:=span_range (Dilate1 S eps) (range_exists sup _ hNe (R+eps) hB')
   have hUp:∀x,Dilate1 S eps x→x≤b+eps:=by
     intro x hx;obtain ⟨y,hy,hxy⟩:=hx
     have hY:=(h0.1 y hy).2
     unfold Bound at hxy;grind
   have hLo:∀x,Dilate1 S eps x→a-eps≤x:=by
     intro x hx;obtain ⟨y,hy,hxy⟩:=hx
     have hY:=(h0.1 y hy).1
     unfold Bound at hxy;grind
   have hU:=range_upper_of_bound _ _ _ _ h1 hUp
   have hL:=range_lower_of_bound _ _ _ _ h1 hLo
   rw[hD,hS];grind
 · rw[span_empty S (fun x hx=>h ⟨x,hx⟩)]
   rw[span_empty (Dilate1 S eps) (fun x hx=>by obtain ⟨y,hy,_⟩:=hx;exact h ⟨y,hy⟩)]
   grind
def linePoint {n:Nat}(i:Fin n)(base:V (K:=K) n)(x:K):V (K:=K) n:=fun j=>if j=i then x else base j
def lineSlice {n:Nat}(A:V (K:=K) n→Prop)(i:Fin n)(base:V (K:=K) n)(x:K):Prop:=A (linePoint i base x)
noncomputable def sliceSpan {n:Nat}(A:V (K:=K) n→Prop)(i:Fin n)(base:V (K:=K) n):K:=spanLength (lineSlice A i base)
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linePoint_at {n:Nat}(i:Fin n)(base:V (K:=K) n)(x:K):linePoint i base x i=x:=by unfold linePoint;rw[if_pos rfl]
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linePoint_else {n:Nat}(i j:Fin n)(base:V (K:=K) n)(x:K)(h:j≠i):linePoint i base x j=base j:=by unfold linePoint;rw[if_neg h]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expand_slice_eq {n:Nat}(A:V (K:=K) n→Prop)(eps:K)(i:Fin n)(base:V (K:=K) n):
 lineSlice (Expand A eps i) i base=Dilate1 (lineSlice A i base) eps:=by
 funext t
 apply propext
 constructor
 · intro h
   obtain ⟨p,hp,hEq,hB⟩:=h
   refine ⟨p i,?_,?_⟩
   · have hpEq:linePoint i base (p i)=p:=by
       funext j;by_cases hj:j=i
       · subst j;exact linePoint_at i base _
       · rw[linePoint_else i j base _ hj]
         have hh:=hEq j hj
         rw[linePoint_else i j base _ hj] at hh
         exact hh
     unfold lineSlice;rw[hpEq];exact hp
   · rw[linePoint_at i base t] at hB;exact hB
 · intro h
   obtain ⟨u,hu,hB⟩:=h
   refine ⟨linePoint i base u,hu,?_,?_⟩
   · intro j hj;rw[linePoint_else i j base t hj,linePoint_else i j base u hj]
   · rw[linePoint_at i base t,linePoint_at i base u];exact hB
theorem slice_span_expand {n:Nat}(sup:SupExists (K:=K))(A:V (K:=K) n→Prop)(R eps:K)(heps:0≤eps)(hA:Box R A)(i:Fin n)(base:V (K:=K) n):
 sliceSpan (Expand A eps i) i base≤sliceSpan A i base+2*eps:=by
 unfold sliceSpan
 rw[expand_slice_eq]
 apply span_dilate_bound sup _ R eps heps
 intro x hx
 have hh:=hA (linePoint i base x) hx i
 rwa[linePoint_at] at hh
end R141HullContinuity
#print axioms R141HullContinuity.span_dilate_bound
#print axioms R141HullContinuity.slice_span_expand
namespace R141HullContinuity
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
-- Explicit measure interface: coordinate Fubini for convex sections
-- measured by their interval spans, with bounded base mass. The base
-- coordinate is dummy, so the projection measure lives on a hyperplane.
structure SliceVolumeModel (d:Nat)(K:Type)[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K](R C:K) where
 vol:(V (K:=K) d→Prop)→K
 slice:Fin d→Volume (V (K:=K) d) K
 mono:∀A B,(∀x,A x→B x)→vol A≤vol B
 mass:∀i,(slice i).I (fun _=>1)≤C
 valid:∀A,Convex A→Box R A→∀i,(slice i).valid (sliceSpan A i)
 fubini:∀A,Convex A→Box R A→∀i,vol A=(slice i).I (sliceSpan A i)
theorem expand_volume_step {d:Nat}(sup:SupExists (K:=K))(R C:K)(model:SliceVolumeModel d K R C)
 (A:V (K:=K) d→Prop)(eps:K)(heps:0≤eps)(i:Fin d)(hCvx:Convex A)
 (hA:Box R A)(hAE:Box R (Expand A eps i)):
 model.vol (Expand A eps i)≤model.vol A+2*eps*C:=by
 let P:=model.slice i
 have hAv:P.valid (sliceSpan A i):=model.valid A hCvx hA i
 have hEv:P.valid (sliceSpan (Expand A eps i) i):=model.valid _ (expand_convex A eps i hCvx) hAE i
 have h:=P.monotone (sliceSpan (Expand A eps i) i) (fun base=>sliceSpan A i base+2*eps)
   hEv (P.add _ _ hAv (P.const _)) (slice_span_expand sup A R eps heps hA i)
 have hEq:(fun _:V (K:=K) d=>2*eps)=(fun _=>(2*eps)*1):=by funext x;grind
 rw[P.linear_add _ _ hAv (P.const _),hEq,P.linear_scale _ _ (P.const 1)] at h
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left (model.mass i) (show 0≤2*eps by grind)
 rw[model.fubini A hCvx hA i,model.fubini _ (expand_convex A eps i hCvx) hAE i]
 change P.I (sliceSpan (Expand A eps i) i)≤P.I (sliceSpan A i)+2*eps*C
 grind
theorem prefix_within_big_box {d:Nat}(A:V (K:=K) d→Prop)(R eps:K)(heps:0≤eps)(heps1:eps≤1)(hA:Box R A)(k:Nat)(hk:k≤d):
 Box (R+(d:K)) (ExpandPrefix A eps k):=by
 have h:=expand_prefix_box A R eps heps hA k
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left heps1 (nat_nonnegative (K:=K) k)
 have h2:=nat_le (K:=K) hk
 intro x hx i
 have h3:=h x hx i
 unfold Bound at *
 grind
theorem expand_volume_prefix {d:Nat}(sup:SupExists (K:=K))(R C:K)(model:SliceVolumeModel d K (R+(d:K)) C)
 (A:V (K:=K) d→Prop)(eps:K)(heps:0≤eps)(heps1:eps≤1)(hCvx:Convex A)(hA:Box R A)
 (k:Nat)(hk:k≤d):
 model.vol (ExpandPrefix A eps k)≤model.vol A+2*eps*C*(k:K):=by
 induction k with
 |zero=>change model.vol A≤model.vol A+2*eps*C*((0:Nat):K);grind
 |succ k ih=>
   have hk':k<d:=by omega
   have h1:=ih (by omega)
   have hBox:=prefix_within_big_box A R eps heps heps1 hA k (by omega)
   have hNext:=prefix_within_big_box A R eps heps heps1 hA (k+1) hk
   have hEq:ExpandPrefix A eps (k+1)=Expand (ExpandPrefix A eps k) eps ⟨k,hk'⟩ :=by
     change (if hk:k<d then Expand (ExpandPrefix A eps k) eps ⟨k,hk⟩ else ExpandPrefix A eps k)=_
     rw[dif_pos hk']
   rw[hEq] at hNext
   have hStep:=expand_volume_step sup (R+(d:K)) C model _ eps heps ⟨k,hk'⟩
      (expand_prefix_convex A eps hCvx k) hBox hNext
   rw[hEq]
   grind
theorem hull_volume_lipschitz {d n:Nat}(sup:SupExists (K:=K))(R C:K)(model:SliceVolumeModel d K (R+(d:K)) C)
 (xs ys:Fin n→V (K:=K) d)(eps:K)(heps:0≤eps)(heps1:eps≤1)
 (hX:∀i j,Bound R (xs i j))(hY:∀i j,Bound R (ys i j))(hNear:∀i,CoordNear eps (xs i) (ys i)):
 Bound (2*eps*C*(d:K)) (model.vol (Hull (TupleSet xs))-model.vol (Hull (TupleSet ys))):=by
 let A:=Hull (TupleSet xs)
 let B:=Hull (TupleSet ys)
 have hAc:Convex A:=fun x y θ hθ hθ1 hx hy=>Hull.convex hθ hθ1 hx hy
 have hBc:Convex B:=fun x y θ hθ hθ1 hx hy=>Hull.convex hθ hθ1 hx hy
 have hAb:Box R A:=hull_box R _ (by intro x hx j;obtain ⟨i,rfl⟩:=hx;exact hX i j)
 have hBb:Box R B:=hull_box R _ (by intro x hx j;obtain ⟨i,rfl⟩:=hx;exact hY i j)
 have hAB:∀x,A x→ExpandPrefix B eps d x:=by
   intro x hx
   obtain ⟨y,hy,h⟩:=hull_near eps xs ys hNear x hx
   exact expand_all_near B eps y x hy h
 have hBA:∀x,B x→ExpandPrefix A eps d x:=by
   intro x hx
   obtain ⟨y,hy,h⟩:=hull_near eps ys xs (fun i=>near_symm _ _ _ (hNear i)) x hx
   exact expand_all_near A eps y x hy h
 have h1:=model.mono A (ExpandPrefix B eps d) hAB
 have h2:=model.mono B (ExpandPrefix A eps d) hBA
 have h3:=expand_volume_prefix sup R C model A eps heps heps1 hAc hAb d (Nat.le_refl _)
 have h4:=expand_volume_prefix sup R C model B eps heps heps1 hBc hBb d (Nat.le_refl _)
 change Bound (2*eps*C*(d:K)) (model.vol A-model.vol B)
 unfold Bound;grind
end R141HullContinuity
#print axioms R141HullContinuity.expand_volume_step
#print axioms R141HullContinuity.hull_volume_lipschitz
namespace R141HullContinuity
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem finite_coord_net {d:Nat}(sup:SupExists (K:=K))(A:V (K:=K) d→Prop)(R eps:K)(hR:0≤R)(heps:0<eps)(hA:Box R A):
 ∃m:Nat,∃c:Fin m→{x:V (K:=K) d // A x},∀x:{x:V (K:=K) d // A x},∃i,CoordNear eps x.val (c i).val:=by
 classical
 by_cases h:∃m:Nat,∃c:Fin m→{x:V (K:=K) d // A x},∀x:{x:V (K:=K) d // A x},∃i,CoordNear eps x.val (c i).val
 · exact h
 exfalso
 let X:Type:={x:V (K:=K) d // A x}
 have hNext:∀l:List X,∃x:X,∀y,y∈l→¬CoordNear eps x.val y.val:=by
   intro l
   by_cases h':∃x:X,∀y,y∈l→¬CoordNear eps x.val y.val
   · exact h'
   · exfalso
     apply h
     refine ⟨l.length,l.get,?_⟩
     intro x
     by_cases hx:∃i:Fin l.length,CoordNear eps x.val (l.get i).val
     · exact hx
     · exfalso
       apply h'
       refine ⟨x,?_⟩
       intro y hy hnear
       obtain ⟨i,hi⟩:=List.mem_iff_get.mp hy
       apply hx
       refine ⟨i,?_⟩
       rw[hi];exact hnear
 let next:=fun l:List X=>Classical.choose (hNext l)
 let L:Nat→List X:=fun n=>Nat.rec [] (fun _ l=>next l::l) n
 let f:=fun n=>next (L n)
 have hList:∀j n,j<n→f j∈L n:=by
   intro j n
   induction n with
   |zero=>intro h;omega
   |succ n ih=>
     intro hj
     change f j∈next (L n)::L n
     by_cases he:j=n
     · subst j;exact List.mem_cons.mpr (Or.inl rfl)
     · exact List.mem_cons.mpr (Or.inr (ih (by omega)))
 have hFar:∀j n,j<n→¬CoordNear eps (f n).val (f j).val:=by
   intro j n h
   exact Classical.choose_spec (hNext (L n)) (f j) (hList j n h)
 obtain ⟨x,φ,hφ,hConv⟩:=vector_bw (fun i k=>(f k).val i) R hR
   (fun i k=>hA (f k).val (f k).property i) (scalar_bw_from_sup sup)
 let e:=eps*(2:K)⁻¹
 have he:0<e:=OrderedRing.mul_pos heps (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 obtain ⟨N,hN⟩:=conv_uniform_vector (fun i k=>(f (φ k)).val i) x hConv e he
 have hNear:CoordNear eps (f (φ (N+1))).val (f (φ N)).val:=by
   intro i
   have h1:=hN (N+1) (by omega) i
   have h2:=hN N (Nat.le_refl _) i
   unfold Bound e at *
   grind
 exact hFar (φ N) (φ (N+1)) (hφ N (N+1) (by omega)) hNear
theorem least_nat_witness (P:Nat→Prop)(h:∃n,P n):∃n,P n∧∀j,j<n→¬P j:=by
 obtain ⟨n,hn⟩:=h
 induction n using Nat.strongRecOn with
 |ind n ih=>
   by_cases h':∃j,j<n∧P j
   · obtain ⟨j,hj,hP⟩:=h'
     exact ih j hj hP
   · exact ⟨n,hn,fun j hj hp=>h' ⟨j,hj,hp⟩⟩
theorem least_fin_witness {m:Nat}(P:Fin m→Prop)(h:∃i,P i):∃i,P i∧∀j,j.val<i.val→¬P j:=by
 let Q:=fun j:Nat=>∃h:j<m,P ⟨j,h⟩
 obtain ⟨i,hi⟩:=h
 obtain ⟨n,hn,hN⟩:=least_nat_witness Q ⟨i.val,i.isLt,hi⟩
 obtain ⟨hn',hP⟩:=hn
 refine ⟨⟨n,hn'⟩,hP,?_⟩
 intro j hj hP'
 exact hN j.val hj ⟨j.isLt,hP'⟩
end R141HullContinuity
#print axioms R141HullContinuity.finite_coord_net

