
import R141RationalMultiplicityMoments
namespace R141FiniteHullSeparation
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141CapSupport R141GreedyCapPacking R141Polar R141Packing R141Gram SmartRealCompactness SmartSupConvolution SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def SimplexWeights {m:Nat}(a:V (K:=K) m):Prop:=(∀i,0≤a i)∧sumV a=1
theorem unit_simplex {m:Nat}(i:Fin m):SimplexWeights (unitV (K:=K) i):=by
 refine ⟨?_,unit_vector_sum i⟩
 intro j;unfold unitV;split<;>grind
theorem simplex_coordinate_bound {m:Nat}(a:V (K:=K) m)(ha:SimplexWeights a)(i:Fin m):Bound 1 (a i):=by
 have h:=sum_ge_term a ha.1 i
 rw[ha.2] at h
 have h0:=ha.1 i
 unfold Bound;grind
theorem simplex_mix {m:Nat}(a b:V (K:=K) m)(ha:SimplexWeights a)(hb:SimplexWeights b)(t:K)(ht:0≤t)(ht1:t≤1):
 SimplexWeights (mix t a b):=by
 refine ⟨?_,?_⟩
 · intro i;unfold mix
   have h1:=OrderedRing.mul_nonneg ht (ha.1 i)
   have h2:=OrderedRing.mul_nonneg (show 0≤1-t by grind) (hb.1 i)
   grind
 · unfold mix
   rw[sumV_add,sumV_scale,sumV_scale,ha.2,hb.2];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_mix {d m:Nat}(xs:Fin m→V (K:=K) d)(a b:V (K:=K) m)(t:K):
 liftSum xs (mix t a b)=mix t (liftSum xs a) (liftSum xs b):=by
 have e:mix t a b=add (scale t a) (scale (1-t) b):=rfl
 rw[e,(lift_sum_linear xs).1,(lift_sum_linear xs).2,(lift_sum_linear xs).2]
 rfl
theorem hull_to_weights {d m:Nat}(xs:Fin m→V (K:=K) d)(x:V (K:=K) d)(hx:Hull (TupleSet xs) x):
 ∃a,SimplexWeights a∧liftSum xs a=x:=by
 induction hx with
 |base h=>
   obtain ⟨i,rfl⟩:=h
   exact ⟨unitV i,unit_simplex i,lift_sum_unit xs i⟩
 |@convex x y t ht ht1 _ _ ih1 ih2=>
   obtain ⟨a,ha,hAx⟩:=ih1
   obtain ⟨b,hb,hBy⟩:=ih2
   refine ⟨mix t a b,simplex_mix a b ha hb t ht ht1,?_⟩
   rw[lift_mix xs a b t,hAx,hBy]
theorem weights_to_hull {d m:Nat}(xs:Fin m→V (K:=K) d)(a:V (K:=K) m)(ha:SimplexWeights a):
 Hull (TupleSet xs) (liftSum xs a):=by
 induction m with
 |zero=>have h:=ha.2;unfold sumV at h;grind
 |succ m ih=>
   let l:=a (Fin.last m)
   let p:=fun i:Fin m=>a i.castSucc
   let ys:=fun i:Fin m=>xs i.castSucc
   have hL:0≤l:=ha.1 _
   have hp:∀i,0≤p i:=fun i=>ha.1 _
   have hSum:sumV p+l=1:=ha.2
   have hP0:=nonneg_sum p hp
   have hL1:l≤1:=by grind
   have hLast:Hull (TupleSet xs) (xs (Fin.last m)):=Hull.base ⟨Fin.last m,rfl⟩
   by_cases h:l=1
   · have hzero:∀i,p i=0:=by
       intro i
       have h:=sum_ge_term p hp i
       have h0:=hp i
       grind
     have e:liftSum xs a=xs (Fin.last m):=by
       funext j
       unfold liftSum VecSum scale
       simp only[sumV]
       have hP:(fun i:Fin m=>a i.castSucc*xs i.castSucc j)=(fun _=>0):=by
         funext i;have h:=hzero i;unfold p at h;grind
       rw[hP,sum_zero]
       change (0:K)+l*xs (Fin.last m) j=xs (Fin.last m) j
       rw[h];grind
     rwa[e]
   · let r:=1-l
     have hr:0<r:=by unfold r;grind
     have hri:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
     have hrne:r≠0:=by grind
     let b:=scale r⁻¹ p
     have hb:SimplexWeights b:=by
       refine ⟨fun i=>OrderedRing.mul_nonneg (by grind) (hp i),?_⟩
       unfold b scale
       rw[sumV_scale]
       change r⁻¹*sumV p=1
       have he:sumV p=r:=by unfold r;grind
       rw[he];grind
     have hH:=ih ys b hb
     have hPre:Hull (TupleSet xs) (liftSum ys b):=hull_mono _ _ (by
       intro x hx
       obtain ⟨i,rfl⟩:=hx
       exact ⟨i.castSucc,rfl⟩) _ hH
     have hMix:Hull (TupleSet xs) (mix r (liftSum ys b) (xs (Fin.last m))):=
       Hull.convex (by grind) (by unfold r;grind) hPre hLast
     have e:mix r (liftSum ys b) (xs (Fin.last m))=liftSum xs a:=by
       funext j
       unfold mix liftSum VecSum scale b p ys
       simp only[sumV,scale]
       have hEq:(fun i:Fin m=>r⁻¹*a i.castSucc*xs i.castSucc j)=(fun i=>r⁻¹*(a i.castSucc*xs i.castSucc j)):=by funext i;grind
       rw[hEq,sumV_scale]
       change r*(r⁻¹*sumV (fun i:Fin m=>a i.castSucc*xs i.castSucc j))+(1-r)*xs (Fin.last m) j=
          sumV (fun i:Fin m=>a i.castSucc*xs i.castSucc j)+l*xs (Fin.last m) j
       have hC:r*r⁻¹=1:=Field.mul_inv_cancel hrne
       unfold r at *
       grind
     rwa[e] at hMix
end R141FiniteHullSeparation
#print axioms R141FiniteHullSeparation.hull_to_weights
#print axioms R141FiniteHullSeparation.weights_to_hull

namespace R141FiniteHullSeparation
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141CapSupport R141GreedyCapPacking R141Polar R141Packing R141Gram SmartRealCompactness SmartSupConvolution SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def sqDist {d:Nat}(x y:V (K:=K) d):K:=dot (sub x y) (sub x y)
theorem sqdist_nonnegative {d:Nat}(x y:V (K:=K) d):0≤sqDist x y:=sum_sq_nonneg (sub x y)
theorem sqdist_positive {d:Nat}(x y:V (K:=K) d)(hne:x≠y):0<sqDist x y:=by
 by_cases h:0<sqDist x y
 · exact h
 · have h0:sqDist x y=0:=by have hh:=sqdist_nonnegative x y;grind
   exfalso
   apply hne
   funext i
   have hp:∀j,0≤(x j-y j)*(x j-y j):=fun j=>R141L2.sq_nonneg _
   have h1:=sum_ge_term (fun j=>(x j-y j)*(x j-y j)) hp i
   change (x i-y i)*(x i-y i)≤sqDist x y at h1
   rw[h0] at h1
   have h2:=hp i
   by_cases he:x i=y i
   · exact he
   · by_cases hlt:y i<x i
     · have hP:=OrderedRing.mul_pos (show 0<x i-y i by grind) (show 0<x i-y i by grind)
       grind
     · have hP:=OrderedRing.mul_pos (show 0<y i-x i by grind) (show 0<y i-x i by grind)
       grind
theorem simplex_seq_closed {m:Nat}(f:Nat→V (K:=K) m)(a:V (K:=K) m)(hf:∀n,SimplexWeights (f n))
 (h:∀i,Conv (fun n=>f n i) (a i)):SimplexWeights a:=by
 refine ⟨?_,?_⟩
 · intro i
   exact conv_le (fun _=>0) (fun n=>f n i) 0 (a i) (conv_const _) (h i) (fun n=>(hf n).1 i)
 · have hS:=conv_r141_sum (fun i n=>f n i) a h
   have e:(fun n=>sumV (f n))=(fun _=>1):=funext (fun n=>(hf n).2)
   rw[e] at hS
   exact conv_unique _ _ _ hS (conv_const _)
theorem lift_sum_seq_conv {d m:Nat}(xs:Fin m→V (K:=K) d)(a:Nat→V (K:=K) m)(z:V (K:=K) m)
 (h:∀i,Conv (fun n=>a n i) (z i))(j:Fin d):
 Conv (fun n=>liftSum xs (a n) j) (liftSum xs z j):=by
 unfold liftSum VecSum scale
 exact conv_r141_sum (fun i n=>a n i*xs i j) (fun i=>z i*xs i j)
   (fun i=>conv_mul _ _ _ _ (h i) (conv_const _))
theorem sqdist_seq_conv {d:Nat}(y:V (K:=K) d)(a:Nat→V (K:=K) d)(z:V (K:=K) d)
 (h:∀i,Conv (fun n=>a n i) (z i)):
 Conv (fun n=>sqDist y (a n)) (sqDist y z):=by
 unfold sqDist dot sub
 apply conv_r141_sum
 intro i
 have h1:=conv_sub (fun _=>y i) (fun n=>a n i) _ _ (conv_const _) (h i)
 exact conv_mul _ _ _ _ h1 h1

theorem finite_hull_nearest (sup:SupExists (K:=K)){d m:Nat}(xs:Fin (m+1)→V (K:=K) d)(y:V (K:=K) d):
 ∃p,Hull (TupleSet xs) p∧∀x,Hull (TupleSet xs) x→sqDist y p≤sqDist y x:=by
 classical
 let f:=fun a:V (K:=K) (m+1)=>sqDist y (liftSum xs a)
 let S:=fun t:K=>∃a,SimplexWeights a∧f a=t
 have hNe:∃t,S t:=⟨f (unitV 0),unitV 0,unit_simplex 0,rfl⟩
 have hB:∃l,∀t,S t→l≤t:=by
   refine ⟨0,?_⟩
   intro t ht
   obtain ⟨a,ha,rfl⟩:=ht
   exact sqdist_nonnegative _ _
 obtain ⟨v,hLo,hNear⟩:=inf_exists sup S hNe hB
 let eps:=fun n:Nat=>((n+1:Nat):K)⁻¹
 have hE:∀n,0<eps n:=fun n=>Field.IsOrdered.inv_pos_iff.mpr (cast_succ_positive n)
 have hSeq:∀n,∃a,SimplexWeights a∧f a≤v+eps n:=by
   intro n
   obtain ⟨t,ht,he⟩:=hNear _ (hE n)
   obtain ⟨a,ha,rfl⟩:=ht
   exact ⟨a,ha,he⟩
 let A:=fun n=>Classical.choose (hSeq n)
 have hA:∀n,SimplexWeights (A n)∧f (A n)≤v+eps n:=fun n=>Classical.choose_spec (hSeq n)
 have hConv:Conv (fun n=>f (A n)) v:=by
   apply conv_by_bound _ eps v (reciprocal_null sup)
   intro n
   have h1:=hLo (f (A n)) ⟨A n,(hA n).1,rfl⟩
   have h2:=(hA n).2
   have hE0:=hE n
   unfold Bound;grind
 obtain ⟨a,φ,hφ,ha⟩:=vector_bw (fun i n=>A n i) 1 (by grind)
   (fun i n=>simplex_coordinate_bound (A n) (hA n).1 i) (scalar_bw_from_sup sup)
 have hs:SimplexWeights a:=simplex_seq_closed (fun n=>A (φ n)) a (fun n=>(hA (φ n)).1) ha
 have hL:=sqdist_seq_conv y (fun n=>liftSum xs (A (φ n))) (liftSum xs a)
   (fun i=>lift_sum_seq_conv xs (fun n=>A (φ n)) a ha i)
 have hOld:=conv_subseq _ _ hConv φ hφ
 have hEq:f a=v:=conv_unique _ _ _ hL hOld
 refine ⟨liftSum xs a,weights_to_hull xs a hs,?_⟩
 intro x hx
 obtain ⟨b,hb,hxb⟩:=hull_to_weights xs x hx
 have hh:=hLo (f b) ⟨b,hb,rfl⟩
 rw[←hEq] at hh
 unfold f at hh
 rwa[hxb] at hh
end R141FiniteHullSeparation
#print axioms R141FiniteHullSeparation.sqdist_positive
#print axioms R141FiniteHullSeparation.finite_hull_nearest

namespace R141FiniteHullSeparation
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141CapSupport R141GreedyCapPacking R141Polar R141Packing R141Gram SmartRealCompactness SmartSupConvolution SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sqdist_mix_formula {d:Nat}(y p x:V (K:=K) d)(t:K):
 sqDist y (mix t x p)=sqDist y p-2*t*dot (sub y p) (sub x p)+t*t*sqDist x p:=by
 have he:sub y (mix t x p)=sub (sub y p) (scale t (sub x p)):=by
   funext i;unfold sub mix scale;grind
 unfold sqDist
 rw[he,dot_sub,dot_sub_left,dot_sub_left,dot_scale,dot_comm (scale t (sub x p)) (sub y p),dot_scale]
 have hS:dot (sub (sub y p) (scale t (sub x p))) (sub x p)=dot (sub y p) (sub x p)-t*dot (sub x p) (sub x p):=by
   rw[dot_sub_left,dot_comm (scale t (sub x p)) (sub x p),dot_scale]
 rw[hS]
 grind
theorem nearest_hull_direction {d m:Nat}(xs:Fin m→V (K:=K) d)(y p:V (K:=K) d)
 (hp:Hull (TupleSet xs) p)(hMin:∀x,Hull (TupleSet xs) x→sqDist y p≤sqDist y x)
 (x:V (K:=K) d)(hx:Hull (TupleSet xs) x):
 dot (sub y p) (sub x p)≤0:=by
 let b:=dot (sub y p) (sub x p)
 let c:=sqDist x p
 have hc:0≤c:=sqdist_nonnegative x p
 by_cases h:b≤0
 · exact h
 · have hb:0<b:=by grind
   let r:=b*(c+1)⁻¹
   have hR:0<r:=OrderedRing.mul_pos hb (Field.IsOrdered.inv_pos_iff.mpr (by grind))
   classical
   let t:=if r≤1 then r else 1
   have ht:0<t∧t≤1∧t≤r:=by unfold t;split<;>grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right ht.2.2 (show 0≤c+1 by grind)
   have hne:c+1≠0:=by grind
   have hEq:r*(c+1)=b:=by unfold r;grind
   rw[hEq] at hM
   have htc:0≤t*c:=OrderedRing.mul_nonneg (by grind) hc
   have htc2:t*c≤b:=by grind
   have hMul:=OrderedRing.mul_le_mul_of_nonneg_left htc2 (show 0≤t by grind)
   have hH:Hull (TupleSet xs) (mix t x p):=Hull.convex (by grind) ht.2.1 hx hp
   have hQ:=hMin _ hH
   rw[sqdist_mix_formula] at hQ
   change sqDist y p≤sqDist y p-2*t*b+t*t*c at hQ
   have hP:=OrderedRing.mul_pos ht.1 hb
   grind
theorem finite_hull_separator (sup:SupExists (K:=K)){d m:Nat}(xs:Fin m→V (K:=K) d)(y:V (K:=K) d)
 (hy:¬Hull (TupleSet xs) y):
 ∃f,Separator (TupleSet xs) y f:=by
 cases m with
 |zero=>
   refine ⟨fun _=>1,?_,?_,by grind⟩
   · intro p q t;grind
   · intro x hx
     obtain ⟨i,he⟩:=hx
     exact Fin.elim0 i
 |succ m=>
   obtain ⟨p,hp,hMin⟩:=finite_hull_nearest sup xs y
   have hne:y≠p:=by intro e;rw[e] at hy;exact hy hp
   let r:=sqDist y p
   have hr:0<r:=sqdist_positive y p hne
   let f:V (K:=K) d→K:=fun x=>dot (sub y p) (sub x p)-r/2
   have hf:Affine f:=by
     intro a b t
     unfold f
     rw[dot_sub,dot_mix,dot_sub,dot_sub]
     grind
   have hNeg:∀x,TupleSet xs x→f x<0:=by
     intro x hx
     have h:=nearest_hull_direction xs y p hp hMin x (Hull.base hx)
     unfold f;grind
   have hY:0≤f y:=by unfold f;change 0≤r-r/2;grind
   exact ⟨f,hf,hNeg,hY⟩
end R141FiniteHullSeparation
#print axioms R141FiniteHullSeparation.nearest_hull_direction
#print axioms R141FiniteHullSeparation.finite_hull_separator

namespace R141FiniteHullSeparation
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141CapSupport R141GreedyCapPacking R141Polar R141Packing R141Gram SmartRealCompactness SmartSupConvolution SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def appendTuple {d m:Nat}(xs:Fin m→V (K:=K) d)(x:V (K:=K) d):Fin (m+1)→V (K:=K) d:=Fin.lastCases x xs
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem append_tuple_set {d m:Nat}(xs:Fin m→V (K:=K) d)(x:V (K:=K) d):
 TupleSet (appendTuple xs x)=insert (TupleSet xs) x:=by
 funext y;apply propext;constructor
 · rintro ⟨i,rfl⟩
   refine Fin.lastCases ?_ (fun j=>?_) i
   · exact Or.inr (by simp[appendTuple])
   · exact Or.inl ⟨j,by simp[appendTuple]⟩
 · intro h
   rcases h with ⟨i,rfl⟩|rfl
   · exact ⟨i.castSucc,by simp[appendTuple]⟩
   · exact ⟨Fin.last m,by simp[appendTuple]⟩
theorem finite_tuple_insert_separator (sup:SupExists (K:=K)){d m:Nat}(xs:Fin m→V (K:=K) d)(x y:V (K:=K) d)
 (hy:¬Hull (insert (TupleSet xs) x) y):
 ∃f,Separator (insert (TupleSet xs) x) y f:=by
 rw[←append_tuple_set] at hy ⊢
 exact finite_hull_separator sup _ _ hy
theorem finite_tuple_two_insert_separator (sup:SupExists (K:=K)){d m:Nat}(xs:Fin m→V (K:=K) d)(x z y:V (K:=K) d):
 ∀T,(T=TupleSet xs∨T=insert (TupleSet xs) x∨T=insert (TupleSet xs) z)→¬Hull T y→∃f,Separator T y f:=by
 intro T h hNot
 rcases h with rfl|rfl|rfl
 · exact finite_hull_separator sup _ _ hNot
 · exact finite_tuple_insert_separator sup _ _ _ hNot
 · exact finite_tuple_insert_separator sup _ _ _ hNot
theorem affine_linear_form {d:Nat}(f:V (K:=K) d→K)(hf:Affine f):
 ∃u:V (K:=K) d,∀x,f x=f zeroV+dot u x:=by
 let g:=fun x=>f x-f zeroV
 have hScale:∀a x,g (scale a x)=a*g x:=by
   intro a x
   have h:=hf x zeroV a
   have e:mix a x zeroV=scale a x:=by funext i;unfold mix scale zeroV;grind
   rw[e] at h
   unfold g;grind
 have hAdd:∀x y,g (add x y)=g x+g y:=by
   intro x y
   have e:add x y=mix (2:K)⁻¹ (scale 2 x) (scale 2 y):=by funext i;unfold add mix scale;grind
   rw[e]
   have h:=hf (scale 2 x) (scale 2 y) (2:K)⁻¹
   have hx:=hScale 2 x
   have hy:=hScale 2 y
   unfold g at *
   grind
 have hg:LinearScalar g:=⟨hAdd,hScale⟩
 refine ⟨fun i=>g (unitV i),?_⟩
 intro x
 have h:=linear_scalar_dot g hg x
 unfold g at h
 grind
theorem separator_to_cap {d:Nat}(A S:V (K:=K) d→Prop)(y:V (K:=K) d)(f:V (K:=K) d→K)(h:Separator S y f):
 ∃u:V (K:=K) d,∃b:K,
 (∀x,A x→(0≤f x↔Capped A u b x))∧
 (∀x,S x→¬Capped A u b x):=by
 obtain ⟨v,hv⟩:=affine_linear_form f h.1
 let u:=neg v
 let b:=f zeroV
 have hEq:∀x,dot u x= -(dot v x):=by intro x;unfold u;rw[dot_comm,dot_neg,dot_comm x v]
 refine ⟨u,b,?_,?_⟩
 · intro x hx
   have hh:=hv x
   have hD:=hEq x
   unfold Capped b
   grind
 · intro x hx hCap
   have hF:=h.2.1 x hx
   have hV:=hv x
   have hD:=hEq x
   have hC:=hCap.2
   unfold b at hC
   grind
end R141FiniteHullSeparation
#print axioms R141FiniteHullSeparation.finite_tuple_two_insert_separator
#print axioms R141FiniteHullSeparation.affine_linear_form
#print axioms R141FiniteHullSeparation.separator_to_cap

