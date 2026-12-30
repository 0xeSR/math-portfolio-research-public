import SmartRealCompactness
namespace SmartWedgeMinimum
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartOrthoComplement SmartCILAssembly SmartCompactSequence SmartSpectralSelector SmartRealCompactness SmartCILError
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def VecCont {n:Nat}(f:V (K:=K) n→K)(D:V (K:=K) n→Prop):Prop:=
 ∀(vs:Nat→V (K:=K) n)(a:V (K:=K) n),(∀k,D (vs k))→D a→(∀i,Conv (fun k=>vs k i) (a i))→Conv (fun k=>f (vs k)) (f a)
def ScalarContPos (log:K→K):Prop:=∀f:Nat→K,∀a:K,(∀k,0<f k)→0<a→Conv f a→Conv (fun k=>log (f k)) (log a)
def LogData (log:K→K):Prop:=
 log 1=0∧
 (∀a b,0<a→a≤b→log a≤log b)∧
 (∀C:K,∃δ:K,0<δ∧∀a,0<a→a<δ→log a<C)∧
 ScalarContPos log∧
 (∀a b,0<a→0<b→log (a*b)=log a+log b)

theorem unit_limit {n:Nat}(vs:Nat→V (K:=K) n)(a:V (K:=K) n)(hUnit:∀k,dot (vs k) (vs k)=1)
 (hConv:∀i,Conv (fun k=>vs k i) (a i)):dot a a=1:=by
 have h:=conv_vector_norm vs a hConv
 have h1:=conv_le _ _ _ _ h (conv_const 1) (fun k=>by rw[hUnit];exact Std.le_refl _)
 have h2:=conv_le _ _ _ _ (conv_const 1) h (fun k=>by rw[hUnit];exact Std.le_refl _)
 grind

theorem sphere_lower {n:Nat}(sup:SupExists (K:=K))(L:V (K:=K) n→K)
 (hL:VecCont L (fun v=>dot v v=1)):∃M:K,∀v:V (K:=K) n,dot v v=1→M≤L v:=by
 by_cases h:∃M:K,∀v:V (K:=K) n,dot v v=1→M≤L v
 · exact h
 · exfalso
   have hEx:∀k:Nat,∃v:V (K:=K) n,dot v v=1∧L v< -(k:K):=by
     intro k
     by_cases hh:∃v:V (K:=K) n,dot v v=1∧L v< -(k:K)
     · exact hh
     · exfalso;apply h
       refine ⟨-(k:K),?_⟩
       intro v hv
       by_cases hle:-(k:K)≤L v
       · exact hle
       · exfalso;exact hh ⟨v,hv,by grind⟩
   let vs:Nat→V (K:=K) n:=fun k=>Classical.choose (hEx k)
   have hUnit:∀k,dot (vs k) (vs k)=1:=fun k=>(Classical.choose_spec (hEx k)).1
   have hLow:∀k,L (vs k)< -(k:K):=fun k=>(Classical.choose_spec (hEx k)).2
   obtain ⟨a,φ,hφ,hConv⟩:=vector_bw (fun i k=>vs k i) 1 (by grind) (fun i k=>unit_bound (vs k) (hUnit k) i) (scalar_bw_from_sup sup)
   have hU:=unit_limit (fun k=>vs (φ k)) a (fun k=>hUnit (φ k)) hConv
   have hC:=hL (fun k=>vs (φ k)) a (fun k=>hUnit (φ k)) hU hConv
   obtain ⟨N,hN⟩:=hC 1 (by grind)
   obtain ⟨J,hJ⟩:=arch_from_sup sup (1-L a)
   let i:=max N J
   have hI:=hN i (by unfold i;omega)
   have hJφ:(J:K)≤(φ i:K):=nat_le (K:=K) (Nat.le_trans (by unfold i;omega) (increasing_ge φ hφ i))
   have hval:=hLow (φ i)
   unfold Bound at hI
   grind

theorem conv_dot_pair {n:Nat}(xs ys:Nat→V (K:=K) n)(x y:V (K:=K) n)
 (hx:∀i,Conv (fun k=>xs k i) (x i))(hy:∀i,Conv (fun k=>ys k i) (y i)):
 Conv (fun k=>dot (xs k) (ys k)) (dot x y):=by
 unfold dot
 exact conv_sum _ _ (fun i=>conv_mul _ _ _ _ (hx i) (hy i))

theorem conv_gram {n:Nat}(xs ys:Nat→V (K:=K) n)(x y:V (K:=K) n)
 (hx:∀i,Conv (fun k=>xs k i) (x i))(hy:∀i,Conv (fun k=>ys k i) (y i)):
 Conv (fun k=>gramW (xs k) (ys k)) (gramW x y):=by
 unfold gramW
 exact conv_sub _ _ _ _
   (conv_mul _ _ _ _ (conv_dot_pair xs xs x x hx hx) (conv_dot_pair ys ys y y hy hy))
   (conv_mul _ _ _ _ (conv_dot_pair xs ys x y hx hy) (conv_dot_pair xs ys x y hx hy))

def wedgeEnergy {n:Nat}(L M:V (K:=K) n→K)(log:K→K)(x y:V (K:=K) n):K:=
 L x+M y-(2:K)⁻¹*log (gramW x y)

theorem unit_wedge_le {n:Nat}(x y:V (K:=K) n)(hx:dot x x=1)(hy:dot y y=1):gramW x y≤1:=by
 unfold gramW;rw[hx,hy];have h:=square_nonnegative (dot x y);grind

theorem wedge_minimum_unit {l:Nat}(sup:SupExists (K:=K))
 (L M:V (K:=K) (l+2)→K)(log:K→K)(hLog:LogData log)
 (hL:VecCont L (fun v=>dot v v=1))(hM:VecCont M (fun v=>dot v v=1)):
 ∃x y:V (K:=K) (l+2),dot x x=1∧dot y y=1∧0<gramW x y∧
 ∀u v,dot u u=1→dot v v=1→0<gramW u v→wedgeEnergy L M log x y≤wedgeEnergy L M log u v:=by
 let S:K→Prop:=fun a=>∃x y:V (K:=K) (l+2),dot x x=1∧dot y y=1∧0<gramW x y∧wedgeEnergy L M log x y=a
 let u0:V (K:=K) (l+2):=basis (Fin.last (l+1))
 let v0:V (K:=K) (l+2):=basis (Fin.last l).castSucc
 have hu0:dot u0 u0=1:=by unfold u0;rw[basis_orthogonal,if_pos rfl]
 have hv0:dot v0 v0=1:=by unfold v0;rw[basis_orthogonal,if_pos rfl]
 have huv0:dot u0 v0=0:=by
   unfold u0 v0;rw[basis_orthogonal,if_neg]
   intro he;have hh:=congrArg Fin.val he;simp at hh
 have hW0:0<gramW u0 v0:=by unfold gramW;rw[hu0,hv0,huv0];grind
 have hS:∃a,S a:=⟨wedgeEnergy L M log u0 v0,u0,v0,hu0,hv0,hW0,rfl⟩
 obtain ⟨mL,hmL⟩:=sphere_lower sup L hL
 obtain ⟨mM,hmM⟩:=sphere_lower sup M hM
 have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hLower:∃a,∀v,S v→a≤v:=by
   refine ⟨mL+mM,?_⟩
   intro v hv
   obtain ⟨x,y,hx,hy,hW,hE⟩:=hv
   rw[←hE]
   have hlog:=hLog.2.1 (gramW x y) 1 hW (unit_wedge_le x y hx hy)
   rw[hLog.1] at hlog
   have h1:=hmL x hx
   have h2:=hmM y hy
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left hlog (Std.le_of_lt hi)
   unfold wedgeEnergy
   grind
 obtain ⟨a,ha,hNear⟩:=inf_exists sup S hS hLower
 obtain ⟨eps,hEps,hNull⟩:=positive_null_from_sup sup
 have hEx:∀k,∃x y:V (K:=K) (l+2),dot x x=1∧dot y y=1∧0<gramW x y∧wedgeEnergy L M log x y≤a+eps k:=by
   intro k
   obtain ⟨v,hv,hNear⟩:=hNear _ (hEps k)
   obtain ⟨x,y,hx,hy,hW,hE⟩:=hv
   exact ⟨x,y,hx,hy,hW,by rwa[hE]⟩
 let xs:Nat→V (K:=K) (l+2):=fun k=>Classical.choose (hEx k)
 let ys:Nat→V (K:=K) (l+2):=fun k=>Classical.choose (Classical.choose_spec (hEx k))
 have hProps:∀k,dot (xs k) (xs k)=1∧dot (ys k) (ys k)=1∧0<gramW (xs k) (ys k)∧wedgeEnergy L M log (xs k) (ys k)≤a+eps k:=fun k=>Classical.choose_spec (Classical.choose_spec (hEx k))
 let bw:=scalar_bw_from_sup sup
 obtain ⟨x,φ,hφ,hxC⟩:=vector_bw (fun i k=>xs k i) 1 (by grind) (fun i k=>unit_bound (xs k) (hProps k).1 i) bw
 obtain ⟨y,ψ,hψ,hyC⟩:=vector_bw (fun i k=>ys (φ k) i) 1 (by grind) (fun i k=>unit_bound (ys (φ k)) (hProps (φ k)).2.1 i) bw
 let θ:Nat→Nat:=fun k=>φ (ψ k)
 have hθ:Increasing θ:=fun i j hij=>hφ _ _ (hψ _ _ hij)
 have hxC':∀i,Conv (fun k=>xs (θ k) i) (x i):=fun i=>conv_subseq _ _ (hxC i) ψ hψ
 have hyC':∀i,Conv (fun k=>ys (θ k) i) (y i):=hyC
 have hx:=unit_limit (fun k=>xs (θ k)) x (fun k=>(hProps (θ k)).1) hxC'
 have hy:=unit_limit (fun k=>ys (θ k)) y (fun k=>(hProps (θ k)).2.1) hyC'
 have hGC:=conv_gram (fun k=>xs (θ k)) (fun k=>ys (θ k)) x y hxC' hyC'
 -- Energy sublevels keep the wedge determinant uniformly positive in the tail.
 obtain ⟨δ,hδ,hLogSmall⟩:=hLog.2.2.1 (2*(mL+mM-a-1))
 obtain ⟨N,hN⟩:=hNull 1 (by grind)
 have hTail:∀k,N≤k→δ≤gramW (xs k) (ys k):=by
   intro k hk
   by_cases hh:δ≤gramW (xs k) (ys k)
   · exact hh
   · exfalso
     have hp:=hProps k
     have hl:=hmL (xs k) hp.1
     have hm:=hmM (ys k) hp.2.1
     have hsmall:=hLogSmall _ hp.2.2.1 (by grind)
     have hErr:=hN k hk
     unfold Bound at hErr
     have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have hmul:=OrderedRing.mul_lt_mul_of_pos_left hsmall hi
     have hE:=hp.2.2.2
     unfold wedgeEnergy at hE
     grind
 have hWlim:δ≤gramW x y:=by
   let g:Nat→K:=fun k=>gramW (xs (θ k)) (ys (θ k))
   have hGC':Conv (fun k=>g (k+N)) (gramW x y):=conv_subseq g _ hGC (fun k=>k+N) (by intro i j hij;change i+N<j+N;omega)
   have hle:=conv_le _ _ _ _ (conv_const δ) hGC' (fun k=>hTail (θ (k+N)) (Nat.le_trans (by omega) (increasing_ge θ hθ (k+N))))
   exact hle
 have hW:0<gramW x y:=Std.lt_of_lt_of_le hδ hWlim
 have hLC:=hL (fun k=>xs (θ k)) x (fun k=>(hProps (θ k)).1) hx hxC'
 have hMC:=hM (fun k=>ys (θ k)) y (fun k=>(hProps (θ k)).2.1) hy hyC'
 have hLogC:=hLog.2.2.2.1 _ _ (fun k=>(hProps (θ k)).2.2.1) hW hGC
 have hEnergy:Conv (fun k=>wedgeEnergy L M log (xs (θ k)) (ys (θ k))) (wedgeEnergy L M log x y):=
   conv_sub _ _ _ _ (conv_add _ _ _ _ hLC hMC) (conv_mul _ _ _ _ (conv_const ((2:K)⁻¹)) hLogC)
 have hEpsC:=conv_subseq eps 0 hNull θ hθ
 have hMin:=conv_le _ _ _ _ hEnergy (conv_add _ _ _ _ (conv_const a) hEpsC) (fun k=>(hProps (θ k)).2.2.2)
 have hEmin:wedgeEnergy L M log x y≤a:=by grind
 refine ⟨x,y,hx,hy,hW,?_⟩
 intro u v hu hv huv
 exact Std.le_trans hEmin (ha _ ⟨u,v,hu,hv,huv,rfl⟩)

def LogHom {n:Nat}(L:V (K:=K) n→K)(log:K→K):Prop:=
 ∀x:V (K:=K) n,0<dot x x→∀t:K,0<t→L (scale t x)=L x+log t

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gram_scale {n:Nat}(x y:V (K:=K) n)(s t:K):
 gramW (scale s x) (scale t y)=s*s*t*t*gramW x y:=by
 unfold gramW
 repeat rw[dot_scale_left]
 repeat rw[dot_scale]
 grind

theorem gram_norm_positive {n:Nat}(x y:V (K:=K) n)(hW:0<gramW x y):0<dot x x∧0<dot y y:=by
 constructor
 · by_cases h:0<dot x x
   · exact h
   · exfalso
     have h0:=dot_self_zero x (by grind)
     rw[h0] at hW
     unfold gramW at hW
     rw[zero_dot_left,zero_dot_left] at hW
     grind
 · by_cases h:0<dot y y
   · exact h
   · exfalso
     have h0:=dot_self_zero y (by grind)
     rw[h0] at hW
     unfold gramW at hW
     rw[dot_zero,dot_zero] at hW
     grind

theorem wedge_scale_invariant {n:Nat}(L M:V (K:=K) n→K)(log:K→K)(hLog:LogData log)
 (hL:LogHom L log)(hM:LogHom M log)(x y:V (K:=K) n)(hW:0<gramW x y)(s t:K)(hs:0<s)(ht:0<t):
 wedgeEnergy L M log (scale s x) (scale t y)=wedgeEnergy L M log x y:=by
 obtain ⟨hx,hy⟩:=gram_norm_positive x y hW
 unfold wedgeEnergy
 rw[hL x hx s hs,hM y hy t ht,gram_scale]
 have hmul:=hLog.2.2.2.2
 have hs2:=OrderedRing.mul_pos hs hs
 have ht2:=OrderedRing.mul_pos ht ht
 have hst:=OrderedRing.mul_pos (OrderedRing.mul_pos hs2 ht) ht
 rw[hmul _ _ hst hW,hmul _ _ (OrderedRing.mul_pos hs2 ht) ht,hmul _ _ hs2 ht,hmul _ _ hs hs]
 have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 grind

theorem wedge_minimum_global {l:Nat}(sup:SupExists (K:=K))
 (L M:V (K:=K) (l+2)→K)(log:K→K)(hLog:LogData log)
 (hL:VecCont L (fun v=>dot v v=1))(hM:VecCont M (fun v=>dot v v=1))
 (hHomL:LogHom L log)(hHomM:LogHom M log):
 ∃x y:V (K:=K) (l+2),dot x x=1∧dot y y=1∧0<gramW x y∧
 ∀u v,0<gramW u v→wedgeEnergy L M log x y≤wedgeEnergy L M log u v:=by
 obtain ⟨x,y,hx,hy,hW,hMin⟩:=wedge_minimum_unit sup L M log hLog hL hM
 refine ⟨x,y,hx,hy,hW,?_⟩
 intro u v huv
 obtain ⟨hu,hv⟩:=gram_norm_positive u v huv
 obtain ⟨s,hs,hs2⟩:=root_positive (roots_from_sup sup) (dot u u) hu
 obtain ⟨t,ht,ht2⟩:=root_positive (roots_from_sup sup) (dot v v) hv
 have hsi:0<s⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hs
 have hti:0<t⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ht
 have hsc:s*s⁻¹=1:=Field.mul_inv_cancel (by grind)
 have htc:t*t⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hu':dot (scale s⁻¹ u) (scale s⁻¹ u)=1:=by rw[dot_scale_left,dot_scale,←hs2];grind
 have hv':dot (scale t⁻¹ v) (scale t⁻¹ v)=1:=by rw[dot_scale_left,dot_scale,←ht2];grind
 have hW':0<gramW (scale s⁻¹ u) (scale t⁻¹ v):=by
   rw[gram_scale]
   exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hsi hsi) hti) hti) huv
 have h:=hMin (scale s⁻¹ u) (scale t⁻¹ v) hu' hv' hW'
 rwa[wedge_scale_invariant L M log hLog hHomL hHomM u v huv s⁻¹ t⁻¹ hsi hti] at h

theorem actual_exponents_from_global_minimum_jets {l:Nat}(sup:SupExists (K:=K))
 (L M:V (K:=K) (l+2)→K)(log:K→K)(hLog:LogData log)
 (hL:VecCont L (fun v=>dot v v=1))(hM:VecCont M (fun v=>dot v v=1))
 (hHomL:LogHom L log)(hHomM:LogHom M log)
 (F:Matrix (K:=K) (l+2)→K)(lam Lam alpha beta:K)(hl:0<lam)(hLe:lam≤Lam)
 (hHom:∀Y:Matrix (K:=K) (l+2),Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hAtMinimum:∀x y:V (K:=K) (l+2),0<gramW x y→
    (∀u v,0<gramW u v→wedgeEnergy L M log x y≤wedgeEnergy L M log u v)→
    ∀eps:K,0<eps→∃X Y:Matrix (K:=K) (l+2),Symmetric X∧Symmetric Y∧
    F (matScale (-1) (matSub X (matScale alpha (outer (dualP x y) (dualP x y)))))≤0∧
    0≤F (matSub Y (matScale beta (outer (dualQ x y) (dualQ x y))))∧
    ∀(e:Fin l→V (K:=K) (l+2)),Orthonormal e→
    (∀i,dot (e i) x=0∧dot (e i) y=0)→
    (∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))→
      ∀u v,Hess x y u v≤bilin X u u+bilin Y v v+
         eps*blockError (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e) u v):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 obtain ⟨x,y,hx,hy,hW,hMin⟩:=wedge_minimum_global sup L M log hLog hL hM hHomL hHomM
 exact actual_exponents_from_complete_field_jets x y hW sup F lam Lam alpha beta hl hLe hHom hH1 (hAtMinimum x y hW hMin)

end SmartWedgeMinimum
#print axioms SmartWedgeMinimum.unit_limit
#print axioms SmartWedgeMinimum.sphere_lower
#print axioms SmartWedgeMinimum.conv_dot_pair
#print axioms SmartWedgeMinimum.conv_gram
#print axioms SmartWedgeMinimum.unit_wedge_le
#print axioms SmartWedgeMinimum.wedge_minimum_unit

#print axioms SmartWedgeMinimum.gram_scale
#print axioms SmartWedgeMinimum.gram_norm_positive
#print axioms SmartWedgeMinimum.wedge_scale_invariant
#print axioms SmartWedgeMinimum.wedge_minimum_global

#print axioms SmartWedgeMinimum.actual_exponents_from_global_minimum_jets
