
import R141CapCutVolume
namespace R141ScaleLocalization
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141WetUpper R141GreedyCapPacking R141FiniteHullSeparation R141CapCutVolume R141CapSupport R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def scaleHeight (t:K)(j:Nat):K:=t*power (2:K) j
theorem scale_positive (t:K)(ht:0<t)(j:Nat):0<scaleHeight t j:=
 OrderedRing.mul_pos ht (R141PoissonAnalytic.power_positive _ (by grind) _)
theorem scale_class_exists (t v:K)(_ht:0<t)(J:Nat)(h:v≤scaleHeight t J):
 v≤t∨∃j:Nat,0<j∧j≤J∧scaleHeight t j/2<v∧v≤scaleHeight t j:=by
 induction J with
 |zero=>left;unfold scaleHeight power at h;grind
 |succ J ih=>
   by_cases hPrev:v≤scaleHeight t J
   · rcases ih hPrev with h0|⟨j,hj,hjJ,h1,h2⟩
     · exact Or.inl h0
     · exact Or.inr ⟨j,hj,by omega,h1,h2⟩
   · right
     have he:scaleHeight t (J+1)/2=scaleHeight t J:=by unfold scaleHeight;rw[show power (2:K) (J+1)=2*power (2:K) J by rfl];grind
     exact ⟨J+1,by omega,by omega,by rw[he];grind,h⟩
structure ScaleNet {d m q J:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(t:K) where
 level:Fin m→Nat
 D:Fin m→V (K:=K) d→Prop
 test:Fin m→Fin q→V (K:=K) d→Prop
 cover:∀j:Nat,j≤J→∀u a,scaleHeight t j/2≤M.vol (Capped A u a)→M.vol (Capped A u a)≤scaleHeight t j→
    ∃i,level i=j∧∃k:Fin q,(∀x,test i k x→Capped A u a x)∧(∀x,Capped A u a x→D i x)
def EmptyTest {d:Nat}(S B:V (K:=K) d→Prop):Prop:=∀x,S x→¬B x
def activeCap {d m q J:Nat}{M:AffineVolumeModel d K}{A:V (K:=K) d→Prop}{t:K}(net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(S:V (K:=K) d→Prop)(i:Fin m):Prop:=
 net.level i=0∨∃k,EmptyTest S (net.test i k)
def topEvent {d m q J:Nat}{M:AffineVolumeModel d K}{A:V (K:=K) d→Prop}{t:K}(net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(S:V (K:=K) d→Prop):Prop:=
 ∃i,net.level i=J∧∃k,EmptyTest S (net.test i k)
theorem scale_net_empty_localization (sup:SupExists (K:=K)){d m q J:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)
 (S:V (K:=K) d→Prop)(u:V (K:=K) d)(a:K)(i0:Fin d)
 (hne:∃x,Capped A u a x)(hEmpty:EmptyTest S (Capped A u a)):
 topEvent net S∨∃i,activeCap net S i∧∀x,Capped A u a x→net.D i x:=by
 classical
 let v:=M.vol (Capped A u a)
 by_cases hNorm:u=zeroV
 · have hEq:Capped A u a=A:=by
     obtain ⟨x,hx⟩:=hne
     have hzero:∀y,dot u y=0:=by
       intro y;rw[hNorm];rw[dot_comm];unfold dot zeroV
       have he:(fun i=>y i*(0:K))=(fun _=>0):=by funext i;grind
       rw[he,sum_zero]
     have ha:0≤a:=by have h:=hx.2;rw[hzero] at h;exact h
     funext y;apply propext;constructor
     · exact fun h=>h.1
     · intro hy;refine ⟨hy,?_⟩;rw[hzero];exact ha
   let w:=unitV (K:=K) i0
   have hw:w i0≠0:=by unfold w unitV;rw[if_pos rfl];grind
   obtain ⟨l,h,hL,hH⟩:=cap_cut_extremes M A hAv R hR hBox w
   have hV:scaleHeight t J≤M.vol (Capped A w h):=by rw[hH];grind
   obtain ⟨b,hb,hbV⟩:=cap_resize_down sup M A hAv hA R C hR hC hBox F MF w i0 hw h (scaleHeight t J) (scale_positive t ht J) hV
   obtain ⟨i,hi,k,hK,hD⟩:=net.cover J (by omega) w b (by rw[hbV];have h:=scale_positive t ht J;grind) (by rw[hbV];exact Std.le_refl _)
   left
   refine ⟨i,hi,k,?_⟩
   intro x hx htest
   have hc:=hK x htest
   have hOrig:Capped A u a x:=by rw[hEq];exact hc.1
   exact hEmpty x hx hOrig
 · have hI:∃i:Fin d,u i≠0:=by
     apply Classical.byContradiction
     intro hn
     apply hNorm
     funext i
     by_cases he:u i=0
     · exact he
     · exact False.elim (hn ⟨i,he⟩)
   obtain ⟨j,hj⟩:=hI
   by_cases hV:v≤scaleHeight t J
   · obtain hLow|⟨l,hl,hlJ,hlo,hhi⟩:=scale_class_exists t v ht J hV
     · obtain ⟨b,hb,hbV⟩:=cap_resize_up sup M A hAv hA R C hR hC hBox F MF u j hj a t ht htA hLow
       have hS:scaleHeight t 0=t:=by unfold scaleHeight power;grind
       obtain ⟨i,hi,k,hK,hD⟩:=net.cover 0 (by omega) u b (by rw[hS,hbV];grind) (by rw[hS,hbV];exact Std.le_refl _)
       right
       refine ⟨i,Or.inl hi,?_⟩
       intro x hx
       exact hD x ⟨hx.1,Std.le_trans hx.2 hb⟩
     · obtain ⟨i,hi,k,hK,hD⟩:=net.cover l hlJ u a (by unfold v at hlo;grind) hhi
       right
       refine ⟨i,Or.inr ⟨k,?_⟩,hD⟩
       intro x hx htest
       exact hEmpty x hx (hK x htest)
   · obtain ⟨b,hb,hbV⟩:=cap_resize_down sup M A hAv hA R C hR hC hBox F MF u j hj a (scaleHeight t J) (scale_positive t ht J) (by unfold v at hV;grind)
     obtain ⟨i,hi,k,hK,hD⟩:=net.cover J (by omega) u b (by rw[hbV];have h:=scale_positive t ht J;grind) (by rw[hbV];exact Std.le_refl _)
     left
     refine ⟨i,hi,k,?_⟩
     intro x hx htest
     have hc:=hK x htest
     exact hEmpty x hx ⟨hc.1,Std.le_trans hc.2 hb⟩
end R141ScaleLocalization
#print axioms R141ScaleLocalization.scale_class_exists
#print axioms R141ScaleLocalization.scale_net_empty_localization

namespace R141ScaleLocalization
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141WetUpper R141GreedyCapPacking R141FiniteHullSeparation R141CapCutVolume R141CapSupport R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem hull_inside_convex {d:Nat}(A S:V (K:=K) d→Prop)(hA:Convex A)(hSub:∀x,S x→A x)(x:V (K:=K) d)(hx:Hull S x):A x:=by
 induction hx with
 |base hx=>exact hSub _ hx
 |convex h1 h2 _ _ ih1 ih2=>exact hA _ _ _ h1 h2 ih1 ih2
theorem cap_bound_nonnegative {X:Type}{m:Nat}(D:Fin m→X→Prop)(active:Fin m→Prop)(top:Prop)(x y:X):
 0≤capBound (K:=K) D active top x y:=by
 unfold capBound
 have h1:=ind_pos (K:=K) (fun _:X=>top) y
 have h2:=nonneg_sum (fun i=>indicator (K:=K) (fun p=>active i∧D i x∧D i p) y) (fun i=>ind_pos _ _)
 grind
theorem cap_bound2_nonnegative {X:Type}{m:Nat}(D:Fin m→X→Prop)(active:Fin m→Prop)(top:Prop)(x z y:X):
 0≤capBound2 (K:=K) D active top x z y:=by
 unfold capBound2
 have h1:=ind_pos (K:=K) (fun _:X=>top) y
 have h2:=nonneg_sum (fun i=>indicator (K:=K) (fun p=>active i∧D i x∧D i z∧D i p) y) (fun i=>ind_pos _ _)
 grind
theorem actual_first_cap_localization (sup:SupExists (K:=K)){d m q J n:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (xs:Fin n→V (K:=K) d)(hXs:∀i,A (xs i))(x y:V (K:=K) d)(hx:A x):
 firstGain (TupleSet xs) x y≤capBound net.D (activeCap net (TupleSet xs)) (topEvent net (TupleSet xs)) x y:=by
 by_cases h:firstGain (TupleSet xs) x y=0
 · rw[h];exact cap_bound_nonnegative net.D _ _ x y
 · have hGain:¬Hull (TupleSet xs) y∧Hull (insert (TupleSet xs) x) y:=(first_gain_bounds (TupleSet xs) x y).2.2 h
   have hy:A y:=hull_inside_convex A _ hA (by
     intro p hp
     rcases hp with ⟨i,rfl⟩|rfl
     · exact hXs i
     · exact hx) y hGain.2
   apply first_support_bound (TupleSet xs) x y net.D (activeCap net (TupleSet xs)) (topEvent net (TupleSet xs))
     (fun h=>finite_hull_separator sup xs y h)
   intro f hf hfx
   obtain ⟨u,a,hEq,hEmpty⟩:=separator_to_cap A (TupleSet xs) y f hf
   have hCapY:Capped A u a y:=(hEq y hy).1 hf.2.2
   have hCapX:Capped A u a x:=(hEq x hx).1 hfx
   obtain hT|⟨i,hi,hD⟩:=scale_net_empty_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net (TupleSet xs) u a i0 ⟨y,hCapY⟩ hEmpty
   · exact Or.inl hT
   · exact Or.inr ⟨i,hi,hD x hCapX,hD y hCapY⟩
theorem actual_second_cap_localization (sup:SupExists (K:=K)){d m q J n:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (xs:Fin n→V (K:=K) d)(hXs:∀i,A (xs i))(x z y:V (K:=K) d)(hx:A x)(hz:A z):
 Bound (capBound2 net.D (activeCap net (TupleSet xs)) (topEvent net (TupleSet xs)) x z y) (secondChange (TupleSet xs) x z y):=by
 by_cases h:secondChange (TupleSet xs) x z y=0
 · rw[h]
   have hp:=cap_bound2_nonnegative (K:=K) net.D (activeCap net (TupleSet xs)) (topEvent net (TupleSet xs)) x z y
   unfold Bound;grind
 · have hChange:SecondChange (TupleSet xs) x z y:=(second_change_equiv_nonzero (TupleSet xs) x z y).1 h
   have hy:A y:=hull_inside_convex A _ hA (by
     intro p hp
     rcases hp with (⟨i,rfl⟩|rfl)|rfl
     · exact hXs i
     · exact hx
     · exact hz) y hChange.2.1
   apply second_support_bound (TupleSet xs) x z y net.D (activeCap net (TupleSet xs)) (topEvent net (TupleSet xs))
     (finite_tuple_two_insert_separator sup xs x z y)
   intro f hf hfx hfz
   obtain ⟨u,a,hEq,hEmpty⟩:=separator_to_cap A (TupleSet xs) y f hf
   have hCapY:Capped A u a y:=(hEq y hy).1 hf.2.2
   have hCapX:Capped A u a x:=(hEq x hx).1 hfx
   have hCapZ:Capped A u a z:=(hEq z hz).1 hfz
   obtain hT|⟨i,hi,hD⟩:=scale_net_empty_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net (TupleSet xs) u a i0 ⟨y,hCapY⟩ hEmpty
   · exact Or.inl hT
   · exact Or.inr ⟨i,hi,hD x hCapX,hD z hCapZ,hD y hCapY⟩
end R141ScaleLocalization
#print axioms R141ScaleLocalization.actual_first_cap_localization
#print axioms R141ScaleLocalization.actual_second_cap_localization

namespace R141ScaleLocalization
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141WetUpper R141GreedyCapPacking R141FiniteHullSeparation R141CapCutVolume R141CapSupport R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cap_bound_eq_envelope {X:Type}{m:Nat}(D:Fin m→X→Prop)(active:Fin m→Prop)(top:Prop)(x y:X):
 capBound (K:=K) D active top x y=envelope D (fun i=>active i∧D i x) top y:=by
 unfold capBound envelope
 congr 2
 funext i
 congr 1
 funext p;apply propext;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cap_bound2_eq_envelope {X:Type}{m:Nat}(D:Fin m→X→Prop)(active:Fin m→Prop)(top:Prop)(x z y:X):
 capBound2 (K:=K) D active top x z y=envelope D (fun i=>active i∧D i x∧D i z) top y:=by
 unfold capBound2 envelope
 congr 2
 funext i
 congr 1
 funext p;apply propext;grind

theorem actual_integrated_first_localization (sup:SupExists (K:=K)){d m q J n:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (xs:Fin n→V (K:=K) d)(hXs:∀i,A (xs i))(x:V (K:=K) d)(hx:A x)
 (P:Volume (V (K:=K) d) K)(hD:∀i,P.valid (indicator (net.D i)))
 (hS:P.valid (missed (TupleSet xs)))(hX:P.valid (missed (insert (TupleSet xs) x))):
 let S:=TupleSet xs
 Bound (gated P net.D (fun i=>activeCap net S i∧net.D i x) (topEvent net S))
     (Fvol P S-Fvol P (insert S x)):=by
 let S:=TupleSet xs
 let a:=activeCap net S
 let top:=topEvent net S
 have hg:P.valid (firstGain S x):=domain_sub P.toDomain _ _ hS hX
 have hPoint:∀y,Bound (envelope (K:=K) net.D (fun i=>a i∧net.D i x) top y) (firstGain S x y):=by
   intro y
   have h:=actual_first_cap_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 xs hXs x y hx
   rw[cap_bound_eq_envelope] at h
   have h0:0≤firstGain S x y:=(first_gain_bounds S x y).1
   unfold Bound
   exact ⟨by grind,h⟩
 have h:=signed_envelope_integral P net.D (fun i=>a i∧net.D i x) top hD (firstGain S x) hg hPoint
 have he:P.I (firstGain S x)=Fvol P S-Fvol P (insert S x):=I_sub P _ _ hS hX
 rw[he] at h
 exact h
theorem actual_integrated_second_localization (sup:SupExists (K:=K)){d m q J n:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (xs:Fin n→V (K:=K) d)(hXs:∀i,A (xs i))(x z:V (K:=K) d)(hx:A x)(hz:A z)
 (P:Volume (V (K:=K) d) K)(hD:∀i,P.valid (indicator (net.D i)))
 (hS:P.valid (missed (TupleSet xs)))(hX:P.valid (missed (insert (TupleSet xs) x)))
 (hZ:P.valid (missed (insert (TupleSet xs) z)))(hXZ:P.valid (missed (insert (insert (TupleSet xs) x) z))):
 let S:=TupleSet xs
 Bound (gated P net.D (fun i=>activeCap net S i∧net.D i x∧net.D i z) (topEvent net S))
     (Fvol P (insert (insert S x) z)-Fvol P (insert S x)-Fvol P (insert S z)+Fvol P S):=by
 let S:=TupleSet xs
 let a:=activeCap net S
 let top:=topEvent net S
 have hv1:=domain_sub P.toDomain _ _ hXZ hX
 have hv2:=domain_sub P.toDomain _ _ hv1 hZ
 have hg:P.valid (secondChange S x z):=P.add _ _ hv2 hS
 have hPoint:∀y,Bound (envelope (K:=K) net.D (fun i=>a i∧net.D i x∧net.D i z) top y) (secondChange S x z y):=by
   intro y
   have h:=actual_second_cap_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 xs hXs x z y hx hz
   rwa[cap_bound2_eq_envelope] at h
 have h:=signed_envelope_integral P net.D (fun i=>a i∧net.D i x∧net.D i z) top hD (secondChange S x z) hg hPoint
 have he:P.I (secondChange S x z)=Fvol P (insert (insert S x) z)-Fvol P (insert S x)-Fvol P (insert S z)+Fvol P S:=by
   unfold secondChange Fvol
   rw[P.linear_add _ _ hv2 hS,I_sub P _ _ hv1 hZ,I_sub P _ _ hXZ hX]
 rw[he] at h
 exact h
end R141ScaleLocalization
#print axioms R141ScaleLocalization.actual_integrated_first_localization
#print axioms R141ScaleLocalization.actual_integrated_second_localization

