
import R141FiniteHullSeparation
namespace R141CapCutVolume
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141WetUpper R141GreedyCapPacking R141FiniteHullSeparation R141Polar R141Packing SmartRealCompactness SmartSupConvolution SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Slab {d:Nat}(A:V (K:=K) d→Prop)(u:V (K:=K) d)(a b:K)(x:V (K:=K) d):Prop:=A x∧a<dot u x∧dot u x≤b
theorem slab_convex {d:Nat}(A:V (K:=K) d→Prop)(hA:Convex A)(u:V (K:=K) d)(a b:K):Convex (Slab A u a b):=by
 intro x y t ht ht1 hx hy
 refine ⟨hA x y t ht ht1 hx.1 hy.1,?_,?_⟩
 · rw[dot_mix]
   by_cases ht0:0<t
   · have h1:=OrderedRing.mul_lt_mul_of_pos_left hx.2.1 ht0
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hy.2.1) (show 0≤1-t by grind)
     grind
   · have e:t=0:=by grind
     rw[e]
     have h:=hy.2.1
     grind
 · rw[dot_mix]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hx.2.2 ht
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hy.2.2 (show 0≤1-t by grind)
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_dot_difference {d:Nat}(u:V (K:=K) d)(i:Fin d)(base:V (K:=K) d)(x y:K):
 dot u (linePoint i base x)-dot u (linePoint i base y)=u i*(x-y):=by
 rw[←dot_sub]
 have e:sub (linePoint i base x) (linePoint i base y)=scale (x-y) (unitV i):=by
   funext j
   unfold sub scale unitV
   by_cases h:j=i
   · subst j;rw[if_pos rfl,linePoint_at,linePoint_at];grind
   · rw[if_neg h,linePoint_else i j base x h,linePoint_else i j base y h];grind
 rw[e,dot_scale,dot_unit];grind
theorem span_pair_bound (sup:SupExists (K:=K))(S:K→Prop)(R L:K)(hL:0≤L)
 (hBox:∀x,S x→Bound R x)(hPair:∀x y,S x→S y→x-y≤L):
 spanLength S≤L:=by
 classical
 by_cases h:∃x,S x
 · obtain ⟨a,b,hR,hEq⟩:=span_range S (range_exists sup S h R hBox)
   rw[hEq]
   by_cases h:b-a≤L
   · exact h
   · let e:K:=(b-a-L)/3
     have he:0<e:=by unfold e;grind
     obtain ⟨x,hx,hx'⟩:=hR.2.2 e he
     obtain ⟨y,hy,hy'⟩:=hR.2.1 e he
     have hh:=hPair x y hx hy
     unfold e at *;grind
 · rw[span_empty S (fun x hx=>h ⟨x,hx⟩)];exact hL
theorem slab_slice_span (sup:SupExists (K:=K)){d:Nat}(A:V (K:=K) d→Prop)(u:V (K:=K) d)(a b R:K)(hab:a≤b)(hBox:Box R A)
 (i:Fin d)(hi:u i≠0)(base:V (K:=K) d):
 sliceSpan (Slab A u a b) i base≤(b-a)*(mag (u i))⁻¹:=by
 let S:=lineSlice (Slab A u a b) i base
 let c:=mag (u i)
 have hc:0<c:=by unfold c mag;split<;>grind
 have hci:0<c⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hc
 have hL:0≤(b-a)*c⁻¹:=OrderedRing.mul_nonneg (by grind) (by grind)
 apply span_pair_bound sup S R _ hL
 · intro x hx
   have hh:=hBox (linePoint i base x) hx.1 i
   rwa[linePoint_at] at hh
 · intro x y hx hy
   have hx1:=hx.2.1
   have hx2:=hx.2.2
   have hy1:=hy.2.1
   have hy2:=hy.2.2
   have hE:=line_dot_difference u i base x y
   have hP:u i*(x-y)≤b-a:=by grind
   have hN: -(b-a)≤u i*(x-y):=by grind
   by_cases h:0≤u i
   · have hC:c=u i:=by unfold c mag;rw[if_pos h]
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right hP (show 0≤c⁻¹ by grind)
     have hne:c≠0:=by grind
     have he:u i*(x-y)*c⁻¹=x-y:=by rw[←hC];grind
     rwa[he] at hm
   · have hC:c= -u i:=by unfold c mag;rw[if_neg h]
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right hN (show 0≤c⁻¹ by grind)
     have hne:c≠0:=by grind
     have he:u i*(x-y)*c⁻¹= -(x-y):=by
       have e:u i= -c:=by grind
       rw[e];grind
     rw[he] at hm
     grind

structure SliceAgreement {d:Nat}(M:AffineVolumeModel d K)(R C:K)(S:SliceVolumeModel d K R C) where
 equal:∀A,M.valid A→Convex A→Box R A→M.vol A=S.vol A

theorem cap_cut_lipschitz (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)
 (hA:Convex A)(R C:K)(_hR:0≤R)(_hC:0≤C)(hBox:Box R A)(S:SliceVolumeModel d K R C)(MS:SliceAgreement M R C S)
 (u:V (K:=K) d)(i:Fin d)(hi:u i≠0)(a b:K)(hab:a≤b):
 M.vol (Capped A u b)-M.vol (Capped A u a)≤C*(mag (u i))⁻¹*(b-a):=by
 let E:=Capped A u b
 let D:=Capped A u a
 let T:=Slab A u a b
 have hEv:M.valid E:=M.cap_valid _ hAv _ _
 have hDv:M.valid D:=M.cap_valid _ hAv _ _
 have hSub:∀x,D x→E x:=by intro x hx;exact ⟨hx.1,Std.le_trans hx.2 hab⟩
 have hEq:(fun x=>E x∧¬D x)=T:=by
   funext x;apply propext;unfold E D T Slab Capped;grind
 have hT:=M.diff_valid E D hEv hDv
 rw[hEq] at hT
 have hV:=M.diff E D hEv hDv hSub
 rw[hEq] at hV
 have hTC:Convex T:=slab_convex A hA u a b
 have hTB:Box R T:=fun x hx=>hBox x hx.1
 have h1:=MS.equal T hT hTC hTB
 rw[S.fubini T hTC hTB i] at h1
 let L:K:=(b-a)*(mag (u i))⁻¹
 have hmag:0<mag (u i):=by unfold mag;split<;>grind
 have hL:0≤L:=OrderedRing.mul_nonneg (by grind) (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
 have hSpan:=S.valid T hTC hTB i
 have hh:∀base,sliceSpan T i base≤L:=fun base=>slab_slice_span sup A u a b R hab hBox i hi base
 let P:=S.slice i
 have hI:=P.monotone _ (fun _=>L) hSpan (P.const L) hh
 have hConst:(fun _:V (K:=K) d=>L)=(fun _=>L*1):=by funext x;grind
 rw[hConst,P.linear_scale _ _ (P.const 1)] at hI
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (S.mass i) hL
 rw[hV] at h1
 change M.vol E-M.vol D≤C*(mag (u i))⁻¹*(b-a)
 unfold L at *
 grind
end R141CapCutVolume
#print axioms R141CapCutVolume.slab_slice_span
#print axioms R141CapCutVolume.cap_cut_lipschitz

namespace R141CapCutVolume
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141AffineFrame R141WeightedDyadic R141HullContinuity R141HullLocalization R141WetUpper R141GreedyCapPacking R141FiniteHullSeparation R141Polar R141Packing SmartRealCompactness SmartSupConvolution SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LT K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cap_volume_mono {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hA:M.valid A)(u:V (K:=K) d)(a b:K)(hab:a≤b):
 M.vol (Capped A u a)≤M.vol (Capped A u b):=
 M.mono _ _ (M.cap_valid _ hA _ _) (M.cap_valid _ hA _ _) (fun _x hx=>⟨hx.1,Std.le_trans hx.2 hab⟩)
theorem cap_cut_bound (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)
 (hA:Convex A)(R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(S:SliceVolumeModel d K R C)(MS:SliceAgreement M R C S)
 (u:V (K:=K) d)(i:Fin d)(hi:u i≠0)(a b:K):
 Bound (C*(mag (u i))⁻¹*mag (b-a)) (M.vol (Capped A u b)-M.vol (Capped A u a)):=by
 have hmag:0<mag (u i):=by unfold mag;split<;>grind
 have hC0:0≤C*(mag (u i))⁻¹:=OrderedRing.mul_nonneg hC (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
 by_cases hab:a≤b
 · have h:=cap_cut_lipschitz sup M A hAv hA R C hR hC hBox S MS u i hi a b hab
   have h2:=cap_volume_mono M A hAv u a b hab
   have e:mag (b-a)=b-a:=by unfold mag;rw[if_pos (by grind)]
   rw[e]
   have h3:=OrderedRing.mul_nonneg hC0 (show 0≤b-a by grind)
   unfold Bound;grind
 · have h:=cap_cut_lipschitz sup M A hAv hA R C hR hC hBox S MS u i hi b a (by grind)
   have h2:=cap_volume_mono M A hAv u b a (by grind)
   have e:mag (b-a)=a-b:=by unfold mag;rw[if_neg (by grind)];grind
   rw[e]
   have h3:=OrderedRing.mul_nonneg hC0 (show 0≤a-b by grind)
   unfold Bound;grind
theorem cap_cut_continuous (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)
 (hA:Convex A)(R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(S:SliceVolumeModel d K R C)(MS:SliceAgreement M R C S)
 (u:V (K:=K) d)(i:Fin d)(hi:u i≠0):
 ScalarCont (fun t=>M.vol (Capped A u t)):=by
 intro xs x hx eps he
 let B:=C*(mag (u i))⁻¹+1
 have hmag:0<mag (u i):=by unfold mag;split<;>grind
 have hC0:0≤C*(mag (u i))⁻¹:=OrderedRing.mul_nonneg hC (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
 have hB:0<B:=by unfold B;grind
 let e:=eps*B⁻¹
 have he0:0<e:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hB)
 have hne:B≠0:=by grind
 obtain ⟨N,hN⟩:=hx e he0
 refine ⟨N,?_⟩
 intro k hk
 have h:=cap_cut_bound sup M A hAv hA R C hR hC hBox S MS u i hi x (xs k)
 have hE:=mag_le _ _ (hN k hk)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hE hC0
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show C*(mag (u i))⁻¹≤B by unfold B;grind) (show 0≤e by grind)
 have hEq:B*e=eps:=by unfold e;grind
 rw[hEq] at h2
 exact bound_relax _ _ _ h (Std.le_trans h1 h2)
theorem cap_cut_extremes {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(R:K)(hR:0≤R)(hBox:Box R A)
 (u:V (K:=K) d):
 ∃l h, M.vol (Capped A u l)=0∧Capped A u h=A:=by
 obtain ⟨U,hU⟩:=dot_bound_box A R hR hBox u
 obtain ⟨N,hN⟩:=dot_bound_box A R hR hBox (neg u)
 let l:= -N-1
 have hL:Capped A u l=(fun _=>False):=by
   funext x;apply propext;constructor
   · intro hx
     have hh:=hN x hx.1
     rw[dot_comm,dot_neg,dot_comm x u] at hh
     have hX:=hx.2
     unfold l at hX
     grind
   · intro h;exact False.elim h
 have hH:Capped A u U=A:=by funext x;apply propext;constructor;exact fun h=>h.1;exact fun h=>⟨h,hU x h⟩
 have hE:=affine_empty_valid M A hAv
 refine ⟨l,U,?_,hH⟩
 rw[hL];exact hE.2
theorem cap_resize_up (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)
 (hA:Convex A)(R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(S:SliceVolumeModel d K R C)(MS:SliceAgreement M R C S)
 (u:V (K:=K) d)(i:Fin d)(hi:u i≠0)(a t:K)(_ht:0<t)(htA:t<M.vol A)
 (hVol:M.vol (Capped A u a)≤t):
 ∃b,a≤b∧M.vol (Capped A u b)=t:=by
 by_cases he:M.vol (Capped A u a)=t
 · exact ⟨a,Std.le_refl _,he⟩
 · obtain ⟨l,h,hL,hH⟩:=cap_cut_extremes M A hAv R hR hBox u
   have hah:a<h:=by
     by_cases h':a<h
     · exact h'
     · have hh:=cap_volume_mono M A hAv u h a (by grind)
       rw[hH] at hh
       grind
   let f:=fun b=>M.vol (Capped A u b)-t
   have hF:ScalarCont f:=fun xs x hc=>conv_sub _ _ _ _ (cap_cut_continuous sup M A hAv hA R C hR hC hBox S MS u i hi xs x hc) (conv_const _)
   have h1:f a<0:=by unfold f;grind
   have h2:0<f h:=by unfold f;rw[hH];grind
   obtain ⟨b,hb1,hb2,hb⟩:=ivt sup f hF a h hah h1 h2
   exact ⟨b,Std.le_of_lt hb1,by unfold f at hb;grind⟩
theorem cap_resize_down (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)
 (hA:Convex A)(R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(S:SliceVolumeModel d K R C)(MS:SliceAgreement M R C S)
 (u:V (K:=K) d)(i:Fin d)(hi:u i≠0)(a t:K)(ht:0<t)
 (hVol:t≤M.vol (Capped A u a)):
 ∃b,b≤a∧M.vol (Capped A u b)=t:=by
 by_cases he:M.vol (Capped A u a)=t
 · exact ⟨a,Std.le_refl _,he⟩
 · obtain ⟨l,h,hL,hH⟩:=cap_cut_extremes M A hAv R hR hBox u
   have hah:l<a:=by
     by_cases h':l<a
     · exact h'
     · have hh:=cap_volume_mono M A hAv u a l (by grind)
       rw[hL] at hh
       grind
   let f:=fun b=>M.vol (Capped A u b)-t
   have hF:ScalarCont f:=fun xs x hc=>conv_sub _ _ _ _ (cap_cut_continuous sup M A hAv hA R C hR hC hBox S MS u i hi xs x hc) (conv_const _)
   have h1:f l<0:=by unfold f;rw[hL];grind
   have h2:0<f a:=by unfold f;grind
   obtain ⟨b,hb1,hb2,hb⟩:=ivt sup f hF l a hah h1 h2
   exact ⟨b,Std.le_of_lt hb2,by unfold f at hb;grind⟩
end R141CapCutVolume
#print axioms R141CapCutVolume.cap_cut_continuous
#print axioms R141CapCutVolume.cap_resize_up
#print axioms R141CapCutVolume.cap_resize_down

