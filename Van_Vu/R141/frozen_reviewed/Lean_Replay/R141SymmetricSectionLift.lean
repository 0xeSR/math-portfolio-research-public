
import R141ConeComparison
namespace R141SymmetricSection
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141CentroidOutline R141AffineFrame R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def Section {d:Nat}(A:V (K:=K) (d+1)→Prop)(t:K)(x:V (K:=K) d):Prop:=A (joinV t x)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem symregion_convex {d:Nat}(A:V (K:=K) d→Prop)(hC:Convex A):Convex (SymRegion A):=by
 intro x y t ht ht1 hx hy
 refine ⟨hC x y t ht ht1 hx.1 hy.1,?_⟩
 have he:neg (mix t x y)=mix t (neg x) (neg y):=by funext i;unfold neg mix;grind
 rw[he]
 exact hC _ _ _ ht ht1 hx.2 hy.2
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem symregion_symmetric {d:Nat}(A:V (K:=K) d→Prop):Symmetric (SymRegion A):=by
 intro x hx
 refine ⟨hx.2,?_⟩
 have e:neg (neg x)=x:=by funext i;unfold neg;grind
 rw[e];exact hx.1
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem section_convex {d:Nat}(A:V (K:=K) (d+1)→Prop)(t:K)(hC:Convex A):Convex (Section A t):=by
 intro x y r hr hr1 hx hy
 have h:=hC (joinV t x) (joinV t y) r hr hr1 hx hy
 have e:mix r (joinV t x) (joinV t y)=joinV t (mix r x y):=by
   apply vec_head_tail_ext
   · unfold mix;rw[join_head,join_head,join_head];grind
   · funext i;unfold tailV mix;rw[join_tail,join_tail,join_tail]
 rwa[e] at h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_section_symmetric {d:Nat}(A:V (K:=K) (d+1)→Prop)(x:V (K:=K) d)
 (hx:SymRegion (Section A 0) x):SymRegion A (joinV 0 x):=by
 refine ⟨hx.1,?_⟩
 have e:neg (joinV 0 x)=joinV 0 (neg x):=by
   apply vec_head_tail_ext
   · unfold neg;rw[join_head,join_head];grind
   · funext i;unfold tailV neg;rw[join_tail,join_tail]
 rw[e];exact hx.2
theorem symmetric_lift_point {d:Nat}(A D:V (K:=K) (d+1)→Prop)(hC:Convex A)(hD:Convex D)(hDA:∀x,D x→A x)
 (u v:V (K:=K) (d+1))(hu:D u)(hv:D v)(h:K)(_hh:0<h)(hu0:u 0=h)(hv0:v 0= -h)
 (L:K)(hL:0<L)(hContain:∀x,Section D 0 x→DilSet L (SymRegion (Section A 0)) x):
 ∃p,SymRegion A p∧p 0=h/(1+L):=by
 let w:=mix (2:K)⁻¹ u v
 have hw:D w:=hD u v _ (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (by grind) hu hv
 have hw0:w 0=0:=by unfold w mix;rw[hu0,hv0];grind
 have he:w=joinV 0 (tailV w):=by
   apply vec_head_tail_ext
   · rw[hw0,join_head]
   · funext i;unfold tailV;rw[join_tail]
 have hwS:Section D 0 (tailV w):=by unfold Section;rw[←he];exact hw
 obtain ⟨b,hb,hwe⟩:=hContain _ hwS
 let z:=joinV 0 (neg b)
 have hbNeg:SymRegion (Section A 0) (neg b):=symregion_symmetric _ b hb
 have hz:SymRegion A z:=lift_section_symmetric A _ hbNeg
 let theta:K:=(1+L)⁻¹
 have hTheta:0<theta:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hTheta1:theta≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤1+L by grind) (show 0≤theta by grind)
   have hne:1+L≠0:=by grind
   have e:(1+L)*theta=1:=by unfold theta;grind
   rw[e] at h;grind
 let p:=mix theta u z
 let q:=mix theta v z
 have hp:A p:=hC u z theta (by grind) hTheta1 (hDA _ hu) hz.1
 have hq:A q:=hC v z theta (by grind) hTheta1 (hDA _ hv) hz.1
 have hEq:neg p=q:=by
   have htne:1+L≠0:=by grind
   have hTh:(1-theta)=theta*L:=by unfold theta;grind
   apply vec_head_tail_ext
   · change -(theta*u 0+(1-theta)*0)=theta*v 0+(1-theta)*0
     rw[hu0,hv0];grind
   · funext i
     have hW:=congrFun hwe i
     change (2:K)⁻¹*u i.succ+(1-(2:K)⁻¹)*v i.succ=L*b i at hW
     have he':u i.succ+v i.succ=2*L*b i:=by grind
     change -(theta*u i.succ+(1-theta)*(-b i))=theta*v i.succ+(1-theta)*(-b i)
     rw[hTh]
     have hS:=congrArg (fun a=>theta*a) he'
     change theta*(u i.succ+v i.succ)=theta*(2*L*b i) at hS
     grind
 have hp0:p 0=h/(1+L):=by unfold p mix z theta;rw[hu0,join_head];grind
 exact ⟨p,⟨hp,by rwa[hEq]⟩,hp0⟩

-- Fubini's elementary section lower estimate; standard volume semantics.
structure HorizontalVolume {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K) where
 section_valid:∀A,N.valid A→∀t,M.valid (Section A t)
 slice_lower:∀A,N.valid A→∀l u c,l≤u→0≤c→
   (∀t,l≤t→t≤u→c≤M.vol (Section A t))→(u-l)*c≤N.vol A

theorem symmetric_prism_lower {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (S:V (K:=K) (d+1)→Prop)(B:V (K:=K) d→Prop)
 (hS:N.valid S)(hB:M.valid B)(hS0:S zeroV)(hSC:Convex S)(hSym:Symmetric S)
 (hSub:∀x,B x→S (joinV 0 x))(p:V (K:=K) (d+1))(hp:S p)(hp0:0<p 0):
 p 0*power (2:K)⁻¹ d*M.vol B≤N.vol S:=by
 let ell:K:=p 0/2
 have hpne:p 0≠0:=by grind
 have hEll:0<ell:=by unfold ell;grind
 let q:K:=(2:K)⁻¹
 have hq:0<q:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hD:=M.dilate_valid q B (by grind) hB
 have hSlice:∀t,-ell≤t→t≤ell→power q d*M.vol B≤M.vol (Section S t):=by
   intro t ht1 ht2
   let a:=t*(p 0)⁻¹
   have hi:0<(p 0)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp0
   have hA:Bound 1 (2*a):=by
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right ht1 (show 0≤(p 0)⁻¹ by grind)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right ht2 (show 0≤(p 0)⁻¹ by grind)
     unfold ell at *
     have hEq:(p 0/2)*(p 0)⁻¹=1/2:=by grind
     rw[hEq] at h2
     have hEq': -(p 0/2)*(p 0)⁻¹= -(1/2):=by grind
     rw[hEq'] at h1
     unfold a Bound;grind
   let T:=TransSet (scale a (tailV p)) (DilSet q B)
   have hT:M.valid T:=M.trans_valid _ _ hD
   have hInside:∀x,T x→Section S t x:=by
     intro x hx
     obtain ⟨v,⟨z,hz,rfl⟩,rfl⟩:=hx
     have h1:=signed_scale_in S hSC hSym hS0 p hp (2*a) hA
     have h2:=hSC _ _ q (by grind) (by unfold q;grind) h1 (hSub z hz)
     have e:mix q (scale (2*a) p) (joinV 0 z)=joinV t (add (scale a (tailV p)) (scale q z)):=by
       apply vec_head_tail_ext
       · unfold mix scale q a;rw[join_head,join_head];grind
       · funext i;unfold tailV mix scale add q;rw[join_tail,join_tail];grind
     rwa[e] at h2
   have hVol:=M.mono T _ hT (V0.section_valid S hS t) hInside
   unfold T at hVol
   rw[M.trans _ _ hD,M.dilate _ _ (by grind) hB] at hVol
   exact hVol
 have hV:0≤power q d*M.vol B:=OrderedRing.mul_nonneg (Std.le_of_lt (power_positive q hq d)) (M.nonneg B hB)
 have hMain:=V0.slice_lower S hS (-ell) ell (power q d*M.vol B) (by grind) hV hSlice
 unfold ell q at hMain
 grind
end R141SymmetricSection
#print axioms R141SymmetricSection.symmetric_lift_point
#print axioms R141SymmetricSection.symmetric_prism_lower

namespace R141SymmetricSection
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141CentroidOutline R141AffineFrame R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem symmetric_section_lift (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (A D:V (K:=K) (d+1)→Prop)(hA:Convex A)(hD:Convex D)(hDA:∀x,D x→A x)
 (hW:N.valid (SymRegion A))
 (u v:V (K:=K) (d+1))(hu:D u)(hv:D v)(h:K)(hh:0<h)(hu0:u 0=h)(hv0:v 0= -h)
 (T:V (K:=K) d→Prop)(hTv:M.valid T)(hTC:Convex T)(hB:M.valid (SymRegion (Section A 0)))
 (hBVol:0<M.vol (SymRegion (Section A 0)))(δ:K)(hδ:0<δ)
 (hBox:ContainsBox δ (SymRegion (Section A 0)))(hMax:MaxLinear (SymRegion (Section A 0)))
 (hBT:∀x,SymRegion (Section A 0) x→T x)(hST:∀x,Section D 0 x→T x)
 (c a:K)(hc:0<c)(ha:0<a)(hVol:M.vol T≤c*a):
 let b:=M.vol (SymRegion (Section A 0))
 let k:=power (2:K)⁻¹ d
 let G:=4*coeffBound (K:=K) d*(k⁻¹+1)*k⁻¹
 h*k*b*b≤(1+G)*c*a*N.vol (SymRegion A):=by
 let B:=SymRegion (Section A 0)
 let b:=M.vol B
 let k:=power (2:K)⁻¹ d
 let G:=4*coeffBound (K:=K) d*(k⁻¹+1)*k⁻¹
 let R:=c*a*b⁻¹
 let L:=G*R
 have hb:0<b:=hBVol
 have hbne:b≠0:=by grind
 have hCA:0<c*a:=OrderedRing.mul_pos hc ha
 have hR:0<R:=OrderedRing.mul_pos hCA (Field.IsOrdered.inv_pos_iff.mpr hb)
 have hk:0<k:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d
 have hG:0<G:=by
   have hi:0<k⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hk
   have hC:=coeff_positive (K:=K) d
   unfold G
   exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hC) (by grind)) hi
 have hL:0<L:=OrderedRing.mul_pos hG hR
 have hVol':M.vol T≤R*M.vol B:=by
   change M.vol T≤c*a*b⁻¹*b
   have e:c*a*b⁻¹*b=c*a:=by grind
   rw[e];exact hVol
 have hLo:=M.mono B T hB hTv hBT
 have hR1:1≤R:=by
   by_cases h:1≤R
   · exact h
   · have hh:=OrderedRing.mul_lt_mul_of_pos_right (show R<1 by grind) hb
     change b≤M.vol T at hLo
     change M.vol T≤R*b at hVol'
     grind
 have hBC:Convex B:=symregion_convex _ (section_convex A 0 hA)
 have hBS:Symmetric B:=symregion_symmetric _
 have hContain:∀x,Section D 0 x→DilSet L B x:=by
   intro x hx
   exact cone_comparison sup M B T hB hTv hb hBC hBS δ hδ hBox hMax hTC hBT x (hST x hx) R hVol'
 obtain ⟨p,hp,hp0⟩:=symmetric_lift_point A D hA hD hDA u v hu hv h hh hu0 hv0 L hL hContain
 have hpP:0<p 0:=by
   rw[hp0]
   have hI:0<(1+L)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hP:=OrderedRing.mul_pos hh hI
   grind
 have h0B:B zeroV:=hBox _ (by intro i;unfold zeroV Bound;grind)
 have h0W:SymRegion A zeroV:=by
   have h:=lift_section_symmetric A zeroV h0B
   have e:joinV (0:K) (zeroV:V (K:=K) d)=zeroV:=by funext i;refine Fin.cases ?_ (fun j=>?_) i<;>rfl
   rwa[e] at h
 have hPr:=symmetric_prism_lower M N V0 (SymRegion A) B hW hB h0W (symregion_convex _ hA) (symregion_symmetric _)
   (fun x hx=>lift_section_symmetric A x hx) p hp hpP
 let W:=N.vol (SymRegion A)
 change p 0*k*b≤W at hPr
 have hW0:0≤W:=N.nonneg _ hW
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hPr (show 0≤1+L by grind)
 rw[hp0] at hm
 have hne:1+L≠0:=by grind
 have hEq:(1+L)*(h/(1+L)*k*b)=h*k*b:=by grind
 rw[hEq] at hm
 have hR2:1+L≤(1+G)*R:=by unfold L;grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hR2 hW0
 have hFin:h*k*b≤(1+G)*R*W:=Std.le_trans hm hM
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hFin (show 0≤b by grind)
 have hEq':((1+G)*R*W)*b=(1+G)*c*a*W:=by unfold R;grind
 rw[hEq'] at hMul
 exact hMul

theorem section_cap_doubled {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)
 (hA:M.valid A)(hAC:Convex A)(u:V (K:=K) d)(a:K)(ha:0≤a)
 (p:V (K:=K) d)(hp:A p)(hMin:∀x,A x→dot u p≤dot u x):
 let S:=Capped A u a
 let T:=Capped A u (dot u p+2*(a-dot u p))
 M.valid T∧Convex T∧(∀x,S x→T x)∧(∀x,SymRegion A x→T x)∧
 M.vol T≤power (2:K) d*M.vol S:=by
 let S:=Capped A u a
 let T:=Capped A u (dot u p+2*(a-dot u p))
 have hTv:M.valid T:=M.cap_valid A hA _ _
 have hTC:Convex T:=by
   intro x y t ht ht1 hx hy
   refine ⟨hAC x y t ht ht1 hx.1 hy.1,?_⟩
   rw[dot_mix]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hx.2 ht
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 (show 0≤1-t by grind)
   grind
 have hST:∀x,S x→T x:=by
   intro x hx
   have h:=hMin x hx.1
   exact ⟨hx.1,by have h':=hx.2;grind⟩
 have hBT:∀x,SymRegion A x→T x:=by
   intro x hx
   have h:=hMin (neg x) hx.2
   rw[dot_neg] at h
   exact ⟨hx.1,by grind⟩
 have hVol:=cap_enlargement_volume M A hAC hA p u hp a 2 (by grind)
 exact ⟨hTv,hTC,hST,hBT,hVol⟩
end R141SymmetricSection
#print axioms R141SymmetricSection.symmetric_section_lift
#print axioms R141SymmetricSection.section_cap_doubled

namespace R141SymmetricSection
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141CentroidOutline R141AffineFrame R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem cap_slice_symmetric_lift (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (A D:V (K:=K) (d+1)→Prop)(hAv:N.valid A)(hA:Convex A)(hD:Convex D)(hDA:∀x,D x→A x)
 (hW:N.valid (SymRegion A))
 (u v:V (K:=K) (d+1))(hu:D u)(hv:D v)(h:K)(hh:0<h)(hu0:u 0=h)(hv0:v 0= -h)
 (normal:V (K:=K) d)(height:K)(hheight:0≤height)
 (hSliceEq:Section D 0=Capped (Section A 0) normal height)
 (hSliceVol:0<M.vol (Section D 0))(hLMax:MaxLinear (Section A 0))
 (hB:M.valid (SymRegion (Section A 0)))(hBVol:0<M.vol (SymRegion (Section A 0)))
 (δ:K)(hδ:0<δ)(hBox:ContainsBox δ (SymRegion (Section A 0)))(hMax:MaxLinear (SymRegion (Section A 0))):
 let a:=M.vol (Section D 0)
 let b:=M.vol (SymRegion (Section A 0))
 let k:=power (2:K)⁻¹ d
 let G:=4*coeffBound (K:=K) d*(k⁻¹+1)*k⁻¹
 h*k*b*b≤(1+G)*power (2:K) d*a*N.vol (SymRegion A):=by
 let C:=Section A 0
 have hCv:M.valid C:=V0.section_valid A hAv 0
 have hCC:Convex C:=section_convex A 0 hA
 have hFun:LinearScalar (fun x=> -dot normal x):=by
   constructor
   · intro x y;change -dot normal (add x y)= -dot normal x+ -dot normal y;rw[dot_add];grind
   · intro a x;change -dot normal (scale a x)=a*(-dot normal x);rw[dot_scale];grind
 obtain ⟨p,hp,hMin⟩:=hLMax _ hFun
 have hMin':∀x,C x→dot normal p≤dot normal x:=by intro x hx;have hh:=hMin x hx;grind
 let T:=Capped C normal (dot normal p+2*(height-dot normal p))
 obtain ⟨hTv,hTC,hST,hBT,hV⟩:=section_cap_doubled M C hCv hCC normal height hheight p hp hMin'
 have hSub:∀x,Section D 0 x→T x:=by intro x hx;rw[hSliceEq] at hx;exact hST x hx
 have hV':M.vol T≤power (2:K) d*M.vol (Section D 0):=by rw[hSliceEq];exact hV
 exact symmetric_section_lift sup M N V0 A D hA hD hDA hW u v hu hv h hh hu0 hv0 T hTv hTC hB hBVol δ hδ hBox hMax hBT hSub
   (power (2:K) d) (M.vol (Section D 0)) (power_positive 2 (by grind) d) hSliceVol hV'
end R141SymmetricSection
#print axioms R141SymmetricSection.cap_slice_symmetric_lift

