import R141SymmetricSectionLift
import R141UniformWetUpper
namespace R141ActualSectionGeometry
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141SymmetricSection R141SliceMain
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def shiftOffsets {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(x:V (K:=K) d)(i:A):K:=off i+dot (normal i) x
theorem shifted_body_eq {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(x:V (K:=K) d):
 Body normal (shiftOffsets normal off x)=TransSet (neg x) (Body normal off):=by
 funext y;apply propext;constructor
 · intro h
   refine ⟨add x y,?_,?_⟩
   · intro a
     have ha:=h a
     unfold height shiftOffsets at ha
     unfold height
     rw[dot_add]
     grind
   · funext i;unfold add neg;grind
 · intro h
   obtain ⟨z,hz,hEq⟩:=h
   intro a
   have ha:=hz a
   unfold height shiftOffsets
   rw[hEq,dot_add,dot_neg]
   unfold height at ha
   grind
theorem shifted_cap_eq {d:Nat}(A:V (K:=K) d→Prop)(x u:V (K:=K) d)(a:K):
 TransSet (neg x) (Capped A u a)=Capped (TransSet (neg x) A) u (a-dot u x):=by
 funext y;apply propext;constructor
 · intro h
   obtain ⟨z,hz,hEq⟩:=h
   refine ⟨⟨z,hz.1,hEq⟩,?_⟩
   rw[hEq,dot_add,dot_neg]
   have h:=hz.2
   grind
 · intro h
   obtain ⟨z,hz,hEq⟩:=h.1
   refine ⟨z,⟨hz,?_⟩,hEq⟩
   have h:=h.2
   rw[hEq,dot_add,dot_neg] at h
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_head_tail {d:Nat}(f:Fin (d+1)→K):sumV f=f 0+sumV (fun i:Fin d=>f i.succ):=by
 induction d with
 |zero=>change 0+f (Fin.last 0)=f 0+0;have h:Fin.last 0=(0:Fin 1):=rfl;rw[h];grind
 |succ d ih=>
   change sumV (fun i:Fin (d+1)=>f i.castSucc)+f (Fin.last (d+1))=f 0+(sumV (fun i:Fin d=>f i.castSucc.succ)+f (Fin.last d).succ)
   rw[ih (fun i=>f i.castSucc)]
   have he:(fun i:Fin d=>f i.succ.castSucc)=(fun i=>f i.castSucc.succ):=by funext i;congr 1
   rw[he]
   have h0:(0:Fin (d+1)).castSucc=(0:Fin (d+2)):=rfl
   have hL:(Fin.last d).succ=Fin.last (d+1):=rfl
   rw[h0,hL];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_join_head_tail {d:Nat}(u:V (K:=K) (d+1))(z:K)(x:V (K:=K) d):
 dot u (joinV z x)=u 0*z+dot (tailV u) x:=by
 unfold dot
 rw[sum_head_tail,join_head]
 rfl
theorem section_body_eq {A:Type}{d:Nat}(normal:A→V (K:=K) (d+1))(off:A→K)(z:K):
 Section (Body normal off) z=Body (fun a=>tailV (normal a)) (fun a=>off a+(normal a) 0*z):=by
 funext x;apply propext
 unfold Section Body height
 constructor
 · intro h a
   have ha:=h a
   rw[dot_join_head_tail] at ha
   grind
 · intro h a
   have ha:=h a
   rw[dot_join_head_tail]
   grind
theorem section_cap_eq {d:Nat}(A:V (K:=K) (d+1)→Prop)(u:V (K:=K) (d+1))(a z:K):
 Section (Capped A u a) z=Capped (Section A z) (tailV u) (a-u 0*z):=by
 funext x;apply propext
 unfold Section Capped
 rw[dot_join_head_tail]
 grind
theorem centered_section_eq {d:Nat}(A:V (K:=K) (d+1)→Prop)(z:K)(y:V (K:=K) d):
 Section (TransSet (neg (joinV z y)) A) 0=TransSet (neg y) (Section A z):=by
 funext x;apply propext;constructor
 · intro h
   obtain ⟨w,hw,hEq⟩:=h
   have hW:w 0=z:=by
     have hh:=congrArg (fun v:V (K:=K) (d+1)=>v 0) hEq
     unfold add neg at hh
     rw[join_head,join_head] at hh
     grind
   have hJ:w=joinV z (tailV w):=by
     apply vec_head_tail_ext
     · rwa[join_head]
     · funext i;rfl
   refine ⟨tailV w,by unfold Section;rw[←hJ];exact hw,?_⟩
   funext i
   have hh:=congrArg (fun v:V (K:=K) (d+1)=>v i.succ) hEq
   unfold add neg at hh ⊢
   change x i= -(y i)+w i.succ
   exact hh
 · intro h
   obtain ⟨w,hw,hEq⟩:=h
   refine ⟨joinV z w,hw,?_⟩
   apply vec_head_tail_ext
   · unfold add neg;rw[join_head,join_head,join_head];grind
   · funext i;exact congrFun hEq i
theorem point_at_height {d:Nat}(D:V (K:=K) (d+1)→Prop)(hD:Convex D)(l u:V (K:=K) (d+1))(hl:D l)(hu:D u)(z:K)
 (hLU:l 0<u 0)(hL:l 0≤z)(hU:z≤u 0):
 ∃x,D x∧x 0=z:=by
 let θ:K:=(z-l 0)/(u 0-l 0)
 have hDen:0<u 0-l 0:=by grind
 have hI:0<(u 0-l 0)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hDen
 have hθ:0≤θ:=by unfold θ;have h:=OrderedRing.mul_nonneg (show 0≤z-l 0 by grind) (Std.le_of_lt hI);grind
 have hθ1:θ≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (show z-l 0≤u 0-l 0 by grind) (Std.le_of_lt hI)
   unfold θ
   grind
 refine ⟨mix θ u l,hD u l θ hθ hθ1 hu hl,?_⟩
 unfold mix θ
 grind
theorem convex_cap {d:Nat}(A:V (K:=K) d→Prop)(hA:Convex A)(u:V (K:=K) d)(a:K):Convex (Capped A u a):=by
 intro x y r hr hr1 hx hy
 refine ⟨hA x y r hr hr1 hx.1 hy.1,?_⟩
 change dot u (mix r x y)≤a
 rw[dot_mix]
 have hh1:=OrderedRing.mul_le_mul_of_nonneg_left hx.2 hr
 have hh2:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 (show 0≤1-r by grind)
 grind
theorem centered_sym_eq_shape {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(x:V (K:=K) d):
 SymRegion (TransSet (neg x) (Body normal off))=Shape normal off x:=by
 funext y;apply propext
 rw[shape_actual_symmetry]
 unfold SymRegion
 constructor
 · intro h
   obtain ⟨z,hz,hEq⟩:=h.1
   obtain ⟨w,hw,hEq'⟩:=h.2
   have e1:z=add x y:=by funext i;have hh:=congrArg (fun v:V (K:=K) d=>v i) hEq;simp only[add,neg] at hh ⊢;grind
   have e2:w=sub x y:=by funext i;have hh:=congrArg (fun v:V (K:=K) d=>v i) hEq';simp only[add,sub,neg] at hh ⊢;grind
   rw[e1] at hz
   rw[e2] at hw
   exact ⟨hz,hw⟩
 · intro h
   refine ⟨⟨add x y,h.1,?_⟩,⟨sub x y,h.2,?_⟩⟩ <;> funext i <;> simp only[add,sub,neg] <;> grind
noncomputable def symmetricVolumeAt {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(x:V (K:=K) d):K:=
 M.vol (SymRegion (TransSet (neg x) A))
theorem actual_cap_slice_lift (sup:SupExists (K:=K)){A:Type}{d:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (u:V (K:=K) (d+1))(a z:K)(y:V (K:=K) d)(hy:Section (Capped (Body normal off) u a) z y)
 (lo hi:V (K:=K) (d+1))(hlo:Capped (Body normal off) u a lo)(hhi:Capped (Body normal off) u a hi)
 (h:K)(hh:0<h)(hL:lo 0≤z-h)(hU:z+h≤hi 0)
 (hSliceVol:0<M.vol (Section (Capped (Body normal off) u a) z))
 (hLMax:MaxLinear (TransSet (neg y) (Section (Body normal off) z)))
 (hB:M.valid (SymRegion (TransSet (neg y) (Section (Body normal off) z))))
 (hBVol:0<symmetricVolumeAt M (Section (Body normal off) z) y)
 (δ:K)(hδ:0<δ)(hBox:ContainsBox δ (SymRegion (TransSet (neg y) (Section (Body normal off) z))))
 (hMax:MaxLinear (SymRegion (TransSet (neg y) (Section (Body normal off) z)))):
 let b:=symmetricVolumeAt M (Section (Body normal off) z) y
 let k:=power (2:K)⁻¹ d
 let G:=4*coeffBound (K:=K) d*(k⁻¹+1)*k⁻¹
 h*k*b*b≤(1+G)*power (2:K) d*M.vol (Section (Capped (Body normal off) u a) z)*symmetricVolumeAt N (Body normal off) (joinV z y):=by
 dsimp
 let A0:=Body normal off
 let D0:=Capped A0 u a
 let x:=joinV z y
 let A':=TransSet (neg x) A0
 let D':=TransSet (neg x) D0
 have hC:Convex A0:=body_convex normal off
 have hD:Convex D0:=convex_cap A0 hC u a
 have hDvalid:N.valid D0:=N.cap_valid _ hAv _ _
 have hAv':N.valid A':=N.trans_valid _ _ hAv
 have hDconv:Convex D':=trans_convex D0 hD _
 have hDsub:∀x,D' x→A' x:=fun x hx=>let ⟨v,hv,he⟩:=hx;⟨v,hv.1,he⟩
 have hW:N.valid (SymRegion A'):=by
   unfold A'
   rw[centered_sym_eq_shape]
   exact shape_valid N normal off x hAv
 obtain ⟨up,hup,hupZ⟩:=point_at_height D0 hD lo hi hlo hhi (z+h) (by grind) (by grind) hU
 obtain ⟨dn,hdn,hdnZ⟩:=point_at_height D0 hD lo hi hlo hhi (z-h) (by grind) hL (by grind)
 let u':=add (neg x) up
 let v':=add (neg x) dn
 have hu':D' u':=⟨up,hup,rfl⟩
 have hv':D' v':=⟨dn,hdn,rfl⟩
 have hu0:u' 0=h:=by unfold u' x add neg;rw[join_head,hupZ];grind
 have hv0:v' 0= -h:=by unfold v' x add neg;rw[join_head,hdnZ];grind
 have hHeight:0≤a-dot u x:=by
   have hx:Capped A0 u a x:=hy
   have h:=hx.2
   grind
 have hCap':D'=Capped A' u (a-dot u x):=shifted_cap_eq A0 x u a
 have hSliceEq:Section D' 0=Capped (Section A' 0) (tailV u) (a-dot u x):=by
   rw[hCap',section_cap_eq]
   have hE:a-dot u x-u 0*0=a-dot u x:=by grind
   rw[hE]
 have hSS:Section A' 0=TransSet (neg y) (Section A0 z):=centered_section_eq A0 z y
 have hSD:Section D' 0=TransSet (neg y) (Section D0 z):=centered_section_eq D0 z y
 have hSDV:M.vol (Section D' 0)=M.vol (Section D0 z):=by rw[hSD,M.trans _ _ (V0.section_valid D0 hDvalid z)]
 have hLMax':MaxLinear (Section A' 0):=by rw[hSS];exact hLMax
 have hB':M.valid (SymRegion (Section A' 0)):=by rw[hSS];exact hB
 have hBVol':0<M.vol (SymRegion (Section A' 0)):=by rw[hSS];exact hBVol
 have hBox':ContainsBox δ (SymRegion (Section A' 0)):=by rw[hSS];exact hBox
 have hMax':MaxLinear (SymRegion (Section A' 0)):=by rw[hSS];exact hMax
 have H:=cap_slice_symmetric_lift sup M N V0 A' D' hAv' (trans_convex A0 hC _) hDconv hDsub hW u' v' hu' hv' h hh hu0 hv0 (tailV u) (a-dot u x) hHeight hSliceEq
    (by rw[hSDV];exact hSliceVol) hLMax' hB' hBVol' δ hδ hBox' hMax'
 dsimp only at H
 rw[hSS,hSDV] at H
 exact H
end R141ActualSectionGeometry
#print axioms R141ActualSectionGeometry.centered_section_eq
#print axioms R141ActualSectionGeometry.point_at_height

#print axioms R141ActualSectionGeometry.actual_cap_slice_lift

