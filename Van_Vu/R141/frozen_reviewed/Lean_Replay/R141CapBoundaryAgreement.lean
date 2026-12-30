import R141ActualWeightedGeometry
namespace R141CapBoundaryAgreement
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure PositiveCubeVolume {d:Nat}(M:AffineVolumeModel d K) where
 valid:∀r,0<r→M.valid (Cube r)
 positive:∀r,0<r→0<M.vol (Cube r)
structure HyperplaneAE {d:Nat}(P:Volume (V (K:=K) d) K) where
 agree:∀m (u:Fin m→V (K:=K) d)(b:Fin m→K)(f g:V (K:=K) d→K),
   (∀i,∃j,u i j≠0)→P.valid f→P.valid g→
   (∀x,(∀i,dot (u i) x≠b i)→f x=g x)→P.I f=P.I g
theorem strict_cap_inner_cube {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)
 (x u:V (K:=K) d)(b:K)(hStrict:dot u x<b)(δ:K)(hδ:0<δ)
 (hBox:ContainsBox δ (SymRegion (Body normal (shiftOffsets normal off x)))):
 ∃r:K,0<r∧∀v,Cube r v→Capped (Body normal off) u b (add x v):=by
 let R:=δ
 obtain ⟨U,hU⟩:=dot_bound_box (Cube R) R (by grind) (fun v h=>h) u
 have h0:Cube R (zeroV:V (K:=K) d):=by intro i;unfold zeroV Bound;grind
 have hUZ:=hU zeroV h0
 have hZero:dot u zeroV=0:=by
   unfold dot zeroV
   have he:(fun i=>u i*0)=(fun _=>0):=by funext i;grind
   rw[he,sum_zero]
 rw[hZero] at hUZ
 let a:=b-dot u x
 have ha:0<a:=by unfold a;grind
 let t:=a*(a+U+1)⁻¹
 have hA:0<a+U+1:=by grind
 have hAi:0<(a+U+1)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hA
 have ht:0<t:=OrderedRing.mul_pos ha hAi
 have ht1:t≤1:=by
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right (show a≤a+U+1 by grind) (show 0≤(a+U+1)⁻¹ by grind)
   unfold t;grind
 have htU:t*U≤a:=by
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right (show U≤a+U+1 by grind) (show 0≤t by grind)
   have he:(a+U+1)*t=a:=by unfold t;grind
   rw[he] at hM
   grind
 let r:=t*R
 have hr:0<r:=OrderedRing.mul_pos ht hδ
 refine ⟨r,hr,?_⟩
 intro v hv
 let z:=scale t⁻¹ v
 have hZ:Cube R z:=by
   intro i
   have h:=hv i
   have hI:0<t⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ht
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 (show 0≤t⁻¹ by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤t⁻¹ by grind)
   unfold z scale Bound
   unfold r at h1 h2
   have hn:t≠0:=by grind
   have hIeq:t⁻¹*t=1:=by grind
   have hE:t⁻¹*(t*R)=R:=by rw[←Semiring.mul_assoc,hIeq,Semiring.one_mul]
   have hEn:t⁻¹* -(t*R)= -R:=by rw[Ring.mul_neg,hE]
   rw[hEn] at h1
   rw[hE] at h2
   exact ⟨h1,h2⟩
 have hV:Cube R v:=by
   intro i
   have h:=hv i
   have hR:=OrderedRing.mul_le_mul_of_nonneg_right ht1 (show 0≤R by grind)
   unfold r at h
   unfold Bound at *
   grind
 have hIn:=hBox v hV
 have hShift:=hIn.1
 rw[shifted_body_eq] at hShift
 obtain ⟨p,hp,he⟩:=hShift
 have hP:p=add x v:=by funext i;have H:=congrArg (fun w:V (K:=K) d=>w i) he;unfold add neg at H;unfold add;grind
 have hZeq:scale t z=v:=by
   funext i
   unfold z scale
   have hn:t≠0:=by grind
   rw[←Semiring.mul_assoc,Field.mul_inv_cancel hn,Semiring.one_mul]
 refine ⟨by rwa[←hP],?_⟩
 rw[dot_add,←hZeq,dot_scale]
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (hU z hZ) (show 0≤t by grind)
 unfold a at htU
 grind
theorem positive_cube_symmetric_slice {A:Type}{d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (C:PositiveCubeVolume M)(x:V (K:=K) (d+1))(r:K)(hr:0<r)
 (hIn:∀v,Cube r v→Body normal off (add x v)):
 0<symmetricVolumeAt M (Section (Body normal off) (x 0)) (tailV x):=by
 let S:=Section (Body normal off) (x 0)
 let y:=tailV x
 let nz:=fun a=>tailV (normal a)
 let bz:=fun a=>off a+(normal a) 0*(x 0)
 have hS:S=Body nz bz:=section_body_eq normal off _
 have hSv:M.valid S:=V0.section_valid _ hAv _
 let B:=SymRegion (TransSet (neg y) S)
 have hBv:M.valid B:=by unfold B;rw[hS,centered_sym_eq_shape];exact shape_valid M _ _ _ (by rwa[←hS])
 have hSub:∀v,Cube r v→B v:=by
   intro v hv
   have hvn:Cube r (neg v):=by intro i;have h:=hv i;unfold neg Bound at *;grind
   have hJoin:∀w:V (K:=K) d,Cube r w→Cube r (joinV 0 w):=by
     intro w hw i
     cases i using Fin.cases with
     |zero=>rw[join_head];unfold Bound;grind
     |succ j=>rw[join_tail];exact hw j
   have hEq:∀w:V (K:=K) d,add x (joinV 0 w)=joinV (x 0) (add y w):=by
     intro w
     apply vec_head_tail_ext
     · unfold add;rw[join_head,join_head];grind
     · funext i;unfold tailV add y;rw[join_tail,join_tail];rfl
   have h1:=hIn (joinV 0 v) (hJoin v hv)
   have h2:=hIn (joinV 0 (neg v)) (hJoin _ hvn)
   rw[hEq] at h1 h2
   refine ⟨⟨add y v,h1,?_⟩,⟨add y (neg v),h2,?_⟩⟩ <;> funext i <;> unfold add neg <;> grind
 have H:=M.mono (Cube r) B (C.valid r hr) hBv hSub
 exact Std.lt_of_lt_of_le (C.positive r hr) H
theorem strict_cap_actual_active {A:Type}{d m:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (C:PositiveCubeVolume M)(u:Fin m→V (K:=K) (d+1))(b:Fin m→K)(low high:Fin m→V (K:=K) (d+1))
 (hLower:∀l x,Capped (Body normal off) (u l) (b l) x→low l 0≤x 0)
 (hUpper:∀l x,Capped (Body normal off) (u l) (b l) x→x 0≤high l 0)
 (x:V (K:=K) (d+1))(l:Fin m)(hA:Body normal off x)(hStrict:dot (u l) x<b l)
 (data:PolarBodyData N normal (shiftOffsets normal off x)):
 actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high x l:=by
 obtain ⟨r,hr,hBox⟩:=strict_cap_inner_cube normal off x (u l) (b l) hStrict data.sym.delta data.sym.delta_pos data.sym.box
 let p:V (K:=K) (d+1):=scale r (unitV 0)
 have hp:Cube r p:=by
   intro i;by_cases hi:i=0
   · subst i;unfold p scale unitV Bound;rw[if_pos rfl];grind
   · unfold p scale unitV Bound;rw[if_neg hi];grind
 have hpn:Cube r (neg p):=by intro i;have h:=hp i;unfold neg Bound at *;grind
 have h1:=hLower l (add x (neg p)) (hBox _ hpn)
 have h2:=hUpper l (add x p) (hBox _ hp)
 have hP:p 0=r:=by unfold p scale unitV;rw[if_pos rfl];grind
 unfold add neg at h1
 unfold add at h2
 rw[hP] at h1 h2
 let B:=Capped (Body normal off) (u l) (b l)
 let S:=Section B (x 0)
 let y:=tailV x
 let T:=TransSet y (Cube r)
 have hT:M.valid T:=M.trans_valid _ _ (C.valid r hr)
 have hSv:M.valid S:=V0.section_valid B (N.cap_valid _ hAv _ _) _
 have hSub:∀v,T v→S v:=by
   intro v hv
   obtain ⟨q,hq,rfl⟩:=hv
   have hJoin:Cube r (joinV 0 q):=by
     intro i
     cases i using Fin.cases with
     |zero=>rw[join_head];unfold Bound;grind
     |succ j=>rw[join_tail];exact hq j
   have hh:=hBox (joinV 0 q) hJoin
   have he:add x (joinV 0 q)=joinV (x 0) (add y q):=by
     apply vec_head_tail_ext
     · unfold add;rw[join_head,join_head];grind
     · funext i;unfold tailV add y;rw[join_tail,join_tail];rfl
   rwa[he] at hh
 have hV:=M.mono T S hT hSv hSub
 unfold T at hV
 rw[M.trans _ _ (C.valid r hr)] at hV
 have hSpos:=Std.lt_of_lt_of_le (C.positive r hr) hV
 have hSy:=positive_cube_symmetric_slice M N V0 normal off hAv C x r hr (fun v hv=>(hBox v hv).1)
 exact ⟨by grind,by grind,hSpos,⟨hA,Std.le_of_lt hStrict⟩,hSy⟩
theorem cap_boundary_energy_agreement (sup:SupExists (K:=K)){A:Type}{d m:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (P:Volume (V (K:=K) (d+1)) K)(AE:HyperplaneAE P)(C:PositiveCubeVolume M)
 (u:Fin m→V (K:=K) (d+1))(b:Fin m→K)(hu:∀i,∃j,u i j≠0)
 (low high:Fin m→V (K:=K) (d+1))
 (hLow:∀l,Capped (Body normal off) (u l) (b l) (low l))(hHigh:∀l,Capped (Body normal off) (u l) (b l) (high l))
 (hLower:∀l x,Capped (Body normal off) (u l) (b l) x→low l 0≤x 0)
 (hUpper:∀l x,Capped (Body normal off) (u l) (b l) x→x 0≤high l 0)
 (hCenter:∀z y,Section (Body normal off) z y→0<symmetricVolumeAt M (Section (Body normal off) z) y→Nonempty (CenteredSectionData M (Section (Body normal off) z) y))
 (hPolar:∀x,Body normal off x→0<symmetricVolumeAt N (Body normal off) x→Nonempty (PolarBodyData N normal (shiftOffsets normal off x)))
 (w:V (K:=K) (d+1)→K)(hw:P.valid w)
 (hF:P.valid (countSet (K:=K) (fun l x=>Capped (Body normal off) (u l) (b l) x∧0<symmetricVolumeAt N (Body normal off) x)))
 (hG:P.valid (tagTotal (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high))):
 energy P w (countSet (K:=K) (fun l x=>Capped (Body normal off) (u l) (b l) x∧0<symmetricVolumeAt N (Body normal off) x))=
 energy P w (tagTotal (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high)):=by
 let F:=countSet (K:=K) (fun l x=>Capped (Body normal off) (u l) (b l) x∧0<symmetricVolumeAt N (Body normal off) x)
 let G:=tagTotal (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high)
 unfold energy
 apply AE.agree m u b _ _ hu (P.mul _ _ hw (P.mul _ _ hF hF)) (P.mul _ _ hw (P.mul _ _ hG hG))
 intro x h
 have he:F x=G x:=by
   unfold F G countSet tagTotal
   congr 1
   funext l
   have hEq:(Capped (Body normal off) (u l) (b l) x∧0<symmetricVolumeAt N (Body normal off) x)=
     actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high x l:=by
     apply propext
     constructor
     · intro hx
       have ht:dot (u l) x<b l:=by have h1:=hx.1.2;have h2:=h l;grind
       exact strict_cap_actual_active M N V0 normal off hAv C u b low high hLower hUpper x l hx.1.1 ht (Classical.choice (hPolar x hx.1.1 hx.2))
     · intro hx
       exact ⟨hx.2.2.2.1,actual_active_ambient_positive sup M N V0 normal off hAv u b low high hLow hHigh hCenter x l hx⟩
   classical
   by_cases hP:Capped (Body normal off) (u l) (b l) x∧0<symmetricVolumeAt N (Body normal off) x
   · have hA:actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high x l:=hEq ▸ hP
     rw[ind_eq_one (fun y=>Capped (Body normal off) (u l) (b l) y∧0<symmetricVolumeAt N (Body normal off) y) x hP,ind_eq_one (fun _:Unit=>actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high x l) () hA]
   · have hA:¬actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high x l:=fun h=>hP (hEq.symm ▸ h)
     rw[ind_eq_zero (fun y=>Capped (Body normal off) (u l) (b l) y∧0<symmetricVolumeAt N (Body normal off) y) x hP,ind_eq_zero (fun _:Unit=>actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high x l) () hA]
 change w x*(F x*F x)=w x*(G x*G x)
 rw[he]
end R141CapBoundaryAgreement
#print axioms R141CapBoundaryAgreement.strict_cap_actual_active
#print axioms R141CapBoundaryAgreement.cap_boundary_energy_agreement

