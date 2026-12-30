import R141GreedyCapNet
namespace R141GreedyCapPacking
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem shape_valid {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(g:V (K:=K) d)
 (hBody:M.valid (Body normal off)):M.valid (Shape normal off g):=by
 let T:=TransSet (neg g) (Body normal off)
 have hT:M.valid T:=M.trans_valid _ _ hBody
 have hN:=M.neg_valid T hT
 have hD:=M.diff_valid T (NegSet T) hT hN
 have hV:=M.diff_valid T _ hT hD
 have hTe:∀x,T x↔Body normal off (add g x):=by
   intro x;constructor
   · rintro ⟨y,hy,he⟩
     have hh:add g x=y:=by rw[he];funext i;unfold add neg;grind
     rwa[hh]
   · intro hx
     refine ⟨add g x,hx,?_⟩
     funext i;unfold add neg;grind
 have he:(fun x=>T x∧¬(T x∧¬NegSet T x))=Shape normal off g:=by
   funext x;apply propext
   rw[shape_actual_symmetry]
   have hNeg:NegSet T x↔Body normal off (sub g x):=by
     unfold NegSet
     rw[hTe]
     have h:add g (neg x)=sub g x:=by funext i;unfold add neg sub;grind
     rw[h]
   rw[hNeg,hTe]
   grind
 rwa[he] at hV
theorem shape_symmetric {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g:V (K:=K) d):
 Symmetric (Shape normal off g):=by
 intro x hx a
 rw[dot_neg]
 have h:=hx a
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dilate_symmetric {d:Nat}(A:V (K:=K) d→Prop)(a:K)(hA:Symmetric A):Symmetric (DilSet a A):=by
 intro x hx
 obtain ⟨y,hy,rfl⟩:=hx
 refine ⟨neg y,hA y hy,?_⟩
 funext i;unfold neg scale;grind
theorem outlined_in_dilate {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g y:V (K:=K) d)(r:K)(hr:0<r)
 (hY:Outlined normal off g r y):
 TransSet g (DilSet r (Shape normal off g)) y:=by
 let v:=scale r⁻¹ (sub y g)
 have hi:0≤r⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hc:=Field.mul_inv_cancel (show r≠0 by grind)
 have hV:Shape normal off g v:=by
   intro a
   unfold v;rw[dot_scale]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (hY a).1 hi
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hY a).2 hi
   have he1:r⁻¹*(-r*height (normal a) (off a) g)= -height (normal a) (off a) g:=by calc
     _= -(r*r⁻¹)*height (normal a) (off a) g:=by grind
     _=_:=by rw[hc];grind
   have he2:r⁻¹*(r*height (normal a) (off a) g)=height (normal a) (off a) g:=by calc
     _=(r*r⁻¹)*height (normal a) (off a) g:=by grind
     _=_:=by rw[hc];grind
   rw[he1] at h1;rw[he2] at h2
   exact ⟨h1,h2⟩
 refine ⟨scale r v,⟨v,hV,rfl⟩,?_⟩
 funext i;unfold v add scale sub;grind
theorem half_shape_volume_from_cap {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))
 (a:A)(g:V (K:=K) d)(h r s:K)(hr:0<r)(_hs:0<s)
 (hOutline:∀y,CapHeight normal off a h y→Outlined normal off g r y)
 (hCap:s≤M.vol (CapHeight normal off a h)):
 M.valid (HalfShape normal off g)∧
 power (2:K)⁻¹ d*(s/power r d)≤M.vol (HalfShape normal off g):=by
 let S:=Shape normal off g
 have hS:M.valid S:=shape_valid M normal off g hBody
 have hC:CapHeight normal off a h=Capped (Body normal off) (normal a) (h-off a):=by
   funext x;apply propext;unfold CapHeight Capped height;grind
 have hCv:M.valid (CapHeight normal off a h):=by rw[hC];exact M.cap_valid _ hBody _ _
 let E:=TransSet g (DilSet r S)
 have hD:=M.dilate_valid r S (Std.le_of_lt hr) hS
 have hE:M.valid E:=M.trans_valid g _ hD
 have hV:=M.mono (CapHeight normal off a h) E hCv hE (fun y hy=>outlined_in_dilate normal off g y r hr (hOutline y hy))
 unfold E at hV
 rw[M.trans g _ hD,M.dilate r S (Std.le_of_lt hr) hS] at hV
 have hR:0<power r d:=power_positive r hr d
 have hSbound:s/power r d≤M.vol S:=by
   have hRinv:0≤(power r d)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hcap:=Std.le_trans hCap hV
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right hcap hRinv
   have hc:=Field.mul_inv_cancel (show power r d≠0 by grind)
   have he:(power r d*M.vol S)*(power r d)⁻¹=M.vol S:=by calc
     _=(power r d*(power r d)⁻¹)*M.vol S:=by grind
     _=_:=by rw[hc];grind
   rw[he] at hh
   grind
 have hHalf:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hD':M.valid (DilSet (2:K)⁻¹ S):=M.dilate_valid _ _ (Std.le_of_lt hHalf) hS
 refine ⟨M.trans_valid g _ hD',?_⟩
 unfold HalfShape
 change power (2:K)⁻¹ d*(s/power r d)≤M.vol (TransSet g (DilSet (2:K)⁻¹ S))
 rw[M.trans g _ hD',M.dilate _ S (Std.le_of_lt hHalf) hS]
 exact OrderedRing.mul_le_mul_of_nonneg_left hSbound (Std.le_of_lt (power_positive _ hHalf d))
theorem half_shape_cap_part {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))
 (a:A)(g:V (K:=K) d)(h:K)(hG:CapHeight normal off a h g):
 M.valid (fun x=>HalfShape normal off g x∧CapHeight normal off a h x)∧
 M.vol (HalfShape normal off g)≤2*M.vol (fun x=>HalfShape normal off g x∧CapHeight normal off a h x):=by
 let S:=Shape normal off g
 let B:=DilSet (2:K)⁻¹ S
 have hS:M.valid S:=shape_valid M normal off g hBody
 have hHalf:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hB:M.valid B:=M.dilate_valid _ _ hHalf hS
 have hSym:Symmetric B:=dilate_symmetric S _ (shape_symmetric normal off g)
 let T:=HalfShape normal off g
 have hT:M.valid T:=M.trans_valid g _ hB
 let P:=fun x=>T x∧CapHeight normal off a h x
 have hPE:P=Capped T (normal a) (h-off a):=by
   funext x;apply propext
   constructor
   · intro hx
     exact ⟨hx.1,by have hh:=hx.2.2;unfold height at hh;grind⟩
   · intro hx
     exact ⟨hx.1,half_shape_subset normal off g hG.1 x hx.1,by have hh:=hx.2;unfold height;grind⟩
 have hPV:M.valid P:=by rw[hPE];exact M.cap_valid _ hT _ _
 have hBHalf:M.valid (Half B (normal a)):=M.cap_valid B hB _ 0
 have hBV:M.valid (TransSet g (Half B (normal a))):=M.trans_valid _ _ hBHalf
 have hSub:∀x,TransSet g (Half B (normal a)) x→P x:=by
   intro x hx
   obtain ⟨y,hy,rfl⟩:=hx
   have hIn:T (add g y):=⟨y,hy.1,rfl⟩
   refine ⟨hIn,half_shape_subset normal off g hG.1 _ hIn,?_⟩
   unfold height;rw[dot_add]
   have hh:=hy.2
   have hGh:=hG.2
   unfold height at hGh
   grind
 have hV:=M.mono _ P hBV hPV hSub
 rw[M.trans g _ hBHalf] at hV
 have h2:=half_symmetric_volume M B (normal a) hSym hB
 refine ⟨hPV,?_⟩
 change M.vol (TransSet g B)≤2*M.vol P
 rw[M.trans g B hB]
 grind
end R141GreedyCapPacking
#print axioms R141GreedyCapPacking.half_shape_volume_from_cap
#print axioms R141GreedyCapPacking.half_shape_cap_part

