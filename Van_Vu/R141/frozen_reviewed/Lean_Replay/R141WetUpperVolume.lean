import R141HullVolumeContinuity
import R141PoissonCountMomentsTail
namespace R141WetUpper
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def TransSet {d:Nat}(v:V (K:=K) d)(A:V (K:=K) d→Prop)(x:V (K:=K) d):Prop:=∃y,A y∧x=add v y
def DilSet {d:Nat}(a:K)(A:V (K:=K) d→Prop)(x:V (K:=K) d):Prop:=∃y,A y∧x=scale a y
def NegSet {d:Nat}(A:V (K:=K) d→Prop)(x:V (K:=K) d):Prop:=A (neg x)
def Symmetric {d:Nat}(A:V (K:=K) d→Prop):Prop:=∀x,A x→A (neg x)
structure AffineVolumeModel (d:Nat)(K:Type)[Field K][LE K] where
 valid:(V (K:=K) d→Prop)→Prop
 vol:(V (K:=K) d→Prop)→K
 nonneg:∀A,valid A→0≤vol A
 mono:∀A B,valid A→valid B→(∀x,A x→B x)→vol A≤vol B
 union_valid:∀A B,valid A→valid B→valid (fun x=>A x∨B x)
 subadd:∀A B,valid A→valid B→vol (fun x=>A x∨B x)≤vol A+vol B
 diff_valid:∀A B,valid A→valid B→valid (fun x=>A x∧¬B x)
 diff:∀A B,valid A→valid B→(∀x,B x→A x)→vol (fun x=>A x∧¬B x)=vol A-vol B
 trans_valid:∀v A,valid A→valid (TransSet v A)
 trans:∀v A,valid A→vol (TransSet v A)=vol A
 dilate_valid:∀a A,0≤a→valid A→valid (DilSet a A)
 dilate:∀a A,0≤a→valid A→vol (DilSet a A)=power a d*vol A
 neg_valid:∀A,valid A→valid (NegSet A)
 neg:∀A,valid A→vol (NegSet A)=vol A
 cap_valid:∀A,valid A→∀u a,valid (Capped A u a)
def Half {d:Nat}(A:V (K:=K) d→Prop)(u:V (K:=K) d):V (K:=K) d→Prop:=Capped A u 0
theorem half_symmetric_volume {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(u:V (K:=K) d)(hA:Symmetric A)(hValid:M.valid A):
 M.vol A≤2*M.vol (Half A u):=by
 have hCover:∀x,A x→Half A u x∨NegSet (Half A u) x:=by
   intro x hx
   by_cases h:dot u x≤0
   · exact Or.inl ⟨hx,h⟩
   · apply Or.inr
     unfold NegSet Half Capped
     refine ⟨hA x hx,?_⟩
     rw[dot_neg];grind
 have hV:M.valid (Half A u):=M.cap_valid A hValid u 0
 have hNV:=M.neg_valid _ hV
 have hUV:=M.union_valid _ _ hV hNV
 have h:=M.mono A (fun x=>Half A u x∨NegSet (Half A u) x) hValid hUV hCover
 have h2:=M.subadd (Half A u) (NegSet (Half A u)) hV hNV
 rw[M.neg _ hV] at h2
 grind
def Wet {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(t:K)(x:V (K:=K) d):Prop:=
 ∃u a,Capped A u a x∧M.vol (Capped A u a)≤t
theorem inner_ball_cap {d:Nat}(M:AffineVolumeModel d K)(A B:V (K:=K) d→Prop)(hA:Convex A)(hB:Symmetric B)
 (hBA:∀x,B x→A x)(hAv:M.valid A)(hBv:M.valid B)(u:K)(hu:0≤u)(hu1:u≤1)(y x v:V (K:=K) d)(hy:A y)(hx:x=scale (1-u) y)(a:K)(hCap:Capped A v a x):
 power u d*M.vol B≤2*M.vol (Capped A v a):=by
 let C:=Half B v
 have hHalf:=half_symmetric_volume M B v hB hBv
 have hSub:∀z,TransSet x (DilSet u C) z→Capped A v a z:=by
   intro z hz
   obtain ⟨w,⟨b,hb,hw⟩,hz⟩:=hz
   have hB':B b:=hb.1
   have hbDot:dot v b≤0:=hb.2
   have hMix:add x (scale u b)=mix (1-u) y b:=by
     funext i;rw[hx];unfold add scale mix;grind
   constructor
   · rw[hz,hw,hMix]
     exact hA y b (1-u) (by grind) (by grind) hy (hBA b hB')
   · rw[hz,hw,dot_add,dot_scale]
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left hbDot hu
     have h2:=hCap.2
     grind
 have hCv:M.valid C:=M.cap_valid B hBv v 0
 have hDil:=M.dilate_valid u C hu hCv
 have hTrans:=M.trans_valid x _ hDil
 have hCapv:=M.cap_valid A hAv v a
 have hVol:=M.mono (TransSet x (DilSet u C)) (Capped A v a) hTrans hCapv hSub
 rw[M.trans x _ hDil,M.dilate u C hu hCv] at hVol
 have hUall:∀n,0≤power u n:=by
   intro n;induction n with
   |zero=>unfold power;grind
   |succ n ih=>simp only[power];exact OrderedRing.mul_nonneg hu ih
 have hU:=hUall d
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hHalf hU
 unfold C at hVol
 grind
theorem inner_subset {d:Nat}(A:V (K:=K) d→Prop)(hA:Convex A)(h0:A zeroV)(u:K)(hu:0≤u)(hu1:u≤1):
 ∀x,DilSet (1-u) A x→A x:=by
 intro x hx
 obtain ⟨y,hy,rfl⟩:=hx
 have he:scale (1-u) y=mix (1-u) y zeroV:=by funext i;unfold scale mix zeroV;grind
 rw[he]
 exact hA y zeroV (1-u) (by grind) (by grind) hy h0
theorem bernoulli_loss (u:K)(hu:0≤u)(hu1:u≤1)(d:Nat):1-power (1-u) d≤(d:K)*u:=by
 have hp:∀n,0≤power (1-u) n:=by
   intro n;induction n with
   |zero=>unfold power;grind
   |succ n ih=>simp only[power];exact OrderedRing.mul_nonneg (by grind) ih
 have h1:∀n,power (1-u) n≤1:=by
   intro n;induction n with
   |zero=>exact Std.le_refl _
   |succ n ih=>
     simp only[power]
     have h:=OrderedRing.mul_le_mul_of_nonneg_right (show 1-u≤1 by grind) (hp n)
     grind
 induction d with
 |zero=>unfold power;grind
 |succ d ih=>
   have hMul:=OrderedRing.mul_le_mul_of_nonneg_left (h1 d) hu
   simp only[power]
   grind
theorem wet_upper_parameter {d:Nat}(M:AffineVolumeModel d K)(A B:V (K:=K) d→Prop)(hA:Convex A)(h0:A zeroV)(hB:Symmetric B)
 (hBA:∀x,B x→A x)(hAv:M.valid A)(hBv:M.valid B)(u t:K)(hWetv:M.valid (Wet M A t))(hu:0≤u)(hu1:u≤1)(hSep:2*t<power u d*M.vol B):
 M.vol (Wet M A t)≤(d:K)*u*M.vol A:=by
 have hSub:∀x,Wet M A t x→A x∧¬DilSet (1-u) A x:=by
   intro x hx
   obtain ⟨v,a,hCap,hV⟩:=hx
   refine ⟨hCap.1,?_⟩
   intro h
   obtain ⟨y,hy,hxy⟩:=h
   have hLower:=inner_ball_cap M A B hA hB hBA hAv hBv u hu hu1 y x v hy hxy a hCap
   grind
 have hDil:=M.dilate_valid (1-u) A (by grind) hAv
 have hDiff:=M.diff_valid A _ hAv hDil
 have h:=M.mono (Wet M A t) (fun x=>A x∧¬DilSet (1-u) A x) hWetv hDiff hSub
 rw[M.diff A (DilSet (1-u) A) hAv hDil (inner_subset A hA h0 u hu hu1),M.dilate (1-u) A (by grind) hAv] at h
 have hBern:=bernoulli_loss u hu hu1 d
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hBern (M.nonneg A hAv)
 grind
end R141WetUpper
#print axioms R141WetUpper.half_symmetric_volume
#print axioms R141WetUpper.wet_upper_parameter
namespace R141WetUpper
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem power_seq_cont (f:Nat→K)(a:K)(h:Conv f a)(n:Nat):Conv (fun k=>power (f k) n) (power a n):=by
 induction n with
 |zero=>exact conv_const 1
 |succ n ih=>exact conv_mul _ _ _ _ h ih
theorem unit_positive_root (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(v:K)(hv:0<v)(hv1:v≤1):
 ∃u:K,0<u∧u≤1∧power u d=v:=by
 by_cases he:v=1
 · refine ⟨1,by grind,Std.le_refl _,?_⟩
   rw[he]
   exact power_one d
 let f:=fun u=>power u d-v
 have hF:ScalarCont f:=fun xs x h=>conv_sub _ _ _ _ (power_seq_cont xs x h d) (conv_const v)
 have h0:power (0:K) d=0:=by
   cases d with
   |zero=>omega
   |succ d=>simp only[power];grind
 have hA:f 0<0:=by unfold f;rw[h0];grind
 have hB:0<f 1:=by unfold f;rw[power_one];grind
 obtain ⟨u,hu,hu1,hr⟩:=ivt sup f hF 0 1 (by grind) hA hB
 exact ⟨u,hu,Std.le_of_lt hu1,by unfold f at hr;grind⟩
theorem wet_upper_root {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(M:AffineVolumeModel d K)(A B:V (K:=K) d→Prop)
 (hA:Convex A)(h0:A zeroV)(hB:Symmetric B)(hBA:∀x,B x→A x)
 (hAv:M.valid A)(hBv:M.valid B)(t:K)(ht:0<t)(hSmall:4*t≤M.vol B)(hWetv:M.valid (Wet M A t)):
 ∃u:K,0<u∧u≤1∧power u d*M.vol B=4*t∧M.vol (Wet M A t)≤(d:K)*u*M.vol A:=by
 let v:=4*t/M.vol B
 have hVol:0<M.vol B:=by grind
 have hi:0<(M.vol B)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hVol
 have hc:=Field.mul_inv_cancel (show M.vol B≠0 by grind)
 have hv:0<v:=by
   have h:=OrderedRing.mul_pos (show 0<4*t by grind) hi
   unfold v;grind
 have hv1:v≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hSmall (Std.le_of_lt hi)
   unfold v;grind
 obtain ⟨u,hu,hu1,hP⟩:=unit_positive_root sup d hd v hv hv1
 have hEq:power u d*M.vol B=4*t:=by rw[hP];unfold v;grind
 exact ⟨u,hu,hu1,hEq,wet_upper_parameter M A B hA h0 hB hBA hAv hBv u t hWetv (Std.le_of_lt hu) hu1 (by grind)⟩
theorem cap_enlargement_volume {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hA:Convex A)(hAv:M.valid A)
 (p u:V (K:=K) d)(hp:A p)(a lam:K)(hlam:1≤lam):
 M.vol (Capped A u (dot u p+lam*(a-dot u p)))≤power lam d*M.vol (Capped A u a):=by
 let C:=Capped A u a
 have hv:M.valid C:=M.cap_valid A hAv u a
 let D:=TransSet (neg p) C
 let E:=TransSet p (DilSet lam D)
 have hD:M.valid D:=M.trans_valid (neg p) C hv
 have hL:0≤lam:=by grind
 have hDil:=M.dilate_valid lam D hL hD
 have hE:M.valid E:=M.trans_valid p _ hDil
 have hInv:0<lam⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hc:=Field.mul_inv_cancel (show lam≠0 by grind)
 have hInv1:lam⁻¹≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hlam (Std.le_of_lt hInv)
   grind
 have hSub:∀y,Capped A u (dot u p+lam*(a-dot u p)) y→E y:=by
   intro y hy
   let x:=mix lam⁻¹ y p
   have hx:A x:=hA y p lam⁻¹ (Std.le_of_lt hInv) hInv1 hy.1 hp
   have hxd:dot u x≤a:=by
     have hh:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 (Std.le_of_lt hInv)
     have hEq:lam⁻¹*(dot u p+lam*(a-dot u p))=lam⁻¹*dot u p+(a-dot u p):=by
       calc
         _=lam⁻¹*dot u p+(lam*lam⁻¹)*(a-dot u p):=by grind
         _=_:=by rw[hc];grind
     rw[hEq] at hh
     unfold x;rw[dot_mix];grind
   refine ⟨scale lam (add (neg p) x),⟨add (neg p) x,⟨x,⟨hx,hxd⟩,rfl⟩,rfl⟩,?_⟩
   funext i
   unfold add scale neg x mix
   grind
 have h:=M.mono (Capped A u (dot u p+lam*(a-dot u p))) E (M.cap_valid A hAv _ _) hE hSub
 unfold E D at h
 rw[M.trans p _ hDil,M.dilate lam _ hL hD,M.trans (neg p) C hv] at h
 exact h
end R141WetUpper
#print axioms R141WetUpper.wet_upper_root
#print axioms R141WetUpper.cap_enlargement_volume

