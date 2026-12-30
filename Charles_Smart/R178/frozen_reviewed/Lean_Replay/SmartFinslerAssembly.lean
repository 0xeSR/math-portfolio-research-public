import SmartFinslerProjection
namespace SmartFinslerAssembly
open Lean.Grind SmartFinsler SmartFinslerCone SmartFinslerJet SmartFinslerProjection
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_exists {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)
 (hbounded:∀p r,∃j,Upper H ball norm δ p r j)
 (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m):
 ∃J,FinslerLift H ball norm δ J:=by
 classical
 have h:∀p r,∃m,Upper H ball norm δ p r m∧∀j,Upper H ball norm δ p r j→m≤j:=by
   intro p r
   let S:K→Prop:=fun x=>x=δ*norm p r∨∃a q,ball a∧Subgrad H a q∧x=support H a q p r
   have hne:∃x,S x:=⟨_,Or.inl rfl⟩
   obtain ⟨j,hj⟩:=hbounded p r
   have hb:∀x,S x→x≤j:=by
     intro x hx
     rcases hx with he|⟨a,q,ha,hq,he⟩
     · rw[he];exact hj.1
     · rw[he];exact hj.2 a q ha hq
   obtain ⟨m,hm⟩:=hcomplete S hne ⟨j,hb⟩
   refine ⟨m,⟨hm.1 _ (Or.inl rfl),?_⟩,?_⟩
   · intro a q ha hq;exact hm.1 _ (Or.inr ⟨a,q,ha,hq,rfl⟩)
   · intro k hk
     apply hm.2
     intro x hx
     rcases hx with he|⟨a,q,ha,hq,he⟩
     · rw[he];exact hk.1
     · rw[he];exact hk.2 a q ha hq
 exact ⟨fun p r=>Classical.choose (h p r),fun p r=>Classical.choose_spec (h p r)⟩
theorem sublevel_convex {n:Nat}(J:V (K:=K) n→K→K)(k:K)
 (hJ:∀p q r s θ,0≤θ→θ≤1→J (lin θ p q) (θ*r+(1-θ)*s)≤θ*J p r+(1-θ)*J q s):
 ConvexLiftSet (fun p r=>J p r≤k):=by
 intro p q r s θ hθ hθ' hp hq
 have h1:=hJ p q r s θ hθ hθ'
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hp hθ
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hq (show 0≤1-θ by grind)
 grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cone_slice_of_sublevel {n:Nat}(H:V (K:=K) n→K)(J:V (K:=K) n→K→K)(k:K)
 (hs:∀p,J p 1≤1+k↔H p≤k)(z:V (K:=K) n)(C:K)
 (hC:(∀p,H p≤k→dot p z≤C)∧∃p,H p≤k∧dot p z=C):
 SliceMax (fun p r=>J p r≤1+k) z 1 C:=by
 refine ⟨?_,?_⟩
 · intro p hp;exact hC.1 p ((hs p).1 hp)
 · obtain ⟨p,hp,hv⟩:=hC.2;exact ⟨p,(hs p).2 hp,hv⟩
theorem cone_projection_actual {n:Nat}(H:V (K:=K) n→K)(J:V (K:=K) n→K→K)(k c:K)
 (hJ:∀p q r s θ,0≤θ→θ≤1→J (lin θ p q) (θ*r+(1-θ)*s)≤θ*J p r+(1-θ)*J q s)
 (hs:∀p,J p 1≤1+k↔H p≤k)(hc:0<c)
 (hplus:J zeroV (1+c)≤1+k)(hminus:J zeroV (1-c)≤1+k)
 (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m)
 (z:V (K:=K) n)(C:K)(F:K→K)
 (hC:(∀p,H p≤k→dot p z≤C)∧∃p,H p≤k∧dot p z=C)
 (hF:∀s,ConeSupport (fun p r=>J p r≤1+k) z s (F s)):
 ((∀s,C≤F s-s)∧∃s,F s-s=C)∧∀s,c*s≤F s-s∧-(c*s)≤F s-s:=by
 have hslice:=cone_slice_of_sublevel H J k hs z C hC
 have hconv:=sublevel_convex J (1+k) hJ
 have hu:∃p r,J p r≤1+k∧1<r:=⟨zeroV,1+c,hplus,by grind⟩
 have hl:∃p r,J p r≤1+k∧r<1:=⟨zeroV,1-c,hminus,by grind⟩
 refine ⟨cone_infimum_complete _ z C F hslice hF hconv hu hl hcomplete,?_⟩
 intro s
 exact cone_coercive _ z c hplus hminus s (F s) (hF s)
theorem lift_cylinder_cone_comparison {n:Nat}{X:Type}
 (H:V (K:=K) n→K)(J:V (K:=K) n→K→K)(k c U L:K)
 (hJ:∀p q r s θ,0≤θ→θ≤1→J (lin θ p q) (θ*r+(1-θ)*s)≤θ*J p r+(1-θ)*J q s)
 (hs:∀p,J p 1≤1+k↔H p≤k)(hc:0<c)
 (hplus:J zeroV (1+c)≤1+k)(hminus:J zeroV (1-c)≤1+k)
 (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m)
 (S B:X→Prop)(u C:X→K)(F:X→K→K)(z:X→V (K:=K) n)
 (hC:∀x,S x→(∀p,H p≤k→dot p (z x)≤C x)∧∃p,H p≤k∧dot p (z x)=C x)
 (hF:∀x s,S x→ConeSupport (fun p r=>J p r≤1+k) (z x) s (F x s))
 (hU:∀x,S x→u x≤U)(hL:∀x,S x→L≤u x-C x)
 (hcmp:∀T,0<T→CylinderCompare S B u F T):
 Compare S B u C:=by
 have hproj:=fun x hx=>cone_projection_actual H J k c hJ hs hc hplus hminus hcomplete (z x) (C x) (F x) (hC x hx) (fun s=>hF x s hx)
 exact cylinder_projection_exists S B u C F c U L hc hU hL
   (fun x hx=>(hproj x hx).1) (fun x s hx=>(hproj x hx).2 s) hcmp
theorem positive_vertical_slice {n:Nat}(J:V (K:=K) n→K→K)(k:K)(hk:0<k)
 (h0:J zeroV 1=1)
 (hhom:∀p r θ,0≤θ→J (scale θ p) (θ*r)=θ*J p r):
 ∃c,0<c∧J zeroV (1+c)≤1+k∧J zeroV (1-c)≤1+k:=by
 classical
 let c:K:=if k≤1 then k*(2:K)⁻¹ else (2:K)⁻¹
 have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have he:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hhalf:(2:K)⁻¹≤1:=by grind
 have hpos:0<c:=by unfold c;split <;> grind [OrderedRing.mul_pos hk hi]
 have h1:c≤1:=by
   unfold c
   split
   · rename_i hh
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right hh (show 0≤(2:K)⁻¹ by grind)
     grind
   · exact hhalf
 have h2:c≤k:=by
   unfold c
   split
   · have hh:=OrderedRing.mul_le_mul_of_nonneg_left hhalf (show 0≤k by grind)
     grind
   · grind
 have hz:∀θ:K,scale θ (zeroV:V (K:=K) n)=zeroV:=by intro θ;funext i;unfold scale zeroV;grind
 have hJp:=hhom zeroV 1 (1+c) (by grind)
 have hJm:=hhom zeroV 1 (1-c) (by grind)
 rw[hz,h0] at hJp hJm
 have he1:(1+c)*(1:K)=1+c:=by grind
 have he2:(1-c)*(1:K)=1-c:=by grind
 rw[he1] at hJp
 rw[he2] at hJm
 exact ⟨c,hpos,by grind,by grind⟩
end SmartFinslerAssembly
#print axioms SmartFinslerAssembly.lift_exists
#print axioms SmartFinslerAssembly.sublevel_convex
#print axioms SmartFinslerAssembly.cone_slice_of_sublevel
#print axioms SmartFinslerAssembly.cone_projection_actual
#print axioms SmartFinslerAssembly.lift_cylinder_cone_comparison
#print axioms SmartFinslerAssembly.positive_vertical_slice
