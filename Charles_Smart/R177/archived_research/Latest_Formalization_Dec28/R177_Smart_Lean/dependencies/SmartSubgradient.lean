import SmartCoercivity
namespace SmartSubgradient
open Lean.Grind SmartFinsler SmartFinslerGeneral SmartSupConvolution SmartCoercivity
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

theorem sum_nonnegative {n:Nat}(a:V (K:=K) n)(ha:∀i,0≤a i):0≤sumV a:=by
 have hh:=sum_le (fun _:Fin n=>(0:K)) a ha
 rwa[sum_zero] at hh
theorem sum_ge_each {n:Nat}(a:V (K:=K) n)(ha:∀i,0≤a i)(i:Fin n):a i≤sumV a:=by
 induction n with
 |zero=>exact Fin.elim0 i
 |succ n ih=>
   simp only[sumV]
   have h0:=sum_nonnegative (fun j:Fin n=>a j.castSucc) (fun j=>ha j.castSucc)
   by_cases h:i=Fin.last n
   · subst i;grind
   · have hi:i.val<n:=by
       have hval:=i.isLt
       by_cases hh:i.val<n
       · exact hh
       · have he:i.val=n:=by omega
         exfalso;apply h;apply Fin.ext;exact he
     let j:Fin n:=⟨i.val,hi⟩
     have hj:j.castSucc=i:=by apply Fin.ext;rfl
     have hh:=ih (fun j:Fin n=>a j.castSucc) (fun j=>ha j.castSucc) j
     rw[hj] at hh
     have hl:=ha (Fin.last n)
     grind
theorem dot_self_zero {n:Nat}(p:V (K:=K) n)(h:dot p p≤0):p=zeroV:=by
 funext i
 have hh:=sum_ge_each (fun i=>p i*p i) (fun i=>square_nonnegative _) i
 change p i*p i≤dot p p at hh
 have hs:=square_nonnegative (p i)
 unfold zeroV
 by_cases hp:p i=0
 · exact hp
 · have hf:=Field.mul_inv_cancel hp
   have hzero:p i*p i=0:=by grind
   grind
theorem dot_self_nonneg {n:Nat}(p:V (K:=K) n):0≤dot p p:=by
 unfold dot
 exact sum_nonnegative _ (fun i=>square_nonnegative _)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_scale_left {n:Nat}(p q:V (K:=K) n)(a:K):dot (scale a p) q=a*dot p q:=by
 unfold dot scale
 have h:(fun i=>a*p i*q i)=(fun i=>a*(p i*q i)):=by funext i;grind
 rw[h,sum_scale]

-- The supporting-hyperplane condition on the actual epigraph.
def EpigraphSupport {n:Nat}(H:V (K:=K) n→K)(p q:V (K:=K) n)(r:K):Prop:=
 (q≠zeroV∨r≠0)∧∀z t,H z≤t→0≤dot q (sub z p)+r*(t-H p)

theorem support_vertical_nonnegative {n:Nat}(H:V (K:=K) n→K)(p q:V (K:=K) n)(r:K)
 (hs:EpigraphSupport H p q r):0≤r:=by
 have hh:=hs.2 p (H p+1) (by grind)
 have hz:sub p p=zeroV:=by funext i;unfold sub zeroV;grind
 rw[hz,dot_zero] at hh
 grind

theorem support_vertical_positive {n:Nat}(H:V (K:=K) n→K)(p q:V (K:=K) n)(r:K)
 (hs:EpigraphSupport H p q r):0<r:=by
 have h0:=support_vertical_nonnegative H p q r hs
 by_cases hr:r=0
 · have hh:=hs.2 (sub p q) (H (sub p q)) (by grind)
   have he:sub (sub p q) p=scale (-1) q:=by funext i;unfold sub scale;grind
   rw[he,dot_scale,hr] at hh
   have hself:dot q q≤0:=by grind
   have hq:=dot_self_zero q hself
   rcases hs.1 with hne|hne
   · exact False.elim (hne hq)
   · exact False.elim (hne hr)
 · grind

theorem epigraph_support_subgrad {n:Nat}(H:V (K:=K) n→K)(p q:V (K:=K) n)(r:K)
 (hs:EpigraphSupport H p q r):Subgrad H p (scale (-r⁻¹) q):=by
 have hr:=support_vertical_positive H p q r hs
 intro z
 have h:=hs.2 z (H z) (by grind)
 have hi:0≤r⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left h hi
 have hc:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:r⁻¹*(dot q (sub z p)+r*(H z-H p))=
   r⁻¹*dot q (sub z p)+(H z-H p):=by grind
 rw[he] at h1
 rw[dot_scale_left]
 grind

-- This is exactly the standard supporting-hyperplane existence interface
-- for a finite continuous convex H. The positive vertical normal and
-- actual subgradient extraction are derived rather than assumed.
theorem subgrad_exists_from_epigraph {n:Nat}(H:V (K:=K) n→K)
 (hsep:∀p,∃q r,EpigraphSupport H p q r):
 ∀p,∃q,Subgrad H p q:=by
 intro p
 obtain ⟨q,r,hs⟩:=hsep p
 exact ⟨scale (-r⁻¹) q,epigraph_support_subgrad H p q r hs⟩

-- Actual subgradients form a closed halfspace intersection algebraically:
-- if a candidate q is a pointwise directional-dot limit of subgradients,
-- verified via the order condition below, it remains a subgradient.
theorem subgrad_convex {n:Nat}(H:V (K:=K) n→K)(p a b:V (K:=K) n)(t:K)
 (ha:Subgrad H p a)(hb:Subgrad H p b)(ht:0≤t)(ht1:t≤1):
 Subgrad H p (lin t a b):=by
 intro z
 have hA:=ha z
 have hB:=hb z
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hA ht
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hB (show 0≤1-t by grind)
 have he:dot (lin t a b) (sub z p)=t*dot a (sub z p)+(1-t)*dot b (sub z p):=by
   unfold dot lin
   have he:(fun i=>(t*a i+(1-t)*b i)*sub z p i)=(fun i=>t*(a i*sub z p i)+(1-t)*(b i*sub z p i)):=by funext i;grind
   rw[he,sum_add,sum_scale,sum_scale]
 rw[he]
 grind

theorem subgrad_order_closed {n:Nat}(H:V (K:=K) n→K)(p q:V (K:=K) n)
 (hApprox:∀z e,0<e→∃q',Subgrad H p q'∧dot q (sub z p)≤dot q' (sub z p)+e):
 Subgrad H p q:=by
 intro z
 by_cases h:H p+dot q (sub z p)≤H z
 · exact h
 · let e:K:=(H p+dot q (sub z p)-H z)*(2:K)⁻¹
   have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have he:0<e:=OrderedRing.mul_pos (by grind) hi
   obtain ⟨q',hq',happ⟩:=hApprox z e he
   have hb:=hq' z
   have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h2:2*e=H p+dot q (sub z p)-H z:=by unfold e;grind
   grind

-- Quantitative local Lipschitz bound on actual finite convex H, requiring
-- only convexity and nonnegativity. Extend each q-p ray to the larger box.
theorem convex_local_lipschitz_box {n:Nat}(H:V (K:=K) n→K)(hH:ConvexH H)
 (h0:∀p,0≤H p)(R:K)(hR:0≤R):
 ∃M,0≤M∧∀p q:V (K:=K) n,(∀i,Bound R (p i))→(∀i,Bound R (q i))→
   ∀d:K,0<d→d≤1→(∀i,Bound d (p i-q i))→Bound (M*d) (H p-H q):=by
 obtain ⟨M,hM⟩:=convex_box_upper_exists H hH (R+1) (by grind)
 have hzero:∀i:Fin n,Bound (R+1) ((zeroV:V (K:=K) n) i):=by intro i;unfold Bound zeroV;grind
 have hM0:0≤M:=by have hh:=hM zeroV hzero;have h1:=h0 zeroV;grind
 refine ⟨M,hM0,?_⟩
 intro p q hp hq d hd hd1 hclose
 have oneDir:∀a b:V (K:=K) n,(∀i,Bound R (a i))→(∀i,Bound d (b i-a i))→H b-H a≤M*d:=by
   intro a b ha hc
   let y:V (K:=K) n:=fun i=>a i+d⁻¹*(b i-a i)
   have hi:0≤d⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hcan:d*d⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hy:∀i,Bound (R+1) (y i):=by
     intro i
     have hb:=hc i
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left hb.1 hi
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb.2 hi
     have hA:=ha i
     unfold Bound at hA ⊢
     unfold y
     grind
   have hY:=hM y hy
   have hrep:lin d y a=b:=by
     funext i
     unfold lin y
     grind
   have hcv:=hH y a d (by grind) hd1
   rw[hrep] at hcv
   have hA0:=h0 a
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hY (show 0≤d by grind)
   have h2:=OrderedRing.mul_nonneg hA0 (show 0≤d by grind)
   grind
 have hu:=oneDir q p hq hclose
 have hs:∀i,Bound d (q i-p i):=by intro i;have hh:=hclose i;unfold Bound at *;grind
 have hl:=oneDir p q hp hs
 unfold Bound
 grind

-- Cone support close under nested sublevels once compactness gives
-- uniform proximity of K_k to K_0. This proves actual support estimate.
theorem cone_support_uniform_proximity {n:Nat}(H:V (K:=K) n→K)(k delta M:K)
 (hk:0≤k)(hd:0≤delta)(hM:0≤M)
 (hclose:∀p,H p≤k→∃q,H q≤0∧∀i,Bound delta (p i-q i))
 (z:V (K:=K) n)(hz:∀i,Bound M (z i))(C0 Ck:K)
 (hC0:(∀p,H p≤0→dot p z≤C0)∧∃p,H p≤0∧dot p z=C0)
 (hCk:(∀p,H p≤k→dot p z≤Ck)∧∃p,H p≤k∧dot p z=Ck):
 C0≤Ck∧Ck≤C0+(n:K)*(delta*M):=by
 obtain ⟨p0,hp0,he0⟩:=hC0.2
 obtain ⟨pk,hpk,hek⟩:=hCk.2
 have hlow:=hCk.1 p0 (by grind)
 obtain ⟨q,hq,hqb⟩:=hclose pk hpk
 have hb:=dot_box_bound (sub pk q) z delta M hd hM (fun i=>hqb i) hz
 have he:dot (sub pk q) z=dot pk z-dot q z:=by
   unfold dot sub
   have hh:(fun i=>(pk i-q i)*z i)=(fun i=>pk i*z i+(-1)*(q i*z i)):=by funext i;grind
   rw[hh,sum_add,sum_scale];grind
 rw[he,hek] at hb
 have hu:=hC0.1 q hq
 unfold Bound at hb
 exact ⟨by grind,by grind⟩
end SmartSubgradient
#print axioms SmartSubgradient.sum_nonnegative
#print axioms SmartSubgradient.sum_ge_each
#print axioms SmartSubgradient.dot_self_zero
#print axioms SmartSubgradient.dot_self_nonneg
#print axioms SmartSubgradient.dot_scale_left
#print axioms SmartSubgradient.support_vertical_nonnegative
#print axioms SmartSubgradient.support_vertical_positive
#print axioms SmartSubgradient.epigraph_support_subgrad
#print axioms SmartSubgradient.subgrad_exists_from_epigraph
#print axioms SmartSubgradient.subgrad_convex
#print axioms SmartSubgradient.subgrad_order_closed

#print axioms SmartSubgradient.convex_local_lipschitz_box
#print axioms SmartSubgradient.cone_support_uniform_proximity
