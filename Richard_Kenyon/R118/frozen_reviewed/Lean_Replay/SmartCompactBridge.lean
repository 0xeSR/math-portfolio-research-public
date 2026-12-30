import SmartJetAssembly
namespace SmartCompactBridge
open Lean.Grind SmartFinsler SmartFinslerCone SmartFinslerJet SmartFinslerGeneral SmartSupConvolution SmartCoercivity SmartSubgradient SmartLiftedTouch SmartJetAssembly
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def Box {n:Nat}(R:K)(v:V (K:=K) n):Prop:=∀i,Bound R (v i)
def Close {n:Nat}(d:K)(v w:V (K:=K) n):Prop:=∀i,Bound d (v i-w i)
def ClosedByApprox {n:Nat}(S:V (K:=K) n→Prop):Prop:=
 ∀v,(∀d,0<d→∃w,S w∧Close d v w)→S v
def headCoords {n:Nat}(w:V (K:=K) (n+1)):V (K:=K) n:=fun i=>w i.castSucc
def flatten {n:Nat}(J:V (K:=K) n→K→K)(w:V (K:=K) (n+1)):K:=J (headCoords w) (w (Fin.last n))
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prefix_snoc {n:Nat}(p:V (K:=K) n)(r:K):headCoords (snoc p r)=p:=by funext i;exact snoc_cast p r i
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem flatten_snoc {n:Nat}(J:V (K:=K) n→K→K)(p:V (K:=K) n)(r:K):flatten J (snoc p r)=J p r:=by unfold flatten;rw[prefix_snoc,snoc_last]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem snoc_sub {n:Nat}(p q:V (K:=K) n)(r s:K):
 sub (snoc p r) (snoc q s)=snoc (sub p q) (r-s):=by
 funext i;unfold sub snoc
 by_cases h:i.val<n
 · rw[dif_pos h,dif_pos h,dif_pos h]
 · rw[dif_neg h,dif_neg h,dif_neg h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_snoc {n:Nat}(p q:V (K:=K) n)(r s:K):
 dot (snoc p r) (snoc q s)=dot p q+r*s:=by
 unfold dot
 change sumV (fun i:Fin n=>snoc p r i.castSucc*snoc q s i.castSucc)+snoc p r (Fin.last n)*snoc q s (Fin.last n)=_
 rw[snoc_last,snoc_last]
 have he:(fun i:Fin n=>snoc p r i.castSucc*snoc q s i.castSucc)=(fun i=>p i*q i):=by
   funext i;rw[snoc_cast,snoc_cast]
 rw[he]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem flatten_convex {n:Nat}(J:V (K:=K) n→K→K)
 (hJ:∀p q r s t,0≤t→t≤1→J (lin t p q) (t*r+(1-t)*s)≤t*J p r+(1-t)*J q s):
 ConvexH (flatten J):=by
 intro a b t h0 h1
 have ha:snoc (headCoords a) (a (Fin.last n))=a:=snoc_reconstruct a
 have hb:snoc (headCoords b) (b (Fin.last n))=b:=snoc_reconstruct b
 rw[←ha,←hb,snoc_lin,flatten_snoc,flatten_snoc,flatten_snoc]
 exact hJ _ _ _ _ t h0 h1
theorem mapped_subgradient {n:Nat}(J:V (K:=K) n→K→K)(p q:V (K:=K) n)(r h:K):
 LiftedSubgrad J p q r h↔Subgrad (flatten J) (snoc p r) (snoc q h):=by
 constructor
 · intro hs z
   have hz:snoc (headCoords z) (z (Fin.last n))=z:=snoc_reconstruct z
   rw[←hz,snoc_sub,dot_snoc,flatten_snoc,flatten_snoc]
   have hh:=hs (headCoords z) (z (Fin.last n));grind
 · intro hs z s
   have hh:=hs (snoc z s)
   rw[snoc_sub,dot_snoc,flatten_snoc,flatten_snoc] at hh
   grind

theorem subgradient_closed {n:Nat}(H:V (K:=K) n→K)(p:V (K:=K) n):
 ClosedByApprox (fun q=>Subgrad H p q):=by
 intro q hClose
 apply subgrad_order_closed H p q
 intro z eps heps
 obtain ⟨M,hM,hB⟩:=finite_coordinate_bound (sub z p)
 let C:K:=(n:K)*M
 have hC:0≤C:=OrderedRing.mul_nonneg (by grind) hM
 have hi:0<(1+C)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 let d:=eps*(1+C)⁻¹
 have hd:0<d:=OrderedRing.mul_pos heps hi
 obtain ⟨q',hq',hnear⟩:=hClose d hd
 have hb:=dot_box_bound (sub q q') (sub z p) d M (by grind) hM (fun i=>hnear i) hB
 have hcan:(1+C)*(1+C)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:(1+C)*d=eps:=by unfold d;grind
 have hCD:=OrderedRing.mul_nonneg hC (show 0≤d by grind)
 have hdot:dot (sub q q') (sub z p)=dot q (sub z p)-dot q' (sub z p):=by
   unfold dot sub
   have hh:(fun i=>(q i-q' i)*(z i-p i))=(fun i=>q i*(z i-p i)+(-1)*(q' i*(z i-p i))):=by funext i;grind
   rw[hh,sum_add,sum_scale];grind
 rw[hdot] at hb
 have hBound:=hb.2
 unfold C at he
 exact ⟨q',hq',by grind⟩

theorem subgradient_globally_bounded {n:Nat}(H:V (K:=K) n→K)(hH:ConvexH H)
 (h0:∀p,0≤H p)(p:V (K:=K) n):∃M,0≤M∧∀q,Subgrad H p q→Box M q:=by
 obtain ⟨R,hR,hB⟩:=finite_coordinate_bound p
 obtain ⟨M,hM⟩:=convex_box_upper_exists H hH (R+1) (by grind)
 have hz:∀i:Fin n,Bound (R+1) ((zeroV:V (K:=K) n) i):=by intro i;unfold zeroV Bound;grind
 have hM0:0≤M:=by have h:=hM zeroV hz;have hz:=h0 zeroV;grind
 exact ⟨M,hM0,fun q hq=>subgradient_box_bound H R M h0 hM p q hB hq⟩

theorem convex_sublevel_closed {n:Nat}(H:V (K:=K) n→K)(hH:ConvexH H)
 (h0:∀p,0≤H p)(k:K):ClosedByApprox (fun p=>H p≤k):=by
 intro p hNear
 by_cases hp:H p≤k
 · exact hp
 · obtain ⟨R,hR,hpR⟩:=finite_coordinate_bound p
   obtain ⟨M,hM,hLip⟩:=convex_local_lipschitz_box H hH h0 (R+1) (by grind)
   let e:=H p-k
   have he:0<e:=by unfold e;grind
   have hInv:0<(2*(M+1))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   let t:=e*(2*(M+1))⁻¹
   have ht:0<t:=OrderedRing.mul_pos he hInv
   obtain ⟨d,hd,hd1,hdt⟩:=positive_small 1 t (by grind) ht
   obtain ⟨q,hq,hnear⟩:=hNear d hd
   have hpR':∀i,Bound (R+1) (p i):=by intro i;have hh:=hpR i;unfold Bound at *;grind
   have hqR':∀i,Bound (R+1) (q i):=by
     intro i;have h:=hpR i;have hn:=hnear i;unfold Bound at *;grind
   have hh:=hLip p q hpR' hqR' d hd hd1 hnear
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hdt hM
   have h2:=OrderedRing.mul_lt_mul_of_pos_left (show M<2*(M+1) by grind) ht
   have hcan:(2*(M+1))*(2*(M+1))⁻¹=1:=Field.mul_inv_cancel (by grind)
   have heq:t*(2*(M+1))=e:=by unfold t;grind
   rw[heq] at h2
   unfold Bound at hh
   unfold e at h2
   grind

def blockMatrix {n:Nat}(A:Fin n→Fin n→K)(b:V (K:=K) n)(c:K):Fin (n+1)→Fin (n+1)→K:=
 snoc (fun i=>snoc (A i) (b i)) (snoc b c)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quad_snoc_block {n:Nat}(A:Fin n→Fin n→K)(b q:V (K:=K) n)(c h:K):
 quad (blockMatrix A b c) (snoc q h)=blockQuad A b q c h:=by
 unfold quad blockQuad
 change sumV (fun i:Fin n=>sumV (fun j:Fin (n+1)=>snoc q h i.castSucc*blockMatrix A b c i.castSucc j*snoc q h j))+
   sumV (fun j:Fin (n+1)=>snoc q h (Fin.last n)*blockMatrix A b c (Fin.last n) j*snoc q h j)=_
 have hRow:∀i:Fin n,blockMatrix A b c i.castSucc=snoc (A i) (b i):=by
   intro i;unfold blockMatrix;rw[snoc_cast]
 have hLast:blockMatrix A b c (Fin.last n)=snoc b c:=by unfold blockMatrix;rw[snoc_last]
 have h1:(fun i:Fin n=>sumV (fun j:Fin (n+1)=>snoc q h i.castSucc*blockMatrix A b c i.castSucc j*snoc q h j))=
     (fun i=>sumV (fun j:Fin n=>q i*A i j*q j)+q i*b i*h):=by
   funext i
   rw[snoc_cast,hRow]
   change sumV (fun j:Fin n=>q i*snoc (A i) (b i) j.castSucc*snoc q h j.castSucc)+
      q i*snoc (A i) (b i) (Fin.last n)*snoc q h (Fin.last n)=_
   rw[snoc_last,snoc_last]
   congr 2
   funext j;rw[snoc_cast,snoc_cast]
 have h2:sumV (fun j:Fin (n+1)=>snoc q h (Fin.last n)*blockMatrix A b c (Fin.last n) j*snoc q h j)=
     h*dot b q+c*h*h:=by
   rw[snoc_last,hLast]
   change sumV (fun j:Fin n=>h*snoc b c j.castSucc*snoc q h j.castSucc)+h*snoc b c (Fin.last n)*snoc q h (Fin.last n)=_
   rw[snoc_last,snoc_last]
   have he:(fun j:Fin n=>h*snoc b c j.castSucc*snoc q h j.castSucc)=(fun j=>h*(b j*q j)):=by funext j;rw[snoc_cast,snoc_cast];grind
   rw[he,sum_scale]
   unfold dot;grind
 rw[h1,h2,sum_add]
 have h3:(fun i:Fin n=>q i*b i*h)=(fun i=>h*(b i*q i)):=by funext i;grind
 rw[h3,sum_scale]
 unfold dot quad
 grind

-- General real compact maximum interfaces; unlike the source's specialized
-- lifted hmax these apply to any closed bounded finite-dimensional set and
-- any linear or quadratic polynomial. The actual closedness/boundedness
-- and flattening of the relevant set are proved here.
def CompactQuadraticMax (n:Nat):Prop:=
 ∀(S:V (K:=K) n→Prop)(A:Fin n→Fin n→K),
 (∃p,S p)→(∃M,0≤M∧∀p,S p→Box M p)→ClosedByApprox S→
 ∃u,S u∧∀v,S v→quad A v≤quad A u
def CompactLinearMax (n:Nat):Prop:=
 ∀(S:V (K:=K) n→Prop)(z:V (K:=K) n),
 (∃p,S p)→(∃M,0≤M∧∀p,S p→Box M p)→ClosedByApprox S→
 ∃u,S u∧∀v,S v→dot v z≤dot u z

theorem lifted_subgradient_max_exists {n:Nat}(J:V (K:=K) n→K→K)
 (hJ:∀p q r s t,0≤t→t≤1→J (lin t p q) (t*r+(1-t)*s)≤t*J p r+(1-t)*J q s)
 (hJ0:∀p r,0≤J p r)(p:V (K:=K) n)(r:K)
 (hne:∃q h,LiftedSubgrad J p q r h)(A:Fin n→Fin n→K)(b:V (K:=K) n)(c:K)
 (hCompact:CompactQuadraticMax (K:=K) (n+1)):
 ∃M,(∀q h,LiftedSubgrad J p q r h→blockQuad A b q c h≤M)∧
     ∃q h,LiftedSubgrad J p q r h∧blockQuad A b q c h=M:=by
 let H:=flatten J
 let a:=snoc p r
 let S:V (K:=K) (n+1)→Prop:=fun q=>Subgrad H a q
 obtain ⟨q,h,hq⟩:=hne
 have hneS:∃q,S q:=⟨snoc q h,(mapped_subgradient J p q r h).1 hq⟩
 have hConv:ConvexH H:=flatten_convex J hJ
 have hnonneg:∀q,0≤H q:=fun q=>hJ0 _ _
 have hB:∃M,0≤M∧∀v,S v→Box M v:=subgradient_globally_bounded H hConv hnonneg a
 have hClosed:ClosedByApprox S:=subgradient_closed H a
 obtain ⟨v,hv,hmax⟩:=hCompact S (blockMatrix A b c) hneS hB hClosed
 let q:=headCoords v
 let h:=v (Fin.last n)
 have hv':snoc q h=v:=snoc_reconstruct v
 have hq':LiftedSubgrad J p q r h:=(mapped_subgradient J p q r h).2 (by rw[hv'];exact hv)
 refine ⟨blockQuad A b q c h,?_,⟨q,h,hq',rfl⟩⟩
 intro q' h' hq'
 have hh:=hmax (snoc q' h') ((mapped_subgradient J p q' r h').1 hq')
 rw[←hv',quad_snoc_block,quad_snoc_block] at hh
 exact hh

-- Actual coercive sublevel box bound from the Finsler lower norm bound.
theorem lifted_sublevel_bounded {n:Nat}(J N:V (K:=K) n→K→K)(delta k:K)
 (hd:0<delta)(hk:0≤k)
 (hLower:∀p r,delta*N p r≤J p r)
 (hNb:∀p r,Box (N p r) (snoc p r)):
 ∃M,0≤M∧∀w,flatten J w≤k→Box M w:=by
 let M:=k*delta⁻¹
 have hi:0≤delta⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hM:0≤M:=OrderedRing.mul_nonneg hk hi
 refine ⟨M,hM,?_⟩
 intro w hw
 let p:=headCoords w
 let r:=w (Fin.last n)
 have he:snoc p r=w:=snoc_reconstruct w
 have hw':J p r≤k:=hw
 have hle:delta*N p r≤k:=by have hh:=hLower p r;grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hle hi
 have hcan:delta*delta⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hEq:delta*N p r*delta⁻¹=N p r:=by grind
 rw[hEq] at h1
 have hbound:=hNb p r
 rw[he] at hbound
 intro i
 have hh:=hbound i
 unfold Bound at *
 unfold M
 grind
theorem dual_support_from_compact {n:Nat}(J N:V (K:=K) n→K→K)(delta k:K)
 (hd:0<delta)(hk:0≤k)
 (hJ:∀p q r s t,0≤t→t≤1→J (lin t p q) (t*r+(1-t)*s)≤t*J p r+(1-t)*J q s)
 (hJ0:∀p r,0≤J p r)(hzero:J zeroV 0=0)
 (hLower:∀p r,delta*N p r≤J p r)(hNb:∀p r,Box (N p r) (snoc p r))
 (hCompact:CompactLinearMax (K:=K) (n+1)):
 ∀z s,∃F,ConeSupport (fun p r=>J p r≤k) z s F:=by
 intro z s
 let H:=flatten J
 let S:V (K:=K) (n+1)→Prop:=fun w=>H w≤k
 have hne:∃w,S w:=⟨snoc zeroV 0,by unfold S H;rw[flatten_snoc,hzero];exact hk⟩
 have hB:∃M,0≤M∧∀w,S w→Box M w:=lifted_sublevel_bounded J N delta k hd hk hLower hNb
 have hclosed:ClosedByApprox S:=convex_sublevel_closed H (flatten_convex J hJ) (fun w=>hJ0 _ _) k
 obtain ⟨w,hw,hmax⟩:=hCompact S (snoc z s) hne hB hclosed
 let p:=headCoords w
 let r:=w (Fin.last n)
 have hRec:snoc p r=w:=snoc_reconstruct w
 have hp:J p r≤k:=hw
 refine ⟨dot p z+r*s,?_,⟨p,r,hp,rfl⟩⟩
 intro q t hq
 have hh:=hmax (snoc q t) (by unfold S H;rw[flatten_snoc];exact hq)
 rw[←hRec,dot_snoc,dot_snoc] at hh
 exact hh
end SmartCompactBridge
#print axioms SmartCompactBridge.prefix_snoc
#print axioms SmartCompactBridge.flatten_snoc
#print axioms SmartCompactBridge.snoc_sub
#print axioms SmartCompactBridge.dot_snoc
#print axioms SmartCompactBridge.flatten_convex
#print axioms SmartCompactBridge.mapped_subgradient
#print axioms SmartCompactBridge.subgradient_closed
#print axioms SmartCompactBridge.subgradient_globally_bounded
#print axioms SmartCompactBridge.convex_sublevel_closed

#print axioms SmartCompactBridge.quad_snoc_block
#print axioms SmartCompactBridge.lifted_subgradient_max_exists
#print axioms SmartCompactBridge.lifted_sublevel_bounded
#print axioms SmartCompactBridge.dual_support_from_compact
