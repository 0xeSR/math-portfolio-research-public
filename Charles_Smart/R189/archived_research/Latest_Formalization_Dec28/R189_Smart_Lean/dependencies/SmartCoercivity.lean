import SmartSupConvolution
namespace SmartCoercivity
open Lean.Grind SmartFinsler SmartFinslerGeneral SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

def ConvexH {n:Nat}(H:V (K:=K) n→K):Prop:=
 ∀p q t,0≤t→t≤1→H (lin t p q)≤t*H p+(1-t)*H q
def PosHom {n:Nat}(N:V (K:=K) n→K):Prop:=
 ∀p t,0≤t→N (scale t p)=t*N p
-- Coercivity from strictly positive minimum on a sphere; the latter
-- follows analytically from compactness and bounded zero set.
theorem radial_growth {n:Nat}(H N:V (K:=K) n→K)(hcv:ConvexH H)
 (h0:H zeroV=0)(hhom:PosHom N)(R mu:K)(hR:0<R)(_hmu:0<mu)
 (hsphere:∀p,N p=R→mu≤H p)(p:V (K:=K) n):
 N p≤R∨mu*N p≤R*H p:=by
 by_cases h:N p≤R
 · left;exact h
 · right
   have hN:0<N p:=by grind
   let t:=R*(N p)⁻¹
   have hInv:0<(N p)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hN
   have ht:0<t:=OrderedRing.mul_pos hR hInv
   have hcan:N p*(N p)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hle:t≤1:=by
     unfold t
     have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show R≤N p by grind) (show 0≤(N p)⁻¹ by grind)
     rwa[hcan] at hh
   have hNscale:=hhom p t (by grind)
   have he:t*N p=R:=by unfold t;grind
   rw[he] at hNscale
   have h1:=hsphere (scale t p) hNscale
   have hh:=hcv p zeroV t (by grind) hle
   have hlin:lin t p zeroV=scale t p:=by funext i;unfold lin scale zeroV;grind
   rw[hlin,h0] at hh
   have h2:mu≤t*H p:=by grind
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right h2 (show 0≤N p by grind)
   have heq:t*H p*N p=R*H p:=by grind
   rwa[heq] at hm

theorem sublevel_radius {n:Nat}(H N:V (K:=K) n→K)(hcv:ConvexH H)
 (h0:H zeroV=0)(hhom:PosHom N)(R mu k:K)(hR:0<R)(hmu:0<mu)
 (hk:0≤k)(hsphere:∀p,N p=R→mu≤H p)(p:V (K:=K) n)(hp:H p≤k):
 N p≤R+R*k*mu⁻¹:=by
 have hInv:0≤mu⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hprod:0≤R*k*mu⁻¹:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hk) hInv
 rcases radial_growth H N hcv h0 hhom R mu hR hmu hsphere p with h|h
 · grind
 · have h1:=OrderedRing.mul_le_mul_of_nonneg_left hp (show 0≤R by grind)
   have h2:mu*N p≤R*k:=by grind
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 hInv
   have hcan:mu*mu⁻¹=1:=Field.mul_inv_cancel (by grind)
   have he:mu*N p*mu⁻¹=N p:=by grind
   rw[he] at h3
   grind

theorem radial_boundary {n:Nat}(N:V (K:=K) n→K)(hhom:PosHom N)(R:K)(hR:0<R)
 (p:V (K:=K) n)(hp:R<N p):∃t,0≤t∧t≤1∧N (scale t p)=R:=by
 have hn:0<N p:=by grind
 let t:=R*(N p)⁻¹
 have hi:0<(N p)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hn
 have ht:0<t:=OrderedRing.mul_pos hR hi
 have hcan:=Field.mul_inv_cancel (show N p≠0 by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show R≤N p by grind) (show 0≤(N p)⁻¹ by grind)
 rw[hcan] at h1
 refine ⟨t,by grind,h1,?_⟩
 rw[hhom p t (by grind)]
 unfold t;grind

def basis {n:Nat}(j:Fin n):V (K:=K) n:=fun i=>if i=j then 1 else 0
def addV {n:Nat}(p q:V (K:=K) n):V (K:=K) n:=fun i=>p i+q i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_single {n:Nat}(f:V (K:=K) n)(j:Fin n)(h:∀i,i≠j→f i=0):sumV f=f j:=by
 induction n with
 |zero=>exact Fin.elim0 j
 |succ n ih=>
   change sumV (fun i:Fin n=>f i.castSucc)+f (Fin.last n)=f j
   by_cases hj:j=Fin.last n
   · subst j
     have he:(fun i:Fin n=>f i.castSucc)=fun _=>0:=by
       funext i
       apply h
       intro he
       have hv:=congrArg Fin.val he
       have hi:=i.isLt
       simp at hv
       omega
     rw[he,sum_zero];grind
   · have hjv:j.val<n:=by
       have hi:=j.isLt
       by_cases hh:j.val<n
       · exact hh
       · have he:j.val=n:=by omega
         exfalso;apply hj;apply Fin.ext;exact he
     let k:Fin n:=⟨j.val,hjv⟩
     have hk:k.castSucc=j:=by apply Fin.ext;rfl
     have hS:=ih (fun i:Fin n=>f i.castSucc) k (fun i hi=>h i.castSucc (by
       intro hh
       rw[←hk] at hh
       exact hi (Fin.castSucc_inj.mp hh)))
     have hz:=h (Fin.last n) (fun he=>hj he.symm)
     rw[hS,hk,hz];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_basis {n:Nat}(q:V (K:=K) n)(j:Fin n):dot q (basis j)=q j:=by
 unfold dot
 rw[sum_single _ j (fun i hi=>by unfold basis;rw[if_neg hi];grind)]
 unfold basis
 rw[if_pos rfl];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem plus_basis_displacement {n:Nat}(p:V (K:=K) n)(i:Fin n):sub (addV p (basis i)) p=basis i:=by
 funext j;unfold sub addV;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem minus_basis_displacement {n:Nat}(p:V (K:=K) n)(i:Fin n):sub (sub p (basis i)) p=scale (-1) (basis i):=by
 funext j;unfold sub scale;grind
-- A bounded H on a coordinate box of radius R+1 bounds every subgradient
-- coordinate at a point of radius R, by testing a ± e_i.
theorem basis_step_box {n:Nat}(p:V (K:=K) n)(R:K)(hR:∀j,Bound R (p j))(i:Fin n):
 (∀j,Bound (R+1) (addV p (basis i) j))∧∀j,Bound (R+1) (sub p (basis i) j):=by
 constructor <;> intro j
 · unfold addV basis Bound
   have hh:=hR j;unfold Bound at hh
   by_cases he:j=i
   · rw[if_pos he];grind
   · rw[if_neg he];grind
 · unfold sub basis Bound
   have hh:=hR j;unfold Bound at hh
   by_cases he:j=i
   · rw[if_pos he];grind
   · rw[if_neg he];grind
theorem subgradient_box_bound {n:Nat}(H:V (K:=K) n→K)(R M:K)
 (hNonneg:∀p,0≤H p)
 (hBound:∀p,(∀i,Bound (R+1) (p i))→H p≤M)
 (p q:V (K:=K) n)(hp:∀i,Bound R (p i))(hq:Subgrad H p q):
 ∀i,Bound M (q i):=by
 intro i
 have h:=basis_step_box p R hp i
 have hu:=hBound _ h.1
 have hl:=hBound _ h.2
 have hplus:=hq (addV p (basis i))
 have hminus:=hq (sub p (basis i))
 rw[plus_basis_displacement,dot_basis] at hplus
 rw[minus_basis_displacement,dot_scale,dot_basis] at hminus
 have hp0:=hNonneg p
 unfold Bound
 grind

theorem scalar_bound_exists (x:K):∃B,0≤B∧Bound B x:=by
 by_cases hx:0≤x
 · exact ⟨x,hx,by unfold Bound;grind⟩
 · exact ⟨-x,by grind,by unfold Bound;grind⟩
theorem finite_coordinate_bound {n:Nat}(p:V (K:=K) n):∃B,0≤B∧∀i,Bound B (p i):=by
 induction n with
 |zero=>exact ⟨0,by grind,fun i=>Fin.elim0 i⟩
 |succ n ih=>
   obtain ⟨B,hB,hpre⟩:=ih (fun i:Fin n=>p i.castSucc)
   obtain ⟨C,hC,hLast⟩:=scalar_bound_exists (p (Fin.last n))
   refine ⟨B+C,by grind,?_⟩
   intro i
   by_cases he:i=Fin.last n
   · subst i;unfold Bound at *;grind
   · have hi:i.val<n:=by
       have h1:=i.isLt
       by_cases hh:i.val<n
       · exact hh
       · have hv:i.val=n:=by omega
         exfalso;apply he;apply Fin.ext;exact hv
     let j:Fin n:=⟨i.val,hi⟩
     have hj:j.castSucc=i:=by apply Fin.ext;rfl
     have hp:=hpre j
     rw[hj] at hp
     unfold Bound at *;grind
theorem product_bound (a b x y:K)(ha:0≤a)(hb:0≤b)(hx:Bound a x)(hy:Bound b y):
 Bound (a*b) (x*y):=by
 unfold Bound at *
 by_cases hx0:0≤x <;> by_cases hy0:0≤y
 · have hl:=OrderedRing.mul_nonneg hx0 hy0
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hx.2 hy0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 ha
   have hp:=OrderedRing.mul_nonneg ha hb
   grind
 · have hn:0≤ -y:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hx.2 hn
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show -y≤b by grind) ha
   have h3:=OrderedRing.mul_nonneg hx0 hn
   have hp:=OrderedRing.mul_nonneg ha hb
   grind
 · have hn:0≤ -x:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show -x≤a by grind) hy0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 ha
   have h3:=OrderedRing.mul_nonneg hn hy0
   have hp:=OrderedRing.mul_nonneg ha hb
   grind
 · have hnx:0≤ -x:=by grind
   have hny:0≤ -y:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show -x≤a by grind) hny
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show -y≤b by grind) ha
   have h3:=OrderedRing.mul_nonneg hnx hny
   have hp:=OrderedRing.mul_nonneg ha hb
   grind
theorem dot_box_bound {n:Nat}(p q:V (K:=K) n)(P Q:K)(hP:0≤P)(hQ:0≤Q)
 (hp:∀i,Bound P (p i))(hq:∀i,Bound Q (q i)):
 Bound ((n:K)*(P*Q)) (dot p q):=by
 have hpoint:=fun i=>product_bound P Q (p i) (q i) hP hQ (hp i) (hq i)
 have hu:=sum_le (fun i=>p i*q i) (fun _:Fin n=>P*Q) (fun i=>(hpoint i).2)
 have hl:=sum_le (fun _:Fin n=> -(P*Q)) (fun i=>p i*q i) (fun i=>(hpoint i).1)
 rw[sum_constant] at hu hl
 unfold Bound dot
 exact ⟨by grind,hu⟩
theorem vertical_subgrad_bound {n:Nat}(H:V (K:=K) n→K)
 (R M:K)(hR:0≤R)(hM:0≤M)(h0:∀a,0≤H a)
 (hBound:∀a,(∀i,Bound (R+1) (a i))→H a≤M)
 (a q:V (K:=K) n)(ha:∀i,Bound R (a i))(hq:Subgrad H a q):
 Bound (1+M+(n:K)*(M*R)) (1+H a-dot q a):=by
 have hA:=hBound a (fun i=>by have h:=ha i;unfold Bound at *;grind)
 have hqB:=subgradient_box_bound H R M h0 hBound a q ha hq
 have hdot:=dot_box_bound q a M R hM hR hqB ha
 have hA0:=h0 a
 unfold Bound at *
 grind
theorem vertical_subgrad_square_bound {n:Nat}(H:V (K:=K) n→K)
 (R M:K)(hR:0≤R)(hM:0≤M)(h0:∀a,0≤H a)
 (hBound:∀a,(∀i,Bound (R+1) (a i))→H a≤M)
 (a q:V (K:=K) n)(ha:∀i,Bound R (a i))(hq:Subgrad H a q):
 (1+H a-dot q a)*(1+H a-dot q a)≤
 (1+M+(n:K)*(M*R))*(1+M+(n:K)*(M*R)):=by
 let C:=1+M+(n:K)*(M*R)
 have hC:0≤C:=by
   have h1:=OrderedRing.mul_nonneg hM hR
   have h2:=OrderedRing.mul_nonneg (show 0≤(n:K) by grind) h1
   unfold C;grind
 have hh:Bound C (1+H a-dot q a):=vertical_subgrad_bound H R M hR hM h0 hBound a q ha hq
 exact (product_bound C C _ _ hC hC hh hh).2
-- Discharges the finite-envelope boundedness and subgradient-vertical
-- bound assumptions in the previous Finsler construction from compact
-- coordinate-box bounds on the original Hamiltonian.
theorem support_upper_exists {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(delta R M:K)(hR:0≤R)(hM:0≤M)
 (h0:∀a,0≤H a)(hball:∀a,ball a→∀i,Bound R (a i))
 (hBound:∀a,(∀i,Bound (R+1) (a i))→H a≤M):
 ∀p r,∃j,Upper H ball norm delta p r j:=by
 intro p r
 obtain ⟨P,hP,hp⟩:=finite_coordinate_bound p
 obtain ⟨Q,hQ,hr⟩:=scalar_bound_exists r
 let C:=1+M+(n:K)*(M*R)
 have hC:0≤C:=by
   have h1:=OrderedRing.mul_nonneg hM hR
   have h2:=OrderedRing.mul_nonneg (show 0≤(n:K) by grind) h1
   unfold C;grind
 let B:K:=(n:K)*(M*P)+Q*C
 have hS:∀a q,ball a→Subgrad H a q→support H a q p r≤B:=by
   intro a q ha hq
   have hb:=hball a ha
   have hqb:=subgradient_box_bound H R M h0 hBound a q hb hq
   have hdot:=dot_box_bound q p M P hM hP hqb hp
   have hv:Bound C (1+H a-dot q a):=vertical_subgrad_bound H R M hR hM h0 hBound a q hb hq
   have hmul:=product_bound Q C r _ hQ hC hr hv
   unfold Bound at hdot hmul
   unfold support B
   grind
 by_cases hb:delta*norm p r≤B
 · exact ⟨B,hb,hS⟩
 · exact ⟨delta*norm p r,by grind,fun a q ha hq=>by have hh:=hS a q ha hq;grind⟩

def snoc {n:Nat}(p:V (K:=K) n)(a:K):V (K:=K) (n+1):=fun i=>
 if h:i.val<n then p ⟨i.val,h⟩ else a
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem snoc_cast {n:Nat}(p:V (K:=K) n)(a:K)(i:Fin n):snoc p a i.castSucc=p i:=by
 unfold snoc
 have hi:i.castSucc.val<n:=i.isLt
 rw[dif_pos hi]
 congr 1
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem snoc_last {n:Nat}(p:V (K:=K) n)(a:K):snoc p a (Fin.last n)=a:=by
 unfold snoc
 rw[dif_neg (by simp)]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem snoc_lin {n:Nat}(p q:V (K:=K) n)(a b t:K):
 lin t (snoc p a) (snoc q b)=snoc (lin t p q) (t*a+(1-t)*b):=by
 funext i
 unfold lin snoc
 by_cases hi:i.val<n
 · rw[dif_pos hi,dif_pos hi,dif_pos hi]
 · rw[dif_neg hi,dif_neg hi,dif_neg hi]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lin_same {n:Nat}(p:V (K:=K) n)(t:K):lin t p p=p:=by funext i;unfold lin;grind
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem snoc_reconstruct {n:Nat}(p:V (K:=K) (n+1)):
 snoc (fun i:Fin n=>p i.castSucc) (p (Fin.last n))=p:=by
 funext i
 unfold snoc
 by_cases hi:i.val<n
 · rw[dif_pos hi]
   congr 1
 · rw[dif_neg hi]
   congr 1
   apply Fin.ext
   have hh:=i.isLt
   simp
   omega
theorem face_convex {n:Nat}(H:V (K:=K) (n+1)→K)(hH:ConvexH H)(a:K):
 ConvexH (fun p:V (K:=K) n=>H (snoc p a)):=by
 intro p q t h0 h1
 have hh:=hH (snoc p a) (snoc q a) t h0 h1
 rw[snoc_lin] at hh
 have he:t*a+(1-t)*a=a:=by grind
 rw[he] at hh
 exact hh
-- Boundedness on an actual finite coordinate cube follows solely from convexity
-- and finite Hamiltonian values. No continuity/compactness assumption needed.
theorem convex_box_upper_exists {n:Nat}(H:V (K:=K) n→K)(hH:ConvexH H)(R:K)(hR:0<R):
 ∃M,∀p,(∀i,Bound R (p i))→H p≤M:=by
 classical
 induction n with
 |zero=>
   refine ⟨H zeroV,?_⟩
   intro p _
   have he:p=zeroV:=by funext i;exact Fin.elim0 i
   rw[he]
   grind
 |succ n ih=>
   obtain ⟨Mpos,hpos⟩:=ih (fun p=>H (snoc p R)) (face_convex H hH R)
   obtain ⟨Mneg,hneg⟩:=ih (fun p=>H (snoc p (-R))) (face_convex H hH (-R))
   let M:=if Mpos≤Mneg then Mneg else Mpos
   have hMp:Mpos≤M:=by unfold M;split <;> grind
   have hMn:Mneg≤M:=by unfold M;split <;> grind
   refine ⟨M,?_⟩
   intro p hp
   let q:V (K:=K) n:=fun i=>p i.castSucc
   let a:=p (Fin.last n)
   have ha:Bound R a:=hp _
   have hq:∀i,Bound R (q i):=fun i=>hp i.castSucc
   have hu:=hpos q hq
   have hl:=hneg q hq
   let t:K:=(a+R)*(2*R)⁻¹
   have hi:0≤(2*R)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have ht:0≤t:=by unfold t;exact OrderedRing.mul_nonneg (by unfold Bound at ha;grind) hi
   have hcan:2*R*(2*R)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have ht1:t≤1:=by
     unfold t
     have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show a+R≤2*R by unfold Bound at ha;grind) hi
     rwa[hcan] at hh
   have he:t*R+(1-t)*(-R)=a:=by unfold t;grind
   have hc:=hH (snoc q R) (snoc q (-R)) t ht ht1
   rw[snoc_lin,lin_same,he] at hc
   have hrec:snoc q a=p:=snoc_reconstruct p
   rw[hrec] at hc
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show H (snoc q R)≤M by grind) ht
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show H (snoc q (-R))≤M by grind) (show 0≤1-t by grind)
   grind
theorem convex_support_bounded {n:Nat}(H:V (K:=K) n→K)(hH:ConvexH H)
 (ball:V (K:=K) n→Prop)(norm:V (K:=K) n→K→K)(delta R:K)(hR:0≤R)
 (hzero:∀p,0≤H p)(hball:∀p,ball p→∀i,Bound R (p i)):
 (∀p r,∃j,Upper H ball norm delta p r j) ∧
 (∀p,ball p→∃B,0≤B∧∀q,Subgrad H p q→(1+H p-dot q p)*(1+H p-dot q p)≤B):=by
 obtain ⟨M,hM⟩:=convex_box_upper_exists H hH (R+1) (by grind)
 have hz:∀i:Fin n,Bound (R+1) ((zeroV:V (K:=K) n) i):=by intro i;unfold Bound zeroV;grind
 have hM0:0≤M:=by have h:=hM zeroV hz;have h0:=hzero zeroV;grind
 refine ⟨support_upper_exists H ball norm delta R M hR hM0 hzero hball hM,?_⟩
 intro p hp
 let C:=1+M+(n:K)*(M*R)
 refine ⟨C*C,square_nonnegative C,?_⟩
 intro q hq
 exact vertical_subgrad_square_bound H R M hR hM0 hzero hM p q (hball p hp) hq
end SmartCoercivity
#print axioms SmartCoercivity.radial_growth
#print axioms SmartCoercivity.sublevel_radius
#print axioms SmartCoercivity.radial_boundary
#print axioms SmartCoercivity.sum_single
#print axioms SmartCoercivity.dot_basis
#print axioms SmartCoercivity.plus_basis_displacement
#print axioms SmartCoercivity.minus_basis_displacement
#print axioms SmartCoercivity.basis_step_box
#print axioms SmartCoercivity.subgradient_box_bound

#print axioms SmartCoercivity.scalar_bound_exists
#print axioms SmartCoercivity.finite_coordinate_bound
#print axioms SmartCoercivity.product_bound
#print axioms SmartCoercivity.dot_box_bound
#print axioms SmartCoercivity.vertical_subgrad_bound
#print axioms SmartCoercivity.vertical_subgrad_square_bound
#print axioms SmartCoercivity.support_upper_exists

#print axioms SmartCoercivity.snoc_cast
#print axioms SmartCoercivity.snoc_last
#print axioms SmartCoercivity.snoc_lin
#print axioms SmartCoercivity.lin_same
#print axioms SmartCoercivity.snoc_reconstruct
#print axioms SmartCoercivity.face_convex
#print axioms SmartCoercivity.convex_box_upper_exists
#print axioms SmartCoercivity.convex_support_bounded
