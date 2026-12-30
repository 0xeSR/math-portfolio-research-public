import SmartCompactBridge
namespace SmartAronsson
open Lean.Grind SmartFinsler SmartFinslerCone SmartFinslerJet SmartFinslerProjection SmartFinslerAssembly SmartFinslerMain SmartFinslerGeneral SmartSupConvolution SmartCoercivity SmartSubgradient SmartLiftedTouch SmartJetAssembly SmartCompactBridge
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def OpenBox {n:Nat}(O:V (K:=K) n→Prop):Prop:=
  ∀x,O x→∃r:K,0<r∧∀y,Close r y x→O y
def QuadTouch {n:Nat}(O:V (K:=K) n→Prop)(u:V (K:=K) n→K)(x p:V (K:=K) n)(A:Fin n→Fin n→K):Prop:=
  O x∧∃r:K,0<r∧∀y,Close r y x→O y∧u y≤u x+dot p (sub y x)+(2:K)⁻¹*quad A (sub y x)
def QuadSub {n:Nat}(O:V (K:=K) n→Prop)(H u:V (K:=K) n→K):Prop:=
  ∀x p A,QuadTouch O u x p A→∃q,Subgrad H p q∧0≤quad A q
def LiftQuadTouch {n:Nat}(O:V (K:=K) n→Prop)(u:V (K:=K) n→K)(x p:V (K:=K) n)(A:Fin n→Fin n→K)(b:V (K:=K) n)(r c:K):Prop:=
  O x∧∃rho:K,0<rho∧∀y s,Close rho y x→Bound rho s→
  O y∧u y+s≤u x+dot p (sub y x)+r*s+(2:K)⁻¹*blockQuad A b (sub y x) c s
def LiftQuadSub {n:Nat}(O:V (K:=K) n→Prop)(J:V (K:=K) n→K→K)(u:V (K:=K) n→K):Prop:=
  ∀x p A b r c,LiftQuadTouch O u x p A b r c→∃q h,LiftedSubgrad J p q r h∧0≤blockQuad A b q c h
def LocalSlope {n:Nat}(O:V (K:=K) n→Prop)(N:V (K:=K) n→K)(u:V (K:=K) n→K)(B:K):Prop:=
  0≤B∧∀x,O x→∃rho:K,0<rho∧∀y,Close rho y x→u x-B*N (sub y x)≤u y
structure NormData {n:Nat}(N:V (K:=K) n→K):Prop where
  nn : ∀p,0≤N p
  sq : ∀p,N p*N p=dot p p
  sym : ∀p,N (scale (-1) p)=N p
  hom : PosHom N
  cv : ConvexH N
theorem norm_zero {n:Nat}(N:V (K:=K) n→K)(hN:NormData N):N zeroV=0:=by
  have h:=hN.hom zeroV 0 (by grind)
  have he:scale (0:K) (zeroV:V (K:=K) n)=zeroV:=by funext i;unfold scale zeroV;grind
  rw[he] at h;grind
theorem norm_pos {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p:V (K:=K) n)(hp:p≠zeroV):0<N p:=by
  have h:=hN.nn p
  by_cases he:N p=0
  · have hh:=hN.sq p
    rw[he] at hh
    exact False.elim (hp (dot_self_zero p (by grind)))
  · grind
theorem norm_box {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p:V (K:=K) n):Box (N p) p:=by
  intro i
  have hh:=sum_ge_each (fun j=>p j*p j) (fun j=>square_nonnegative (p j)) i
  have hsq:=hN.sq p
  change p i*p i≤dot p p at hh
  rw[←hsq] at hh
  have hn:=hN.nn p
  constructor
  · by_cases he:-N p≤p i
    · exact he
    · have h1:=OrderedRing.mul_pos (by grind:0< -p i-N p) (by grind:0< -p i+N p)
      grind
  · by_cases he:p i≤N p
    · exact he
    · have h1:=OrderedRing.mul_pos (by grind:0<p i-N p) (by grind:0<p i+N p)
      grind
open Classical in
noncomputable def absK (s:K):K:=if 0≤s then s else -s
theorem abs_bounds (s:K):0≤absK s∧s≤absK s∧-s≤absK s:=by
  unfold absK;split <;> grind
theorem abs_pos (s:K)(hs:s≠0):0<absK s:=by unfold absK;split <;> grind
theorem abs_hom (a s:K)(ha:0≤a):absK (a*s)=a*absK s:=by
  by_cases hz:a=0
  · subst a;unfold absK;split <;> split <;> grind
  · have hp:0<a:=by grind
    unfold absK
    by_cases hs:0≤s
    · have h:=OrderedRing.mul_nonneg ha hs
      rw[if_pos h,if_pos hs]
    · have h:=OrderedRing.mul_lt_mul_of_pos_left (show s<0 by grind) hp
      rw[if_neg (by grind),if_neg hs]
      grind
theorem abs_convex (a b t:K)(ht:0≤t)(ht1:t≤1):
    absK (t*a+(1-t)*b)≤t*absK a+(1-t)*absK b:=by
  have ha:=abs_bounds a
  have hb:=abs_bounds b
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left ha.2.1 ht
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb.2.1 (show 0≤1-t by grind)
  have h3:=OrderedRing.mul_le_mul_of_nonneg_left ha.2.2 ht
  have h4:=OrderedRing.mul_le_mul_of_nonneg_left hb.2.2 (show 0≤1-t by grind)
  by_cases he:0≤t*a+(1-t)*b
  · have hh:absK (t*a+(1-t)*b)=t*a+(1-t)*b:=by unfold absK;rw[if_pos he]
    rw[hh];grind
  · have hh:absK (t*a+(1-t)*b)= -(t*a+(1-t)*b):=by unfold absK;rw[if_neg he]
    rw[hh];grind
noncomputable def liftNorm {n:Nat}(N:V (K:=K) n→K)(p:V (K:=K) n)(r:K):K:=N p+absK r
theorem liftNorm_positive {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p:V (K:=K) n)(r:K)
    (h:p≠zeroV∨r≠0):0<liftNorm N p r:=by
  have ha:=abs_bounds r
  have hn:=hN.nn p
  rcases h with h|h
  · have hp:=norm_pos N hN p h;unfold liftNorm;grind
  · have hp:=abs_pos r h;unfold liftNorm;grind
theorem liftNorm_nonnegative {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p:V (K:=K) n)(r:K):
    0≤liftNorm N p r:=by
  have ha:=abs_bounds r
  have hn:=hN.nn p
  unfold liftNorm;grind
theorem liftNorm_hom {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p:V (K:=K) n)(r t:K)(ht:0≤t):
    liftNorm N (scale t p) (t*r)=t*liftNorm N p r:=by
  unfold liftNorm;rw[hN.hom _ _ ht,abs_hom _ _ ht];grind
theorem liftNorm_cv {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p q:V (K:=K) n)(r s t:K)(ht:0≤t)(ht1:t≤1):
    liftNorm N (lin t p q) (t*r+(1-t)*s)≤t*liftNorm N p r+(1-t)*liftNorm N q s:=by
  have h1:=hN.cv p q t ht ht1
  have h2:=abs_convex r s t ht ht1
  unfold liftNorm;grind
theorem liftNorm_box {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p:V (K:=K) n)(r:K):
    Box (liftNorm N p r) (snoc p r):=by
  have hp:=norm_box N hN p
  have hnn:=hN.nn p
  have ha:=abs_bounds r
  intro i
  by_cases hi:i.val<n
  · have he:snoc p r i=p ⟨i.val,hi⟩:=by unfold snoc;rw[dif_pos hi]
    rw[he]
    have h:=hp ⟨i.val,hi⟩
    unfold Bound liftNorm at *
    grind
  · unfold snoc;rw[dif_neg hi]
    unfold Bound liftNorm
    grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sub_self {n:Nat}(x:V (K:=K) n):sub x x=zeroV:=by funext i;unfold sub zeroV;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sub_add_scale {n:Nat}(x v:V (K:=K) n)(s:K):sub (addV x (scale s v)) x=scale s v:=by
  funext i;unfold sub addV scale;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quad_scale_exact {n:Nat}(A:Fin n→Fin n→K)(v:V (K:=K) n)(s:K):
    quad A (scale s v)=s*s*quad A v:=by
  unfold quad
  have he:(fun i:Fin n=>sumV (fun j:Fin n=>scale s v i*A i j*scale s v j))=
    (fun i=>s*s*sumV (fun j:Fin n=>v i*A i j*v j)):=by
      funext i
      have h:(fun j:Fin n=>scale s v i*A i j*scale s v j)=(fun j=>s*s*(v i*A i j*v j)):=by
        funext j;unfold scale;grind
      rw[h,sum_scale]
  rw[he,sum_scale]
theorem lifted_quad_contact {n:Nat}(O:V (K:=K) n→Prop)(H u:V (K:=K) n→K)
    (N:V (K:=K) n→K)(hN:NormData N)(B:K)(hLip:LocalSlope O N u B)(hSub:QuadSub O H u)
    (x p:V (K:=K) n)(A:Fin n→Fin n→K)(b:V (K:=K) n)(r c:K)
    (ht:LiftQuadTouch O u x p A b r c):
    r=1∧0≤c∧N p≤B∧∀eps,0<eps→∃q,Subgrad H p q∧0≤quad (schur A b c eps) q:=by
  obtain ⟨hx,rho,hR,hTouch⟩:=ht
  have hvertical:∀s,Bound rho s→s≤r*s+(2:K)⁻¹*c*s*s:=by
    intro s hs
    have h:=hTouch x s (by intro i;unfold Bound;grind) hs
    rw[sub_self,dot_zero] at h
    unfold blockQuad at h
    rw[zero_quad,dot_zero] at h
    grind
  have hr:=vertical_slope_one r ((2:K)⁻¹*c) rho hR (fun s hs=>by have hh:=hvertical s hs;grind)
  have hc:0≤c:=by
    have hh:=hvertical rho (by unfold Bound;grind)
    rw[hr] at hh
    have h1:0<rho*rho:=OrderedRing.mul_pos hR hR
    have h2:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
    by_cases he:0≤c
    · exact he
    · have h3:=OrderedRing.mul_lt_mul_of_pos_left (by grind:c<0) h2
      have h4:=OrderedRing.mul_lt_mul_of_pos_right (show (2:K)⁻¹*c<0 by grind) h1
      grind
  obtain ⟨sigma,hS,hSL⟩:=hLip.2 x hx
  have hp:N p≤B:=by
    apply horizontal_gradient_bound p N B hLip.1 hN.nn hN.sym (hN.sq p)
    intro v
    obtain ⟨d,hd,h1,h2⟩:=positive_small rho sigma hR hS
    obtain ⟨a,ha,hDir⟩:=positive_direction_radius v d hd
    refine ⟨a,(2:K)⁻¹*quad A v,ha,?_⟩
    intro s hs hs'
    let y:=addV x (scale s v)
    have hD:sub y x=scale s v:=sub_add_scale x v s
    have hC:Close d y x:=by
      intro i
      have hh:=hDir s (by grind) hs' i
      have he:y i-x i=s*v i:=by unfold y addV scale;grind
      rwa[he]
    have hY:Close rho y x:=by intro i;have hh:=hC i;unfold Bound at *;grind
    have hY':Close sigma y x:=by intro i;have hh:=hC i;unfold Bound at *;grind
    have hLower:=hSL y hY'
    have hUpper:=(hTouch y 0 hY (by unfold Bound;grind)).2
    rw[hD,hN.hom v s (by grind)] at hLower
    rw[hD,dot_scale] at hUpper
    unfold blockQuad at hUpper
    rw[quad_scale_exact] at hUpper
    grind
  refine ⟨hr,hc,hp,?_⟩
  intro eps heps
  let Psi:=fun y s=>u x+dot p (sub y x)+r*s+(2:K)⁻¹*blockQuad A b (sub y x) c s
  have h0: u x+0=Psi x 0:=by
    unfold Psi
    rw[sub_self,dot_zero]
    unfold blockQuad
    rw[zero_quad,dot_zero]
    grind
  have hTouch':∀y s,Close rho y x→Bound rho (s-0)→u y+s≤Psi y s:=by
    intro y s hy hs
    exact (hTouch y s hy (by unfold Bound at *;grind)).2
  obtain ⟨rad,hRad,hCenter,hRest⟩:=restriction_touches Psi u x 0 rho b c eps hR hc heps h0 hTouch'
  obtain ⟨a,ha,ha1,ha2⟩:=positive_small rho rad hR hRad
  have htest:QuadTouch O u x p (schur A b c eps):=by
    refine ⟨hx,a,ha,?_⟩
    intro y hy
    have hyR:Close rho y x:=by intro i;have hh:=hy i;unfold Bound at *;grind
    have hyA:Close rad y x:=by intro i;have hh:=hy i;unfold Bound at *;grind
    refine ⟨(hTouch y 0 hyR (by unfold Bound;grind)).1,?_⟩
    have hbound:=hRest y hyA
    let s:=verticalShift b c eps (sub y x)
    have heq:restrictedTest Psi x 0 b c eps y=u x+dot p (sub y x)+(2:K)⁻¹*quad (schur A b c eps) (sub y x):=by
      have hQ:=restricted_quadratic_schur A b (sub y x) c eps hc heps
      change blockQuad A b (sub y x) c s+eps*s*s=quad (schur A b c eps) (sub y x) at hQ
      unfold restrictedTest
      change Psi y (0+s)-(0+s)+eps*(2:K)⁻¹*(s*s)=_
      unfold Psi
      rw[hr]
      grind
    rw[heq] at hbound
    exact hbound
  exact hSub x p (schur A b c eps) htest
def Finsler {n:Nat}(J:V (K:=K) n→K→K):Prop:=
    (∀p q r s t,0≤t→t≤1→J (lin t p q) (t*r+(1-t)*s)≤t*J p r+(1-t)*J q s)∧
    (∀p r t,0≤t→J (scale t p) (t*r)=t*J p r)∧
    (∀p r,0≤J p r)∧(∀p r,p≠zeroV∨r≠0→0<J p r)
def ConeVal {n:Nat}(H:V (K:=K) n→K)(k:K)(z:V (K:=K) n)(C:K):Prop:=
    (∀p,H p≤k→dot p z≤C)∧∃p,H p≤k∧dot p z=C
theorem cone_exists {n:Nat}(H N:V (K:=K) n→K)(hH:ConvexH H)(h0:∀p,0≤H p)
    (hzero:H zeroV=0)(hN:NormData N)(R k:K)(hR:0≤R)(hk:0≤k)
    (hbound:∀p,H p≤k→N p≤R)(hcompact:CompactLinearMax (K:=K) n):
    ∀z:V (K:=K) n,∃C,ConeVal H k z C:=by
  intro z
  have hned:∃p,H p≤k:=⟨zeroV,by rw[hzero];exact hk⟩
  have hb:∃M,0≤M∧∀p,H p≤k→Box M p:=by
    refine ⟨R,hR,?_⟩
    intro p hp i
    have hh:=norm_box N hN p i
    have hl:=hbound p hp
    unfold Bound at *
    grind
  have hc:=convex_sublevel_closed H hH h0 k
  obtain ⟨p,hp,hm⟩:=hcompact (fun p=>H p≤k) z hned hb hc
  exact ⟨dot p z,hm,⟨p,hp,rfl⟩⟩
theorem build_finsler_lift {n:Nat}(H N:V (K:=K) n→K)(hH:ConvexH H)(h0:∀p,0≤H p)
    (hzero:H zeroV=0)(hN:NormData N)(hsg:∀p,∃q,Subgrad H p q)
    (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m)
    (B R k:K)(hB:0≤B)(hBR:B<R)(hk:0<k)(hRadius:∀p,H p≤k→N p<R)
    (O:V (K:=K) n→Prop)(u:V (K:=K) n→K)(hLip:LocalSlope O N u B)(hSub:QuadSub O H u)
    (hCompact:CompactQuadraticMax (K:=K) (n+1)):
    ∃J,Finsler J∧J zeroV 1=1∧
      (∀p,J p 1≤1+k↔H p≤k)∧
      (∀p r,(R+1)⁻¹*liftNorm N p r≤J p r)∧LiftQuadSub O J u:=by
  let ball:V (K:=K) n→Prop:=fun p=>N p≤R
  let openBall:V (K:=K) n→Prop:=fun p=>N p<R
  let δ:K:=(R+1)⁻¹
  have hR:0<R:=by grind
  have hd:0<δ:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have hball0:ball zeroV:=by unfold ball;rw[norm_zero N hN];grind
  have hball_box:∀p,ball p→Box R p:=by
    intro p hp i
    have hh:=norm_box N hN p i
    unfold ball at hp
    unfold Bound at *
    grind
  obtain ⟨hbounded,hsgbound⟩:=convex_support_bounded H hH ball (liftNorm N) δ R (by grind) h0 hball_box
  obtain ⟨J,hJ⟩:=lift_exists H ball (liftNorm N) δ hbounded hcomplete
  have hconv:∀p q r s t,0≤t→t≤1→J (lin t p q) (t*r+(1-t)*s)≤t*J p r+(1-t)*J q s:=by
    apply lift_convex H ball (liftNorm N) δ J hJ
    intro p q r s t ht ht1
    have hh:=liftNorm_cv N hN p q r s t ht ht1
    have hm:=OrderedRing.mul_le_mul_of_nonneg_left hh (show 0≤δ by grind)
    grind
  have hhom:∀p r t,0≤t→J (scale t p) (t*r)=t*J p r:=by
    apply lift_homogeneous H ball (liftNorm N) δ J hJ
    intro p r t ht
    rw[liftNorm_hom N hN p r t ht]
    grind
  have hnonneg:∀p r,0≤J p r:=by
    intro p r
    have h1:=(hJ p r).1.1
    have h2:=OrderedRing.mul_nonneg (show 0≤δ by grind) (liftNorm_nonnegative N hN p r)
    grind
  have hpos:∀p r,p≠zeroV∨r≠0→0<J p r:=by
    intro p r hp
    exact lift_pos H ball (liftNorm N) δ J hJ p r (OrderedRing.mul_pos hd (liftNorm_positive N hN p r hp))
  have hn:∀p,ball p→δ*liftNorm N p 1≤1+H p:=by
    intro p hp
    have ha:absK (1:K)=1:=by unfold absK;rw[if_pos (by grind)]
    unfold liftNorm
    rw[ha]
    have hcan:(R+1)*δ=1:=by unfold δ;exact Field.mul_inv_cancel (by grind)
    have hm:=OrderedRing.mul_le_mul_of_nonneg_left (show N p+1≤R+1 by unfold ball at hp;grind) (show 0≤δ by grind)
    have hp0:=h0 p
    grind
  have hJone:J zeroV 1=1:=by
    rw[lift_at_one H ball (liftNorm N) δ J hJ zeroV hball0 (hn _ hball0) (hsg _),hzero]
    grind
  have hcross:∀p,¬ball p→∃θ,0≤θ∧θ≤1∧ball (scale θ p)∧¬openBall (scale θ p):=by
    intro p hp
    have hp':R<N p:=by unfold ball at hp;grind
    obtain ⟨t,ht,ht1,hEq⟩:=radial_boundary N hN.hom R hR p hp'
    exact ⟨t,ht,ht1,by unfold ball;rw[hEq];grind,by unfold openBall;rw[hEq];grind⟩
  have hrad:∀p θ,0≤θ→θ≤1→J (scale θ p) 1≤θ*J p 1+(1-θ)*J zeroV 1:=by
    intro p t ht ht1
    have hh:=hconv p zeroV 1 1 t ht ht1
    have he:lin t p zeroV=scale t p:=by funext i;unfold lin zeroV scale;grind
    have he':t*(1:K)+(1-t)*1=1:=by grind
    rwa[he,he'] at hh
  have hslice:=lift_sublevel_slice H ball openBall (liftNorm N) δ k J hJ (by grind) hzero hball0
    hRadius (fun p hp=>by unfold openBall at hp;unfold ball;grind)
    (fun p _=>hsg p) hn hcross hrad
  have hsubJ:LiftQuadSub O J u:=by
    intro x p A b r c ht
    obtain ⟨hr,hc,hp,hSchur⟩:=lifted_quad_contact O H u N hN B hLip hSub x p A b r c ht
    have hpB:ball p:=by unfold ball;grind
    obtain ⟨q,hq⟩:=hsg p
    have hne:∃q h,LiftedSubgrad J p q 1 h:=⟨q,1+H p-dot q p,lift_subgradient H ball (liftNorm N) δ J hJ p q hpB (hn p hpB) hq⟩
    obtain ⟨M,hM⟩:=lifted_subgradient_max_exists J hconv hnonneg p 1 hne A b c hCompact
    obtain ⟨D,hD,hBound⟩:=hsgbound p hpB
    rw[hr]
    exact lifted_test H ball (liftNorm N) δ J hJ p hpB (hn p hpB) A b c hc hSchur M D hD hBound hM
  exact ⟨J,⟨hconv,hhom,hnonneg,hpos⟩,hJone,hslice,fun p r=>(hJ p r).1.1,hsubJ⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem norm_scale_zero {n:Nat}(p:V (K:=K) n):scale (0:K) p=zeroV:=by funext i;unfold scale zeroV;grind
def MorfeInput {n:Nat}(O S B:V (K:=K) n→Prop)(u:V (K:=K) n→K)(x0:V (K:=K) n)(k:K):Prop:=
  ∀(J:V (K:=K) n→K→K)(F:V (K:=K) n→K→K),Finsler J→LiftQuadSub O J u→
  (∀x s,S x→ConeSupport (fun p r=>J p r≤1+k) (sub x x0) s (F x s))→
  ∀T,0<T→CylinderCompare S B u F T
theorem lip_quadratic_cone {n:Nat}(H N:V (K:=K) n→K)(hH:ConvexH H)(h0:∀p,0≤H p)
    (hzero:H zeroV=0)(hN:NormData N)(hsg:∀p,∃q,Subgrad H p q)
    (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m)
    (B0 R k:K)(hB:0≤B0)(hBR:B0<R)(hk:0<k)(hRadius:∀p,H p≤k→N p<R)
    (O S B:V (K:=K) n→Prop)(u C:V (K:=K) n→K)(x0:V (K:=K) n)
    (hLip:LocalSlope O N u B0)(hSub:QuadSub O H u)
    (hC:∀x,S x→ConeVal H k (sub x x0) (C x))
    (hbounded:∃M,0≤M∧∀x,S x→Bound M (u x)∧Box M (sub x x0))
    (hCQ:CompactQuadraticMax (K:=K) (n+1))(hCL:CompactLinearMax (K:=K) (n+1))
    (hMorfe:MorfeInput O S B u x0 k):
    Compare S B u C:=by
  obtain ⟨J,hJ,hJone,hslice,hLower,hJsub⟩:=build_finsler_lift H N hH h0 hzero hN hsg hcomplete B0 R k hB hBR hk hRadius O u hLip hSub hCQ
  have hR:0<R:=by grind
  have hδ:0<(R+1)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have hJzero:J zeroV 0=0:=by
    have hh:=hJ.2.1 zeroV 1 0 (by grind)
    rw[norm_scale_zero] at hh
    have he:0*(1:K)=0:=by grind
    rw[he] at hh
    grind
  have hdual:∀x s,∃f,ConeSupport (fun p r=>J p r≤1+k) (sub x x0) s f:=
    fun x s=>dual_support_from_compact J (liftNorm N) (R+1)⁻¹ (1+k) hδ (by grind)
      hJ.1 hJ.2.2.1 hJzero hLower (liftNorm_box N hN) hCL (sub x x0) s
  classical
  let F:=fun x s=>Classical.choose (hdual x s)
  have hF:∀x s,ConeSupport (fun p r=>J p r≤1+k) (sub x x0) s (F x s):=
    fun x s=>Classical.choose_spec (hdual x s)
  obtain ⟨c,hc,hp,hm⟩:=positive_vertical_slice J k hk hJone hJ.2.1
  obtain ⟨M,hM,hBound⟩:=hbounded
  have hU:∀x,S x→u x≤M:=fun x hx=>(hBound x hx).1.2
  have hL:∀x,S x→ -M-(n:K)*(R*M)≤u x-C x:=by
    intro x hx
    obtain ⟨p,hp,hEq⟩:=(hC x hx).2
    have hb:Box R p:=by
      intro i
      have hh:=norm_box N hN p i
      have hR':=hRadius p hp
      unfold Bound at *
      grind
    have hd:=dot_box_bound p (sub x x0) R M (by grind) hM hb (hBound x hx).2
    have hU': -M≤u x:=(hBound x hx).1.1
    rw[hEq] at hd
    unfold Bound at hd
    grind
  exact lift_cylinder_cone_comparison H J k c M (-M-(n:K)*(R*M)) hJ.1 hslice hc hp hm hcomplete S B u C F (fun x=>sub x x0)
    hC (fun x s _=>hF x s) hU hL (hMorfe J F hJ hJsub (fun x s _=>hF x s))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem translated_displacement {n:Nat}(x y z:V (K:=K) n):
    sub (shift x y z) x=sub z y:=by funext i;unfold shift sub;grind
theorem supconvolution_quad_sub {n:Nat}(O A B:V (K:=K) n→Prop)(H u v P:V (K:=K) n→K)
    (hOpen:OpenBox O)(hOB:∀x,O x→B x)(hC:SupConvolution A B u v P)
    (hInterior:∀x y,A x→B y→u y-P (sub x y)=v x→O y)
    (hSub:QuadSub O H u):
    QuadSub A H v:=by
  intro x p M ht
  obtain ⟨hx,r,hr,hTouch⟩:=ht
  obtain ⟨y,hy,hymax⟩:=(hC x hx).2
  have hyO:=hInterior x y hx hy hymax
  obtain ⟨s,hs,hOpenY⟩:=hOpen y hyO
  obtain ⟨rho,hR,h1,h2⟩:=positive_small r s hr hs
  have hTest:QuadTouch O u y p M:=by
    refine ⟨hyO,rho,hR,?_⟩
    intro z hz
    have hzS:Close s z y:=by intro i;have hh:=hz i;unfold Bound at *;grind
    have hzO:=hOpenY z hzS
    refine ⟨hzO,?_⟩
    let w:=shift x y z
    have hdisp:sub w x=sub z y:=translated_displacement x y z
    have hclose:Close r w x:=by
      intro i
      have he:w i-x i=z i-y i:=congrFun hdisp i
      rw[he]
      have hh:=hz i
      unfold Bound at *
      grind
    obtain ⟨hw,hwTouch⟩:=hTouch w hclose
    have h1':=(hC w hw).1 z (hOB z hzO)
    have he:sub w z=sub x y:=shift_displacement x y z
    rw[he] at h1'
    rw[hdisp] at hwTouch
    grind
  exact hSub y p M hTest
theorem supconvolution_local_slope {n:Nat}(A B:V (K:=K) n→Prop)(N:V (K:=K) n→K)
    (hN:NormData N)(u v:V (K:=K) n→K)(eps M:K)
    (heps:0<eps)(hM:0≤M)(hC:SupConvolution A B u v (penalty eps))
    (hA:∀x,A x→Box M x)(hB:∀x,B x→Box M x)(hOpen:OpenBox A):
    LocalSlope A N v ((n:K)*(4*M)*(2*eps)⁻¹):=by
  have hInv:0≤(2*eps)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
  have hnn:0≤(n:K)*(4*M)*(2*eps)⁻¹:=OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (by grind) (by grind)) hInv
  refine ⟨hnn,?_⟩
  intro x hx
  obtain ⟨r,hr,hOpenX⟩:=hOpen x hx
  refine ⟨r,hr,?_⟩
  intro y hy
  have hyA:=hOpenX y hy
  let d:=N (sub y x)
  have hd:0≤d:=hN.nn _
  have hclose:Close d x y:=by
    intro i
    have hb:=norm_box N hN (sub y x) i
    change Bound d (y i-x i) at hb
    unfold Bound at *
    grind
  have hsl:=supconvolution_lipschitz_box A B u v eps M d heps hM hd hC hA hB x y hx hyA hclose
  unfold Bound at hsl
  unfold d at hsl
  grind
def ContinuousOnBox {n:Nat}(S:V (K:=K) n→Prop)(f:V (K:=K) n→K):Prop:=
  ∀x,S x→∀eta:K,0<eta→∃r:K,0<r∧∀y,S y→Close r y x→Bound eta (f y-f x)
def UniformOnBox {n:Nat}(S:V (K:=K) n→Prop)(f:V (K:=K) n→K):Prop:=
  ∀eta:K,0<eta→∃r:K,0<r∧∀x y,S x→S y→Close r y x→Bound eta (f y-f x)
def CompactScalarMax (n:Nat):Prop:=
  ∀(S:V (K:=K) n→Prop)(f:V (K:=K) n→K),
  (∃x,S x)→(∃M,0≤M∧∀x,S x→Box M x)→ClosedByApprox S→ContinuousOnBox S f→
  ∃x,S x∧∀y,S y→f y≤f x
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dist_symm_exact {n:Nat}(x y:V (K:=K) n):distSq x y=distSq y x:=by
  unfold distSq dot sub
  congr
  funext i
  grind
theorem close_symm {n:Nat}(d:K)(x y:V (K:=K) n)(h:Close d x y):Close d y x:=by
  intro i
  have hh:=h i
  unfold Bound at *
  grind
theorem close_mono {n:Nat}(d r:K)(x y:V (K:=K) n)(h:Close d x y)(hdr:d≤r):Close r x y:=by
  intro i
  have hh:=h i
  unfold Bound at *
  grind
theorem objective_continuous {n:Nat}(B:V (K:=K) n→Prop)(u:V (K:=K) n→K)
    (eps M:K)(heps:0<eps)(hM:0≤M)(hB:∀y,B y→Box M y)
    (hCont:ContinuousOnBox B u)(x:V (K:=K) n)(hx:Box M x):
    ContinuousOnBox B (fun y=>u y-penalty eps (sub x y)):=by
  intro y hy eta he
  have hi:0<(2*eps)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  let L:K:=(n:K)*(4*M)*(2*eps)⁻¹
  have hL:0≤L:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) (by grind)
  have hhalf:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have hehalf:0<eta/2:=by have hh:=OrderedRing.mul_pos he hhalf;grind
  obtain ⟨r,hr,hU⟩:=hCont y hy (eta/2) hehalf
  let s:=eta*(2*(1+L))⁻¹
  have hs:0<s:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr (by grind))
  obtain ⟨d,hd,hd1,hd2⟩:=positive_small r s hr hs
  refine ⟨d,hd,?_⟩
  intro z hz hzclose
  have hU':=hU z hz (close_mono d r z y hzclose hd1)
  have hdist:=distSq_change M d hM (by grind) z y x (hB z hz) (hB y hy) hx hzclose
  rw[dist_symm_exact z x,dist_symm_exact y x] at hdist
  have hp1:=OrderedRing.mul_le_mul_of_nonneg_right hdist.1 (show 0≤(2*eps)⁻¹ by grind)
  have hp2:=OrderedRing.mul_le_mul_of_nonneg_right hdist.2 (show 0≤(2*eps)⁻¹ by grind)
  have hLs:=OrderedRing.mul_le_mul_of_nonneg_left hd2 hL
  have hcan:2*(1+L)*(2*(1+L))⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hEq:2*(1+L)*s=eta:=by unfold s;grind
  have hnonneg:=OrderedRing.mul_nonneg (show 0≤s by grind) hL
  have hLD:L*d≤eta/2:=by grind
  unfold L at hLD
  unfold Bound at hU'
  unfold penalty distSq Bound at *
  grind
theorem supconvolution_exists {n:Nat}(A B:V (K:=K) n→Prop)(u:V (K:=K) n→K)
    (eps M:K)(heps:0<eps)(hM:0≤M)(hA:∀x,A x→Box M x)(hB:∀x,B x→Box M x)
    (hne:∃x,B x)(hclosed:ClosedByApprox B)(hCont:ContinuousOnBox B u)
    (hCompact:CompactScalarMax (K:=K) n):
    ∃v,SupConvolution A B u v (penalty eps):=by
  classical
  have hmax:∀x,A x→∃y,B y∧∀z,B z→u z-penalty eps (sub x z)≤u y-penalty eps (sub x y):=by
    intro x hx
    exact hCompact B _ hne ⟨M,hM,hB⟩ hclosed (objective_continuous B u eps M heps hM hB hCont x (hA x hx))
  let v:=fun x=>if hx:A x then u (Classical.choose (hmax x hx))-penalty eps (sub x (Classical.choose (hmax x hx))) else 0
  refine ⟨v,?_⟩
  intro x hx
  have hm:=Classical.choose_spec (hmax x hx)
  unfold v
  rw[dif_pos hx]
  exact ⟨hm.2,⟨_,hm.1,rfl⟩⟩
theorem dist_close {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(x y:V (K:=K) n)
    (r:K)(hr:0<r)(h:distSq x y<r*r):Close r y x:=by
  rw[dist_symm_exact] at h
  have hh:=hN.sq (sub y x)
  change dot (sub y x) (sub y x)<r*r at h
  rw[←hh] at h
  have hn:=hN.nn (sub y x)
  have hn':N (sub y x)≤r:=by
    by_cases he:N (sub y x)≤r
    · exact he
    · have hprod:=OrderedRing.mul_pos (by grind:0<N (sub y x)-r) (by grind:0<N (sub y x)+r)
      grind
  exact close_mono (N (sub y x)) r y x (norm_box N hN (sub y x)) hn'
theorem supconvolution_continuous {n:Nat}(A B:V (K:=K) n→Prop)(u v:V (K:=K) n→K)
    (eps M:K)(heps:0<eps)(hM:0≤M)(hC:SupConvolution A B u v (penalty eps))
    (hA:∀x,A x→Box M x)(hB:∀x,B x→Box M x):
    ContinuousOnBox A v:=by
  intro x hx eta he
  let L:K:=(n:K)*(4*M)*(2*eps)⁻¹
  have hInv:0≤(2*eps)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
  have hL:0≤L:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) hInv
  let d:=eta*(L+1)⁻¹
  have hi:0<(L+1)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have hd:0<d:=OrderedRing.mul_pos he hi
  refine ⟨d,hd,?_⟩
  intro y hy hclose
  have hh:=supconvolution_lipschitz_box A B u v eps M d heps hM (by grind) hC hA hB y x hy hx hclose
  have hcan:(L+1)*(L+1)⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hEq:(L+1)*d=eta:=by unfold d;grind
  have hnonneg:=OrderedRing.mul_nonneg hL (show 0≤d by grind)
  have hle:L*d≤eta:=by grind
  unfold L at hle
  unfold Bound at *
  grind
theorem cone_bound_diff {n:Nat}(H:V (K:=K) n→K)(k R d:K)(hR:0≤R)(hd:0≤d)
    (hb:∀p,H p≤k→Box R p)(z w:V (K:=K) n)(C D:K)(hC:ConeVal H k z C)(hD:ConeVal H k w D)
    (hc:Close d z w):Bound ((n:K)*(R*d)) (C-D):=by
  obtain ⟨p,hp,hpC⟩:=hC.2
  obtain ⟨q,hq,hqD⟩:=hD.2
  have h1:=hD.1 p hp
  have h2:=hC.1 q hq
  have h3:=dot_box_bound p (sub z w) R d hR hd (hb p hp) hc
  have h4:=dot_box_bound q (sub z w) R d hR hd (hb q hq) hc
  rw[dot_sub,hpC] at h3
  rw[dot_sub,hqD] at h4
  unfold Bound at *
  grind
theorem cone_objective_continuous {n:Nat}(S:V (K:=K) n→Prop)(u C H:V (K:=K) n→K)
    (k R:K)(hR:0≤R)(hbound:∀p,H p≤k→Box R p)(x0:V (K:=K) n)
    (hC:∀x,S x→ConeVal H k (sub x x0) (C x))(hU:ContinuousOnBox S u):
    ContinuousOnBox S (fun x=>u x-C x):=by
  intro x hx eta he
  let L:K:=(n:K)*R
  have hL:0≤L:=OrderedRing.mul_nonneg (by grind) hR
  have hhalf:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have hehalf:0<eta/2:=by have hh:=OrderedRing.mul_pos he hhalf;grind
  obtain ⟨r,hr,hU'⟩:=hU x hx (eta/2) hehalf
  let s:=eta*(2*(L+1))⁻¹
  have hi:0<(2*(L+1))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have hs:0<s:=OrderedRing.mul_pos he hi
  obtain ⟨d,hd,hd1,hd2⟩:=positive_small r s hr hs
  refine ⟨d,hd,?_⟩
  intro y hy hclose
  have hClo:Close d (sub y x0) (sub x x0):=by
    intro i;have hh:=hclose i;unfold Bound sub at *;grind
  have hcb:=cone_bound_diff H k R d hR (by grind) hbound _ _ _ _ (hC y hy) (hC x hx) hClo
  have hh:=hU' y hy (close_mono d r y x hclose hd1)
  have hcan:2*(L+1)*(2*(L+1))⁻¹=1:=Field.mul_inv_cancel (by grind)
  have heq:2*(L+1)*s=eta:=by unfold s;grind
  have hLd:=OrderedRing.mul_le_mul_of_nonneg_left hd2 hL
  have hL' := OrderedRing.mul_nonneg (show 0≤s by grind) hL
  have hLe:L*d≤eta/2:=by grind
  unfold L at hLe
  unfold Bound at *
  grind
theorem bound_radius_box {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(R:K)(p:V (K:=K) n)(hp:N p≤R):
    Box R p:=by
  intro i
  have hh:=norm_box N hN p i
  unfold Bound at *
  grind
theorem continuous_positive_cone {n:Nat}
    (H N:V (K:=K) n→K)(hH:ConvexH H)(h0:∀p,0≤H p)(hzero:H zeroV=0)(hN:NormData N)
    (hsg:∀p,∃q,Subgrad H p q)
    (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m)
    (k R0:K)(hk:0<k)(hR0:0≤R0)(hRad:∀p,H p≤k→N p≤R0)
    (O A D S B:V (K:=K) n→Prop)(u C:V (K:=K) n→K)(x0:V (K:=K) n)
    (hO:OpenBox O)(hA:OpenBox A)(hAD:∀x,A x→D x)(hOD:∀x,O x→D x)
    (hSA:∀x,S x→A x)(hBS:∀x,B x→S x)
    (hDne:∃x,D x)(hBne:∃x,B x)
    (hDclosed:ClosedByApprox D)(hBclosed:ClosedByApprox B)
    (M gap:K)(hM:0≤M)(hgap:0<gap)
    (hBound:∀x,D x→Box M x∧Bound M (u x))
    (hMargin:∀x y,A x→D y→¬O y→gap≤distSq x y)
    (hUniform:UniformOnBox D u)
    (hSub:QuadSub O H u)
    (hC:∀x,S x→ConeVal H k (sub x x0) (C x))
    (hCS:CompactScalarMax (K:=K) n)
    (hCQ:CompactQuadraticMax (K:=K) (n+1))(hCL:CompactLinearMax (K:=K) (n+1))
    (hMorfe:∀v,ContinuousOnBox A v→(∃B0,LocalSlope A N v B0)→MorfeInput A S B v x0 k):
    Compare S B u C:=by
  have hcont:ContinuousOnBox D u:=by
    intro x hx eta he
    obtain ⟨r,hr,h⟩:=hUniform eta he
    exact ⟨r,hr,fun y hy hclose=>h x y hx hy hclose⟩
  have hBD:∀x,B x→D x:=fun x hx=>hAD x (hSA x (hBS x hx))
  have hCB:ContinuousOnBox B u:=by
    intro x hx eta he
    obtain ⟨r,hr,h⟩:=hcont x (hBD x hx) eta he
    exact ⟨r,hr,fun y hy hclose=>h y (hBD y hy) hclose⟩
  have hMax:=hCS B (fun x=>u x-C x) hBne ⟨M,hM,fun x hx=>(hBound x (hBD x hx)).1⟩ hBclosed
    (cone_objective_continuous B u C H k R0 hR0 (fun p hp=>bound_radius_box N hN R0 p (hRad p hp)) x0
      (fun x hx=>hC x (hBS x hx)) hCB)
  apply compare_limit_fixed_cone S B u C hMax
  intro eta heta
  obtain ⟨r,hr,hmod⟩:=hUniform eta heta
  obtain ⟨rho,hR,hrG,hrR⟩:=positive_small gap (r*r) hgap (OrderedRing.mul_pos hr hr)
  let eps:=rho*(8*(M+1))⁻¹
  have hi:0<(8*(M+1))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have heps:0<eps:=OrderedRing.mul_pos hR hi
  have hcan:8*(M+1)*(8*(M+1))⁻¹=1:=Field.mul_inv_cancel (by grind)
  have heq:8*(M+1)*eps=rho:=by unfold eps;grind
  have hmul:=OrderedRing.mul_pos (show 0<8*(M+1)-4*M by grind) heps
  have hsmall:4*eps*M<rho:=by grind
  obtain ⟨v,hV⟩:=supconvolution_exists A D u eps M heps hM
    (fun x hx=>(hBound x (hAD x hx)).1) (fun x hx=>(hBound x hx).1) hDne hDclosed hcont hCS
  have hMod:∀x y,D x→D y→distSq x y<rho→u y-u x≤eta:=by
    intro x y hx hy hdist
    have hclose:=dist_close N hN x y r hr (by grind)
    exact (hmod x y hx hy hclose).2
  have hMargin':∀x y,A x→D y→¬O y→rho≤distSq x y:=by
    intro x y hx hy hn
    have h:=hMargin x y hx hy hn
    grind
  obtain ⟨hApprox,hInterior⟩:=uniform_approx_and_interior A D O u v eps M eta rho heps (by grind) hV hAD
    (fun x hx=>(hBound x hx).2) hsmall hMod hMargin'
  let B0:K:=(n:K)*(4*M)*(2*eps)⁻¹
  have hLip:LocalSlope A N v B0:=supconvolution_local_slope A D N hN u v eps M heps hM hV
    (fun x hx=>(hBound x (hAD x hx)).1) (fun x hx=>(hBound x hx).1) hA
  have hVcont:=supconvolution_continuous A D u v eps M heps hM hV
    (fun x hx=>(hBound x (hAD x hx)).1) (fun x hx=>(hBound x hx).1)
  have hSub':QuadSub A H v:=supconvolution_quad_sub O A D H u v (penalty eps) hO hOD hV hInterior hSub
  let R:=B0+R0+1
  have hBR:B0<R:=by unfold R;grind
  have hRadius:∀p,H p≤k→N p<R:=by intro p hp;have hh:=hRad p hp;have hB0:=hLip.1;unfold R;grind
  obtain ⟨M0,hM0,hx0⟩:=finite_coordinate_bound x0
  let M1:=M+M0+1
  have hBound':∃M2,0≤M2∧∀x,S x→Bound M2 (v x)∧Box M2 (sub x x0):=by
    refine ⟨M1,by unfold M1;grind,?_⟩
    intro x hx
    have hxA:=hSA x hx
    have hxD:=hAD x hxA
    have hu:= (hBound x hxD).2
    obtain ⟨y,hy,hymax⟩:=(hV x hxA).2
    have hp:=penalty_nonnegative eps heps x y
    have hUy:=(hBound y hy).2
    have hl: u x≤v x:=(hApprox x hxA).1
    constructor
    · unfold Bound at *
      unfold M1
      grind
    · intro i
      have hh:=(hBound x hxD).1 i
      have hh':=hx0 i
      unfold Bound sub M1 at *
      grind
  have hcmp:=lip_quadratic_cone H N hH h0 hzero hN hsg hcomplete B0 R k hLip.1 hBR hk hRadius A S B v C x0 hLip hSub' hC hBound' hCQ hCL
    (hMorfe v hVcont ⟨B0,hLip⟩)
  refine ⟨v,?_,?_,hcmp⟩
  · intro x hx
    have hh:=hApprox x (hSA x hx)
    grind
  · intro x hx
    have hh:=hApprox x (hSA x (hBS x hx))
    grind
theorem norm_triangle {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p q:V (K:=K) n):
    N (addV p q)≤N p+N q:=by
  have h1:=hN.cv p q ((2:K)⁻¹) (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (by grind)
  have he:lin ((2:K)⁻¹) p q=scale ((2:K)⁻¹) (addV p q):=by
    funext i
    unfold lin scale addV
    have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
    grind
  rw[he,hN.hom _ _ (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))] at h1
  have hh:=OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0≤(2:K) by grind)
  have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
  grind
theorem norm_diff {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(p q:V (K:=K) n):
    Bound (N (sub p q)) (N p-N q):=by
  have h1:=norm_triangle N hN (sub p q) q
  have h2:=norm_triangle N hN (sub q p) p
  have he1:addV (sub p q) q=p:=by funext i;unfold addV sub;grind
  have he2:addV (sub q p) p=q:=by funext i;unfold addV sub;grind
  have he3:sub q p=scale (-1) (sub p q):=by funext i;unfold scale sub;grind
  rw[he1] at h1
  rw[he2,he3,hN.sym] at h2
  unfold Bound
  grind
theorem square_bound (d x:K)(_hd:0≤d)(hx:Bound d x):x*x≤d*d:=by
  have h1:=OrderedRing.mul_nonneg (show 0≤d-x by unfold Bound at hx;grind) (show 0≤d+x by unfold Bound at hx;grind)
  grind
theorem norm_from_box {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(d:K)(hd:0≤d)(p:V (K:=K) n)(hp:Box d p):
    N p≤((n:K)+1)*d:=by
  have hsq:=hN.sq p
  have h1:=sum_le (fun i=>p i*p i) (fun _:Fin n=>d*d) (fun i=>square_bound d (p i) hd (hp i))
  rw[sum_constant] at h1
  change dot p p≤(n:K)*(d*d) at h1
  rw[←hsq] at h1
  have hn:0≤(n:K):=by grind
  have hnn:=square_nonnegative (n:K)
  have hN0:0≤N p:=hN.nn p
  have hprod:=OrderedRing.mul_nonneg (show 0≤(n:K)+1 by grind) hd
  have hM:((n:K)+1)*((n:K)+1)≥(n:K):=by grind
  have hM':(n:K)*(d*d)≤((n:K)+1)*((n:K)+1)*(d*d):=OrderedRing.mul_le_mul_of_nonneg_right hM (square_nonnegative d)
  by_cases hh:N p≤((n:K)+1)*d
  · exact hh
  · have hpos:=OrderedRing.mul_pos (show 0<N p-((n:K)+1)*d by grind) (show 0<N p+((n:K)+1)*d by grind)
    grind
theorem norm_sphere_closed {n:Nat}(N:V (K:=K) n→K)(hN:NormData N)(R:K):
    ClosedByApprox (fun p=>N p=R):=by
  intro p hnear
  by_cases he:N p=R
  · exact he
  · let g:=absK (N p-R)
    have hg:0<g:=abs_pos _ (by grind)
    let d:=g*(2*((n:K)+1))⁻¹
    have hInv:0<(2*((n:K)+1))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
    have hd:0<d:=OrderedRing.mul_pos hg hInv
    obtain ⟨q,hq,hclose⟩:=hnear d hd
    have hNpq:=norm_from_box N hN d (by grind) (sub p q) hclose
    have hB:=norm_diff N hN p q
    change N q=R at hq
    rw[hq] at hB
    have hcan:2*((n:K)+1)*(2*((n:K)+1))⁻¹=1:=Field.mul_inv_cancel (by grind)
    have heq:2*((n:K)+1)*d=g:=by unfold d;grind
    unfold g absK at *
    unfold Bound at hB
    split at * <;> grind
theorem convex_continuous {n:Nat}(H:V (K:=K) n→K)(hH:ConvexH H)(h0:∀p,0≤H p)
    (S:V (K:=K) n→Prop):ContinuousOnBox S H:=by
  intro p hp eta he
  obtain ⟨R,hR,hpR⟩:=finite_coordinate_bound p
  obtain ⟨M,hM,hLip⟩:=convex_local_lipschitz_box H hH h0 (R+1) (by grind)
  let d:=eta*(M+1)⁻¹
  have hInv:0<(M+1)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have hd:0<d:=OrderedRing.mul_pos he hInv
  obtain ⟨r,hr,hr1,hr2⟩:=positive_small 1 d (by grind) hd
  refine ⟨r,hr,?_⟩
  intro q hq hclose
  have hp':Box (R+1) p:=by intro i;have hh:=hpR i;unfold Bound at *;grind
  have hq':Box (R+1) q:=by
    intro i
    have h1:=hpR i
    have h2:=hclose i
    unfold Bound at *
    grind
  have hb:=hLip q p hq' hp' r hr hr1 hclose
  have hcan:(M+1)*(M+1)⁻¹=1:=Field.mul_inv_cancel (by grind)
  have heq:(M+1)*d=eta:=by unfold d;grind
  have hle:=OrderedRing.mul_le_mul_of_nonneg_left hr2 hM
  unfold Bound at *
  grind
theorem neg_continuous {n:Nat}(S:V (K:=K) n→Prop)(f:V (K:=K) n→K)(hf:ContinuousOnBox S f):
    ContinuousOnBox S (fun x=> -f x):=by
  intro x hx eta he
  obtain ⟨r,hr,h⟩:=hf x hx eta he
  refine ⟨r,hr,?_⟩
  intro y hy hclose
  have hh:=h y hy hclose
  unfold Bound at *
  grind
theorem sublevel_bounded_from_zero {n:Nat}(H N:V (K:=K) n→K)(hn:0<n)
    (hH:ConvexH H)(h0:∀p,0≤H p)(hzero:H zeroV=0)(hN:NormData N)
    (R0:K)(hR0:0≤R0)(hZ:∀p,H p=0→N p≤R0)
    (hCS:CompactScalarMax (K:=K) n):
    ∀k,0≤k→∃R,0≤R∧∀p,H p≤k→N p≤R:=by
  let R:=R0+1
  have hR:0<R:=by unfold R;grind
  let S:V (K:=K) n→Prop:=fun p=>N p=R
  have hne:∃p,S p:=by
    let i:Fin n:=⟨0,hn⟩
    let p:V (K:=K) n:=basis i
    have hp:p≠zeroV:=by
      intro h
      have hh:=congrFun h i
      simp[p,basis,zeroV] at hh
      grind
    have hNp:=norm_pos N hN p hp
    let t:=R*(N p)⁻¹
    have hInv:0<(N p)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hNp
    have ht:0<t:=OrderedRing.mul_pos hR hInv
    refine ⟨scale t p,?_⟩
    unfold S
    rw[hN.hom p t (by grind)]
    have hcan:N p*(N p)⁻¹=1:=Field.mul_inv_cancel (by grind)
    unfold t
    grind
  have hB:∃M,0≤M∧∀p,S p→Box M p:=⟨R,by grind,fun p hp=>bound_radius_box N hN R p (by unfold S at hp;grind)⟩
  obtain ⟨q,hq,hmin⟩:=hCS S (fun p=> -H p) hne hB (norm_sphere_closed N hN R)
    (neg_continuous S H (convex_continuous H hH h0 S))
  let mu:=H q
  have hmu:0<mu:=by
    have h:=h0 q
    by_cases he:H q=0
    · have h1:=hZ q he
      unfold S R at hq
      grind
    · unfold mu
      grind
  have hSphere:∀p,N p=R→mu≤H p:=by intro p hp;have hh:=hmin p hp;unfold mu;grind
  intro k hk
  have hInv:0≤mu⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
  have hprod:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤R by grind) hk) hInv
  refine ⟨R+R*k*mu⁻¹,by grind,?_⟩
  intro p hp
  exact sublevel_radius H N hH hzero hN.hom R mu k hR hmu hk hSphere p hp
def AwayZero {n:Nat}(H N:V (K:=K) n→K)(delta:K)(p:V (K:=K) n):Prop:=
  ∀q,H q=0→delta≤N (sub p q)
theorem away_closed {n:Nat}(H N:V (K:=K) n→K)(hN:NormData N)(delta:K):
    ClosedByApprox (AwayZero H N delta):=by
  intro p hnear q hq
  by_cases h:delta≤N (sub p q)
  · exact h
  · let gap:=delta-N (sub p q)
    have hg:0<gap:=by unfold gap;grind
    let d:=gap*(2*((n:K)+1))⁻¹
    have hi:0<(2*((n:K)+1))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
    have hd:0<d:=OrderedRing.mul_pos hg hi
    obtain ⟨p',hp',hclose⟩:=hnear d hd
    have hpq:=hp' q hq
    have hn:=norm_from_box N hN d (by grind) (sub p p') hclose
    have hh:=norm_diff N hN (sub p q) (sub p' q)
    have he:sub (sub p q) (sub p' q)=sub p p':=by funext i;unfold sub;grind
    rw[he] at hh
    have hcan:2*((n:K)+1)*(2*((n:K)+1))⁻¹=1:=Field.mul_inv_cancel (by grind)
    have heq:2*((n:K)+1)*d=gap:=by unfold d;grind
    unfold Bound at hh
    unfold gap at *
    grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem closed_intersection {n:Nat}(S T:V (K:=K) n→Prop)(hS:ClosedByApprox S)(hT:ClosedByApprox T):
    ClosedByApprox (fun x=>S x∧T x):=by
  intro x h
  refine ⟨hS x ?_,hT x ?_⟩
  · intro d hd
    obtain ⟨y,hy,hyc⟩:=h d hd
    exact ⟨y,hy.1,hyc⟩
  · intro d hd
    obtain ⟨y,hy,hyc⟩:=h d hd
    exact ⟨y,hy.2,hyc⟩
theorem zero_level_approx {n:Nat}(H N:V (K:=K) n→K)(hH:ConvexH H)(h0:∀p,0≤H p)
    (hN:NormData N)(R:K)(hR:0≤R)(hbound:∀p,H p≤1→N p≤R)(hCS:CompactScalarMax (K:=K) n)
    (delta:K)(hd:0<delta):
    ∃k,0<k∧k≤1∧∀p,H p≤k→∃q,H q=0∧Close delta p q:=by
  classical
  let S:V (K:=K) n→Prop:=fun p=>H p≤1∧AwayZero H N delta p
  have hnone:∀p, S p→H p≠0:=by
    intro p hp he
    have hh:=hp.2 p he
    rw[sub_self,norm_zero N hN] at hh
    grind
  have happroach:∀p,¬AwayZero H N delta p→∃q,H q=0∧Close delta p q:=by
    intro p hp
    apply Classical.byContradiction
    intro h
    apply hp
    intro q hq
    by_cases hNq:delta≤N (sub p q)
    · exact hNq
    · exact False.elim (h ⟨q,hq,bound_radius_box N hN delta (sub p q) (by grind)⟩)
  by_cases hne:∃p,S p
  · have hB:∃M,0≤M∧∀p,S p→Box M p:=⟨R,hR,fun p hp=>bound_radius_box N hN R p (hbound p hp.1)⟩
    have hclosed:ClosedByApprox S:=closed_intersection (fun p=>H p≤1) (AwayZero H N delta)
      (convex_sublevel_closed H hH h0 1) (away_closed H N hN delta)
    obtain ⟨p,hp,hmin⟩:=hCS S (fun p=> -H p) hne hB hclosed (neg_continuous S H (convex_continuous H hH h0 S))
    have hmu:0<H p:=by have hh:=h0 p;have he:=hnone p hp;grind
    have hh:0<H p/2:=by have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind);have hh:=OrderedRing.mul_pos hmu hi;grind
    obtain ⟨k,hk,hk1,hk2⟩:=positive_small 1 (H p/2) (by grind) hh
    refine ⟨k,hk,hk1,?_⟩
    intro q hq
    apply happroach
    intro hqAway
    have hqS:S q:=⟨by grind,hqAway⟩
    have hminq:=hmin q hqS
    grind
  · refine ⟨1,by grind,by grind,?_⟩
    intro p hp
    apply happroach
    intro hpAway
    exact hne ⟨p,hp,hpAway⟩
theorem full_cone_reduction {n:Nat}
    (H N:V (K:=K) n→K)(hn:0<n)(hH:ConvexH H)(h0:∀p,0≤H p)(hzero:H zeroV=0)(hN:NormData N)
    (R0:K)(hR0:0≤R0)(hZ:∀p,H p=0→N p≤R0)
    -- Ordinary finite-dimensional supporting-hyperplane and compact extrema theorems.
    (hSep:∀p,∃q r,EpigraphSupport H p q r)
    (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m)
    (O A D S B:V (K:=K) n→Prop)(u:V (K:=K) n→K)(x0:V (K:=K) n)
    -- Actual bounded nested sets, with the approximation region A a positive distance from D outside O.
    (hO:OpenBox O)(hA:OpenBox A)(hAD:∀x,A x→D x)(hOD:∀x,O x→D x)
    (hSA:∀x,S x→A x)(hBS:∀x,B x→S x)
    (hDne:∃x,D x)(hBne:∃x,B x)
    (hDclosed:ClosedByApprox D)(hBclosed:ClosedByApprox B)
    (M gap:K)(hM:0≤M)(hgap:0<gap)
    (hBound:∀x,D x→Box M x∧Bound M (u x))
    (hMargin:∀x y,A x→D y→¬O y→gap≤distSq x y)
    (hUniform:UniformOnBox D u)
    -- Viscosity subsolution in the literal quadratic upper-test form.
    (hSub:QuadSub O H u)
    (hCS:CompactScalarMax (K:=K) n)(hC0:CompactLinearMax (K:=K) n)
    (hCQ:CompactQuadraticMax (K:=K) (n+1))(hCL:CompactLinearMax (K:=K) (n+1))
    -- Morfe's general Finsler comparison theorem on the actual lifted cylinders.
    (hMorfe:∀v k,0<k→ContinuousOnBox A v→(∃B0,LocalSlope A N v B0)→MorfeInput A S B v x0 k):
    ∃C:K→V (K:=K) n→K,∀k,0≤k→(∀x,ConeVal H k (sub x x0) (C k x))∧Compare S B u (C k):=by
  classical
  have hsg:=subgrad_exists_from_epigraph H hSep
  have hRad:=sublevel_bounded_from_zero H N hn hH h0 hzero hN R0 hR0 hZ hCS
  have hExist:∀k,0≤k→∀x:V (K:=K) n,∃c,ConeVal H k (sub x x0) c:=by
    intro k hk x
    obtain ⟨r,hr,hb⟩:=hRad k hk
    exact cone_exists H N hH h0 hzero hN r k hr hk hb hC0 (sub x x0)
  let C:=fun k x=>if hk:0≤k then Classical.choose (hExist k hk x) else 0
  have hC:∀k,0≤k→∀x,ConeVal H k (sub x x0) (C k x):=by
    intro k hk x
    simp only[C,dif_pos hk]
    exact Classical.choose_spec (hExist k hk x)
  have hPos:∀k,0<k→Compare S B u (C k):=by
    intro k hk
    obtain ⟨r,hr,hR⟩:=hRad k (by grind)
    exact continuous_positive_cone H N hH h0 hzero hN hsg hcomplete k r hk hr hR
      O A D S B u (C k) x0 hO hA hAD hOD hSA hBS hDne hBne hDclosed hBclosed M gap hM hgap
      hBound hMargin hUniform hSub (fun x _=>hC k (by grind) x) hCS hCQ hCL (fun v hc hv=>hMorfe v k hk hc hv)
  refine ⟨C,fun k hk=>⟨hC k hk,?_⟩⟩
  by_cases hp:0<k
  · exact hPos k hp
  have hk0:k=0:=by grind
  subst k
  have hBD:∀x,B x→D x:=fun x hx=>hAD x (hSA x (hBS x hx))
  have hBC:ContinuousOnBox B u:=by
    intro x hx eta he
    obtain ⟨r,hr,h⟩:=hUniform eta he
    exact ⟨r,hr,fun y hy hclose=>h x y (hBD x hx) (hBD y hy) hclose⟩
  have hMax:=hCS B (fun x=>u x-C 0 x) hBne ⟨M,hM,fun x hx=>(hBound x (hBD x hx)).1⟩ hBclosed
    (cone_objective_continuous B u (C 0) H 0 R0 hR0
      (fun p hp=>bound_radius_box N hN R0 p (hZ p (by have h:=h0 p;grind))) x0
      (fun x _=>hC 0 (by grind) x) hBC)
  apply compare_limit_fixed_function S B u (C 0) hMax
  intro eta heta
  obtain ⟨M0,hM0,hx0⟩:=finite_coordinate_bound x0
  let M1:K:=M+M0+1
  have hM1:0≤M1:=by unfold M1;grind
  have hzBound:∀x,S x→Box M1 (sub x x0):=by
    intro x hx i
    have hh:=(hBound x (hAD x (hSA x hx))).1 i
    have hh':=hx0 i
    unfold Bound sub M1 at *
    grind
  let L:K:=(n:K)*M1
  have hL:0≤L:=OrderedRing.mul_nonneg (by grind) hM1
  let d:=eta*(L+1)⁻¹
  have hd:0<d:=OrderedRing.mul_pos heta (Field.IsOrdered.inv_pos_iff.mpr (by grind))
  obtain ⟨r,hr,hR⟩:=hRad 1 (by grind)
  obtain ⟨k,hk,hk1,hNear⟩:=zero_level_approx H N hH h0 hN r hr hR hCS d hd
  have hcan:(L+1)*(L+1)⁻¹=1:=Field.mul_inv_cancel (by grind)
  have heq:(L+1)*d=eta:=by unfold d;grind
  have hcd: (n:K)*(d*M1)≤eta:=by
    have h1:L*d≤eta:=by grind
    unfold L at h1
    grind
  have hSupport:∀x,S x→C 0 x≤C k x∧C k x≤C 0 x+(n:K)*(d*M1):=by
    intro x hx
    apply cone_support_uniform_proximity H k d M1 (by grind) (by grind) hM1
      (fun p hp=>by obtain ⟨q,hq,hc⟩:=hNear p hp;exact ⟨q,by grind,hc⟩)
      (sub x x0) (hzBound x hx) (C 0 x) (C k x) (hC 0 (by grind) x) (hC k (by grind) x)
  refine ⟨C k,?_,?_,hPos k hk⟩
  · intro x hx
    have hh:=hSupport x hx
    grind
  · intro x hx
    have hh:=hSupport x (hBS x hx)
    grind
end SmartAronsson
#print axioms SmartAronsson.lifted_quad_contact
#print axioms SmartAronsson.build_finsler_lift
#print axioms SmartAronsson.lip_quadratic_cone
#print axioms SmartAronsson.supconvolution_quad_sub
#print axioms SmartAronsson.supconvolution_exists
#print axioms SmartAronsson.supconvolution_continuous
#print axioms SmartAronsson.continuous_positive_cone
#print axioms SmartAronsson.sublevel_bounded_from_zero
#print axioms SmartAronsson.zero_level_approx
#print axioms SmartAronsson.full_cone_reduction

