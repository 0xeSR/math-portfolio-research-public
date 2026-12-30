import SmartLiftedTouch
namespace SmartJetAssembly
open Lean.Grind SmartFinsler SmartFinslerJet SmartFinslerGeneral SmartSupConvolution SmartCoercivity SmartSubgradient SmartLiftedTouch
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def BoxTouch {n:Nat}(u phi:V (K:=K) n→K)(x:V (K:=K) n):Prop:=
 phi x=u x∧∃rho,0<rho∧∀y,(∀i,Bound rho (y i-x i))→u y≤phi y
def LiftedJet {n:Nat}(Psi:V (K:=K) n→K→K)(x p:V (K:=K) n)(t r:K)
 (A:Fin n→Fin n→K)(b:V (K:=K) n)(c:K):Prop:=
 ∀v w,Taylor2 (fun τ=>Psi (addV x (scale τ v)) (t+τ*w))
     (Psi x t) (dot p v+r*w) (blockQuad A b v c w)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem zero_direction {n:Nat}(x:V (K:=K) n)(tau:K):
 addV x (scale tau zeroV)=x:=by funext i;unfold addV scale zeroV;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem zero_quad {n:Nat}(A:Fin n→Fin n→K):quad A zeroV=0:=by
 unfold quad zeroV
 have h:(fun i:Fin n=>sumV (fun j:Fin n=>(0:K)*A i j*0))=fun _=>0:=by
   funext i
   have he:(fun j:Fin n=>(0:K)*A i j*0)=fun _=>0:=by funext j;grind
   rw[he,sum_zero]
 rw[h,sum_zero]

-- The entire vertical Taylor extraction from a local actual lifted contact.
theorem vertical_jet_from_touch {n:Nat}(Psi:V (K:=K) n→K→K)(u:V (K:=K) n→K)
 (x p:V (K:=K) n)(t r rho:K)(A:Fin n→Fin n→K)(b:V (K:=K) n)(c:K)
 (hR:0<rho)(he:u x+t=Psi x t)
 (hTouch:∀y s,(∀i,Bound rho (y i-x i))→Bound rho (s-t)→u y+s≤Psi y s)
 (hJet:LiftedJet Psi x p t r A b c):
 r=1∧0≤c:=by
 have hV:=hJet zeroV 1
 have hF:(fun τ=>Psi (addV x (scale τ zeroV)) (t+τ*(1:K)))=
     (fun τ=>Psi x (t+τ)):=by funext τ;rw[zero_direction];congr 1;grind
 rw[hF,dot_zero] at hV
 have hs:0+r*1=r:=by grind
 rw[hs] at hV
 have hc:blockQuad A b zeroV c 1=c:=by unfold blockQuad;rw[zero_quad,dot_zero];grind
 rw[hc] at hV
 have hone:∀tau,Bound rho tau→u x+(t+tau)≤Psi x (t+tau):=by
   intro tau ht
   apply hTouch
   · intro i;unfold Bound;grind
   · unfold Bound at *;grind
 obtain ⟨R,hRp,hApprox⟩:=hV 1 (by grind)
 obtain ⟨d,hd,hdR,hdr⟩:=positive_small R rho hRp hR
 have hSlope:∀tau,Bound d tau→tau≤r*tau+((2:K)⁻¹*c+1)*tau*tau:=by
   intro tau ht
   have h1:=hApprox tau (by unfold Bound at *;grind)
   have h2:=hone tau (by unfold Bound at *;grind)
   unfold Bound at h1
   grind
 have hr:=vertical_slope_one r ((2:K)⁻¹*c+1) d hd hSlope
 refine ⟨hr,?_⟩
 apply vertical_curvature_nonnegative c
 intro eta heta
 have hhalf:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 obtain ⟨R,hRp,hApprox⟩:=hV (eta*(2:K)⁻¹) (OrderedRing.mul_pos heta hhalf)
 obtain ⟨d,hd,hdR,hdr⟩:=positive_small R rho hRp hR
 refine ⟨d,hd,?_⟩
 intro tau ht
 have h1:=hApprox tau (by unfold Bound at *;grind)
 have h2:=hone tau (by unfold Bound at *;grind)
 unfold Bound at h1
 rw[hr] at h1
 have hu:=h1.2
 have h3:0≤(2:K)⁻¹*(c+eta)*(tau*tau):=by grind
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h3 (show 0≤(2:K) by grind)
 have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 grind

-- A radius shrink aligns the actual direction with the coordinate box.
theorem positive_direction_radius {n:Nat}(v:V (K:=K) n)(rho:K)(hR:0<rho):
 ∃d,0<d∧∀tau,0≤tau→tau≤d→∀i,Bound rho (tau*v i):=by
 obtain ⟨M,hM,hB⟩:=finite_coordinate_bound v
 have hi:0<(1+M)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 let d:=rho*(1+M)⁻¹
 have hd:0<d:=OrderedRing.mul_pos hR hi
 have hc:(1+M)*(1+M)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:(1+M)*d=rho:=by unfold d;grind
 have hD:0≤d:=by grind
 have hMD:=OrderedRing.mul_nonneg hM hD
 have hBnd:M*d≤rho:=by grind
 refine ⟨d,hd,?_⟩
 intro tau ht htd i
 have h:=hB i
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 ht
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 ht
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left htd hM
 unfold Bound
 grind

theorem horizontal_jet_from_touch {n:Nat}
 (Psi:V (K:=K) n→K→K)(u:V (K:=K) n→K)
 (x p:V (K:=K) n)(t r rho:K)(A:Fin n→Fin n→K)(b:V (K:=K) n)(c:K)
 (hR:0<rho)(he:u x+t=Psi x t)
 (hTouch:∀y s,(∀i,Bound rho (y i-x i))→Bound rho (s-t)→u y+s≤Psi y s)
 (hJet:LiftedJet Psi x p t r A b c)
 (N:V (K:=K) n→K)(B:K)(hB:0≤B)(hN:∀v,0≤N v)(hSym:∀v,N (scale (-1) v)=N v)
 (hHom:PosHom N)(hEuclid:N p*N p=dot p p)
 (hLip:∀y,(∀i,Bound rho (y i-x i))→u x-B*N (sub y x)≤u y):
 N p≤B:=by
 apply horizontal_gradient_bound p N B hB hN hSym hEuclid
 intro v
 have hT:=hJet v 0
 have hf:(fun τ=>Psi (addV x (scale τ v)) (t+τ*(0:K)))=(fun τ=>Psi (addV x (scale τ v)) t):=by
   funext τ;congr 1;grind
 rw[hf] at hT
 have hs:dot p v+r*0=dot p v:=by grind
 have hq:blockQuad A b v c 0=quad A v:=by unfold blockQuad;grind
 rw[hs,hq] at hT
 obtain ⟨R,hR0,hApprox⟩:=hT 1 (by grind)
 obtain ⟨d,hd,hDir⟩:=positive_direction_radius v rho hR
 obtain ⟨R',hR',hR1,hR2⟩:=positive_small R d hR0 hd
 refine ⟨R',(2:K)⁻¹*quad A v+1,hR',?_⟩
 intro tau ht htR
 let y:=addV x (scale tau v)
 have hBox:∀i,Bound rho (y i-x i):=by
   intro i
   have hh:=hDir tau (by grind) (by grind) i
   have he:y i-x i=tau*v i:=by unfold y addV scale;grind
   rwa[he]
 have hU:=hLip y hBox
 have hD:sub y x=scale tau v:=by funext i;unfold y sub addV scale;grind
 rw[hD,hHom v tau (by grind)] at hU
 have hTouchNow:=hTouch y t hBox (by unfold Bound;grind)
 have hApproxNow:=hApprox tau (by unfold Bound;grind)
 change Bound (1*(tau*tau)) (Psi y t-(Psi x t+dot p v*tau+(2:K)⁻¹*quad A v*(tau*tau))) at hApproxNow
 unfold Bound at hApproxNow
 grind

-- The viscosity-test interface: for smooth actual functions touching from
-- above with actual directional Taylor coefficients p,A, apply Aronsson.
def AronssonSubsolutionAt {n:Nat}(H u:V (K:=K) n→K)(x:V (K:=K) n)
 (Smooth:(V (K:=K) n→K)→Prop):Prop:=
 ∀phi p A,Smooth phi→BoxTouch u phi x→
 (∀v,Taylor2 (fun tau=>phi (addV x (scale tau v))) (phi x) (dot p v) (quad A v))→
 ∃q,Subgrad H p q∧0≤quad A q

theorem actual_lifted_jet_schur {n:Nat}
 (H:V (K:=K) n→K)(Psi:V (K:=K) n→K→K)(u:V (K:=K) n→K)
 (x p:V (K:=K) n)(t r rho:K)(A:Fin n→Fin n→K)(b:V (K:=K) n)(c:K)
 (hR:0<rho)(he:u x+t=Psi x t)
 (hTouch:∀y s,(∀i,Bound rho (y i-x i))→Bound rho (s-t)→u y+s≤Psi y s)
 (hJet:LiftedJet Psi x p t r A b c)
 (N:V (K:=K) n→K)(B:K)(hB:0≤B)(hN:∀v,0≤N v)(hSym:∀v,N (scale (-1) v)=N v)
 (hHom:PosHom N)(hEuclid:N p*N p=dot p p)
 (hLip:∀y,(∀i,Bound rho (y i-x i))→u x-B*N (sub y x)≤u y)
 (Smooth:(V (K:=K) n→K)→Prop)
 -- Standard real smoothness closure under affine restriction.
 (hSmooth:∀eps,0<eps→Smooth (restrictedTest Psi x t b c eps))
 (hSub:AronssonSubsolutionAt H u x Smooth):
 r=1∧0≤c∧N p≤B∧∀eps,0<eps→∃q,Subgrad H p q∧0≤quad (schur A b c eps) q:=by
 obtain ⟨hr,hc⟩:=vertical_jet_from_touch Psi u x p t r rho A b c hR he hTouch hJet
 have hp:=horizontal_jet_from_touch Psi u x p t r rho A b c hR he hTouch hJet N B hB hN hSym hHom hEuclid hLip
 refine ⟨hr,hc,hp,?_⟩
 intro eps heps
 let phi:=restrictedTest Psi x t b c eps
 obtain ⟨r',hr',hcenter,hbox⟩:=restriction_touches Psi u x t rho b c eps hR hc heps he hTouch
 have hTouchPhi:BoxTouch u phi x:=⟨hcenter,r',hr',hbox⟩
 have hTaylorPhi:∀v,Taylor2 (fun tau=>phi (addV x (scale tau v))) (phi x) (dot p v) (quad (schur A b c eps) v):=by
   intro v
   have hT:∀w,Taylor2 (fun tau=>Psi (addV x (scale tau v)) (t+tau*w))
       (Psi x t) (dot p v+w) (blockQuad A b v c w):=by
     intro w
     have hh:=hJet v w
     rw[hr] at hh
     have hs:dot p v+(1:K)*w=dot p v+w:=by grind
     rwa[hs] at hh
   have hh:=restricted_directional_taylor Psi x p t A b v c eps hc heps hT
   have hphi:phi x=Psi x t-t:=restriction_center Psi x t b c eps
   rw[hphi]
   exact hh
 exact hSub phi p (schur A b c eps) (hSmooth eps heps) hTouchPhi hTaylorPhi

-- Full local lifted viscosity bridge under explicit smoothness and compact
-- maximum interfaces, feeding the already verified eta-removal lemma.
theorem actual_lifted_subsolution {n:Nat}
 (H:V (K:=K) n→K)(Psi:V (K:=K) n→K→K)(u:V (K:=K) n→K)
 (x p:V (K:=K) n)(t r rho:K)(A:Fin n→Fin n→K)(b:V (K:=K) n)(c:K)
 (hR:0<rho)(he:u x+t=Psi x t)
 (hTouch:∀y s,(∀i,Bound rho (y i-x i))→Bound rho (s-t)→u y+s≤Psi y s)
 (hJet:LiftedJet Psi x p t r A b c)
 (N:V (K:=K) n→K)(B:K)(hB:0≤B)(hN:∀v,0≤N v)(hSym:∀v,N (scale (-1) v)=N v)
 (hHom:PosHom N)(hEuclid:N p*N p=dot p p)
 (hLip:∀y,(∀i,Bound rho (y i-x i))→u x-B*N (sub y x)≤u y)
 (Smooth:(V (K:=K) n→K)→Prop)
 (hSmooth:∀eps,0<eps→Smooth (restrictedTest Psi x t b c eps))
 (hSub:AronssonSubsolutionAt H u x Smooth)
 (ball:V (K:=K) n→Prop)(norm:V (K:=K) n→K→K)(delta:K)(J:V (K:=K) n→K→K)
 (hJ:FinslerLift H ball norm delta J)(hball:∀v,N v≤B→ball v)
 (hn:∀v,ball v→delta*norm v 1≤1+H v)
 (hH:ConvexH H)(hNonneg:∀v,0≤H v)(R:K)(hR0:0≤R)
 (hBallBound:∀v,ball v→∀i,Bound R (v i))
 (maxVal:K)
 -- Compactness/continuous maximum theorem for lifted subgradient set.
 (hmax:(∀q h,LiftedSubgrad J p q 1 h→blockQuad A b q c h≤maxVal)∧
    ∃q h,LiftedSubgrad J p q 1 h∧blockQuad A b q c h=maxVal):
 r=1∧∃q h,LiftedSubgrad J p q r h∧0≤blockQuad A b q c h:=by
 obtain ⟨hr,hc,hp,hSchur⟩:=actual_lifted_jet_schur H Psi u x p t r rho A b c hR he hTouch hJet N B hB hN hSym hHom hEuclid hLip Smooth hSmooth hSub
 have hP:=hball p hp
 obtain ⟨_,hbound⟩:=convex_support_bounded H hH ball norm delta R hR0 hNonneg hBallBound
 obtain ⟨C,hC,hBound⟩:=hbound p hP
 have hL:=lifted_test H ball norm delta J hJ p hP (hn p hP) A b c hc hSchur maxVal C hC hBound hmax
 exact ⟨hr,by rw[hr];exact hL⟩
end SmartJetAssembly
#print axioms SmartJetAssembly.zero_direction
#print axioms SmartJetAssembly.zero_quad
#print axioms SmartJetAssembly.vertical_jet_from_touch
#print axioms SmartJetAssembly.positive_direction_radius
#print axioms SmartJetAssembly.horizontal_jet_from_touch

#print axioms SmartJetAssembly.actual_lifted_jet_schur
#print axioms SmartJetAssembly.actual_lifted_subsolution
