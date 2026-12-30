import SmartNetworkIntegral
namespace SmartNetworkN
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
omit [CompleteOrder K] in
theorem cube_distance_bound {n:Nat}(A B:K)(_hAB:A≤B)(x y:Vec (K:=K) n)(hx:Cube A B x)(hy:Cube A B y):
 distSq x y≤sumV (fun _:Fin n=>(B-A)*(B-A)):=by
 unfold distSq
 apply sumV_mono
 intro i
 have h1:-(B-A)≤x i-y i:=by have:=hx i;have:=hy i;grind
 have h2:x i-y i≤B-A:=by have:=hx i;have:=hy i;grind
 have hp:=OrderedRing.mul_nonneg (by grind:0≤B-A-(x i-y i)) (by grind:0≤B-A+(x i-y i))
 grind
omit [CompleteOrder K] in
theorem scalar_square_coordinate_bound (x b:K)(hb:0≤b)(hx:x*x≤b):-(b+1)≤x∧x≤b+1:=by
 constructor
 · have hp:=sq_nonneg b
   by_cases h:-(b+1)≤x
   · exact h
   · have hh:=OrderedRing.mul_pos (by grind:0< -x-(b+1)) (by grind:0< -x+(b+1))
     grind
 · have hp:=sq_nonneg b
   by_cases h:x≤b+1
   · exact h
   · have hh:=OrderedRing.mul_pos (by grind:0<x-(b+1)) (by grind:0<x+(b+1))
     grind
omit [CompleteOrder K] in
theorem norm_cube {d:Nat}(x:Vec (K:=K) d):Cube (-(norm2 x+1)) (norm2 x+1) x:=by
 intro i
 have hi:=sumV_coord_le (fun j=>x j*x j) (fun _=>sq_nonneg _) i
 exact scalar_square_coordinate_bound (x i) (norm2 x) (dot_nonneg x) hi
omit [CompleteOrder K] in
theorem boundary_and_point_bounded {n d:Nat}(X Bdry:Vec (K:=K) n→Prop)(hBX:∀x,Bdry x→X x)
 (A B:K)(hAB:A≤B)(hX:∀x,X x→Cube A B x)
 (b0:Vec (K:=K) n)(hb0:Bdry b0)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(L:K)(_hL:0≤L)(hphi:GlobalLip Bdry phi L)
 (z:Vec (K:=K) d):
 ∃C D:K,C≤D∧(∀x,Bdry x→Cube C D (phi x))∧Cube C D z:=by
 let Q:=sumV (fun _:Fin n=>(B-A)*(B-A))
 have hQ:0≤Q:=sumV_nonneg _ (fun _=>sq_nonneg _)
 let R:=L*L*Q
 have hR:0≤R:=OrderedRing.mul_nonneg (sq_nonneg L) hQ
 let H:=R+norm2 (phi b0)+norm2 z+2
 have hb:=norm_cube (phi b0)
 have hz:=norm_cube z
 have hnorm1:0≤norm2 (phi b0):=dot_nonneg _
 have hnorm2:0≤norm2 z:=dot_nonneg _
 have hH:0≤H:=by unfold H;grind
 refine ⟨-H,H,by grind,?_,?_⟩
 · intro x hx i
   have hd:=cube_distance_bound A B hAB x b0 (hX x (hBX x hx)) (hX b0 (hBX b0 hb0))
   have hp:=hphi x b0 hx hb0
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hd (sq_nonneg L)
   have hcoord:=coord_sq_le (phi x) (phi b0) i
   have hcoord':(phi x i-phi b0 i)*(phi x i-phi b0 i)≤R:=by unfold R Q;grind
   have hdiff:=scalar_square_coordinate_bound _ _ hR hcoord'
   have hbi:=hb i
   unfold H
   grind
 · intro i;have hi:=hz i;unfold H;grind
theorem N_forward {n d:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)(M:K)(hM:0≤M)(hRho:∀u,U u→rho u≤M)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(p:Vec (K:=K) n)(z:Vec (K:=K) d)
 (f:Vec (K:=K) n→Vec (K:=K) d)(L:K)(hL:0≤L)(hG:GlobalLip (Closure U) f L)
 (hf:∀x,Boundary U x→f x=phi x)(hp:f p=z)
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))(hBound:∀u,U u→Lf u≤rho u):
 NetworkEnergyTest U (arcUpperIntegral rho) phi p z:=by
 intro V m G lab hgeo hw k hk
 let v:=fun i=>f (lab i)
 refine ⟨v,fun i hi=>hf _ ((hgeo.bdry i).mp hi),by unfold v;rw[hk,hp],?_⟩
 unfold vectorEnergy
 apply sumV_mono
 intro e
 have h:=arc_upper_forward U rho f L M hL hM hG (lab (G.src e)) (lab (G.dst e)) (hgeo.proper e).1 Lf hExact hBound hRho
 exact OrderedRing.mul_le_mul_of_nonneg_left h (by have:=hw e;grind)
theorem N_exact_upper_integral {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p:Vec (K:=K) (n+1))(hp:U p)
 (rho:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
 (hrho:∀x,U x→0≤rho x∧rho x≤L)
 (husc:∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀y,U y→distSq y x<r*r→rho y≤c)
 (phi:Vec (K:=K) (n+1)→Vec (K:=K) d)(hphi:GlobalLip (Boundary U) phi L)
 (A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)(z:Vec (K:=K) d):
 NetworkEnergyTest U (arcUpperIntegral rho) phi p z↔
 ∃f:Vec (K:=K) (n+1)→Vec (K:=K) d,∃Lf:Vec (K:=K) (n+1)→K,∃L':K,
 0≤L'∧GlobalLip (Closure U) f L'∧(∀x,Boundary U x→f x=phi x)∧f p=z∧
 ∀x,U x→ExactLip U f x (Lf x)∧Lf x≤rho x:=by
 constructor
 · intro hW
   let outside:Vec (K:=K) (n+1):=fun _=>B+1
   have hout:¬U outside:=by
     intro h;have hB:=(hX outside (closure_inside U outside h)) 0;unfold outside at hB;grind
   obtain ⟨b0,hb0,_⟩:=interior_anchor U hOpen outside p hout hp
   obtain ⟨C,D,hCD,hPhi,hz⟩:=boundary_and_point_bounded (Closure U) (Boundary U) (fun _ h=>h.1) A B hAB hX b0 hb0 phi L hL hphi z
   obtain ⟨f,Lf,hG,hB,hP,hF⟩:=network_continuum_N_reverse U hOpen p hp rho L hL hrho husc (arcUpperIntegral rho)
     (arc_upper_budget U rho L hL (fun x hx=>(hrho x hx).2)) phi hphi A B C D hAB hCD hX hPhi z hz hW
   exact ⟨f,Lf,L,hL,hG,hB,hP,hF⟩
 · rintro ⟨f,Lf,L',hL',hG,hf,hp,hF⟩
   exact N_forward U rho L hL (fun x hx=>(hrho x hx).2) phi p z f L' hL' hG hf hp
     Lf (fun x hx=>(hF x hx).1) (fun x hx=>(hF x hx).2)
#print axioms SmartNetworkN.N_exact_upper_integral
end Field
end SmartNetworkN
