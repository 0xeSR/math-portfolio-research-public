import SmartNetworkContinuousGlue
namespace SmartNetworkGlueComplete
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkSequential SmartNetworkContinuousGlue
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
inductive PolygonReach {n:Nat}(W:Vec (K:=K) n→Prop)(x:Vec (K:=K) n):Vec (K:=K) n→Prop
 | start (hx:W x):PolygonReach W x x
 | step (y z:Vec (K:=K) n)(h:PolygonReach W x y)(hline:∀t:K,0≤t→t≤1→W (linePath y z t)):PolygonReach W x z
omit [CompleteOrder K] in
theorem polygon_mem {n:Nat}(W:Vec (K:=K) n→Prop)(x y:Vec (K:=K) n)(h:PolygonReach W x y):W y:=by
 cases h with
 | start hx=>exact hx
 | step y z h hline=>
   have he:=hline 1 (by grind) (by grind)
   rw[SmartNetworkRigidReverse.line_one] at he;exact he
omit [CompleteOrder K] in
theorem polygon_open {n:Nat}(W:Vec (K:=K) n→Prop)(hW:OpenSet W)(x:Vec (K:=K) n):OpenSet (PolygonReach W x):=by
 intro y hy
 obtain ⟨r,hr,hR⟩:=hW y (polygon_mem W x y hy)
 refine ⟨r,hr,?_⟩
 intro z hz
 apply PolygonReach.step y z hy
 intro t ht0 ht1
 apply hR
 exact line_in_ball y z y r t ht0 ht1 (by rw[distSq_same];exact OrderedRing.mul_pos hr hr) hz
omit [CompleteOrder K] in
theorem polygon_boundary_outside {n:Nat}(W:Vec (K:=K) n→Prop)(hW:OpenSet W)(x y:Vec (K:=K) n)
 (hy:Boundary (PolygonReach W x) y):¬W y:=by
 intro h
 obtain ⟨r,hr,hR⟩:=hW y h
 obtain ⟨z,hz,hd⟩:=hy.1 r hr
 apply hy.2
 apply PolygonReach.step z y hz
 intro t ht0 ht1
 exact hR _ (line_in_ball z y y r t ht0 ht1 hd (by rw[distSq_same];exact OrderedRing.mul_pos hr hr))
omit [CompleteOrder K] in
theorem polygon_piecewise_tight {n d:Nat}(U Gamma:Vec (K:=K) n→Prop)(hW:OpenSet (fun x=>U x∧¬Gamma x))
 (u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K)
 (hT:∀x,U x→¬Gamma x→TightMap (Closure (PolygonReach (fun y=>U y∧¬Gamma y) x))
   (PolygonReach (fun y=>U y∧¬Gamma y) x) (Boundary (PolygonReach (fun y=>U y∧¬Gamma y) x)) u Lu):
 PiecewiseTight U Gamma u Lu:=by
 classical
 intro x hx hG
 let W:=fun y=>U y∧¬Gamma y
 let V:=PolygonReach W x
 have hVU:∀y,V y→U y:=fun y hy=>(polygon_mem W x y hy).1
 refine ⟨V,polygon_open W hW x,PolygonReach.start ⟨hx,hG⟩,hVU,?_,hT x hx hG⟩
 intro y hy
 have hCU:=closure_subset U V hVU y hy.1
 have hnot:=polygon_boundary_outside W hW x y hy
 by_cases h:U y
 · by_cases h':Gamma y
   · exact Or.inr ⟨h,h'⟩
   · exact False.elim (hnot ⟨h,h'⟩)
 · exact Or.inl ⟨hCU,h⟩
def GeneralNetworkTest {n d:Nat}(U:Vec (K:=K) n→Prop)(ell:Vec (K:=K) n→Vec (K:=K) n→K)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(p:Vec (K:=K) n)(z:Vec (K:=K) d):Prop:=
 ∀(V m:Nat)(G:Network (K:=K) V m)(lab:Fin V→Vec (K:=K) n),
 (∀i,Closure U (lab i))→(∀i,G.bdry i↔Boundary U (lab i))→
 (∀e,SegmentInterior U (lab (G.src e)) (lab (G.dst e)))→(∀e,0≤G.weight e)→∀k,lab k=p→
 ∃v:Fin V→Vec (K:=K) d,(∀i,G.bdry i→v i=phi (lab i))∧v k=z∧
 vectorEnergy G v≤sumV (fun e=>G.weight e*(ell (lab (G.src e)) (lab (G.dst e))*ell (lab (G.src e)) (lab (G.dst e))))
theorem general_network_test_equiv {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p:Vec (K:=K) (n+1))(hp:U p)
 (rho:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
 (hrho:∀x,U x→0≤rho x∧rho x≤L)(husc:UpperSC U rho)
 (phi:Vec (K:=K) (n+1)→Vec (K:=K) d)(hphi:GlobalLip (Boundary U) phi L)
 (A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)(z:Vec (K:=K) d):
 GeneralNetworkTest U (arcUpperIntegral rho) phi p z↔NetworkEnergyTest U (arcUpperIntegral rho) phi p z:=by
 constructor
 · intro h V m G lab hg hw k hk
   exact h V m G lab hg.vertices hg.bdry (fun e=>(hg.proper e).1.2.2) (fun e=>by have:=hw e;grind) k hk
 · intro h
   obtain ⟨f,Lf,L',hL',hG,hf,hfp,hLf⟩:=(N_exact_upper_integral U hOpen p hp rho L hL hrho husc phi hphi A B hAB hX z).mp h
   intro V m G lab hx hbd hseg hw k hk
   let v:=fun i=>f (lab i)
   refine ⟨v,fun i hi=>hf _ ((hbd i).mp hi),by unfold v;rw[hk,hfp],?_⟩
   unfold vectorEnergy;apply sumV_mono
   intro e
   have h:=arc_upper_forward U rho f L' L hL' hL hG (lab (G.src e)) (lab (G.dst e)) ⟨hx _,hx _,hseg e⟩ Lf (fun x hx=>(hLf x hx).1) (fun x hx=>(hLf x hx).2) (fun x hx=>(hrho x hx).2)
   exact OrderedRing.mul_le_mul_of_nonneg_left h (hw e)
def GeneralNetworkSingleton {n d:Nat}(U Gamma:Vec (K:=K) n→Prop)(u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K):Prop:=
 ∀x,U x→Gamma x→∀s:K,0<s→s<Lu x→∀z,GeneralNetworkTest U (arcUpperIntegral (raised Lu s)) u x z→z=u x
theorem network_singleton_interface_equiv {n d:Nat}(U Gamma:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (u:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lu:Vec (K:=K) (n+1)→K)(C:K)(hC:0≤C)
 (huG:GlobalLip (Closure U) u C)(hu:∀x,U x→ExactLip U u x (Lu x)):
 InterfaceRigidity U Gamma u Lu↔GeneralNetworkSingleton U Gamma u Lu:=by
 have hrho:=exact_lip_global_bound U u Lu C hC huG hu
 have husc:=exact_lip_USC U u Lu hu
 have hphi:GlobalLip (Boundary U) u C:=fun x y hx hy=>huG x y hx.1 hy.1
 have hS:∀x,U x→∀s:K,0<s→s<Lu x→∀z,
 GeneralNetworkTest U (arcUpperIntegral (raised Lu s)) u x z↔
 ∃(v:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lv:Vec (K:=K) (n+1)→K)(L':K),0≤L'∧GlobalLip (Closure U) v L'∧(∀y,Boundary U y→v y=u y)∧v x=z∧
 ∀y,U y→ExactLip U v y (Lv y)∧(Lv y≤Lu y∨Lv y≤s):=by
   intro x hx s hs hsx z
   let rho:=raised Lu s
   have hsC:s≤C:=by have:=(hrho x hx).2;grind
   have hR:∀y,U y→0≤rho y∧rho y≤C:=fun y hy=>⟨by have:=(raised_bounds Lu s y).2;unfold rho;grind,raised_exact Lu s C y (hrho y hy).2 hsC⟩
   have hUSC:=raised_USC U Lu s husc
   rw[general_network_test_equiv U hOpen x hx rho C hC hR hUSC u hphi A B hAB hX z]
   have hN:=N_exact_upper_integral U hOpen x hx rho C hC hR hUSC u hphi A B hAB hX z
   constructor
   · intro h
     obtain ⟨f,Lf,L',hL',hG,hB,hP,hF⟩:=hN.mp h
     exact ⟨f,Lf,L',hL',hG,hB,hP,fun y hy=>⟨(hF y hy).1,raised_to_or Lu s _ y (hF y hy).2⟩⟩
   · rintro ⟨f,Lf,L',hL',hG,hB,hP,hF⟩
     apply hN.mpr
     refine ⟨f,Lf,L',hL',hG,hB,hP,?_⟩
     intro y hy;refine ⟨(hF y hy).1,?_⟩
     have h:=raised_bounds Lu s y
     obtain h'|h':=(hF y hy).2 <;> unfold rho <;> grind
 constructor
 · intro h x hx hG s hs hsx z hz
   obtain ⟨v,Lv,L',hL',hvG,hvb,hvp,hv⟩:=(hS x hx s hs hsx z).mp hz
   have hC:Competitor (Closure U) U (Boundary U) u v Lv:=⟨⟨L',hL',hvG⟩,(fun y hy=>(hvb y hy).symm),fun y hy=>(hv y hy).1⟩
   have he:=h s hs v Lv hC (fun y hy=>(hv y hy).2) x hx hG hsx
   rw[←hvp,←he]
 · intro h s hs v Lv hv hmax x hx hG hsx
   obtain ⟨⟨L',hL',hvG⟩,hvbd,hvL⟩:=hv
   have htest:GeneralNetworkTest U (arcUpperIntegral (raised Lu s)) u x (v x):=(hS x hx s hs hsx (v x)).mpr
     ⟨v,Lv,L',hL',hvG,(fun y hy=>(hvbd y hy).symm),rfl,fun y hy=>⟨hvL y hy,hmax y hy⟩⟩
   exact (h x hx hG s hs hsx (v x) htest).symm
theorem Q8_glue_network {n d:Nat}(U Gamma:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (hW:OpenSet (fun x=>U x∧¬Gamma x))
 (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (u:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lu:Vec (K:=K) (n+1)→K)(C:K)(hC:0≤C)
 (huG:GlobalLip (Closure U) u C)(hu:∀x,U x→ExactLip U u x (Lu x))(hCont:RelativeContinuous (Closure U) Lu)
 (hT:∀x,U x→¬Gamma x→TightMap (Closure (PolygonReach (fun y=>U y∧¬Gamma y) x))
   (PolygonReach (fun y=>U y∧¬Gamma y) x) (Boundary (PolygonReach (fun y=>U y∧¬Gamma y) x)) u Lu):
 TightMap (Closure U) U (Boundary U) u Lu↔GeneralNetworkSingleton U Gamma u Lu:=by
 exact (continuous_interface_glue U Gamma hOpen p0 hp0 A B hAB hX u Lu C hC huG hu hCont (polygon_piecewise_tight U Gamma hW u Lu hT)).trans
    (network_singleton_interface_equiv U Gamma hOpen A B hAB hX u Lu C hC huG hu)
#print axioms SmartNetworkGlueComplete.Q8_glue_network
theorem general_network_minimum {V m d:Nat}(G:Network (K:=K) V m)(hw:∀e,0≤G.weight e)
 (fixed:Fin V→Prop)(f:Fin V→Vec (K:=K) d):
 ∃v:Fin V→Vec (K:=K) d,(∀i,fixed i→v i=f i)∧
 ∀w:Fin V→Vec (K:=K) d,(∀i,fixed i→w i=f i)→vectorEnergy G v≤vectorEnergy G w:=by
 let p:=fun e k=>graphCoord fixed f (G.src e) k
 let q:=fun e k=>graphCoord fixed f (G.dst e) k
 obtain ⟨A,hA,hBound⟩:=graph_fixed_bound fixed f
 let h:=fun x:Vec (K:=K) (V*d)=>sumV (fun e=>G.weight e*objective x (p e) (q e) 0)
 have hH:Cont h:=cont_finsum _ (fun e=>cont_scale _ _ (objective_cont (p e) (q e) 0))
 have hs:∀x,h x=vectorEnergy G (valuesOf fixed f x):=by
   intro x;unfold h vectorEnergy
   congr 1;funext e
   have he:objective x (p e) (q e) 0=distSq (valuesOf fixed f x (G.src e)) (valuesOf fixed f x (G.dst e))-0:=rfl
   rw[he];grind
 have hl:∀x,0≤h x:=by
   intro x;rw[hs];unfold vectorEnergy
   exact sumV_nonneg _ (fun e=>OrderedRing.mul_nonneg (hw e) (distSq_nonneg _ _))
 have hAB:-A≤A:=by grind
 obtain ⟨x,hx,hmin⟩:=compact_minimum (Cube (-A) A) (cube_closed (-A) A) (-A) A hAB (fun _ h=>h)
   ⟨fun _=>0,fun _=>by grind⟩ h hH ⟨0,fun x _=>hl x⟩
 refine ⟨valuesOf fixed f x,values_fixed fixed f x,?_⟩
 intro w hw'
 let y:=packValues w
 let yc:=clipVec (-A) A y
 have hyc:Cube (-A) A yc:=clip_cube (-A) A hAB y
 have hmin':h x≤h yc:=hmin yc hyc
 have hclip:h yc≤h y:=by
   unfold h
   apply sumV_mono
   intro e
   exact OrderedRing.mul_le_mul_of_nonneg_left (objective_clip (p e) (q e) 0 (-A) A hAB (fun k=>hBound (G.src e) k) (fun k=>hBound (G.dst e) k) y) (hw e)
 rw[hs x] at hmin'
 rw[hs y,values_pack fixed f w hw'] at hclip
 grind
def GeneralMinimumTest {n d:Nat}(U:Vec (K:=K) n→Prop)(ell:Vec (K:=K) n→Vec (K:=K) n→K)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(p:Vec (K:=K) n)(z:Vec (K:=K) d):Prop:=
 ∀(V m:Nat)(G:Network (K:=K) V m)(lab:Fin V→Vec (K:=K) n),
 (∀i,Closure U (lab i))→(∀i,G.bdry i↔Boundary U (lab i))→
 (∀e,SegmentInterior U (lab (G.src e)) (lab (G.dst e)))→(∀e,0≤G.weight e)→∀k,lab k=p→
 ∃v:Fin V→Vec (K:=K) d,(∀i,G.bdry i→v i=phi (lab i))∧v k=z∧
 vectorEnergy G v≤sumV (fun e=>G.weight e*(ell (lab (G.src e)) (lab (G.dst e))*ell (lab (G.src e)) (lab (G.dst e))))∧
 ∀w:Fin V→Vec (K:=K) d,(∀i,G.bdry i→w i=phi (lab i))→w k=z→vectorEnergy G v≤vectorEnergy G w
theorem general_minimum_test_iff {n d:Nat}(U:Vec (K:=K) n→Prop)(ell:Vec (K:=K) n→Vec (K:=K) n→K)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(p:Vec (K:=K) n)(hp:U p)(z:Vec (K:=K) d):
 GeneralMinimumTest U ell phi p z↔GeneralNetworkTest U ell phi p z:=by
 classical
 constructor
 · intro h V m G lab hx hbd hs hw k hk
   obtain ⟨v,hv,hvk,he,_⟩:=h V m G lab hx hbd hs hw k hk
   exact ⟨v,hv,hvk,he⟩
 · intro h V m G lab hx hbd hs hw k hk
   let fixed:=fun i=>G.bdry i∨i=k
   let f:=fun i=>if i=k then z else phi (lab i)
   have hnk:¬G.bdry k:=by intro h;have he:Boundary U (lab k):=(hbd k).mp h;rw[hk] at he;exact he.2 hp
   obtain ⟨v,hv,hmin⟩:=general_network_minimum G hw fixed f
   have hvb:∀i,G.bdry i→v i=phi (lab i):=by
     intro i hi
     have h:=hv i (Or.inl hi)
     unfold f at h
     have hne:i≠k:=fun he=>hnk (he ▸ hi)
     rw[if_neg hne] at h;exact h
   have hvk:v k=z:=by have h:=hv k (Or.inr rfl);unfold f at h;rw[if_pos rfl] at h;exact h
   have hmin':∀w:Fin V→Vec (K:=K) d,(∀i,G.bdry i→w i=phi (lab i))→w k=z→vectorEnergy G v≤vectorEnergy G w:=by
     intro w hwb hwk
     apply hmin
     intro i hi
     unfold f
     by_cases he:i=k
     · rw[if_pos he,he];exact hwk
     · rw[if_neg he];exact hwb i (hi.resolve_right he)
   obtain ⟨w,hwb,hwk,hwe⟩:=h V m G lab hx hbd hs hw k hk
   have hle:=hmin' w hwb hwk
   exact ⟨v,hvb,hvk,by grind,hmin'⟩
theorem Q8_glue_global {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (u:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lu:Vec (K:=K) (n+1)→K)(C:K)(hC:0≤C)
 (huG:GlobalLip (Closure U) u C)(hu:∀x,U x→ExactLip U u x (Lu x)):
 TightMap (Closure U) U (Boundary U) u Lu↔
 ∀x,U x→∀s:K,0<s→s<Lu x→∀z,GeneralMinimumTest U (arcUpperIntegral (raised Lu s)) u x z→z=u x:=by
 let D:=sumV (fun _:Fin (n+1)=>(B-A)*(B-A))
 have hD:0≤D:=sumV_nonneg _ (fun _=>sq_nonneg _)
 have hDist:∀x,Closure U x→distSq x p0≤D:=fun x hx=>cube_distance_bound A B hAB x p0 (hX x hx) (hX p0 (closure_inside U p0 hp0))
 have hRig:=actual_rigidity_equiv (Closure U) U (Boundary U) (closure_inside U) hOpen u Lu C hC huG hu p0 (closure_inside U p0 hp0) D hD hDist
 have hNet:=network_singleton_interface_equiv U U hOpen A B hAB hX u Lu C hC huG hu
 constructor
 · intro h x hx s hs hsx z hz
   have hI:InterfaceRigidity U U u Lu:=fun s hs v Lv hv hmax y hy _ hsy=>hRig.mp h s hs v Lv hv hmax y hy hsy
   exact hNet.mp hI x hx hx s hs hsx z ((general_minimum_test_iff U _ u x hx z).mp hz)
 · intro h
   have hn:GeneralNetworkSingleton U U u Lu:=fun x hx _ s hs hsx z hz=>h x hx s hs hsx z ((general_minimum_test_iff U _ u x hx z).mpr hz)
   have hI:=hNet.mpr hn
   exact hRig.mpr (fun s hs v Lv hv hmax y hy hsy=>hI s hs v Lv hv hmax y hy hy hsy)
#print axioms SmartNetworkGlueComplete.Q8_glue_global
#print axioms SmartNetworkGlueComplete.general_minimum_test_iff
theorem Q8_glue_minimum {n d:Nat}(U Gamma:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (hW:OpenSet (fun x=>U x∧¬Gamma x))
 (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (u:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lu:Vec (K:=K) (n+1)→K)(C:K)(hC:0≤C)
 (huG:GlobalLip (Closure U) u C)(hu:∀x,U x→ExactLip U u x (Lu x))(hCont:RelativeContinuous (Closure U) Lu)
 (hT:∀x,U x→¬Gamma x→TightMap (Closure (PolygonReach (fun y=>U y∧¬Gamma y) x))
   (PolygonReach (fun y=>U y∧¬Gamma y) x) (Boundary (PolygonReach (fun y=>U y∧¬Gamma y) x)) u Lu):
 TightMap (Closure U) U (Boundary U) u Lu↔
 ∀x,U x→Gamma x→∀s:K,0<s→s<Lu x→∀z,GeneralMinimumTest U (arcUpperIntegral (raised Lu s)) u x z→z=u x:=by
 have h:=Q8_glue_network U Gamma hOpen hW p0 hp0 A B hAB hX u Lu C hC huG hu hCont hT
 constructor
 · intro ht x hx hG s hs hsx z hz
   exact h.mp ht x hx hG s hs hsx z ((general_minimum_test_iff U _ u x hx z).mp hz)
 · intro h'
   exact h.mpr (fun x hx hG s hs hsx z hz=>h' x hx hG s hs hsx z ((general_minimum_test_iff U _ u x hx z).mpr hz))
theorem Q8_self_in_network_set {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (u:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lu:Vec (K:=K) (n+1)→K)(C:K)(hC:0≤C)
 (huG:GlobalLip (Closure U) u C)(hu:∀x,U x→ExactLip U u x (Lu x))
 (x:Vec (K:=K) (n+1))(hx:U x)(s:K)(hs:0<s)(hsx:s<Lu x):
 GeneralMinimumTest U (arcUpperIntegral (raised Lu s)) u x (u x):=by
 have hrho:=exact_lip_global_bound U u Lu C hC huG hu
 have husc:=exact_lip_USC U u Lu hu
 have hphi:GlobalLip (Boundary U) u C:=fun x y hx hy=>huG x y hx.1 hy.1
 let rho:=raised Lu s
 have hsC:s≤C:=by have:=(hrho x hx).2;grind
 have hR:∀y,U y→0≤rho y∧rho y≤C:=fun y hy=>⟨by have:=(raised_bounds Lu s y).2;unfold rho;grind,raised_exact Lu s C y (hrho y hy).2 hsC⟩
 have hUSC:=raised_USC U Lu s husc
 have htest:=N_forward U rho C hC (fun x hx=>(hR x hx).2) u x (u x) u C hC huG (fun _ _=>rfl) rfl Lu hu (fun x hx=>(raised_bounds Lu s x).1)
 exact (general_minimum_test_iff U _ u x hx _).mpr ((general_network_test_equiv U hOpen x hx rho C hC hR hUSC u hphi A B hAB hX _).mpr htest)
#print axioms SmartNetworkGlueComplete.Q8_glue_minimum
#print axioms SmartNetworkGlueComplete.Q8_self_in_network_set
def RelOpen {n:Nat}(P Q:Vec (K:=K) n→Prop):Prop:=
 ∀x,Q x→∃r:K,0<r∧∀y,P y→distSq y x<r*r→Q y
def Separation {n:Nat}(P A B:Vec (K:=K) n→Prop):Prop:=
 RelOpen P A∧RelOpen P B∧(∀x,A x→P x)∧(∀x,B x→P x)∧(∀x,P x→A x∨B x)∧(∀x,A x→¬B x)
def Connected {n:Nat}(P:Vec (K:=K) n→Prop):Prop:=
 ∀A B,Separation P A B→(∀x,¬A x)∨(∀x,¬B x)
theorem line_near_parameter {n:Nat}(x y:Vec (K:=K) n)(r:K)(hr:0<r)(s t:K)(hs:t≤s)
 (h:s-t<r/(distance x y+1)):distSq (linePath x y t) (linePath x y s)<r*r:=by
 let D:=distance x y
 have hD:0≤D:=(distance_spec x y).1
 have heq:r/(D+1)*(D+1)=r:=by grind
 have hm:=OrderedRing.mul_lt_mul_of_pos_right h (by grind:0<distance x y+1)
 change (s-t)*(D+1)<r/(D+1)*(D+1) at hm
 rw[heq] at hm
 have hh:(s-t)*D<r:=by grind
 have hDist:=distance_line x y t s hs
 exact (distance_lt_sq_iff _ _ r hr).mp (by rw[hDist];exact hh)
theorem line_no_separation_cross {n:Nat}(P A B:Vec (K:=K) n→Prop)(hSep:Separation P A B)
 (x y:Vec (K:=K) n)(hline:∀t:K,0≤t→t≤1→P (linePath x y t))(hx:A x)(hy:B y):False:=by
 classical
 let S:=fun t:K=>0≤t∧t≤1∧A (linePath x y t)
 have h0:S 0:=by refine ⟨by grind,by grind,?_⟩;rw[SmartNetworkRigidReverse.line_zero];exact hx
 obtain ⟨s,hS,hmin⟩:=CompleteOrder.supremum S ⟨0,h0⟩ ⟨1,fun t ht=>ht.2.1⟩
 have hs0:0≤s:=hS 0 h0
 have hs1:s≤1:=hmin 1 (fun _ ht=>ht.2.1)
 obtain hh|hh:=hSep.2.2.2.2.1 _ (hline s hs0 hs1)
 · have hs':s<1:=by
     by_cases h:s=1
     · rw[h,SmartNetworkRigidReverse.line_one] at hh;exact False.elim (hSep.2.2.2.2.2 _ hh hy)
     · grind
   obtain ⟨r,hr,hR⟩:=hSep.1 _ hh
   have hD:= (distance_spec x y).1
   obtain ⟨δ,hδ,hδr,hδ1⟩:=minpos (r/(distance x y+1)) (1-s) (positive_div _ _ hr (by grind)) (by grind)
   let t:=s+δ
   have ht0:0≤t:=by unfold t;grind
   have ht1:t≤1:=by unfold t;grind
   have hd:distSq (linePath x y t) (linePath x y s)<r*r:=by
     rw[distSymm]
     exact line_near_parameter x y r hr t s (by unfold t;grind) (by unfold t;grind)
   have htA:=hR _ (hline t ht0 ht1) hd
   have h:=hS t ⟨ht0,ht1,htA⟩
   unfold t at h;grind
 · have hs':0<s:=by
     by_cases h:s=0
     · rw[h,SmartNetworkRigidReverse.line_zero] at hh;exact False.elim (hSep.2.2.2.2.2 _ hx hh)
     · grind
   obtain ⟨r,hr,hR⟩:=hSep.2.1 _ hh
   let δ:=r/(distance x y+1)
   have hδ:0<δ:=positive_div _ _ hr (by have:=(distance_spec x y).1;grind)
   have hn:∃t,S t∧s-δ<t:=by
     by_cases h:∃t,S t∧s-δ<t
     · exact h
     · exfalso;have hm:=hmin (s-δ) (by intro t ht;by_cases h':t≤s-δ;exact h';exact False.elim (h ⟨t,ht,by grind⟩));grind
   obtain ⟨t,ht,htδ⟩:=hn
   have hd:=line_near_parameter x y r hr s t (hS t ht) (by unfold δ at htδ;grind)
   have htB:=hR _ (hline t ht.1 ht.2.1) hd
   exact hSep.2.2.2.2.2 _ ht.2.2 htB
omit [CompleteOrder K] in
theorem polygon_intermediate {n:Nat}(W:Vec (K:=K) n→Prop)(x y z:Vec (K:=K) n)(hy:PolygonReach W x y)
 (hline:∀t:K,0≤t→t≤1→W (linePath y z t))(s:K)(hs0:0≤s)(hs1:s≤1):
 PolygonReach W x (linePath y z s):=by
 apply PolygonReach.step y _ hy
 intro t ht0 ht1
 rw[line_reparam]
 have h0:=OrderedRing.mul_nonneg hs0 ht0
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left ht1 hs0
 exact hline _ h0 (by grind)
theorem polygon_connected {n:Nat}(W:Vec (K:=K) n→Prop)(x:Vec (K:=K) n)(hx:W x):Connected (PolygonReach W x):=by
 intro A B hSep
 obtain hA|hB:=hSep.2.2.2.2.1 x (PolygonReach.start hx)
 · right
   intro y hy
   have hReach:=hSep.2.2.2.1 y hy
   have hAll:∀y,PolygonReach W x y→A y:=by
     intro y hy
     induction hy with
     | start=>exact hA
     | step y z h hline ih=>
       obtain hA'|hB':=hSep.2.2.2.2.1 z (PolygonReach.step y z h hline)
       · exact hA'
       · exact False.elim (line_no_separation_cross _ A B hSep y z (polygon_intermediate W x y z h hline) ih hB')
   exact hSep.2.2.2.2.2 y (hAll y hReach) hy
 · left
   have hSep':Separation (PolygonReach W x) B A:=⟨hSep.2.1,hSep.1,hSep.2.2.2.1,hSep.2.2.1,
     (fun y hy=>((hSep.2.2.2.2.1 y hy).symm)),fun y hy ha=>hSep.2.2.2.2.2 y ha hy⟩
   intro y hy
   have hReach:=hSep.2.2.1 y hy
   have hAll:∀y,PolygonReach W x y→B y:=by
     intro y hy
     induction hy with
     | start=>exact hB
     | step y z h hline ih=>
       obtain hB'|hA':=hSep'.2.2.2.2.1 z (PolygonReach.step y z h hline)
       · exact hB'
       · exact False.elim (line_no_separation_cross _ B A hSep' y z (polygon_intermediate W x y z h hline) ih hA')
   exact hSep.2.2.2.2.2 y hy (hAll y hReach)
omit [CompleteOrder K] in
theorem polygon_complement_open_relative {n:Nat}(W:Vec (K:=K) n→Prop)(hW:OpenSet W)(x:Vec (K:=K) n):
 RelOpen W (fun y=>W y∧¬PolygonReach W x y):=by
 intro y hy
 obtain ⟨r,hr,hR⟩:=hW y hy.1
 refine ⟨r,hr,?_⟩
 intro z hz hd
 refine ⟨hz,?_⟩
 intro h
 apply hy.2
 apply PolygonReach.step z y h
 intro t ht0 ht1
 exact hR _ (line_in_ball z y y r t ht0 ht1 hd (by rw[distSq_same];exact OrderedRing.mul_pos hr hr))
omit [CompleteOrder K] in
theorem polygon_component_maximal {n:Nat}(W Y:Vec (K:=K) n→Prop)(hW:OpenSet W)(x:Vec (K:=K) n)
 (hx:Y x)(hYW:∀z,Y z→W z)(hY:Connected Y):∀y,Y y→PolygonReach W x y:=by
 classical
 let A:=fun y=>Y y∧PolygonReach W x y
 let B:=fun y=>Y y∧¬PolygonReach W x y
 have hA:RelOpen Y A:=by
   intro y hy
   obtain ⟨r,hr,hR⟩:=polygon_open W hW x y hy.2
   exact ⟨r,hr,fun z hz hd=>⟨hz,hR z hd⟩⟩
 have hB:RelOpen Y B:=by
   intro y hy
   obtain ⟨r,hr,hR⟩:=polygon_complement_open_relative W hW x y ⟨hYW y hy.1,hy.2⟩
   exact ⟨r,hr,fun z hz hd=>⟨hz,(hR z (hYW z hz) hd).2⟩⟩
 have hsep:Separation Y A B:=⟨hA,hB,fun z hz=>hz.1,fun z hz=>hz.1,
   (fun z hz=>by by_cases h:PolygonReach W x z;exact Or.inl ⟨hz,h⟩;exact Or.inr ⟨hz,h⟩),
   fun z ha hb=>hb.2 ha.2⟩
 obtain h|h:=hY A B hsep
 · exact False.elim (h x ⟨hx,PolygonReach.start (hYW x hx)⟩)
 · intro y hy
   by_cases h':PolygonReach W x y
   · exact h'
   · exact False.elim (h y ⟨hy,h'⟩)
def ConnectedComponent {n:Nat}(W:Vec (K:=K) n→Prop)(x y:Vec (K:=K) n):Prop:=
 ∃Y:Vec (K:=K) n→Prop,Connected Y∧(∀z,Y z→W z)∧Y x∧Y y
theorem polygon_is_connected_component {n:Nat}(W:Vec (K:=K) n→Prop)(hW:OpenSet W)(x:Vec (K:=K) n)(hx:W x):
 ∀y,PolygonReach W x y↔ConnectedComponent W x y:=by
 intro y
 constructor
 · intro hy
   exact ⟨PolygonReach W x,polygon_connected W x hx,polygon_mem W x,PolygonReach.start hx,hy⟩
 · rintro ⟨Y,hY,hYW,hYx,hYy⟩
   exact polygon_component_maximal W Y hW x hYx hYW hY y hYy
theorem Q8_connected_component_glue {n d:Nat}(U Gamma:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (hW:OpenSet (fun x=>U x∧¬Gamma x))
 (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (u:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lu:Vec (K:=K) (n+1)→K)(C:K)(hC:0≤C)
 (huG:GlobalLip (Closure U) u C)(hu:∀x,U x→ExactLip U u x (Lu x))(hCont:RelativeContinuous (Closure U) Lu)
 (hT:∀x,U x→¬Gamma x→TightMap (Closure (ConnectedComponent (fun y=>U y∧¬Gamma y) x))
   (ConnectedComponent (fun y=>U y∧¬Gamma y) x) (Boundary (ConnectedComponent (fun y=>U y∧¬Gamma y) x)) u Lu):
 TightMap (Closure U) U (Boundary U) u Lu↔
 ∀x,U x→Gamma x→∀s:K,0<s→s<Lu x→∀z,GeneralMinimumTest U (arcUpperIntegral (raised Lu s)) u x z→z=u x:=by
 apply Q8_glue_minimum U Gamma hOpen hW p0 hp0 A B hAB hX u Lu C hC huG hu hCont
 intro x hx hG
 have he:PolygonReach (fun y=>U y∧¬Gamma y) x=ConnectedComponent (fun y=>U y∧¬Gamma y) x:=by
   funext y;exact propext (polygon_is_connected_component _ hW x ⟨hx,hG⟩ y)
 rw[he]
 exact hT x hx hG
#print axioms SmartNetworkGlueComplete.Q8_connected_component_glue
end Field
end SmartNetworkGlueComplete
