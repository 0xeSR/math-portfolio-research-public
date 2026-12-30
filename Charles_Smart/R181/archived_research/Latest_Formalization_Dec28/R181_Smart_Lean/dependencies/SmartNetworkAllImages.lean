import SmartNetworkGeometricUnion
namespace SmartNetworkAllImages
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
def UpperSC {n:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K):Prop:=
 ∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀y,U y→distSq y x<r*r→rho y≤c
noncomputable def raised {n:Nat}(rho:Vec (K:=K) n→K)(s:K):Vec (K:=K) n→K:=by
 classical
 exact fun x=>if rho x≤s then s else rho x
omit [CompleteOrder K] in
theorem raised_bounds {n:Nat}(rho:Vec (K:=K) n→K)(s:K)(x:Vec (K:=K) n):
 rho x≤raised rho s x∧s≤raised rho s x:=by
 classical
 unfold raised;split <;> grind
omit [CompleteOrder K] [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem raised_exact {n:Nat}(rho:Vec (K:=K) n→K)(s L:K)(x:Vec (K:=K) n)(hx:rho x≤L)(hs:s≤L):
 raised rho s x≤L:=by
 classical
 unfold raised;split <;> grind
omit [CompleteOrder K] [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem raised_to_or {n:Nat}(rho:Vec (K:=K) n→K)(s c:K)(x:Vec (K:=K) n)(h:c≤raised rho s x):c≤rho x∨c≤s:=by
 classical
 unfold raised at h;split at h
 · exact Or.inr h
 · exact Or.inl h
omit [CompleteOrder K] in
theorem raised_USC {n:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)(s:K)(h:UpperSC U rho):UpperSC U (raised rho s):=by
 intro x hx c hc
 have hh:=raised_bounds rho s x
 obtain ⟨r,hr,hR⟩:=h x hx c (by grind)
 refine ⟨r,hr,?_⟩
 intro y hy hdy
 exact raised_exact rho s c y (hR y hy hdy) (by grind)
omit [CompleteOrder K] in
theorem exact_lip_global_bound {n d:Nat}(U:Vec (K:=K) n→Prop)(u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K)
 (L:K)(hL:0≤L)(hG:GlobalLip (Closure U) u L)(hu:∀x,U x→ExactLip U u x (Lu x)):
 ∀x,U x→0≤Lu x∧Lu x≤L:=by
 intro x hx
 refine ⟨(hu x hx).1,(hu x hx).2.2 L hL ?_⟩
 refine ⟨1,by grind,?_⟩
 intro y z hy hz _ _
 exact hG y z (closure_inside U y hy) (closure_inside U z hz)
theorem exact_lip_USC {n d:Nat}(U:Vec (K:=K) n→Prop)(u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K)
 (hu:∀x,U x→ExactLip U u x (Lu x)):UpperSC U Lu:=by
 intro x hx c hc
 obtain ⟨r,hr,hlocal⟩:=(hu x hx).2.1 c hc
 let a:=r/3
 have ha:0<a:=positive_div _ _ hr (by grind)
 refine ⟨a,ha,?_⟩
 intro y hy hdy
 have hc0:0≤c:=by have:=(hu x hx).1;grind
 apply (hu y hy).2.2 c hc0
 refine ⟨a,ha,?_⟩
 intro v w hv hw hdv hdw
 have near:∀z,distSq z y<a*a→distSq z x<r*r:=by
   intro z hz
   have h1:distance z y≤a:=(distance_le_iff _ _ _ (by grind)).mpr (by grind)
   have h2:distance y x≤a:=(distance_le_iff _ _ _ (by grind)).mpr (by grind)
   have ht:=distance_triangle z y x
   have h3:distance z x≤2*a:=by grind
   have h4:2*a<r:=by unfold a;grind
   have h5:0≤distance z x:=(distance_spec _ _).1
   have hp:=OrderedRing.mul_pos (by grind:0<r-distance z x) (by grind:0<r+distance z x)
   rw[←(distance_spec z x).2]
   grind
 have h:=hlocal v w hv hw
 exact h (near v hdv) (near w hdw)
def Tiny {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(phi:Vec (K:=K) n→Vec (K:=K) d)(ell:Vec (K:=K) n→Vec (K:=K) n→K):Prop:=
 ∀δ:K,0<δ→∃G:PointNetwork U p,radiusSq hp G phi ell<δ
def Pdata {n d:Nat}(U:Vec (K:=K) n→Prop)(phi:Vec (K:=K) n→Vec (K:=K) d)(rho:Vec (K:=K) n→K):Prop:=
 ∀p (hp:U p),Tiny hp phi (arcUpperIntegral rho)∧∀s:K,0<s→s<rho p→Tiny hp phi (arcUpperIntegral (raised rho s))
def Reconstruct {n d:Nat}(U:Vec (K:=K) n→Prop)(phi:Vec (K:=K) n→Vec (K:=K) d)(rho:Vec (K:=K) n→K)(u:Vec (K:=K) n→Vec (K:=K) d):Prop:=
 ∀p (hp:U p),∀G:PointNetwork U p,∀ε:K,0<ε→radiusSq hp G phi (arcUpperIntegral rho)<ε*ε→distSq (u p) (center hp G phi)<ε*ε
theorem all_images_data_forward {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (phi:Vec (K:=K) (n+1)→Vec (K:=K) d)(rho:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
 (hrho:∀x,U x→0≤rho x∧rho x≤L)(husc:UpperSC U rho)(hphi:GlobalLip (Boundary U) phi L)
 (hF:NetworkFreeTest U (arcUpperIntegral rho) phi)(hP:Pdata U phi rho):
 ∃u:Vec (K:=K) (n+1)→Vec (K:=K) d,∃Lu:Vec (K:=K) (n+1)→K,∃C:K,
 0≤C∧GlobalLip (Closure U) u C∧(∀x,Boundary U x→u x=phi x)∧
 (∀x,U x→ExactLip U u x (Lu x)∧Lu x≤rho x)∧TightMap (Closure U) U (Boundary U) u Lu∧Reconstruct U phi rho u:=by
 obtain ⟨u,Lu,C,hC,hG,hbd,hU⟩:=(F_exact_upper_integral U hOpen p0 hp0 rho L hL hrho husc phi hphi A B hAB hX).mp hF
 let D:=sumV (fun _:Fin (n+1)=>(B-A)*(B-A))
 have hD:0≤D:=sumV_nonneg _ (fun _=>sq_nonneg _)
 have hDist:∀x,Closure U x→distSq x p0≤D:=fun x hx=>cube_distance_bound A B hAB x p0 (hX x hx) (hX p0 (closure_inside U p0 hp0))
 have hR:RigidityMap (Closure U) U (Boundary U) u Lu:=by
   intro s hs v Lv hv hmax x hx hsx
   have hsR:s<rho x:=by have:=(hU x hx).2;grind
   let rs:=raised rho s
   have hM:0≤L+s:=by grind
   have hRB:∀y,U y→rs y≤L+s:=by intro y hy;exact raised_exact rho s (L+s) y (by have:=(hrho y hy).2;grind) (by grind)
   have hUL:∀y,U y→Lu y≤rs y:=by intro y hy;have:=(hU y hy).2;have:=(raised_bounds rho s y).1;unfold rs;grind
   have hVL:∀y,U y→Lv y≤rs y:=by
     intro y hy
     have h:=raised_bounds rho s y
     have h':=(hU y hy).2
     obtain h0|h0:=hmax y hy <;> unfold rs <;> grind
   have huBall:∀G:PointNetwork U x,Ball (center hx G phi) (radiusSq hx G phi (arcUpperIntegral rs)) (u x):=
     (point_test_iff_balls hx phi (arcUpperIntegral rs) (u x)).mp
       (N_forward U rs (L+s) hM hRB phi x (u x) u C hC hG hbd rfl Lu (fun y hy=>(hU y hy).1) hUL)
   obtain ⟨⟨Cv,hCv,hvG⟩,hvbd,hvL⟩:=hv
   have hvbd':∀y,Boundary U y→v y=phi y:=by intro y hy;rw[←hvbd y hy,hbd y hy]
   have hvBall:∀G:PointNetwork U x,Ball (center hx G phi) (radiusSq hx G phi (arcUpperIntegral rs)) (v x):=
     (point_test_iff_balls hx phi (arcUpperIntegral rs) (v x)).mp
       (N_forward U rs (L+s) hM hRB phi x (v x) v Cv hCv hvG hvbd' rfl Lv hvL hVL)
   exact balls_small_unique (fun G:PointNetwork U x=>center hx G phi) (fun G:PointNetwork U x=>radiusSq hx G phi (arcUpperIntegral rs)) (u x) (v x) huBall hvBall ((hP x hx).2 s hs hsR)
 have hT:= (actual_rigidity_equiv (Closure U) U (Boundary U) (closure_inside U) hOpen u Lu C hC hG
   (fun x hx=>(hU x hx).1) p0 (closure_inside U p0 hp0) D hD hDist).mpr hR
 refine ⟨u,Lu,C,hC,hG,hbd,hU,hT,?_⟩
 intro p hp G ε hε hTiny
 have hball:Ball (center hp G phi) (radiusSq hp G phi (arcUpperIntegral rho)) (u p):=
   (point_test_iff_balls hp phi (arcUpperIntegral rho) (u p)).mp
     (N_forward U rho L hL (fun x hx=>(hrho x hx).2) phi p (u p) u C hC hG hbd rfl Lu (fun x hx=>(hU x hx).1) (fun x hx=>(hU x hx).2)) G
 unfold Ball at hball;grind
#print axioms SmartNetworkAllImages.all_images_data_forward
theorem tight_gives_all_images_data {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (u:Vec (K:=K) (n+1)→Vec (K:=K) (d+1))(Lu:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
 (hG:GlobalLip (Closure U) u L)(hU:∀x,U x→ExactLip U u x (Lu x))
 (hT:TightMap (Closure U) U (Boundary U) u Lu):
 (∀x,U x→0≤Lu x∧Lu x≤L)∧UpperSC U Lu∧GlobalLip (Boundary U) u L∧
 NetworkFreeTest U (arcUpperIntegral Lu) u∧Pdata U u Lu∧Reconstruct U u Lu u:=by
 have hrho:=exact_lip_global_bound U u Lu L hL hG hU
 have husc:=exact_lip_USC U u Lu hU
 have hphi:GlobalLip (Boundary U) u L:=fun x y hx hy=>hG x y hx.1 hy.1
 have hF:NetworkFreeTest U (arcUpperIntegral Lu) u:=
   (F_exact_upper_integral U hOpen p0 hp0 Lu L hL hrho husc u hphi A B hAB hX).mpr ⟨u,Lu,L,hL,hG,fun _ _=>rfl,fun x hx=>⟨hU x hx,by grind⟩⟩
 let D:=sumV (fun _:Fin (n+1)=>(B-A)*(B-A))
 have hD:0≤D:=sumV_nonneg _ (fun _=>sq_nonneg _)
 have hDist:∀x,Closure U x→distSq x p0≤D:=fun x hx=>cube_distance_bound A B hAB x p0 (hX x hx) (hX p0 (closure_inside U p0 hp0))
 have hR:RigidityMap (Closure U) U (Boundary U) u Lu:=(actual_rigidity_equiv (Closure U) U (Boundary U) (closure_inside U) hOpen u Lu L hL hG hU p0 (closure_inside U p0 hp0) D hD hDist).mp hT
 let outside:Vec (K:=K) (n+1):=fun _=>B+1
 have hout:¬U outside:=by
   intro h;have hB:=(hX outside (closure_inside U outside h)) 0;unfold outside at hB;grind
 obtain ⟨b0,hb0,_⟩:=interior_anchor U hOpen outside p0 hout hp0
 obtain ⟨C,D',hCD,hBd,hz⟩:=boundary_and_point_bounded (Closure U) (Boundary U) (fun _ h=>h.1) A B hAB hX b0 hb0 u L hL hphi (u b0)
 have h0:∀p (hp:U p),∀G:PointNetwork U p,Ball (center hp G u) (radiusSq hp G u (arcUpperIntegral Lu)) (u p):=by
   intro p hp
   exact (point_test_iff_balls hp u (arcUpperIntegral Lu) (u p)).mp
     (N_forward U Lu L hL (fun x hx=>(hrho x hx).2) u p (u p) u L hL hG (fun _ _=>rfl) rfl Lu hU (fun x hx=>by grind))
 refine ⟨hrho,husc,hphi,hF,?_,?_⟩
 · intro p hp
   let G0:=pointNetworkOf U hOpen p outside hp hout
   refine ⟨?_,?_⟩
   · apply (geometric_singleton_iff_tiny hp G0 u (arcUpperIntegral Lu) (u p) (h0 p hp) C D' hCD hBd).mp
     intro z hz
     have hn:NetworkEnergyTest U (arcUpperIntegral Lu) u p z:=(point_test_iff_balls hp u (arcUpperIntegral Lu) z).mpr hz
     obtain ⟨v,Lv,L',hL',hvG,hvb,hvp,hv⟩:=(N_exact_upper_integral U hOpen p hp Lu L hL hrho husc u hphi A B hAB hX z).mp hn
     let J:=L+L'
     have hJ:0≤J:=by unfold J;grind
     have huG':GlobalLip (Closure U) u J:=global_lip_mono _ _ L J hL (by unfold J;grind) hG
     have hvG':GlobalLip (Closure U) v J:=global_lip_mono _ _ L' J hL' (by unfold J;grind) hvG
     have hvu:=rigidity_zero_unique (Closure U) U (closure_inside U) (fun _ h=>h) hOpen u v Lu Lv J hJ huG' hvG' hU
       (fun x hx=>(hv x hx).1) (fun x hx=>(hvb x hx).symm) hR (fun x hx=>(hv x hx).2) p0 D hD hDist p hp
     rw[←hvp,←hvu]
   · intro s hs hsp
     let rs:=raised Lu s
     have hsL:s≤L:=by have:=(hrho p hp).2;grind
     have hrho':∀x,U x→0≤rs x∧rs x≤L:=by
       intro x hx
       exact ⟨by have:=(raised_bounds Lu s x).2;unfold rs;grind,raised_exact Lu s L x (hrho x hx).2 hsL⟩
     have hUSC':UpperSC U rs:=raised_USC U Lu s husc
     have hUL:∀x,U x→Lu x≤rs x:=fun x _=>(raised_bounds Lu s x).1
     have hz:∀G:PointNetwork U p,Ball (center hp G u) (radiusSq hp G u (arcUpperIntegral rs)) (u p):=
       (point_test_iff_balls hp u (arcUpperIntegral rs) (u p)).mp
         (N_forward U rs L hL (fun x hx=>(hrho' x hx).2) u p (u p) u L hL hG (fun _ _=>rfl) rfl Lu hU hUL)
     apply (geometric_singleton_iff_tiny hp G0 u (arcUpperIntegral rs) (u p) hz C D' hCD hBd).mp
     intro z hz'
     have hn:NetworkEnergyTest U (arcUpperIntegral rs) u p z:=(point_test_iff_balls hp u (arcUpperIntegral rs) z).mpr hz'
     obtain ⟨v,Lv,L',hL',hvG,hvb,hvp,hv⟩:=(N_exact_upper_integral U hOpen p hp rs L hL hrho' hUSC' u hphi A B hAB hX z).mp hn
     have hcomp:Competitor (Closure U) U (Boundary U) u v Lv:=⟨⟨L',hL',hvG⟩,(fun x hx=>(hvb x hx).symm),fun x hx=>(hv x hx).1⟩
     have hmax:∀x,U x→Lv x≤Lu x∨Lv x≤s:=fun x hx=>raised_to_or Lu s (Lv x) x (hv x hx).2
     have he:=hR s hs v Lv hcomp hmax p hp hsp
     rw[←hvp,←he]
 · intro p hp G ε hε hTiny
   have hball:=h0 p hp G
   unfold Ball at hball;grind
#print axioms SmartNetworkAllImages.tight_gives_all_images_data
theorem reconstruction_sequences {n d:Nat}{U:Vec (K:=K) n→Prop}(phi:Vec (K:=K) n→Vec (K:=K) d)
 (rho:Vec (K:=K) n→K)(u:Vec (K:=K) n→Vec (K:=K) d)(h:Reconstruct U phi rho u)
 (p:Vec (K:=K) n)(hp:U p)(G:Nat→PointNetwork U p)
 (hsmall:∀δ:K,0<δ→∃N:Nat,∀k,N≤k→radiusSq hp (G k) phi (arcUpperIntegral rho)<δ):
 SmartNetworkSequential.Converges (fun k=>center hp (G k) phi) (u p):=by
 intro e he
 obtain ⟨N,hN⟩:=hsmall (e*e) (OrderedRing.mul_pos he he)
 refine ⟨N,?_⟩
 intro k hk i
 exact radius_coordinate (u p) (center hp (G k) phi) e he (h p hp (G k) e he (hN k hk)) i
theorem reconstructing_sequence_exists {n d:Nat}{U:Vec (K:=K) n→Prop}(phi:Vec (K:=K) n→Vec (K:=K) d)
 (rho:Vec (K:=K) n→K)(u:Vec (K:=K) n→Vec (K:=K) d)(h:Reconstruct U phi rho u)(hP:Pdata U phi rho)
 (p:Vec (K:=K) n)(hp:U p):
 ∃G:Nat→PointNetwork U p,(∀δ:K,0<δ→∃N:Nat,∀k,N≤k→radiusSq hp (G k) phi (arcUpperIntegral rho)<δ)∧
 SmartNetworkSequential.Converges (fun k=>center hp (G k) phi) (u p):=by
 let G:=fun k:Nat=>Classical.choose ((hP p hp).1 (SmartNetworkSequential.rad (K:=K) k) (SmartNetworkSequential.rad_pos k))
 have hG:∀k,radiusSq hp (G k) phi (arcUpperIntegral rho)<SmartNetworkSequential.rad (K:=K) k:=
   fun k=>Classical.choose_spec ((hP p hp).1 (SmartNetworkSequential.rad (K:=K) k) (SmartNetworkSequential.rad_pos k))
 have hsmall:∀δ:K,0<δ→∃N:Nat,∀k,N≤k→radiusSq hp (G k) phi (arcUpperIntegral rho)<δ:=by
   intro δ hδ
   obtain ⟨N,hN⟩:=SmartNetworkSequential.rad_tiny δ hδ
   refine ⟨N,?_⟩
   intro k hk
   have h1:=SmartNetworkSequential.rad_mono (K:=K) hk
   have h2:=hG k;grind
 exact ⟨G,hsmall,reconstruction_sequences phi rho u h p hp G hsmall⟩
theorem reconstruction_unique {n d:Nat}{U:Vec (K:=K) n→Prop}(phi:Vec (K:=K) n→Vec (K:=K) d)
 (rho:Vec (K:=K) n→K)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (hu:Reconstruct U phi rho u)(hv:Reconstruct U phi rho v)(hP:Pdata U phi rho):
 ∀p,U p→u p=v p:=by
 intro p hp
 funext i
 by_cases h:u p i=v p i
 · exact h
 · classical
   let diff:=if u p i<v p i then v p i-u p i else u p i-v p i
   have hd:0<diff:=by unfold diff;split <;> grind
   let e:=diff/3
   have he:0<e:=positive_div _ _ hd (by grind)
   obtain ⟨G,hG⟩:=(hP p hp).1 (e*e) (OrderedRing.mul_pos he he)
   have h1:=radius_coordinate (u p) (center hp G phi) e he (hu p hp G e he hG) i
   have h2:=radius_coordinate (v p) (center hp G phi) e he (hv p hp G e he hG) i
   unfold e at h1 h2
   unfold diff at h1 h2
   split at h1 <;> split at h2 <;> grind
#print axioms SmartNetworkAllImages.reconstruction_sequences
#print axioms SmartNetworkAllImages.reconstructing_sequence_exists
#print axioms SmartNetworkAllImages.reconstruction_unique
end Field
end SmartNetworkAllImages
