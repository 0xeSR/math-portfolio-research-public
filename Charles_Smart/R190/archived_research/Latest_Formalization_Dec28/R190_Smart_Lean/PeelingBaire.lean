import PeelingOscillation
namespace PeelingBaire
open Lean.Grind PeelingProfiles PeelingTaylor PeelingOscillation SandpileWalk SandpileField SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K F:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K][DecidableLE K]
structure MetricData (K F:Type)[Field K][LE K][LT K] where
 d:F→F→K
 nonneg:∀x y,0≤d x y
 refl:∀x,d x x=0
 symm:∀x y,d x y=d y x
 triangle:∀x y z,d x z≤d x y+d y z
 complete:∀u:Nat→F,
   (∀e:K,0<e→∃N:Nat,∀i j,N≤i→N≤j→d (u i) (u j)≤e)→
   ∃x:F,∀e:K,0<e→∃N:Nat,∀i,N≤i→d (u i) x≤e
def Open (D:MetricData K F)(P:F→Prop):Prop:=∀x,P x→∃r:K,0<r∧∀y,D.d x y<r→P y
def DenseOn (D:MetricData K F)(U P:F→Prop):Prop:=∀x,U x→∀r:K,0<r→∃y,U y∧P y∧D.d x y<r
def OpenOn (D:MetricData K F)(U P:F→Prop):Prop:=Open D (fun x=>U x∧P x)
theorem positive_min (a b:K)(ha:0<a)(hb:0<b):∃r:K,0<r∧r≤a∧r≤b:=by
 by_cases h:a≤b
 · exact ⟨a,ha,by grind,h⟩
 · exact ⟨b,hb,by grind,by grind⟩
theorem open_inter (D:MetricData K F)(P Q:F→Prop)(hP:Open D P)(hQ:Open D Q):Open D (fun x=>P x∧Q x):=by
 intro x hx
 obtain ⟨r,hr,hR⟩:=hP x hx.1
 obtain ⟨s,hs,hS⟩:=hQ x hx.2
 obtain ⟨a,ha,hA,hB⟩:=positive_min r s hr hs
 exact ⟨a,ha,fun y hy=>⟨hR y (by grind),hS y (by grind)⟩⟩
theorem on_inter_open (D:MetricData K F)(U P Q:F→Prop)(hP:OpenOn D U P)(hQ:OpenOn D U Q):
 OpenOn D U (fun x=>P x∧Q x):=by
 intro x hx
 obtain ⟨r,hr,hR⟩:=hP x ⟨hx.1,hx.2.1⟩
 obtain ⟨s,hs,hS⟩:=hQ x ⟨hx.1,hx.2.2⟩
 obtain ⟨a,ha,hA,hB⟩:=positive_min r s hr hs
 exact ⟨a,ha,fun y hy=>⟨(hR y (by grind)).1,(hR y (by grind)).2,(hS y (by grind)).2⟩⟩
theorem on_inter_dense (D:MetricData K F)(U P Q:F→Prop)(hP:OpenOn D U P)
 (dP:DenseOn D U P)(dQ:DenseOn D U Q):DenseOn D U (fun x=>P x∧Q x):=by
 intro x hx r hr
 obtain ⟨y,hy,hyp,hxy⟩:=dP x hx (r/2) (div_pos _ _ hr (by grind))
 obtain ⟨s,hs,hS⟩:=hP y ⟨hy,hyp⟩
 obtain ⟨a,ha,hA,hB⟩:=positive_min s (r/2) hs (div_pos _ _ hr (by grind))
 obtain ⟨z,hz,hzq,hyz⟩:=dQ y hy a ha
 have hzp:=(hS z (by grind)).2
 have hD:=D.triangle x y z
 exact ⟨z,hz,⟨hzp,hzq⟩,by grind⟩
def finiteAll (P:Nat→F→Prop)(N:Nat)(x:F):Prop:=∀i,i<N→P i x
theorem finite_open_dense (D:MetricData K F)(U:F→Prop)(hU:Open D U)(P:Nat→F→Prop)
 (hP:∀i,OpenOn D U (P i)∧DenseOn D U (P i))(N:Nat):
 OpenOn D U (finiteAll P N)∧DenseOn D U (finiteAll P N):=by
 induction N with
 |zero=>
   constructor
   · intro x hx
     obtain ⟨r,hr,h⟩:=hU x hx.1
     exact ⟨r,hr,fun y hy=>⟨h y hy,fun i hi=>by omega⟩⟩
   · intro x hx r hr
     exact ⟨x,hx,fun i hi=>by omega,by rw[D.refl];exact hr⟩
 |succ N ih=>
   have hO:=on_inter_open D U (finiteAll P N) (P N) ih.1 (hP N).1
   have hD:=on_inter_dense D U (finiteAll P N) (P N) ih.1 ih.2 (hP N).2
   constructor
   · intro x hx
     obtain ⟨r,hr,hR⟩:=hO x ⟨hx.1,(fun i hi=>hx.2 i (by omega)),hx.2 N (by omega)⟩
     refine ⟨r,hr,?_⟩
     intro y hy
     obtain ⟨hU',h1,h2⟩:=hR y hy
     refine ⟨hU',?_⟩
     intro i hi
     by_cases he:i=N
     · rwa[he]
     · exact h1 i (by omega)
   · intro x hx r hr
     obtain ⟨y,hy,⟨h1,h2⟩,hD'⟩:=hD x hx r hr
     refine ⟨y,hy,?_,hD'⟩
     intro i hi
     by_cases he:i=N
     · rwa[he]
     · exact h1 i (by omega)
def squareAll (A:Nat→Nat→F→Prop)(N:Nat)(x:F):Prop:=∀i,i<N→∀j,j<N→A i j x
theorem square_open_dense (D:MetricData K F)(U:F→Prop)(hU:Open D U)(A:Nat→Nat→F→Prop)
 (hA:∀i j,OpenOn D U (A i j)∧DenseOn D U (A i j))(N:Nat):
 OpenOn D U (squareAll A N)∧DenseOn D U (squareAll A N):=by
 exact finite_open_dense D U hU (fun i=>finiteAll (A i) N)
   (fun i=>finite_open_dense D U hU (A i) (hA i) N) N
structure Ball (D:MetricData K F)(U:F→Prop) where
 x:F
 r:K
 pos:0<r
 inside:∀y,D.d x y≤r→U y
structure Step (D:MetricData K F)(U P:F→Prop)(b:Ball D U)(eps:K) where
 next:Ball D U
 subset:∀y,D.d next.x y≤next.r→D.d b.x y≤b.r
 event:∀y,D.d next.x y≤next.r→P y
 small:next.r≤eps
theorem step_exists (D:MetricData K F)(U P:F→Prop)(hO:OpenOn D U P)(hD:DenseOn D U P)
 (b:Ball D U)(eps:K)(he:0<eps):Nonempty (Step D U P b eps):=by
 have hxU:U b.x:=by
   apply b.inside
   rw[D.refl]
   have h:=b.pos
   grind
 obtain ⟨y,hy,hyp,hxy⟩:=hD b.x hxU (b.r/2) (div_pos _ _ b.pos (by grind))
 obtain ⟨s,hs,hS⟩:=hO y ⟨hy,hyp⟩
 obtain ⟨a,ha,hA,hB⟩:=positive_min (b.r/2) (s/2) (div_pos _ _ b.pos (by grind)) (div_pos _ _ hs (by grind))
 obtain ⟨r,hr,hC,hE⟩:=positive_min a eps ha he
 have hP:∀z,D.d y z≤r→U z∧P z:=fun z hz=>hS z (by grind)
 let next:Ball D U:=⟨y,r,hr,fun z hz=>(hP z hz).1⟩
 refine ⟨⟨next,?_,(fun z hz=>(hP z hz).2),hE⟩⟩
 intro z hz
 have hTri:=D.triangle b.x y z
 change D.d y z≤r at hz
 grind
noncomputable def nestedBalls (D:MetricData K F)(U:F→Prop)(P:Nat→F→Prop)
 (h:∀n,OpenOn D U (P n)∧DenseOn D U (P n))(eps:Nat→K)(he:∀n,0<eps n)
 (b:Ball D U):Nat→Ball D U
 |0=>b
 |n+1=>(Classical.choice (step_exists D U (P n) (h n).1 (h n).2 (nestedBalls D U P h eps he b n) (eps n) (he n))).next
theorem nested_step (D:MetricData K F)(U:F→Prop)(P:Nat→F→Prop)
 (h:∀n,OpenOn D U (P n)∧DenseOn D U (P n))(eps:Nat→K)(he:∀n,0<eps n)(b:Ball D U)(n:Nat):
 let B:=nestedBalls D U P h eps he b
 (∀y,D.d (B (n+1)).x y≤(B (n+1)).r→D.d (B n).x y≤(B n).r)∧
 (∀y,D.d (B (n+1)).x y≤(B (n+1)).r→P n y)∧(B (n+1)).r≤eps n:=by
 let s:=Classical.choice (step_exists D U (P n) (h n).1 (h n).2 (nestedBalls D U P h eps he b n) (eps n) (he n))
 exact ⟨s.subset,s.event,s.small⟩
theorem nested_all_general (D:MetricData K F)(U:F→Prop)(B:Nat→Ball D U)
 (h:∀n y,D.d (B (n+1)).x y≤(B (n+1)).r→D.d (B n).x y≤(B n).r)
 (i j:Nat)(hij:i≤j)(y:F)(hy:D.d (B j).x y≤(B j).r):
 D.d (B i).x y≤(B i).r:=by
 induction j with
 |zero=>
   have hi:i=0:=by omega
   subst i
   exact hy
 |succ j ih=>
   by_cases he:i=j+1
   · rwa[he]
   · exact ih (by omega) (h j y hy)
theorem limit_nested (D:MetricData K F)(U:F→Prop)(B:Nat→Ball D U)
 (h:∀n y,D.d (B (n+1)).x y≤(B (n+1)).r→D.d (B n).x y≤(B n).r)
 (eps:Nat→K)(he:Lim eps 0)(hSmall:∀n,(B (n+1)).r≤eps n):
 ∃x:F,∀i,D.d (B i).x x≤(B i).r:=by
 have hCenter:∀i j,i≤j→D.d (B i).x (B j).x≤(B i).r:=by
   intro i j hij
   apply nested_all_general D U B h i j hij
   rw[D.refl]
   have hh:=(B j).pos
   grind
 have hC:∀e:K,0<e→∃N:Nat,∀i j,N≤i→N≤j→D.d (B i).x (B j).x≤e:=by
   intro e hp
   obtain ⟨N,hN⟩:=he e hp
   refine ⟨N+1,?_⟩
   intro i j hi hj
   have h1:∀m,N+1≤m→(B m).r≤e:=by
     intro m hm
     obtain ⟨l,hl⟩:∃l:Nat,m=l+1:=⟨m-1,by omega⟩
     rw[hl]
     have hR:=hSmall l
     have hE:=(hN l (by omega)).2
     grind
   by_cases hij:i≤j
   · have hA:=hCenter i j hij
     have hB:=h1 i hi
     grind
   · have hA:=hCenter j i (by omega)
     have hB:=h1 j hj
     rw[D.symm] at hA
     grind
 obtain ⟨x,hx⟩:=D.complete (fun i=>(B i).x) hC
 refine ⟨x,?_⟩
 intro i
 by_cases hI:D.d (B i).x x≤(B i).r
 · exact hI
 · let e:=(D.d (B i).x x-(B i).r)/2
   have hE:0<e:=div_pos _ _ (by grind) (by grind)
   obtain ⟨N,hN⟩:=hx e hE
   let j:=max N i
   have h1:=hCenter i j (by dsimp[j];omega)
   have h2:=hN j (by dsimp[j];omega)
   have h3:=D.triangle (B i).x (B j).x x
   dsimp[e] at h2
   grind
theorem baire_on (D:MetricData K F)(sup:SupExists (K:=K))(U:F→Prop)(hU:Open D U)
 (A:Nat→Nat→F→Prop)(hA:∀i j,OpenOn D U (A i j)∧DenseOn D U (A i j)):
 DenseOn D U (fun x=>∀i j,A i j x):=by
 intro x hx r hr
 obtain ⟨s,hs,hS⟩:=hU x hx
 obtain ⟨q,hq,hQ1,hQ2⟩:=positive_min (r/2) (s/2) (div_pos _ _ hr (by grind)) (div_pos _ _ hs (by grind))
 let b:Ball D U:=⟨x,q,hq,fun y hy=>hS y (by grind)⟩
 obtain ⟨eps,hp,hLim⟩:=positive_null_from_sup sup
 have hE:Lim eps 0:=hLim
 let P:=fun n=>squareAll A (n+1)
 let h:=fun n=>square_open_dense D U hU A hA (n+1)
 let B:=nestedBalls D U P h eps hp b
 have hs1:∀n y,D.d (B (n+1)).x y≤(B (n+1)).r→D.d (B n).x y≤(B n).r:=fun n=>(nested_step D U P h eps hp b n).1
 have hs2:∀n y,D.d (B (n+1)).x y≤(B (n+1)).r→P n y:=fun n=>(nested_step D U P h eps hp b n).2.1
 have hs3:∀n,(B (n+1)).r≤eps n:=fun n=>(nested_step D U P h eps hp b n).2.2
 obtain ⟨y,hy⟩:=limit_nested D U B hs1 eps hE hs3
 have h0:=hy 0
 change D.d x y≤q at h0
 refine ⟨y,b.inside y h0,?_,by grind⟩
 intro i j
 let N:=max i j
 have hP:=hs2 N y (hy (N+1))
 exact hP i (by dsimp[N];omega) j (by dsimp[N];omega)
#print axioms positive_min
#print axioms open_inter
#print axioms on_inter_open
#print axioms on_inter_dense
#print axioms finite_open_dense
#print axioms square_open_dense
#print axioms step_exists
#print axioms nested_step
#print axioms nested_all_general
#print axioms limit_nested
#print axioms baire_on
end PeelingBaire

