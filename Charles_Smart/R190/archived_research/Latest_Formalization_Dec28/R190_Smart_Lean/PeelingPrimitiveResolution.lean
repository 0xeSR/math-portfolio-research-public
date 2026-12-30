import PeelingActualOpen
import PeelingRadialActual
import PeelingFiniteLaw
namespace PeelingPrimitiveResolution
open Lean.Grind PeelingTaylor PeelingProfiles PeelingResidual PeelingLaws PeelingBaire PeelingActualOpen PeelingBiasActual PeelingRadialActual PeelingOscillation SandpileWalk SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K X G C Law:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K][DecidableLE K]
structure PrimitiveData (K X F C:Type)[Field K][LE K][LT K] where
 code:Nat→C
 scale:Nat→K
 scalePos:∀k,0<scale k
 admissibleScale:K→Prop
 eta:Nat→K
 rate:Nat→K
 H:F→X→K
 B:C→X→K
 pert:F→C→K→Nat→F
 Pr:F→Nat→Bool→((X→K)→Prop)→K
 J:F→F→Nat→Bool→(((X→K)×(X→K))→Prop)→K
 marginal1:∀f g m b P,J f g m b (fun uv=>P uv.1)=Pr f m b P
 marginal2:∀f g m b P,J f g m b (fun uv=>P uv.2)=Pr g m b P
 intersect:∀f g m b P Q,J f g m b P+J f g m b Q-1≤J f g m b (fun uv=>P uv∧Q uv)
 mono:∀f g m b P Q,(∀uv,P uv→Q uv)→J f g m b P≤J f g m b Q
structure ActualInputs (D:PrimitiveData K X G C)(dist:G→G→K) where
 etaLim:Lim D.eta 0
 rateLim:Lim D.rate 0
 rationalScale:∀L:Nat,0<L→D.admissibleScale ((n (K:=K) L)⁻¹)
 amplitude:∀f i,∃a0 M C0:K,0<a0∧0≤M∧0≤C0∧∀a,0<a→a<a0→
   (∀N,dist f (D.pert f (D.code i) a N)≤M*a)∧
   (∀e,0<e→Ev (fun N=>Close (fun x=>D.H f x-D.H (D.pert f (D.code i) a N) x)
     (fun x=>a*a*D.B (D.code i) x) (a*a*(C0*a+e))))
 lln:∀f e δ,0<e→0<δ→Ev (fun m=>∀b,1-δ<D.Pr f m b (fun u=>Close u (D.H f) e))
 coupling:∀f i a m δ,0<a→0<δ→Ev (fun N=>∀b,1-δ<D.J f (D.pert f (D.code i) a N) m b
    (fun uv=>Close uv.2 uv.1 (D.rate m)))
 countApprox:∀f m b i k a (eps:Nat→K),(∀n,0<eps n)→(∀n,eps (n+1)≤eps n)→∀t:K,
   t<D.Pr f m b (fun u=>∃n,GapEvent (D.H f) (D.B (D.code i)) a (D.scale k) (eps n) u)→
   ∃n,t<D.Pr f m b (GapEvent (D.H f) (D.B (D.code i)) a (D.scale k) (eps n))
 centerCont:∀f e,0<e→∃r:K,0<r∧∀g,dist f g<r→Close (D.H f) (D.H g) e
 tvCont:∀f m e,0<e→∃r:K,0<r∧∀g,dist f g<r→∀b P,AbsLE (D.Pr f m b P-D.Pr g m b P) e
theorem primitive_small_amplitude (D:PrimitiveData K X G C)(dist:G→G→K)(I:ActualInputs D dist)
 (sup:SupExists (K:=K))(f:G)(i:Nat)(r:K)(k:Nat)(hr:0<r):
 ∃a,0<a∧a<D.scale k∧D.admissibleScale a∧
 (∀N,dist f (D.pert f (D.code i) a N)<r)∧
 ∃N0,∀N,N0≤N→Close (fun x=>D.H f x-D.H (D.pert f (D.code i) a N) x)
    (fun x=>a*a*D.B (D.code i) x) (2*(a*a)*D.scale k/5):=by
 obtain ⟨a0,M,C0,ha0,hM,hC,hA⟩:=I.amplitude f i
 obtain ⟨tol,htol,hT1,hT2⟩:=positive_min a0 (D.scale k) ha0 (D.scalePos k)
 obtain ⟨L,hL,hS⟩:=small_positive_scale sup 1 M 1 C0 tol r (by grind) hM (by grind) hC htol hr
 let a:K:=(n L)⁻¹
 change 0<a∧a<tol∧2*a*M<1∧2*a*M<r∧1*C0*a<tol/5 at hS
 have hA0:a<a0:=by grind
 obtain ⟨hNear,hLim⟩:=hA a hS.1 hA0
 obtain ⟨N0,hN0⟩:=hLim (D.scale k/5) (div_pos _ _ (D.scalePos k) (by grind))
 refine ⟨a,hS.1,by grind,I.rationalScale L hL,?_,N0,?_⟩
 · intro N
   have h:=hNear N
   have hP:=OrderedRing.mul_nonneg (show 0≤a by grind) hM
   grind
 · intro N hN x
   have h:=hN0 N hN x
   have hC':C0*a+D.scale k/5≤2*D.scale k/5:=by grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hC' (show 0≤a*a from OrderedRing.mul_nonneg (by grind) (by grind))
   grind
def skeleton (D:PrimitiveData K X G C)(dist:G→G→K)(I:ActualInputs D dist)(sup:SupExists (K:=K)):ResidualData K X G C where
 Open:=fun _=>True
 Near:=fun f g r=>dist f g<r
 Dense:=fun _=>True
 denseFromBalls:=fun _ _=>trivial
 baire:=fun _ _ _=>trivial
 code:=D.code
 scale:=D.scale
 scalePos:=D.scalePos
 admissibleScale:=D.admissibleScale
 eta:=D.eta
 rate:=D.rate
 H:=D.H
 B:=D.B
 pert:=D.pert
 Pr:=D.Pr
 J:=D.J
 marginal1:=D.marginal1
 marginal2:=D.marginal2
 intersect:=D.intersect
 mono:=D.mono
 openGood:=fun _ _=>trivial
 smallAmplitude:=primitive_small_amplitude D dist I sup
 fixedLLN:=by
   intro f a k ha
   have hS:=OrderedRing.mul_pos (OrderedRing.mul_pos ha ha) (D.scalePos k)
   obtain ⟨N,hN⟩:=I.etaLim (a*a*D.scale k/2) (div_pos _ _ hS (by grind))
   obtain ⟨M,hM⟩:=I.rateLim (a*a*D.scale k/10) (div_pos _ _ hS (by grind))
   obtain ⟨J,hJ⟩:=I.lln f (a*a*D.scale k/5) (D.scale k/3) (div_pos _ _ hS (by grind)) (div_pos _ _ (D.scalePos k) (by grind))
   let m:=max k (max N (max M J))
   refine ⟨m,by dsimp[m];omega,?_,?_,hJ m (by dsimp[m];omega)⟩
   · have h:=(hN m (by dsimp[m];omega)).2
     grind
   · have h:=(hM m (by dsimp[m];omega)).2
     grind
 fixedCoupling:=by
   intro f i a m k ha hRate
   obtain ⟨N,hN⟩:=I.coupling f i a m (D.scale k/3) ha (div_pos _ _ (D.scalePos k) (by grind))
   refine ⟨N,?_⟩
   intro N' b hN'
   have hM:=D.mono f (D.pert f (D.code i) a N') m b (fun uv=>Close uv.2 uv.1 (D.rate m))
      (fun uv=>Close uv.2 uv.1 (a*a*D.scale k/5)) (by
       intro uv hu x
       have h:=hu x
       grind)
   exact Std.lt_of_lt_of_le (hN N' hN' b) hM
def Lift (U:G→Prop)(P:Subtype U→Prop)(x:G):Prop:=∃h:U x,P ⟨x,h⟩
variable (M:MetricData K G)(U:G→Prop)
def distOn (f g:Subtype U):K:=M.d f.val g.val
def actualData (hU:PeelingBaire.Open M U)(sup:SupExists (K:=K))(D:PrimitiveData K X (Subtype U) C)
 (I:ActualInputs D (distOn M U))(eps:Nat→K)(he:∀n,0<eps n)(hDec:∀n,eps (n+1)≤eps n)(hLim:Lim eps 0):
 ResidualData K X (Subtype U) C :=
 let S:=skeleton D (distOn M U) I sup
 { S with
   Open:=fun P=>PeelingBaire.Open M (Lift U P)
   Dense:=fun P=>DenseOn M U (Lift U P)
   denseFromBalls:=by
     intro P h x hx r hr
     obtain ⟨g,hg,hP⟩:=h ⟨x,hx⟩ r hr
     exact ⟨g.val,g.property,⟨g.property,hP⟩,hg⟩
   baire:=by
     intro A hO hD
     have hA:∀i j,OpenOn M U (Lift U (A i j))∧DenseOn M U (Lift U (A i j)):=by
       intro i j
       exact ⟨open_inter M U (Lift U (A i j)) hU (hO i j),hD i j⟩
     have hDense:=baire_on M sup U hU (fun i j=>Lift U (A i j)) hA
     intro x hx r hr
     obtain ⟨y,hy,hY,hxy⟩:=hDense x hx r hr
     refine ⟨y,hy,⟨hy,?_⟩,hxy⟩
     intro i j
     obtain ⟨h',hP⟩:=hY i j
     exact hP
   openGood:=by
     intro i k x hx
     obtain ⟨hX,hE⟩:=hx
     have hEvent:event S i k ⟨x,hX⟩:=hE
     have hNear:NearMonotone S:=by intro f g r s h h';change distOn M U f g<r at h';change distOn M U f g<s;grind
     obtain ⟨r,hr,hR⟩:=actual_open_event S I.countApprox eps he hDec hLim hNear I.centerCont I.tvCont i k ⟨x,hX⟩ hEvent
     obtain ⟨s,hs,hS⟩:=hU x hX
     obtain ⟨a,ha,hA,hB⟩:=positive_min r s hr hs
     refine ⟨a,ha,?_⟩
     intro y hy
     have hY:=hS y (by grind)
     refine ⟨hY,?_⟩
     have hEvent':=hR ⟨y,hY⟩ (by change M.d x y<r;grind)
     exact hEvent'
 }
theorem residual_obstruction_actual (hU:PeelingBaire.Open M U)(sup:SupExists (K:=K))(D:PrimitiveData K X (Subtype U) C)
 (I:ActualInputs D (distOn M U))(eps:Nat→K)(he:∀n,0<eps n)(hDec:∀n,eps (n+1)≤eps n)(hLim:Lim eps 0)
 (hScale:Lim D.scale 0)(hEta:∀m,0≤D.eta m)
 (P Q:X→K)(i j:Nat→Nat)(hP:UniformLim (fun n=>D.B (D.code (i n))) P)
 (hQ:UniformLim (fun n=>D.B (D.code (j n))) Q)
 (x y:X)(hx:0<P x)(hy:P y=0)(hQy:0<Q y)
 (A:PositiveWitness (actualData M U hU sup D I eps he hDec hLim))(W:WeakLawData K Law):
 let S:=actualData M U hU sup D I eps he hDec hLim
 DenseOn M U (Lift U (fun f=>∀i k,event S i k f))∧
 ∀f,(∀i k,event S i k f)→∀(mode:Bool)(b:Nat→K)(L:X→Law),
 (∀z,W.weak (fun n=>Coord S f mode n (b n) z) (L z))→∀z,L z=W.dirac 0:=
 residual_obstruction (actualData M U hU sup D I eps he hDec hLim) hScale hEta P Q i j hP hQ x y hx hy hQy A W
#print axioms primitive_small_amplitude
#print axioms residual_obstruction_actual
end PeelingPrimitiveResolution

