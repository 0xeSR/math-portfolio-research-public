import PeelingLaws
namespace PeelingObservations
open Lean.Grind PeelingProfiles PeelingTaylor PeelingResidual PeelingLaws
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K X Y F C Law:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
structure Observation (K X Y:Type)[Field K][LE K] where
 T:(X→K)→Y→K
 sub:∀u v,T (fun x=>u x-v x)=fun y=>T u y-T v y
 scale:∀a u,T (fun x=>a*u x)=fun y=>a*T u y
 contract:∀u v e,Close u v e→Close (T u) (T v) e
theorem observation_div (O:Observation K X Y)(u v:X→K)(a:K):
 O.T (fun x=>(u x-v x)/a)=fun y=>(O.T u y-O.T v y)/a:=by
 have he:(fun x=>(u x-v x)/a)=(fun x=>a⁻¹*(u x-v x)):=by funext x;grind
 rw[he,O.scale,O.sub]
 funext y
 grind
-- The projected experiment only changes coordinates and probabilities;
-- topology is unused here since the actual original density is already fixed.
def observedData (D:ResidualData K X F C)(O:Observation K X Y):ResidualData K Y F C where
 Open:=fun _=>True
 Near:=D.Near
 Dense:=fun _=>True
 denseFromBalls:=fun _ _=>trivial
 baire:=fun _ _ _=>trivial
 code:=D.code
 scale:=D.scale
 scalePos:=D.scalePos
 admissibleScale:=D.admissibleScale
 eta:=D.eta
 rate:=D.rate
 H:=fun f=>O.T (D.H f)
 B:=fun c=>O.T (D.B c)
 pert:=D.pert
 Pr:=fun f m b P=>D.Pr f m b (fun u=>P (O.T u))
 J:=fun f g m b P=>D.J f g m b (fun uv=>P (O.T uv.1,O.T uv.2))
 marginal1:=fun f g m b P=>D.marginal1 f g m b (fun u=>P (O.T u))
 marginal2:=fun f g m b P=>D.marginal2 f g m b (fun u=>P (O.T u))
 intersect:=fun f g m b P Q=>D.intersect f g m b _ _
 mono:=fun f g m b P Q h=>D.mono f g m b _ _ (fun uv hu=>h (O.T uv.1,O.T uv.2) hu)
 openGood:=fun _ _=>trivial
 smallAmplitude:=by
   intro f i r k hr
   obtain ⟨a,ha,hak,had,hN,N0,hBias⟩:=D.smallAmplitude f i r k hr
   refine ⟨a,ha,hak,had,hN,N0,?_⟩
   intro N hN'
   have h:=O.contract _ _ _ (hBias N hN')
   rw[O.sub,O.scale] at h
   exact h
 fixedLLN:=by
   intro f a k ha
   obtain ⟨m,hm,hEta,hRate,hLLN⟩:=D.fixedLLN f a k ha
   refine ⟨m,hm,hEta,hRate,?_⟩
   intro b
   have hM:=pr_mono D f m b (fun u=>Close u (D.H f) (a*a*D.scale k/5))
      (fun u=>Close (O.T u) (O.T (D.H f)) (a*a*D.scale k/5))
      (fun u hu=>O.contract _ _ _ hu)
   exact Std.lt_of_lt_of_le (hLLN b) hM
 fixedCoupling:=by
   intro f i a m k ha hRate
   obtain ⟨N,hN⟩:=D.fixedCoupling f i a m k ha hRate
   refine ⟨N,?_⟩
   intro j b hj
   have hM:=D.mono f (D.pert f (D.code i) a j) m b
      (fun uv=>Close uv.2 uv.1 (a*a*D.scale k/5))
      (fun uv=>Close (O.T uv.2) (O.T uv.1) (a*a*D.scale k/5))
      (fun uv h=>O.contract _ _ _ h)
   exact Std.lt_of_lt_of_le (hN j b hj) hM
def observedRealization (D:ResidualData K X F C)(O:Observation K X Y)(f:F)(B:X→K)(R:Realization D f B):
 Realization (observedData D O) f (O.T B) where
 m:=R.m
 a:=R.a
 inc:=R.inc
 dec:=R.dec
 apos:=R.apos
 aLim:=R.aLim
 etaLim:=R.etaLim
 conv:=by
   intro e δ he hδ
   obtain ⟨N,hN⟩:=R.conv e δ he hδ
   refine ⟨N,?_⟩
   intro n hn mode
   have h:=hN n hn mode
   have hM:=pr_mono D f (R.m n) mode
      (fun u=>Close (fun x=>(u x-D.H f x)/(R.a n*R.a n)) B e)
      (fun u=>Close (fun y=>(O.T u y-O.T (D.H f) y)/(R.a n*R.a n)) (O.T B) e)
      (fun u hu=>by
        have h:=O.contract _ _ _ hu
        rw[observation_div] at h
        exact h)
   exact Std.lt_of_lt_of_le h hM
theorem observedWitness (D:ResidualData K X F C)(O:Observation K X Y)(A:PositiveWitness D):
 PositiveWitness (observedData D O):=by
 intro f m b P h
 obtain ⟨u,hu⟩:=A f m b (fun u=>P (O.T u)) h
 exact ⟨O.T u,hu⟩
def ObsCoord (D:ResidualData K X F C)(O:Observation K X Y)(f:F)(mode:Bool)(m:Nat)(b:K)(y:Y)(P:K→Prop):K:=
 D.Pr f m mode (fun u=>P (O.T (fun x=>b*(u x-D.H f x)) y))
theorem obsCoord_eq (D:ResidualData K X F C)(O:Observation K X Y)(f:F)(mode:Bool)(m:Nat)(b:K)(y:Y)(P:K→Prop):
 ObsCoord D O f mode m b y P=Coord (observedData D O) f mode m b y P:=by
 unfold ObsCoord Coord observedData
 have he:(fun u=>P (O.T (fun x=>b*(u x-D.H f x)) y))=(fun u=>P (b*(O.T u y-O.T (D.H f) y))):=by
   funext u
   rw[O.scale,O.sub]
 rw[he]
theorem no_nonzero_full_observation (D:ResidualData K X F C)(O:Observation K X Y)(f:F)(mode:Bool)(b:Nat→K)(P Q:X→K)
 (RP:Realization D f P)(RQ:Realization D f Q)(Selected:Y→Prop)(x y:Y)
 (hx:Selected x)(hy:Selected y)(hPx:0<O.T P x)(hPy:O.T P y=0)(hQy:0<O.T Q y)
 (A:PositiveWitness D)(W:WeakLawData K Law)(L:Y→Law)
 (hLaw:∀z,Selected z→W.weak (fun n=>ObsCoord D O f mode n (b n) z) (L z)):
 ∀z,Selected z→L z=W.dirac 0:=by
 have hL:∀z,Selected z→W.weak (fun n=>Coord (observedData D O) f mode n (b n) z) (L z):=by
   intro z hz
   have h:=hLaw z hz
   have he:(fun n=>ObsCoord D O f mode n (b n) z)=(fun n=>Coord (observedData D O) f mode n (b n) z):=by
     funext n P
     exact obsCoord_eq D O f mode n (b n) z P
   rwa[he] at h
 exact no_nonzero_full_marginal (observedData D O) f mode b (O.T P) (O.T Q)
    (observedRealization D O f P RP) (observedRealization D O f Q RQ) Selected x y hx hy hPx hPy hQy
    (observedWitness D O A) W L hL
#print axioms observation_div
#print axioms observedWitness
#print axioms obsCoord_eq
#print axioms no_nonzero_full_observation
end PeelingObservations

