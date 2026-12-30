import SmartQ14Algebra
import R185SternCDF_Existence
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R185SternCurveBridge
open Lean.Grind R185SternLimit SmartQ14Algebra
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K:=Semiring.natCast
def sternCurve (G:K→K)(t:K):K×K:=(4*sternFrac G t-6*sternFrac G (t/2),6*sternFrac G (t/2)-2*sternFrac G t)
theorem stern_curve_bridge (G:K→K)(hB:Bounded G)(h1:G 1=1/2)
 (hG:∀x,3*G x=G (2*x)+G (2*x-1)+G (2*x-2)):IsIntervalCurve (sternCurve G):=by
 have hF:∀t:K,0≤t→t≤1→sternCurve G t=curveFromG G t:=by
   intro t ht hT
   exact stern_two_values G hB h1 hG t ht hT
 refine ⟨?_,?_,?_⟩
 · rw[hF 1 (by grind) (by grind)]
   exact (curveOfG G hB.2.1 hB.2.2 h1 hG).one
 · intro t ht hT
   rw[hF _ (by grind) (by grind),hF t ht hT]
   unfold curveFromG mapL
   apply Prod.ext
   · have h:=hG (1+t/2)
     rw[show 2*(1+t/2)=2+t by grind,show 2+t-1=1+t by grind,show 2+t-2=t by grind,hB.2.2 _ (by grind : 2≤2+t)] at h
     grind
   · have h:=hG (t/2)
     rw[show 2*(t/2)=t by grind,hB.2.1 _ (by grind : t-1≤0),hB.2.1 _ (by grind : t-2≤0)] at h
     grind
 · intro t ht hT
   rw[hF _ (by grind) (by grind),hF t ht hT]
   unfold curveFromG mapR
   apply Prod.ext
   · have h:=hG (1+(1+t)/2)
     rw[show 2*(1+(1+t)/2)=3+t by grind,show 3+t-1=2+t by grind,show 3+t-2=1+t by grind,
       hB.2.2 _ (by grind : 2≤3+t),hB.2.2 _ (by grind : 2≤2+t)] at h
     grind
   · have h:=hG ((1+t)/2)
     rw[show 2*((1+t)/2)=1+t by grind,show 1+t-1=t by grind,show 1+t-2=t-1 by grind,
       hB.2.1 _ (by grind : t-1≤0)] at h
     grind
theorem actual_stern_curve_exists (harch:∀x:K,∃n:Nat,x<(n:K))(hc:SequentialComplete K):
 ∃G:K→K,Bounded G∧Mono G∧UniformContinuous G∧
  (∀x,SeqLimit (fun n=>cdfList (digitValues (K:=K) n) x) (G x))∧
  IsIntervalCurve (sternCurve G)∧
  (∀(a b:K)(_ha:0≤a)(_hab:a<b)(_hb:b≤1)(L:List (Hom K)),
    (L.map Hom.d).Nodup→(∀t∈L,t.cs.length≤t.d+1)→
    (∀t:K,a<t→t<b→evalPoly L (sternCurve G t).1 (sternCurve G t).2=0)→
    ∀t∈L,∀c∈t.cs,c=0):=by
 obtain ⟨G,hB,hM,hCont,h1,hEq,_⟩:=stern_cdf_exists harch hc
 have hCurve:=stern_curve_bridge G hB h1 hEq
 refine ⟨G,hB,hM,hCont,digit_cdf_same_limit harch hc G hB hEq,hCurve,?_⟩
 intro a b ha hab hb L hd hlen hz
 exact no_polynomial_interval_curve harch _ hCurve a b ha hab hb L hd hlen hz
#print axioms stern_curve_bridge
#print axioms actual_stern_curve_exists
end R185SternCurveBridge
