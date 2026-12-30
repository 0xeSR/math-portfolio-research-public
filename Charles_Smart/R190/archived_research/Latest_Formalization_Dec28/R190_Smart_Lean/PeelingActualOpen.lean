import PeelingBaire
import PeelingLaws
namespace PeelingActualOpen
open Lean.Grind PeelingProfiles PeelingTaylor PeelingResidual PeelingLaws PeelingBaire SmartRealCompactness SmartMatrixLimit
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K X F C:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K][DecidableLE K]
def GapEvent (H B:X→K)(a tol g:K)(u:X→K):Prop:=
 ∀x,-(a*a*tol-g)≤u x-H x-a*a*B x∧u x-H x-a*a*B x≤a*a*tol-g
theorem gap_antitone (H B:X→K)(a tol g h:K)(hgh:h≤g)(u:X→K):
 GapEvent H B a tol g u→GapEvent H B a tol h u:=by
 intro hp x
 have hh:=hp x
 grind
theorem gap_union (H B:X→K)(a tol:K)(eps:Nat→K)(he:∀n,0<eps n)(hLim:Lim eps 0):
 GoodEvent H B a tol=(fun u=>∃n,GapEvent H B a tol (eps n) u):=by
 funext u
 apply propext
 constructor
 · intro h
   obtain ⟨g,hg,hG⟩:=h
   obtain ⟨N,hN⟩:=hLim g hg
   have hE:=hN N (by omega)
   have hE':eps N≤g:=by unfold AbsLE at hE;grind
   exact ⟨N,gap_antitone H B a tol g (eps N) hE' u hG⟩
 · intro h
   obtain ⟨N,hN⟩:=h
   exact ⟨eps N,he N,hN⟩
def CountableApprox (D:ResidualData K X F C):Prop:=
 ∀f m b (i k:Nat)(a:K)(eps:Nat→K),(∀n,0<eps n)→(∀n,eps (n+1)≤eps n)→∀t:K,
 t<D.Pr f m b (fun u=>∃n,GapEvent (D.H f) (D.B (D.code i)) a (D.scale k) (eps n) u)→∃n,t<D.Pr f m b (GapEvent (D.H f) (D.B (D.code i)) a (D.scale k) (eps n))
theorem gap_probability_witness (D:ResidualData K X F C)(A:CountableApprox D)
 (eps:Nat→K)(hp:∀n,0<eps n)(hDec:∀n,eps (n+1)≤eps n)(hLim:Lim eps 0)
 (f:F)(m:Nat)(b:Bool)(i k:Nat)(a t:K)
 (h:t<D.Pr f m b (GoodEvent (D.H f) (D.B (D.code i)) a (D.scale k))):
 ∃g:K,0<g∧t<D.Pr f m b (GapEvent (D.H f) (D.B (D.code i)) a (D.scale k) g):=by
 rw[gap_union _ _ _ _ eps hp hLim] at h
 obtain ⟨n,hN⟩:=A f m b i k a eps hp hDec t h
 exact ⟨eps n,hp n,hN⟩
theorem gap_shift (H H' B:X→K)(a tol g r:K)(hr:0<r)(hgr:2*r≤g)
 (hH:Close H H' r)(u:X→K)(hu:GapEvent H B a tol g u):
 GoodEvent H' B a tol u:=by
 refine ⟨r,hr,?_⟩
 intro x
 have h1:=hH x
 have h2:=hu x
 grind
def NearMonotone (D:ResidualData K X F C):Prop:=∀f g r s,r≤s→D.Near f g r→D.Near f g s
def CenterContinuous (D:ResidualData K X F C):Prop:=
 ∀f e,0<e→∃r:K,0<r∧∀g,D.Near f g r→Close (D.H f) (D.H g) e
def SampleTVContinuous (D:ResidualData K X F C):Prop:=
 ∀f m e,0<e→∃r:K,0<r∧∀g,D.Near f g r→∀b P,AbsLE (D.Pr f m b P-D.Pr g m b P) e
theorem actual_open_event (D:ResidualData K X F C)(A:CountableApprox D)
 (eps:Nat→K)(hp:∀n,0<eps n)(hDec:∀n,eps (n+1)≤eps n)(hLim:Lim eps 0)
 (hNear:NearMonotone D)(hCenter:CenterContinuous D)(hTV:SampleTVContinuous D)
 (i k:Nat)(f:F)(hf:event D i k f):
 ∃r:K,0<r∧∀g,D.Near f g r→event D i k g:=by
 obtain ⟨m,a,hm,ha,hak,hAd,hEta,hGood⟩:=hf
 let t:=1-D.scale k
 let H:=D.H f
 let B:=D.B (D.code i)
 obtain ⟨u,hu,huP⟩:=gap_probability_witness D A eps hp hDec hLim f m false i k a t (hGood false)
 obtain ⟨v,hv,hvP⟩:=gap_probability_witness D A eps hp hDec hLim f m true i k a t (hGood true)
 obtain ⟨e,he,heU,heV⟩:=positive_min (u/2) (v/2) (div_pos _ _ hu (by grind)) (div_pos _ _ hv (by grind))
 let sU:K:=(D.Pr f m false (GapEvent H B a (D.scale k) u)-t)/2
 let sV:K:=(D.Pr f m true (GapEvent H B a (D.scale k) v)-t)/2
 have hSU:0<sU:=div_pos _ _ (by grind) (by grind)
 have hSV:0<sV:=div_pos _ _ (by grind) (by grind)
 obtain ⟨s,hs,hsU,hsV⟩:=positive_min sU sV hSU hSV
 obtain ⟨r,hr,hR⟩:=hCenter f e he
 obtain ⟨q,hq,hQ⟩:=hTV f m s hs
 obtain ⟨R,hRp,hRr,hRq⟩:=positive_min r q hr hq
 refine ⟨R,hRp,?_⟩
 intro g hg
 have hC:=hR g (hNear f g R r hRr hg)
 have hTV':=hQ g (hNear f g R q hRq hg)
 refine ⟨m,a,hm,ha,hak,hAd,hEta,?_⟩
 intro b
 cases b with
 |false=>
   have h1:=hTV' false (GapEvent H B a (D.scale k) u)
   have h2:=pr_mono D g m false (GapEvent H B a (D.scale k) u) (GoodEvent (D.H g) B a (D.scale k))
      (fun z hz=>gap_shift H (D.H g) B a (D.scale k) u e he (by grind) hC z hz)
   unfold sU at hsU
   unfold AbsLE at h1
   change t<D.Pr g m false (GoodEvent (D.H g) B a (D.scale k))
   grind
 |true=>
   have h1:=hTV' true (GapEvent H B a (D.scale k) v)
   have h2:=pr_mono D g m true (GapEvent H B a (D.scale k) v) (GoodEvent (D.H g) B a (D.scale k))
      (fun z hz=>gap_shift H (D.H g) B a (D.scale k) v e he (by grind) hC z hz)
   unfold sV at hsV
   unfold AbsLE at h1
   change t<D.Pr g m true (GoodEvent (D.H g) B a (D.scale k))
   grind
theorem fixed_LLN_quantifiers (D:ResidualData K X F C)(hEta:Lim D.eta 0)(hRate:Lim D.rate 0)
 (hLLN:∀f e δ,0<e→0<δ→Ev (fun m=>∀b,1-δ<D.Pr f m b (fun u=>Close u (D.H f) e)))
 (f:F)(a:K)(k:Nat)(ha:0<a):
 ∃m,k≤m∧D.eta m<a*a*D.scale k∧D.rate m<a*a*D.scale k/5∧
 (∀b,1-D.scale k/3<D.Pr f m b (fun u=>Close u (D.H f) (a*a*D.scale k/5))):=by
 have hS:=OrderedRing.mul_pos (OrderedRing.mul_pos ha ha) (D.scalePos k)
 obtain ⟨N,hN⟩:=hEta (a*a*D.scale k/2) (div_pos _ _ hS (by grind))
 obtain ⟨M,hM⟩:=hRate (a*a*D.scale k/10) (div_pos _ _ hS (by grind))
 obtain ⟨J,hJ⟩:=hLLN f (a*a*D.scale k/5) (D.scale k/3) (div_pos _ _ hS (by grind)) (div_pos _ _ (D.scalePos k) (by grind))
 let m:=max k (max N (max M J))
 refine ⟨m,by dsimp[m];omega,?_,?_,hJ m (by dsimp[m];omega)⟩
 · have h:=(hN m (by dsimp[m];omega)).2
   grind
 · have h:=(hM m (by dsimp[m];omega)).2
   grind
#print axioms gap_antitone
#print axioms gap_union
#print axioms gap_probability_witness
#print axioms gap_shift
#print axioms actual_open_event
#print axioms fixed_LLN_quantifiers
end PeelingActualOpen

