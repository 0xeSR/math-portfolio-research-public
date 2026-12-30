import PeelingInterlace
namespace PeelingResidual
open Lean.Grind PeelingInterlace
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def Close {X:Type} (u v:X→K)(a:K):Prop:=∀x,-a≤u x-v x∧u x-v x≤a
theorem normalized_error {X:Type} (old new H Hnew B:X→K)(s tol:K)(hs:0<s)(ht:0<tol)
    (h1:Close old H (s*tol/5))(h2:Close new old (s*tol/5))
    (h3:Close (fun x=>H x-Hnew x) (fun x=>s*B x) (2*s*tol/5)):
    ∀x,-s*tol < new x-Hnew x-s*B x∧new x-Hnew x-s*B x<s*tol :=by
  intro x
  exact dense_coupling_estimate (new x-Hnew x) (old x) (new x) (H x) (Hnew x) (B x) s tol hs ht rfl (h1 x) (h2 x) (h3 x)
theorem both_conventions (p q tol:K)(ht:0<tol)
    (hp:1-tol/3<p)(hq:1-tol/3<q) (r:K)(hu:p+q-1≤r):
    1-tol<r:=by grind

def StrictClose {X:Type} (u v:X→K)(a:K):Prop:=∀x,-a<u x-v x∧u x-v x<a
def GoodEvent {X:Type}(H B:X→K)(a tol:K)(u:X→K):Prop:=
  ∃gap:K,0<gap∧∀x,-(a*a*tol-gap)≤u x-H x-a*a*B x∧u x-H x-a*a*B x≤a*a*tol-gap
structure ResidualData (K X F C:Type)[Field K][LE K][LT K] where
  Open:(F→Prop)→Prop
  Near:F→F→K→Prop
  Dense:(F→Prop)→Prop
  denseFromBalls:∀A:F→Prop,(∀f r,0<r→∃g,Near f g r∧A g)→Dense A
  baire:∀A:Nat→Nat→F→Prop,(∀i k,Open (A i k))→(∀i k,Dense (A i k))→Dense (fun f=>∀i k,A i k f)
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
  openGood:∀i k,Open (fun f=>∃m a,k≤m∧0<a∧a<scale k∧admissibleScale a∧eta m<a*a*scale k∧
       (∀b,1-scale k<Pr f m b (GoodEvent (H f) (B (code i)) a (scale k))))
  smallAmplitude:∀f i r k,0<r→∃a,0<a∧a<scale k∧admissibleScale a∧
       (∀N,Near f (pert f (code i) a N) r)∧
       ∃N0,∀N,N0≤N→Close (fun x=>H f x-H (pert f (code i) a N) x)
                    (fun x=>a*a*B (code i) x) (2*(a*a)*scale k/5)
  fixedLLN:∀f a k,0<a→∃m,k≤m∧eta m<a*a*scale k∧rate m<a*a*scale k/5∧
       (∀b,1-scale k/3<Pr f m b (fun u=>Close u (H f) (a*a*scale k/5)))
  fixedCoupling:∀f i a m k,0<a→rate m<a*a*scale k/5→
       ∃N1,∀N b,N1≤N→1-scale k/3<J f (pert f (code i) a N) m b
          (fun uv=>Close uv.2 uv.1 (a*a*scale k/5))
def event {X F C:Type}(D:ResidualData K X F C)(i k:Nat)(f:F):Prop:=
  ∃m a,k≤m∧0<a∧a<D.scale k∧D.admissibleScale a∧D.eta m<a*a*D.scale k∧
      (∀b,1-D.scale k<D.Pr f m b (GoodEvent (D.H f) (D.B (D.code i)) a (D.scale k)))
theorem dense_event {X F C:Type}(D:ResidualData K X F C)(i k:Nat):D.Dense (event D i k):=by
  apply D.denseFromBalls
  intro f r hr
  obtain ⟨a,ha,hal,had,hn,N0,hbias⟩:=D.smallAmplitude f i r k hr
  obtain ⟨m,hm,he,hrate,hLLN⟩:=D.fixedLLN f a k ha
  obtain ⟨N1,hC⟩:=D.fixedCoupling f i a m k ha hrate
  let N:=max N0 N1
  have h0:N0≤N:=by omega
  have h1:N1≤N:=by omega
  let g:=D.pert f (D.code i) a N
  refine ⟨g,hn N,m,a,hm,ha,hal,had,he,?_⟩
  intro b
  let P:((X→K)×(X→K))→Prop:=fun uv=>Close uv.1 (D.H f) (a*a*D.scale k/5)
  let Q:((X→K)×(X→K))→Prop:=fun uv=>Close uv.2 uv.1 (a*a*D.scale k/5)
  let R:((X→K)×(X→K))→Prop:=fun uv=>GoodEvent (D.H g) (D.B (D.code i)) a (D.scale k) uv.2
  have p:1-D.scale k/3<D.J f g m b P:=by
    change 1-D.scale k/3<D.J f g m b (fun uv=>Close uv.1 (D.H f) (a*a*D.scale k/5))
    rw [D.marginal1 f g m b (fun u=>Close u (D.H f) (a*a*D.scale k/5))]
    exact hLLN b
  have q:1-D.scale k/3<D.J f g m b Q:=hC N b h1
  have H:=D.intersect f g m b P Q
  have I:=both_conventions (D.J f g m b P) (D.J f g m b Q) (D.scale k) (D.scalePos k) p q _ H
  have M:=D.mono f g m b (fun uv=>P uv∧Q uv) R (by
      intro uv huv
      have hs:0<a*a:=OrderedRing.mul_pos ha ha
      have ht:=OrderedRing.mul_pos hs (D.scalePos k)
      refine ⟨a*a*D.scale k/5,by grind,?_⟩
      intro x
      have E:=three_errors (a*a*D.scale k/5) (a*a*D.scale k/5) (2*(a*a)*D.scale k/5)
          (uv.1 x-D.H f x) (uv.2 x-uv.1 x) (D.H f x-D.H g x-a*a*D.B (D.code i) x)
          (huv.1 x) (huv.2 x) (hbias N h0 x)
      grind)
  have final:1-D.scale k<D.J f g m b R:=by grind
  change 1-D.scale k<D.J f g m b (fun uv=>GoodEvent (D.H g) (D.B (D.code i)) a (D.scale k) uv.2) at final
  rw [D.marginal2 f g m b (GoodEvent (D.H g) (D.B (D.code i)) a (D.scale k))] at final
  exact final
theorem dense_residual {X F C:Type}(D:ResidualData K X F C):
    D.Dense (fun f=>∀i k,event D i k f):=
  D.baire (event D) (D.openGood) (dense_event D)
end PeelingResidual
#print axioms PeelingResidual.normalized_error
#print axioms PeelingResidual.both_conventions
#print axioms PeelingResidual.dense_event
#print axioms PeelingResidual.dense_residual
