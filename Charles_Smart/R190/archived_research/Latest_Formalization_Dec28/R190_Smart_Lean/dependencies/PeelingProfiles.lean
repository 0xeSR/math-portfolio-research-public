import PeelingTaylor
namespace PeelingProfiles
open Lean.Grind PeelingResidual PeelingScaling PeelingTaylor
variable {K X F C:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def Ev (p:Nat→Prop):Prop:=∃N,∀n≥N,p n
def Lim (a:Nat→K)(b:K):Prop:=∀e:K,0<e→Ev (fun n=>AbsLE (a n-b) e)
def UniformLim (a:Nat→X→K)(b:X→K):Prop:=∀e:K,0<e→Ev (fun n=>Close (a n) b e)
theorem evAnd (p q:Nat→Prop)(hp:Ev p)(hq:Ev q):Ev (fun n=>p n∧q n):=by
 obtain ⟨N,hN⟩:=hp
 obtain ⟨M,hM⟩:=hq
 exact ⟨max N M,fun n hn=>⟨hN n (by omega),hM n (by omega)⟩⟩
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lim_subseq (a:Nat→K)(b:K)(i:Nat→Nat)(hi:∀n,n≤i n)(h:Lim a b):Lim (fun n=>a (i n)) b:=by
 intro e he
 obtain ⟨N,hN⟩:=h e he
 exact ⟨N,fun n hn=>hN (i n) (by have:=hi n;omega)⟩
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pr_mono (D:ResidualData K X F C)(f:F)(m:Nat)(b:Bool)(P Q:(X→K)→Prop)(h:∀u,P u→Q u):
 D.Pr f m b P≤D.Pr f m b Q:=by
 rw[←D.marginal2 f f m b P,←D.marginal2 f f m b Q]
 exact D.mono f f m b _ _ (fun uv hp=>h uv.2 hp)
structure Pick (D:ResidualData K X F C)(f:F)(code:Nat) where
 k:Nat
 m:Nat
 a:K
 k_le_m:k≤m
 apos:0<a
 asmall:a<D.scale k
 admissible:D.admissibleScale a
 eta:D.eta m<a*a*D.scale k
 good:∀b,1-D.scale k<D.Pr f m b (GoodEvent (D.H f) (D.B (D.code code)) a (D.scale k))
theorem pick_exists (D:ResidualData K X F C)(f:F)(hRes:∀i k,event D i k f)
 (hScale:Lim D.scale 0)(code n M:Nat)(δ:K)(hδ:0<δ):
 ∃p:Pick D f code,n≤p.k∧M≤p.m∧p.a<δ:=by
 obtain ⟨N,hN⟩:=hScale (δ/2) (div_pos _ _ hδ (by grind))
 let k:=max n (max M N)
 obtain ⟨m,a,hm,ha,hal,had,heta,hGood⟩:=hRes code k
 let p:Pick D f code:=⟨k,m,a,hm,ha,hal,had,heta,hGood⟩
 have hS:=hN k (by unfold k;omega)
 have hS2: D.scale k≤δ/2:=by have hh:=hS.2;grind
 exact ⟨p,by dsimp[p,k];omega,by dsimp[p,k];omega,by dsimp[p];grind⟩
noncomputable def picks (D:ResidualData K X F C)(f:F)(hRes:∀i k,event D i k f)
 (hScale:Lim D.scale 0)(codes:Nat→Nat):(n:Nat)→Pick D f (codes n)
 | 0=>Classical.choose (pick_exists D f hRes hScale (codes 0) 0 0 1 (by grind))
 | n+1=>
   let p:=picks D f hRes hScale codes n
   Classical.choose (pick_exists D f hRes hScale (codes (n+1)) (n+1) (p.m+1) p.a p.apos)
theorem picks_spec (D:ResidualData K X F C)(f:F)(hRes:∀i k,event D i k f)
 (hScale:Lim D.scale 0)(codes:Nat→Nat):
 let p:=picks D f hRes hScale codes
 (∀n,n≤(p n).k)∧(∀n,(p n).m<(p (n+1)).m∧(p (n+1)).a<(p n).a):=by
 dsimp
 let p:=picks D f hRes hScale codes
 constructor
 · intro n
   cases n with
   | zero=>omega
   | succ n=>
     let q:=p n
     exact (Classical.choose_spec (pick_exists D f hRes hScale (codes (n+1)) (n+1) (q.m+1) q.a q.apos)).1
 · intro n
   let q:=p n
   have h:=Classical.choose_spec (pick_exists D f hRes hScale (codes (n+1)) (n+1) (q.m+1) q.a q.apos)
   exact ⟨by exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (p n).m) h.2.1,h.2.2⟩
def ConvProfile (D:ResidualData K X F C)(f:F)(m:Nat→Nat)(a:Nat→K)(B:X→K):Prop:=
 ∀e δ:K,0<e→0<δ→Ev (fun n=>∀b,1-δ<D.Pr f (m n) b
   (fun u=>Close (fun x=>(u x-D.H f x)/(a n*a n)) B e))
structure Realization (D:ResidualData K X F C)(f:F)(B:X→K) where
 m:Nat→Nat
 a:Nat→K
 inc:∀n,m n<m (n+1)
 dec:∀n,a (n+1)<a n
 apos:∀n,0<a n
 aLim:Lim a 0
 etaLim:Lim (fun n=>D.eta (m n)/(a n*a n)) 0
 conv:ConvProfile D f m a B
theorem normalized_good (D:ResidualData K X F C)(f:F)(code:Nat)(p:Pick D f code)(u:X→K)
 (h:GoodEvent (D.H f) (D.B (D.code code)) p.a (D.scale p.k) u):
 Close (fun x=>(u x-D.H f x)/(p.a*p.a)) (D.B (D.code code)) (D.scale p.k):=by
 obtain ⟨gap,hgap,h⟩:=h
 intro x
 have h0:=h x
 have hp:0<p.a*p.a:=OrderedRing.mul_pos p.apos p.apos
 have hInv:0<(p.a*p.a)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp
 have hc:p.a*p.a*(p.a*p.a)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h0.1 (show 0≤(p.a*p.a)⁻¹ by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h0.2 (show 0≤(p.a*p.a)⁻¹ by grind)
 have h3:=OrderedRing.mul_nonneg (show 0≤gap by grind) (show 0≤(p.a*p.a)⁻¹ by grind)
 have hLeft:(u x-D.H f x-p.a*p.a*D.B (D.code code) x)*(p.a*p.a)⁻¹=(u x-D.H f x)/(p.a*p.a)-D.B (D.code code) x:=by grind
 have hRight:(p.a*p.a*D.scale p.k-gap)*(p.a*p.a)⁻¹=D.scale p.k-gap*(p.a*p.a)⁻¹:=by grind
 have hNeg:-(p.a*p.a*D.scale p.k-gap)*(p.a*p.a)⁻¹= -(D.scale p.k-gap*(p.a*p.a)⁻¹):=by grind
 rw[hLeft,hRight] at h2
 rw[hLeft,hNeg] at h1
 dsimp
 grind
theorem realize_profile (D:ResidualData K X F C)(f:F)(hRes:∀i k,event D i k f)(hScale:Lim D.scale 0)
 (hEta:∀n,0≤D.eta n)(codes:Nat→Nat)(B:X→K)
 (hB:UniformLim (fun n=>D.B (D.code (codes n))) B):
 Nonempty (Realization D f B):=by
 let p:=picks D f hRes hScale codes
 have hSpec:=picks_spec D f hRes hScale codes
 have hK:∀n,n≤(p n).k:=hSpec.1
 have hKLim:Lim (fun n=>D.scale (p n).k) 0:=lim_subseq _ _ _ hK hScale
 have hA:Lim (fun n=>(p n).a) 0:=by
   intro e he
   obtain ⟨N,hN⟩:=hKLim e he
   exact ⟨N,fun n hn=>by have h:=hN n hn;have h1:=(p n).asmall;have h2:=(p n).apos;unfold AbsLE at *;grind⟩
 have hEt:Lim (fun n=>D.eta (p n).m/((p n).a*(p n).a)) 0:=by
   intro e he
   obtain ⟨N,hN⟩:=hKLim e he
   refine ⟨N,?_⟩
   intro n hn
   have h:=hN n hn
   have hp:0<(p n).a*(p n).a:=OrderedRing.mul_pos (p n).apos (p n).apos
   have hi:0<((p n).a*(p n).a)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp
   have hc:(p n).a*(p n).a*((p n).a*(p n).a)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h1:=OrderedRing.mul_lt_mul_of_pos_right (p n).eta hi
   have h2:=div_nonneg _ _ (hEta (p n).m) hp
   have hEq:(p n).a*(p n).a*D.scale (p n).k*((p n).a*(p n).a)⁻¹=D.scale (p n).k:=by grind
   rw[hEq] at h1
   change AbsLE (D.eta (p n).m/((p n).a*(p n).a)-0) e
   unfold AbsLE at *
   grind
 refine ⟨⟨fun n=>(p n).m,fun n=>(p n).a,(fun n=>(hSpec.2 n).1),(fun n=>(hSpec.2 n).2),(fun n=>(p n).apos),hA,hEt,?_⟩⟩
 intro e δ he hδ
 obtain ⟨N,hN⟩:=hKLim (e/2) (div_pos _ _ he (by grind))
 obtain ⟨M,hM⟩:=hKLim (δ/2) (div_pos _ _ hδ (by grind))
 obtain ⟨J,hJ⟩:=hB (e/2) (div_pos _ _ he (by grind))
 refine ⟨max N (max M J),?_⟩
 intro n hn b
 have hNe:=hN n (by omega)
 have hMd:=hM n (by omega)
 have hPr:1-D.scale (p n).k<D.Pr f (p n).m b (GoodEvent (D.H f) (D.B (D.code (codes n))) (p n).a (D.scale (p n).k)):=(p n).good b
 have hMono:=pr_mono D f (p n).m b _ (fun u=>Close (fun x=>(u x-D.H f x)/((p n).a*(p n).a)) B e)
   (fun u hu=>by
     have h1:=normalized_good D f (codes n) (p n) u hu
     intro x
     have hA:=h1 x
     have hB:=hJ n (by omega) x
     unfold AbsLE at hNe
     dsimp at hA
     grind)
 unfold AbsLE at hMd
 grind
end PeelingProfiles
#print axioms PeelingProfiles.picks_spec
#print axioms PeelingProfiles.realize_profile

