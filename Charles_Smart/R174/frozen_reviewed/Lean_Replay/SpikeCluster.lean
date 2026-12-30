import SpikeDiscrete
namespace SpikeCluster
open Lean.Grind SpikeDiscrete
variable {K X:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def Ev (p:Nat→Prop):Prop:=∃N,∀n≥N,p n
def Lim (a:Nat→K)(b:K):Prop:=∀ε:K,0<ε→Ev (fun n=> -ε<a n-b∧a n-b<ε)
theorem ev_and (p q:Nat→Prop)(h:Ev p)(h':Ev q):Ev (fun n=>p n∧q n):=by
 obtain ⟨N,hN⟩:=h
 obtain ⟨M,hM⟩:=h'
 exact ⟨max N M,fun n hn=>⟨hN n (by omega),hM n (by omega)⟩⟩
theorem ev_imp (p q:Nat→Prop)(h:Ev p)(hp:∀n,p n→q n):Ev q:=by
 obtain ⟨N,hN⟩:=h
 exact ⟨N,fun n hn=>hp n (hN n hn)⟩
theorem lim_sub (a b:Nat→K)(c d:K)(ha:Lim a c)(hb:Lim b d):
 Lim (fun n=>a n-b n) (c-d):=by
 intro ε hε
 obtain ⟨N,hN⟩:=ev_and _ _ (ha (ε/2) (div_pos _ _ hε (by grind))) (hb (ε/2) (div_pos _ _ hε (by grind)))
 exact ⟨N,fun n hn=>by have h:=hN n hn;dsimp;grind⟩
theorem lim_add (a b:Nat→K)(c d:K)(ha:Lim a c)(hb:Lim b d):
 Lim (fun n=>a n+b n) (c+d):=by
 intro ε hε
 obtain ⟨N,hN⟩:=ev_and _ _ (ha (ε/2) (div_pos _ _ hε (by grind))) (hb (ε/2) (div_pos _ _ hε (by grind)))
 exact ⟨N,fun n hn=>by have h:=hN n hn;dsimp;grind⟩
theorem lim_scale_nonneg (a:Nat→K)(b c:K)(hc:0≤c)(ha:Lim a b):Lim (fun n=>c*a n) (c*b):=by
 intro ε hε
 let e:=ε/(c+1)
 have he:0<e:=div_pos _ _ hε (by grind)
 have hEq:e*(c+1)=ε:=Field.div_mul_cancel (by grind)
 obtain ⟨N,hN⟩:=ha e he
 refine ⟨N,?_⟩
 intro n hn
 have h0:=hN n hn
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show -e≤a n-b by grind) hc
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show a n-b≤e by grind) hc
 dsimp
 grind
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lim_subseq (a:Nat→K)(b:K)(i:Nat→Nat)(hI:∀n,n≤i n)(h:Lim a b):Lim (fun n=>a (i n)) b:=by
 intro ε he
 obtain ⟨N,hN⟩:=h ε he
 exact ⟨N,fun n hn=>hN (i n) (by have:=hI n;omega)⟩
theorem lim_const (b:K):Lim (fun _=>b) b:=by intro e he;exact ⟨0,fun _ _=>by dsimp;grind⟩
theorem lim_less (a b:Nat→K)(c d:K)(h:Lim a c)(h':Lim b d)(hcd:c<d):
 Ev (fun n=>a n<b n):=by
 let e:K:=(d-c)/3
 have he:0<e:=div_pos _ _ (by grind) (by grind)
 obtain ⟨N,hN⟩:=ev_and _ _ (h e he) (h' e he)
 exact ⟨N,fun n hn=>by have hh:=hN n hn;unfold e at hh;grind⟩
theorem squeeze (a b c:Nat→K)(m:K)(hA:Lim a m)(hC:Lim c m)(h:Ev (fun n=>a n≤b n∧b n≤c n)):Lim b m:=by
 intro ε he
 obtain ⟨N,hN⟩:=ev_and _ _ (ev_and _ _ (hA ε he) (hC ε he)) h
 exact ⟨N,fun n hn=>by have hh:=hN n hn;grind⟩
def PointLimit (_K X:Type):= (Nat→X)→X→Prop
def Cluster (P:PointLimit K X)(u:X→K)(v:Nat→X→K)(m:K)(x:X):Prop:=
 ∃i:Nat→Nat,∃xs:Nat→X,(∀n,n≤i n)∧P xs x∧Lim (fun n=>u (xs n)-v (i n) (xs n)) m
structure ClusterGeometry (G:GameData K X)(P:PointLimit K X)(u:X→K) where
 maxBall:∀x,G.inside x→∃y,G.nbr x y∧∀z,G.nbr x z→u z≤u y
 approx:∀x y xs,G.inside x→G.nbr x y→(∀z,G.nbr x z→u z≤u y)→P xs x→
   ∃ys:Nat→X,∃δ:Nat→K,P ys y∧Lim δ 0∧
   Ev (fun n=>G.nbr (xs n) (ys n)∧∀z,G.nbr (xs n) z→u z≤u (ys n)+δ n)
 path:∀x,G.inside x→∃N:Nat,∃p:Nat→X,p 0=x∧¬G.inside (p N)∧∀n,n<N→G.nbr (p n) (p (n+1))
 insideEventually:∀xs x,G.inside x→P xs x→Ev (fun n=>G.inside (xs n))
 constLimit:∀x,P (fun _=>x) x
def LocalPeak (G:GameData K X)(u f:X→K)(x:X):Prop:=
 G.inside x∧0<f x∧∀y,G.nbr x y→u y≤u x
structure PeakNet (G:GameData K X)(P:PointLimit K X)(u f:X→K) where
 pins:List X
 peaks:∀p,p∈pins→LocalPeak G u f p
 cover:∀x,LocalPeak G u f x→∃p,p∈pins∧G.nbr x p∧
    (∀xs:Nat→X,P xs x→Ev (fun n=>G.nbr (xs n) p))
 fixedApprox:∀x p xs,G.inside x→G.nbr x p→(∀y,G.nbr x y→u y≤u p)→P xs x→
    ∃δ:Nat→K,Lim δ 0∧Ev (fun n=>∀z,G.nbr (xs n) z→u z≤u p+δ n)
structure NearMaxSequence (G:GameData K X)(P:PointLimit K X)(u:X→K)(v:Nat→X→K)(M:Nat→K)(m:K):Prop where
 bound:∀n x,u x-v n x≤M n
 maxLim:Lim M m
 pos:0<m
 clusterInside:∀x,Cluster P u v m x→G.inside x
 clusterMax:∃x,Cluster P u v m x∧∀y,Cluster P u v m y→u y≤u x
theorem transfer_limit (G:GameData K X)(P:PointLimit K X)(u f:X→K)(v f':Nat→X→K)
 (U:Solution G f u)(V:∀n,Solution G (f' n) (v n))
 (M θ:Nat→K)(m:K)(B:NearMaxSequence G P u v M m)
 (hθ:∀n,0≤θ n)(hθLim:Lim θ 0)(hPay:∀n x,f x-f' n x≤θ n)
 (i:Nat→Nat)(xs ys:Nat→X)(δ:Nat→K)(hI:∀n,n≤i n)
 (hX:Lim (fun n=>u (xs n)-v (i n) (xs n)) m)
 (hInside:Ev (fun n=>G.inside (xs n)))
 (hδ:Lim δ 0)
 (hY:Ev (fun n=>G.nbr (xs n) (ys n)∧∀z,G.nbr (xs n) z→u z≤u (ys n)+δ n)):
 Lim (fun n=>u (ys n)-v (i n) (ys n)) m:=by
 let a:=fun n=>u (xs n)-v (i n) (xs n)
 let e:=fun n=>M (i n)-a n
 let t:=fun n=>G.eps*G.eps*θ (i n)
 have hML:=lim_subseq M m i hI B.maxLim
 have hE:Lim e 0:=by have hh:=lim_sub _ _ m m hML hX;simpa[e,a,show m-m=0 by grind] using hh
 have hp:0≤G.eps*G.eps:=OrderedRing.mul_nonneg (by have:=G.epsPos;grind) (by have:=G.epsPos;grind)
 have hT:Lim t 0:=by have hh:=lim_scale_nonneg _ 0 _ hp (lim_subseq θ 0 i hI hθLim);simpa[t,show G.eps*G.eps*0=0 by grind] using hh
 have hTE:Lim (fun n=>t n+e n) 0:=by have hh:=lim_add _ _ 0 0 hT hE;simpa[show (0:K)+0=0 by grind] using hh
 have hP:=lim_less _ _ 0 m hTE hX B.pos
 have hDE:Lim (fun n=>δ n+(t n+e n)) 0:=by have hh:=lim_add _ _ 0 0 hδ hTE;simpa[show (0:K)+0=0 by grind] using hh
 have hA:Lim (fun n=>a n-(δ n+(t n+e n))) m:=by have hh:=lim_sub _ _ m 0 hX hDE;simpa[show m-0=m by grind] using hh
 apply squeeze _ _ _ m hA hML
 obtain ⟨N,hN⟩:=ev_and _ _ (ev_and _ _ hInside hP) hY
 refine ⟨N,?_⟩
 intro n hn
 have h:=hN n hn
 have hEn:0≤e n:=by unfold e a;have:=B.bound (i n) (xs n);grind
 have hTr:=near_max_transport G f (f' (i n)) u (v (i n)) U (V (i n)) (xs n) (ys n)
   h.1.1 h.2.1 (M (i n)) (e n) (θ (i n)) (δ n) (B.bound (i n)) hEn
   (by unfold e a;grind) (hPay (i n) (xs n)) (hθ (i n)) h.1.2 h.2.2
 refine ⟨?_,B.bound (i n) (ys n)⟩
 dsimp[a,t]
 grind
theorem cluster_neighbor (G:GameData K X)(P:PointLimit K X)(u f:X→K)(v f':Nat→X→K)
 (U:Solution G f u)(V:∀n,Solution G (f' n) (v n))(C:ClusterGeometry G P u)
 (M θ:Nat→K)(m:K)(B:NearMaxSequence G P u v M m)
 (hθ:∀n,0≤θ n)(hθLim:Lim θ 0)(hPay:∀n x,f x-f' n x≤θ n)
 (x y:X)(hx:Cluster P u v m x)(hy:G.nbr x y)(hMax:∀z,G.nbr x z→u z≤u y):
 Cluster P u v m y:=by
 obtain ⟨i,xs,hi,hxs,hX⟩:=hx
 have hxI:G.inside x:=B.clusterInside x ⟨i,xs,hi,hxs,hX⟩
 obtain ⟨ys,δ,hys,hδ,hY⟩:=C.approx x y xs hxI hy hMax hxs
 exact ⟨i,ys,hi,hys,transfer_limit G P u f v f' U V M θ m B hθ hθLim hPay i xs ys δ hi hX (C.insideEventually xs x hxI hxs) hδ hY⟩
#print axioms SpikeCluster.transfer_limit
#print axioms SpikeCluster.cluster_neighbor

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem path_closure_impossible (G:GameData K X)(P:PointLimit K X)(u:X→K)(C:ClusterGeometry G P u)
 (S:X→Prop)(x:X)(hx:S x)(hI:∀x,S x→G.inside x)(hC:∀x y,S x→G.nbr x y→S y):False:=by
 obtain ⟨N,p,h0,hN,hPath⟩:=C.path x (hI x hx)
 have hAll:∀n,n≤N→S (p n):=by
   intro n
   induction n with
   | zero=>intro _;rw[h0];exact hx
   | succ n ih=>intro hn;exact hC _ _ (ih (by omega)) (hPath n (by omega))
 exact hN (hI _ (hAll N (by omega)))
theorem max_cluster_peak (G:GameData K X)(P:PointLimit K X)(u f:X→K)(v f':Nat→X→K)
 (U:Solution G f u)(V:∀n,Solution G (f' n) (v n))(C:ClusterGeometry G P u)
 (M θ:Nat→K)(m:K)(B:NearMaxSequence G P u v M m)
 (hθ:∀n,0≤θ n)(hθLim:Lim θ 0)(hPay:∀n x,f x-f' n x≤θ n):
 ∃x,Cluster P u v m x∧LocalPeak G u f x:=by
 obtain ⟨x0,hx0,hMax⟩:=B.clusterMax
 let S:=fun x=>Cluster P u v m x∧u x=u x0
 have hI:∀x,S x→G.inside x:=fun x hx=>B.clusterInside x hx.1
 have hUp:∀x,S x→(∀y,G.nbr x y→u y≤u x)∧U.up x=0∧0≤f x:=by
   intro x hx
   obtain ⟨y,hy,hY⟩:=C.maxBall x (hI x hx)
   have hE:=cluster_neighbor G P u f v f' U V C M θ m B hθ hθLim hPay x y hx.1 hy hY
   have hYmax:=hMax y hE
   have hLocal:∀z,G.nbr x z→u z≤u x:=fun z hz=>by have hh:=hY z hz;have he:=hx.2;grind
   obtain ⟨z,hz,hEq⟩:=(U.upper x (hI x hx)).2.2
   have hR:=G.rhoPos x z (hI x hx) hz
   have hV:=hLocal z hz
   have hU:0≤U.up x:=(U.upper x (hI x hx)).1
   have hZ:U.up x=0:=by
     by_cases hp:0<U.up x
     · have hh:=OrderedRing.mul_pos hR hp;grind
     · grind
   have hEq2:=U.eq x (hI x hx)
   have hD:0≤U.dn x:=(U.lower x (hI x hx)).1
   have hF:0≤f x:=by
     by_cases he:0≤f x
     · exact he
     · have hh:=OrderedRing.mul_pos G.epsPos (show 0< -f x by grind);grind
   exact ⟨hLocal,hZ,hF⟩
 by_cases hP:∃x,S x∧0<f x
 · obtain ⟨x,hx,hfx⟩:=hP
   exact ⟨x,hx.1,hI x hx,hfx,(hUp x hx).1⟩
 · exfalso
   apply path_closure_impossible G P u C S x0 ⟨hx0,rfl⟩ hI
   intro x y hx hy
   have h:=hUp x hx
   have hf:f x=0:=by
     by_cases hp:0<f x
     · exact False.elim (hP ⟨x,hx,hp⟩)
     · grind
   have hD:U.dn x=0:=by have hh:=U.eq x (hI x hx);grind
   have h1:=h.1 y hy
   have hh: -u y-(-u x)≤G.rho x y*U.dn x:=(U.lower x (hI x hx)).2.1 y hy
   rw[hD] at hh
   have hEq:u y=u x:=by grind
   have hMax':∀z,G.nbr x z→u z≤u y:=fun z hz=>by rw[hEq];exact h.1 z hz
   exact ⟨cluster_neighbor G P u f v f' U V C M θ m B hθ hθLim hPay x y hx.1 hy hMax',by rw[hEq];exact hx.2⟩

theorem fixed_pin_impossible (G:GameData K X)(u f:X→K)(v f':Nat→X→K)
 (U:Solution G f u)(V:∀n,Solution G (f' n) (v n))(M:Nat→K)(m η:K)
 (hM:∀n x,u x-v n x≤M n)(hML:Lim M m)(hm:0<m)(hη:0<η)
 (p:X)(hp:G.inside p)(hPin:∀n,f p+η≤f' n p)
 (i:Nat→Nat)(hI:∀n,n≤i n)(hLim:Lim (fun n=>u p-v (i n) p) m):False:=by
 let w:=fun n=>u p-v (i n) p
 let e:=fun n=>M (i n)-w n
 have hE:Lim e 0:=by have hh:=lim_sub _ _ m m (lim_subseq M m i hI hML) hLim;simpa[e,w,show m-m=0 by grind] using hh
 have hw:=lim_less _ _ 0 m (lim_const 0) hLim hm
 have hTol:0<G.eps*G.eps*η/2:=div_pos _ _ (OrderedRing.mul_pos (OrderedRing.mul_pos G.epsPos G.epsPos) hη) (by grind)
 obtain ⟨N,hN⟩:=ev_and _ _ hw (hE (G.eps*G.eps*η/2) hTol)
 have hN0:=hN N (by omega)
 have hEn:0≤e N:=by unfold e w;have:=hM (i N) p;grind
 have hBal:=near_max_balance G f (f' (i N)) u (v (i N)) U (V (i N)) p hp (M (i N)) (e N) 0
   (hM (i N)) hEn (by unfold e w;grind) hN0.1 (by have:=hPin (i N);grind)
 have hS:=OrderedRing.mul_le_mul_of_nonneg_left (show η≤f' (i N) p-f p by have:=hPin (i N);grind) (show 0≤G.eps by have:=G.epsPos;grind)
 have hB:=Std.le_trans hS hBal.1
 have hC:=OrderedRing.mul_le_mul_of_nonneg_left hB (show 0≤G.eps by have:=G.epsPos;grind)
 have hCan:G.eps*(e N/G.eps)=e N:=by have hh:=Field.div_mul_cancel (x:=e N) (y:=G.eps) (by have:=G.epsPos;grind);grind
 grind

theorem spike_cluster_contradiction (G:GameData K X)(P:PointLimit K X)(u f:X→K)(v f':Nat→X→K)
 (U:Solution G f u)(V:∀n,Solution G (f' n) (v n))(C:ClusterGeometry G P u)(N:PeakNet G P u f)
 (M θ:Nat→K)(m η:K)(B:NearMaxSequence G P u v M m)
 (hθ:∀n,0≤θ n)(hθLim:Lim θ 0)(hPay:∀n x,f x-f' n x≤θ n)
 (hη:0<η)(hPins:∀n p,p∈N.pins→f p+η≤f' n p):False:=by
 obtain ⟨x,hx,hLocal⟩:=max_cluster_peak G P u f v f' U V C M θ m B hθ hθLim hPay
 obtain ⟨p,hp,hNbr,hRobust⟩:=N.cover x hLocal
 have hP:=N.peaks p hp
 have hEq:u x=u p:=by
   have h1:=hLocal.2.2 p hNbr
   have h2:=hP.2.2 x (G.sym x p hNbr)
   grind
 obtain ⟨i,xs,hI,hxs,hX⟩:=hx
 have hMax:∀y,G.nbr x y→u y≤u p:=fun y hy=>by rw[←hEq];exact hLocal.2.2 y hy
 obtain ⟨δ,hδ,hY⟩:=N.fixedApprox x p xs hLocal.1 hNbr hMax hxs
 have hFixed:Lim (fun n=>u p-v (i n) p) m:=
   transfer_limit G P u f v f' U V M θ m B hθ hθLim hPay i xs (fun _=>p) δ hI hX
    (C.insideEventually xs x hLocal.1 hxs) hδ (ev_and _ _ (hRobust xs hxs) hY)
 exact fixed_pin_impossible G u f v f' U V M m η B.bound B.maxLim B.pos hη p hP.1
    (fun n=>hPins n p hp) i hI hFixed
end SpikeCluster
#print axioms SpikeCluster.max_cluster_peak
#print axioms SpikeCluster.spike_cluster_contradiction

