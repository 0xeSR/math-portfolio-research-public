import GilbertWidthCompletion
import GilbertMetricGlue
namespace GilbertPlanMetric
open Lean.Grind GilbertQ3 GilbertMetricGlue GilbertWidthCompletion
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
variable {V:Type}
abbrev EList (V:Type):=List (V×V)
noncomputable def editCost (w:V→V→Nat)(d:V→V→K):EList V→Nat
 |[]=>0
 |e::xs=> (open Classical in if d e.1 e.2=(w e.1 e.2:K) then 0 else 1)+editCost w d xs
def IncOK (io:Bool)(w:V→V→Nat)(d:V→V→K)(E:EList V):Prop:=
 io=true→∀e∈E,(w e.1 e.2:K)≤d e.1 e.2
def Endpoints (S:V→Prop)(E:EList V):Prop:=∀e∈E,S e.1∧S e.2
def MetricFeasible (io:Bool)(w:V→V→Nat)(S:V→Prop)(E:EList V)(u v:V)(c:Nat)(t:K):Prop:=
 ∃d:V→V→K,PM S d∧d u v=t∧editCost w d E≤c∧IncOK io w d E
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [LE K] in
theorem cost_append (w:V→V→Nat)(d:V→V→K)(E F:EList V):
 editCost w d (E++F)=editCost w d E+editCost w d F:=by
 induction E with
 |nil=>simp[editCost]
 |cons e E ih=>
   change _+editCost w d (E++F)=(_+editCost w d E)+editCost w d F
   rw[ih,Nat.add_assoc]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [LE K] in
theorem cost_congr (w:V→V→Nat)(d e:V→V→K)(E:EList V)(h:∀p∈E,d p.1 p.2=e p.1 p.2):
 editCost w d E=editCost w e E:=by
 induction E with
 |nil=>rfl
 |cons p E ih=>
   have h0:=h p (by simp)
   have h1:=ih (fun q hq=>h q (by simp[hq]))
   by_cases heq:d p.1 p.2=(w p.1 p.2:K)
   · have heq':e p.1 p.2=(w p.1 p.2:K):=h0.symm.trans heq
     simp only[editCost,if_pos heq,if_pos heq',h1]
   · have heq':e p.1 p.2≠(w p.1 p.2:K):=fun h=>heq (h0.trans h)
     simp only[editCost,if_neg heq,if_neg heq',h1]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inc_congr (io:Bool)(w:V→V→Nat)(d e:V→V→K)(E:EList V)(h:∀p∈E,d p.1 p.2=e p.1 p.2):
 IncOK io w d E↔IncOK io w e E:=by
 constructor
 · intro H hi p hp;rw[←h p hp];exact H hi p hp
 · intro H hi p hp;rw[h p hp];exact H hi p hp
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inc_append (io:Bool)(w:V→V→Nat)(d:V→V→K)(E F:EList V):
 IncOK io w d (E++F)↔IncOK io w d E∧IncOK io w d F:=by
 constructor
 · intro H
   exact ⟨fun hi p hp=>H hi p (List.mem_append.mpr (Or.inl hp)),fun hi p hp=>H hi p (List.mem_append.mpr (Or.inr hp))⟩
 · intro H hi p hp
   rcases List.mem_append.mp hp with h|h
   · exact H.1 hi p h
   · exact H.2 hi p h
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem restrict_PM {S T:V→Prop}{d:V→V→K}(h:PM T d)(sub:∀x,S x→T x):PM S d:=
 ⟨fun x hx=>h.zero x (sub x hx),fun x hx y hy=>h.symm x (sub x hx) y (sub y hy),fun x hx y hy z hz=>h.tri x (sub x hx) y (sub y hy) z (sub z hz)⟩
theorem metric_parallel_iff (io:Bool)(w:V→V→Nat)(S T:V→Prop)(E F:EList V)(u v:V)
 (hu:OnOverlap S T u)(hv:OnOverlap S T v)(hMeet:∀x,OnOverlap S T x→x=u∨x=v)(hE:Endpoints S E)(hF:Endpoints T F)(c:Nat)(t:K):
 MetricFeasible io w (Union S T) (E++F) u v c t ↔ ∃i≤c,MetricFeasible io w S E u v i t∧MetricFeasible io w T F u v (c-i) t:=by
 constructor
 · intro h
   obtain ⟨d,hd,ht,hc,hi⟩:=h
   rw[cost_append] at hc
   have hInc:IncOK io w d E∧IncOK io w d F:=(inc_append io w d E F).mp hi
   refine ⟨editCost w d E,by omega,?_,?_⟩
   · exact ⟨d,restrict_PM hd (fun x hx=>Or.inl hx),ht,Nat.le_refl _,hInc.1⟩
   · exact ⟨d,restrict_PM hd (fun x hx=>Or.inr hx),ht,by omega,hInc.2⟩
 · intro h
   obtain ⟨i,hi,⟨d,hd,ht,hc,hInc⟩,⟨e,he,ht',hc',hInc'⟩⟩:=h
   obtain ⟨f,hf,hfS,hfT⟩:=parallel_metric hd he u v hu hv hMeet (ht.trans ht'.symm)
   have hEq:∀p∈E,f p.1 p.2=d p.1 p.2:=fun p hp=>hfS _ (hE p hp).1 _ (hE p hp).2
   have hEq':∀p∈F,f p.1 p.2=e p.1 p.2:=fun p hp=>hfT _ (hF p hp).1 _ (hF p hp).2
   refine ⟨f,hf,(hfS _ hu.1 _ hv.1).trans ht,?_,?_⟩
   · rw[cost_append,cost_congr w f d E hEq,cost_congr w f e F hEq'];omega
   · exact (inc_append io w f E F).mpr ⟨(inc_congr io w f d E hEq).mpr hInc,(inc_congr io w f e F hEq').mpr hInc'⟩
theorem metric_series_iff (io:Bool)(w:V→V→Nat)(S T:V→Prop)(E F:EList V)(u x v:V)
 (hu:S u)(hxS:S x)(hxT:T x)(hv:T v)(hux:u≠x)(hxv:x≠v)(huv:u≠v)
 (hMeet:∀k,OnOverlap S T k→k=x)(hE:Endpoints S E)(hF:Endpoints T F)(c:Nat)(t:K):
 MetricFeasible io w (Union S T) (E++F) u v c t ↔ ∃i≤c,∃a b,MetricFeasible io w S E u x i a∧MetricFeasible io w T F x v (c-i) b∧Tri a b t:=by
 constructor
 · intro h
   obtain ⟨d,hd,ht,hc,hInc⟩:=h
   rw[cost_append] at hc
   have hI:IncOK io w d E∧IncOK io w d F:=(inc_append io w d E F).mp hInc
   have hu':Union S T u:=Or.inl hu
   have hx':Union S T x:=Or.inl hxS
   have hv':Union S T v:=Or.inr hv
   have h1:=hd.tri u hu' x hx' v hv'
   have h2:=hd.tri u hu' v hv' x hx'
   have h3:=hd.tri x hx' u hu' v hv'
   rw[←ht]
   refine ⟨editCost w d E,by omega,d u x,d x v,?_,?_,?_⟩
   · exact ⟨d,restrict_PM hd (fun _ h=>Or.inl h),rfl,Nat.le_refl _,hI.1⟩
   · exact ⟨d,restrict_PM hd (fun _ h=>Or.inr h),rfl,by omega,hI.2⟩
   · unfold Tri
     have h4:=nonneg hd u x hu' hx'
     have h5:=nonneg hd x v hx' hv'
     have h6:=nonneg hd u v hu' hv'
     have h7:=hd.symm v hv' x hx'
     have h8:=hd.symm x hx' u hu'
     grind
 · intro h
   obtain ⟨i,hi,a,b,⟨d,hd,ht,hc,hInc⟩,⟨e,he,ht',hc',hInc'⟩,hTri⟩:=h
   rw[←ht,←ht'] at hTri
   obtain ⟨f,hf,hft,hfS,hfT⟩:=series_metric hd he u x v hu hxS hxT hv hux hxv huv hMeet t hTri
   have hEq:∀p∈E,f p.1 p.2=d p.1 p.2:=fun p hp=>hfS _ (hE p hp).1 _ (hE p hp).2
   have hEq':∀p∈F,f p.1 p.2=e p.1 p.2:=fun p hp=>hfT _ (hF p hp).1 _ (hF p hp).2
   refine ⟨f,hf,hft,?_,?_⟩
   · rw[cost_append,cost_congr w f d E hEq,cost_congr w f e F hEq'];omega
   · exact (inc_append io w f E F).mpr ⟨(inc_congr io w f d E hEq).mpr hInc,(inc_congr io w f e F hEq').mpr hInc'⟩

theorem leaf_blank_iff (io:Bool)(w:V→V→Nat)(u v:V)(ne:u≠v)(c:Nat)(t:K):
 Feasible io (.leaf 0) c t ↔ MetricFeasible io w (Two u v) [] u v c t:=by
 have he:Feasible io (.leaf 0) c t↔0≤t:=by simp[Feasible,leafBin,Mem];grind
 rw[he]
 constructor
 · intro ht
   refine ⟨twoDist t,two_metric u v t ht,?_,by simp[editCost],?_⟩
   · unfold twoDist;rw[if_neg ne]
   · intro _ e h;contradiction
 · intro h
   obtain ⟨d,hd,ht,hc,hi⟩:=h
   rw[←ht]
   exact nonneg hd u v (Or.inl rfl) (Or.inr rfl)
theorem leaf_real_iff (io:Bool)(w:V→V→Nat)(u v:V)(ne:u≠v)(hw:0<w u v)(c:Nat)(t:K):
 Feasible io (.leaf (w u v)) c t ↔ MetricFeasible io w (Two u v) [(u,v)] u v c t:=by
 have hwp:0≤(w u v:K):=cast_nonneg _
 have he:Feasible io (.leaf (w u v)) c t↔0≤t∧(c=0→t=(w u v:K))∧(io=true→(w u v:K)≤t):=by
   cases io <;> by_cases hc:c=0 <;> simp[Feasible,leafBin,Mem,show w u v≠0 by omega,hc] <;> grind
 rw[he]
 constructor
 · intro h
   have ht:twoDist t u v=t:=by unfold twoDist;rw[if_neg ne]
   refine ⟨twoDist t,two_metric u v t h.1,ht,?_,?_⟩
   · unfold editCost
     rw[ht]
     by_cases hc:c=0
     · simp[hc,h.2.1 hc,editCost]
     · split <;> simp[editCost] <;> omega
   · intro hi e he
     have hx:e=(u,v):=by simpa using he
     subst e
     rw[ht]
     exact h.2.2 hi
 · intro h
   obtain ⟨d,hd,ht,hc,hi⟩:=h
   have hn:0≤t:=by rw[←ht];exact nonneg hd u v (Or.inl rfl) (Or.inr rfl)
   refine ⟨hn,?_,?_⟩
   · intro h0
     unfold editCost at hc
     rw[ht] at hc
     by_cases hE:t=(w u v:K)
     · exact hE
     · rw[if_neg hE,h0] at hc
       simp[editCost] at hc
   · intro hio
     have H:=hi hio (u,v) (by simp)
     change (w u v:K)≤d u v at H
     rwa[ht] at H
def Listing (A D:V→V→Prop)(E:EList V):Prop:=
 (∀x y,D x y∧A x y↔∃e∈E,Edge e.1 e.2 x y)∧
 E.Pairwise (fun a b=>DisE (Edge a.1 a.2) (Edge b.1 b.2))
theorem listing_endpoints {S:V→Prop}{A D:V→V→Prop}{u v:V}{n:Nat}(h:Net S A u v n)(E:EList V)(hE:Listing A D E):
 Endpoints S E:=by
 intro e he
 have h0:Edge e.1 e.2 e.1 e.2:=Or.inl ⟨rfl,rfl⟩
 have H: D e.1 e.2∧A e.1 e.2:=(hE.1 _ _).mpr ⟨e,he,h0⟩
 have H2:=inside h _ _ H.2
 exact ⟨H2.1,H2.2.1⟩
theorem listing_merge (A B D:V→V→Prop)(E F:EList V)(hE:Listing A D E)(hF:Listing B D F)(hDis:DisE A B):
 Listing (EUnion A B) D (E++F):=by
 refine ⟨?_,?_⟩
 · intro x y
   constructor
   · intro h
     rcases h.2 with hA|hB
     · obtain ⟨e,he,hh⟩:=(hE.1 x y).mp ⟨h.1,hA⟩
       exact ⟨e,List.mem_append.mpr (Or.inl he),hh⟩
     · obtain ⟨e,he,hh⟩:=(hF.1 x y).mp ⟨h.1,hB⟩
       exact ⟨e,List.mem_append.mpr (Or.inr he),hh⟩
   · intro h
     obtain ⟨e,he,hh⟩:=h
     rcases List.mem_append.mp he with hE'|hF'
     · have H:=(hE.1 x y).mpr ⟨e,hE',hh⟩;exact ⟨H.1,Or.inl H.2⟩
     · have H:=(hF.1 x y).mpr ⟨e,hF',hh⟩;exact ⟨H.1,Or.inr H.2⟩
 · apply List.pairwise_append.mpr
   refine ⟨hE.2,hF.2,?_⟩
   intro a ha b hb x y hx hy
   have H1:=(hE.1 x y).mpr ⟨a,ha,hx⟩
   have H2:=(hF.1 x y).mpr ⟨b,hb,hy⟩
   exact hDis x y H1.2 H2.2
def planLeaves : Plan→Nat
 |.leaf _=>1
 |.par p q=>planLeaves p+planLeaves q
 |.ser p q=>planLeaves p+planLeaves q
theorem compile_net {S:V→Prop}{A:V→V→Prop}{u v:V}{n:Nat}(h:Net S A u v n)
 (D:V→V→Prop)(w:V→V→Nat)(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y):
 ∃p:Plan,∃E:EList V,planLeaves p=n∧Listing A D E∧
 ∀io c (t:K),Feasible io p c t↔MetricFeasible io w S E u v c t:=by
 induction h with
 | @tip u v ne=>
   by_cases hD:D u v
   · refine ⟨.leaf (w u v),[(u,v)],rfl,?_,fun io c t=>leaf_real_iff io w u v ne (hPos u v hD) c t⟩
     refine ⟨?_,by simp⟩
     intro x y
     constructor
     · intro h;exact ⟨(u,v),by simp,h.2⟩
     · intro h
       obtain ⟨e,he,h⟩:=h
       have he':e=(u,v):=by simpa using he
       subst e
       refine ⟨?_,h⟩
       rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · exact hD
       · exact hSym _ _ hD
   · refine ⟨.leaf 0,[],rfl,?_,fun io c t=>leaf_blank_iff io w u v ne c t⟩
     refine ⟨?_,by simp⟩
     intro x y
     constructor
     · intro h
       rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · exact False.elim (hD h.1)
       · exact False.elim (hD (hSym _ _ h.1))
     · intro h;obtain ⟨e,he,_⟩:=h;contradiction
 | @par S T A B u v n m l r meet dis il ir=>
   obtain ⟨p,E,hp,hE,ep⟩:=il
   obtain ⟨q,F,hq,hF,eq⟩:=ir
   have hL:=ends l
   have hR:=ends r
   refine ⟨.par p q,E++F,by simp[planLeaves,hp,hq],listing_merge A B D E F hE hF dis,?_⟩
   intro io c t
   rw[metric_parallel_iff io w S T E F u v ⟨hL.1,hR.1⟩ ⟨hL.2.1,hR.2.1⟩ (fun x h=>meet x h.1 h.2) (listing_endpoints l E hE) (listing_endpoints r F hF)]
   change (∃i≤c,Feasible io p i t∧Feasible io q (c-i) t)↔_
   constructor
   · intro h;obtain ⟨i,hi,h1,h2⟩:=h;exact ⟨i,hi,(ep io i t).mp h1,(eq io (c-i) t).mp h2⟩
   · intro h;obtain ⟨i,hi,h1,h2⟩:=h;exact ⟨i,hi,(ep io i t).mpr h1,(eq io (c-i) t).mpr h2⟩
 | @ser S T A B u v x n m l r meet ne dis il ir=>
   obtain ⟨p,E,hp,hE,ep⟩:=il
   obtain ⟨q,F,hq,hF,eq⟩:=ir
   have hL:=ends l
   have hR:=ends r
   refine ⟨.ser p q,E++F,by simp[planLeaves,hp,hq],listing_merge A B D E F hE hF dis,?_⟩
   intro io c t
   rw[metric_series_iff io w S T E F u x v hL.1 hL.2.1 hR.1 hR.2.1 hL.2.2 hR.2.2 ne (fun k h=>meet k h.1 h.2) (listing_endpoints l E hE) (listing_endpoints r F hF)]
   change (∃i≤c,∃a b,Feasible io p i a∧Feasible io q (c-i) b∧Tri a b t)↔_
   constructor
   · intro h;obtain ⟨i,hi,a,b,h1,h2,hT⟩:=h;exact ⟨i,hi,a,b,(ep io i a).mp h1,(eq io (c-i) b).mp h2,hT⟩
   · intro h;obtain ⟨i,hi,a,b,h1,h2,hT⟩:=h;exact ⟨i,hi,a,b,(ep io i a).mpr h1,(eq io (c-i) b).mpr h2,hT⟩

noncomputable def floorOne (d:V→V→K)(x y:V):K:=open Classical in if x=y then 0 else maxK 1 (d x y)
theorem max_ge (a b:K):a≤maxK a b∧b≤maxK a b:=by unfold maxK;split <;> grind
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem max_le (a b c:K)(ha:a≤c)(hb:b≤c):maxK a b≤c:=by unfold maxK;split <;> grind
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem max_right_eq (a b:K)(h:a≤b):maxK a b=b:=by unfold maxK;rw[if_pos h]
theorem floorOne_pos (d:V→V→K)(x y:V)(h:x≠y):1≤floorOne d x y:=by unfold floorOne;rw[if_neg h];exact (max_ge _ _).1
theorem floorOne_nonneg (d:V→V→K)(x y:V):0≤floorOne d x y:=by
 by_cases h:x=y
 · unfold floorOne;rw[if_pos h];exact Std.le_refl _
 · have H:=floorOne_pos d x y h;grind
theorem floorOne_ge {S:V→Prop}{d:V→V→K}(h:PM S d)(x y:V)(hx:S x):d x y≤floorOne d x y:=by
 unfold floorOne
 by_cases hxy:x=y
 · subst y;rw[if_pos rfl,h.zero x hx];exact Std.le_refl _
 · rw[if_neg hxy];exact (max_ge _ _).2
theorem floorOne_PM {S:V→Prop}{d:V→V→K}(h:PM S d):PM S (floorOne d):=by
 refine ⟨?_,?_,?_⟩
 · intro x _;unfold floorOne;rw[if_pos rfl]
 · intro x hx y hy
   unfold floorOne
   by_cases hxy:x=y
   · subst y;rw[if_pos rfl]
   · rw[if_neg hxy,if_neg (Ne.symm hxy),h.symm x hx y hy]
 · intro x hx y hy z hz
   by_cases hxz:x=z
   · have h0:floorOne d x z=0:=by unfold floorOne;rw[if_pos hxz]
     rw[h0]
     have h1:=floorOne_nonneg d x y
     have h2:=floorOne_nonneg d y z
     grind
   · have h0:floorOne d x z=maxK 1 (d x z):=by unfold floorOne;rw[if_neg hxz]
     rw[h0]
     apply max_le
     · by_cases hxy:x=y
       · subst y
         have H:=floorOne_pos d x z hxz
         have hN:=floorOne_nonneg d x x
         grind
       · have H:=floorOne_pos d x y hxy
         have hN:=floorOne_nonneg d y z
         grind
     · have H:=h.tri x hx y hy z hz
       have h1:=floorOne_ge h x y hx
       have h2:=floorOne_ge h y z hy
       grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem floorOne_fixed (d:V→V→K)(x y:V)(hxy:x≠y)(a:K)(ha:1≤a)(he:d x y=a):floorOne d x y=a:=by
 unfold floorOne
 rw[if_neg hxy,he,max_right_eq _ _ ha]
theorem floor_cost_le (w:V→V→Nat)(d:V→V→K)(E:EList V)
 (hE:∀p∈E,p.1≠p.2∧1≤w p.1 p.2):
 editCost w (floorOne d) E≤editCost w d E:=by
 induction E with
 |nil=>simp[editCost]
 |cons p E ih=>
   have hp:=hE p (by simp)
   have hI:=ih (fun p hp=>hE p (by simp[hp]))
   have hW:(1:K)≤(w p.1 p.2:K):=by have h:=cast_le_iff (K:=K) (n:=1) (m:=w p.1 p.2);simpa only[Semiring.natCast_one] using h.mpr hp.2
   by_cases he:d p.1 p.2=(w p.1 p.2:K)
   · have hf:=floorOne_fixed d p.1 p.2 hp.1 _ hW he
     simp only[editCost,if_pos he,if_pos hf]
     omega
   · simp only[editCost,if_neg he]
     split <;> omega
theorem floor_preserves_inc {S:V→Prop}{d:V→V→K}(h:PM S d)(io:Bool)(w:V→V→Nat)(E:EList V)(hE:Endpoints S E)
 (hi:IncOK io w d E):IncOK io w (floorOne d) E:=by
 intro hio p hp
 exact Std.le_trans (hi hio p hp) (floorOne_ge h _ _ (hE p hp).1)
def PositiveRepair (io:Bool)(w:V→V→Nat)(S:V→Prop)(E:EList V)(c:Nat):Prop:=
 ∃d:V→V→K,PM S d∧(∀x y,x≠y→1≤d x y)∧editCost w d E≤c∧IncOK io w d E
theorem metric_feasible_positive (io:Bool)(w:V→V→Nat)(S:V→Prop)(E:EList V)(u v:V)(c:Nat)
 (hE:Endpoints S E)(hW:∀p∈E,p.1≠p.2∧1≤w p.1 p.2):
 (∃t:K,MetricFeasible io w S E u v c t)↔PositiveRepair (K:=K) io w S E c:=by
 constructor
 · intro h
   obtain ⟨t,d,hd,ht,hc,hi⟩:=h
   exact ⟨floorOne d,floorOne_PM hd,floorOne_pos d,Std.le_trans (floor_cost_le w d E hW) hc,floor_preserves_inc hd io w E hE hi⟩
 · intro h
   obtain ⟨d,hd,hp,hc,hi⟩:=h
   exact ⟨d u v,d,hd,rfl,hc,hi⟩
theorem width_two_evaluator {S:V→Prop}{D:V→V→Prop}{k:Nat}(h:Elim S D k)
 (w:V→V→Nat)(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y):
 ∃p:Plan,∃E:EList V,planLeaves p+3=2*k∧Listing D D E∧
 ∀io c,PositiveRepair (K:=K) io w S E c↔∃t:K,Contains (read (table io p c) c) t:=by
 obtain ⟨A,u,v,n,hN,hSub,hCount⟩:=completion h
 obtain ⟨p,E,hP,hList,hEval⟩:=compile_net (K:=K) hN D w hSym hPos
 have hL:Listing D D E:=by
   refine ⟨?_,hList.2⟩
   intro x y
   constructor
   · intro h;exact (hList.1 _ _).mp ⟨h.1,hSub _ _ h.2⟩
   · intro h;have H:=(hList.1 _ _).mpr h;exact ⟨H.1,H.1⟩
 have hEnd:=listing_endpoints hN E hList
 have hW:∀p∈E,p.1≠p.2∧1≤w p.1 p.2:=by
   intro p hp
   have H:=(hList.1 p.1 p.2).mpr ⟨p,hp,Or.inl ⟨rfl,rfl⟩⟩
   exact ⟨(inside hN _ _ H.2).2.2,hPos _ _ H.1⟩
 refine ⟨p,E,by rw[hP,hCount],hL,?_⟩
 intro io c
 rw[←metric_feasible_positive io w S E u v c hEnd hW]
 constructor
 · intro h;obtain ⟨t,ht⟩:=h
   exact ⟨t,(table_correct io p c c (Nat.le_refl _) t).mpr ((hEval io c t).mpr ht)⟩
 · intro h;obtain ⟨t,ht⟩:=h
   exact ⟨t,(hEval io c t).mp ((table_correct io p c c (Nat.le_refl _) t).mp ht)⟩
end GilbertPlanMetric
#print axioms GilbertPlanMetric.metric_parallel_iff
#print axioms GilbertPlanMetric.metric_series_iff
#print axioms GilbertPlanMetric.compile_net
#print axioms GilbertPlanMetric.width_two_evaluator
