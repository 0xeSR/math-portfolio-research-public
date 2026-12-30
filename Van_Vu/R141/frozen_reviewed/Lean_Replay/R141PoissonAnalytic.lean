import R141PoissonSeries
import KenyonRealRootStability
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem series_split (a:Nat→K)(n m:Nat):series a (n+m)=series a n+series (fun i=>a (n+i)) m:=by
 induction m with
 |zero=>change series a n=series a n+0;grind
 |succ m ih=>
   rw[Nat.add_succ,series_succ,ih,series_succ];grind
theorem reciprocal_null (sup:SupExists (K:=K)):Conv (fun n=>((n+1:Nat):K)⁻¹) 0:=by
 intro eps he
 obtain ⟨N,hN⟩:=arch_from_sup sup eps⁻¹
 refine ⟨N,?_⟩
 intro k hk
 have h1:=nat_le (K:=K) (show N≤k+1 by omega)
 have h2:eps⁻¹<((k+1:Nat):K):=by grind
 have hp:0<((k+1:Nat):K):=cast_succ_positive k
 have hi:0<((k+1:Nat):K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt h2) (Std.le_of_lt hi)
 rw[Field.mul_inv_cancel (show ((k+1:Nat):K)≠0 by grind)] at h3
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h3 (Std.le_of_lt he)
 have heps:eps*eps⁻¹=1:=Field.mul_inv_cancel (by grind)
 have heq:eps*(eps⁻¹*((k+1:Nat):K)⁻¹)=((k+1:Nat):K)⁻¹:=by calc
   _=(eps*eps⁻¹)*((k+1:Nat):K)⁻¹:=by grind
   _=_:=by rw[heps];grind
 rw[heq] at h4
 unfold SmartSupConvolution.Bound
 grind
theorem weight_decay (sup:SupExists (K:=K))(L:K)(hL:0≤L):Conv (weight L) 0:=by
 obtain ⟨N,hN⟩:=arch_from_sup sup (2*L)
 have hn:2*L≤((N+1:Nat):K):=by have h:=nat_le (K:=K) (show N≤N+1 by omega);grind
 have hq:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hqcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hgeom:∀k,0≤power ((2:K)⁻¹) k∧((k+1:Nat):K)*power ((2:K)⁻¹) k≤1:=by
   intro k;induction k with
   |zero=>simp [power];grind
   |succ k ih=>
     change 0≤(2:K)⁻¹*power ((2:K)⁻¹) k ∧ ((k+2:Nat):K)*((2:K)⁻¹*power ((2:K)⁻¹) k)≤1
     have hp:=OrderedRing.mul_nonneg hq ih.1
     have hcast:((k+2:Nat):K)≤2*((k+1:Nat):K):=by have h:=nat_nonnegative (K:=K) k;grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right hcast hp
     grind
 have hb:∀k,SmartSupConvolution.Bound (weight L N*((k+1:Nat):K)⁻¹) (weight L (N+k)):=by
   intro k
   have h:=tail_geometric L hL N hn k
   have hh:=hgeom k
   have hpos:0≤weight L N:=weight_nonneg L hL N
   have ht:=weight_nonneg L hL (N+k)
   have hk:0<((k+1:Nat):K):=cast_succ_positive k
   have hi:0≤((k+1:Nat):K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hc:=Field.mul_inv_cancel (show ((k+1:Nat):K)≠0 by grind)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hh.2 hi
   have h2:power ((2:K)⁻¹) k≤((k+1:Nat):K)⁻¹:=by
     have heq:(((k+1:Nat):K)*power ((2:K)⁻¹) k)*((k+1:Nat):K)⁻¹=power ((2:K)⁻¹) k:=by calc
       _=(((k+1:Nat):K)*((k+1:Nat):K)⁻¹)*power ((2:K)⁻¹) k:=by grind
       _=_:=by rw[hc];grind
     rw[heq] at h1
     grind
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 hpos
   unfold SmartSupConvolution.Bound
   grind
 have hlim:=conv_mul (fun _=>weight L N) (fun k=>((k+1:Nat):K)⁻¹) (weight L N) 0 (conv_const _) (reciprocal_null sup)
 have hlim':Conv (fun k=>weight L N*((k+1:Nat):K)⁻¹) 0:=by
   have h:weight L N*0=0:=by grind
   rwa[h] at hlim
 have hshift:Conv (fun k=>weight L (N+k)) 0:=conv_by_bound _ _ 0 hlim' (fun k=>by have h:=hb k;unfold SmartSupConvolution.Bound at *;grind)
 intro eps he
 obtain ⟨A,hA⟩:=hshift eps he
 refine ⟨A+N,?_⟩
 intro i hi
 have h:=hA (i-N) (by omega)
 have heq:N+(i-N)=i:=by omega
 change SmartSupConvolution.Bound eps (weight L (N+(i-N))-0) at h
 rwa[heq] at h
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.weight_decay
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem conv_of_tail_bound (sup:SupExists (K:=K))(f e:Nat→K)(N:Nat)(he0:∀k,0≤e k)(he:Conv e 0)
 (hf:∀n m,N≤n→n≤m→Bound (e n) (f m-f n)):
 ∃a,Conv f a∧∀n,N≤n→Bound (e n) (a-f n):=by
 let g:=fun k=>f (N+k)-f N
 have hg:∀k,Bound (e N) (g k):=fun k=>hf N (N+k) (by omega) (by omega)
 obtain ⟨b,φ,hφ,hb⟩:=scalar_bw_from_sup sup g ⟨e N,he0 N,hg⟩
 let a:=b+f N
 have hSub:Conv (fun k=>f (N+φ k)) a:=by
   have h:=conv_add _ (fun _=>f N) b (f N) hb (conv_const _)
   have hEq:(fun k=>g (φ k)+f N)=(fun k=>f (N+φ k)):=by funext k;unfold g;grind
   rwa[hEq] at h
 have hTail:∀n,N≤n→Bound (e n) (a-f n):=by
   intro n hn
   let h:=fun k=>f (N+φ (n+k))-f n
   have hconv:Conv h (a-f n):=by
     exact conv_sub _ _ _ _ (conv_reindex_ge _ _ hSub (fun k=>n+k) (fun k=>by omega)) (conv_const _)
   have hh:∀k,Bound (e n) (h k):=by
     intro k
     exact hf n (N+φ (n+k)) hn (by have hi:=increasing_ge φ hφ (n+k);omega)
   exact ⟨conv_le (fun _=> -e n) h _ _ (conv_const _) hconv (fun k=>(hh k).1),conv_le h (fun _=>e n) _ _ hconv (conv_const _) (fun k=>(hh k).2)⟩
 refine ⟨a,?_,hTail⟩
 intro eps hep
 obtain ⟨M,hM⟩:=he eps hep
 refine ⟨max M N,?_⟩
 intro i hi
 have h1:=hTail i (by omega)
 have h2:=hM i (by omega)
 unfold Bound at *
 grind
theorem poisson_poly_converges (sup:SupExists (K:=K))(lam L M:K)(hlam:0≤lam)(hLL:lam≤L)(hM:0≤M)(φ:Nat→K)
 (hφ:∀k,bounded M (φ k)):
 ∃a,Conv (poissonPoly lam φ) a∧∀n,2*L≤((n+1:Nat):K)→Bound (2*weight L n*M) (a-poissonPoly lam φ n):=by
 have hL:0≤L:=by grind
 obtain ⟨N,hN⟩:=arch_from_sup sup (2*L)
 let e:=fun n=>2*weight L n*M
 have he0:∀n,0≤e n:=by intro n;exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (weight_nonneg L hL n)) hM
 have he:Conv e 0:=by
   have h:=conv_mul _ (fun _=>M) _ _ (conv_mul (fun _=>(2:K)) _ 2 0 (conv_const _) (weight_decay sup L hL)) (conv_const M)
   have hh:2*(0:K)*M=0:=by grind
   rwa[hh] at h
 have hf:∀n m,n≤m→2*L≤((n+1:Nat):K)→Bound (e n) (poissonPoly lam φ m-poissonPoly lam φ n):=by
   intro n m hnm hn
   have heq:n+(m-n)=m:=by omega
   have hs:=series_split (fun k=>weight lam k*φ k) n (m-n)
   rw[heq] at hs
   have ht:=uniform_weighted_tail lam L M hlam hLL hM n (m-n) hn φ hφ
   unfold poissonPoly Bound bounded e at *
   grind
 obtain ⟨a,ha,hTail⟩:=conv_of_tail_bound sup _ e N he0 he (by
   intro n m hn hnm
   apply hf n m hnm
   have h:=nat_le (K:=K) (show N≤n+1 by omega);grind)
 refine ⟨a,ha,?_⟩
 intro n hn
 let f:=fun k=>poissonPoly lam φ (n+k)-poissonPoly lam φ n
 have hc:Conv f (a-poissonPoly lam φ n):=conv_sub _ _ _ _ (conv_reindex_ge _ _ ha (fun k=>n+k) (fun k=>by omega)) (conv_const _)
 have hb:∀k,Bound (e n) (f k):=fun k=>hf n (n+k) (by omega) hn
 exact ⟨conv_le (fun _=> -e n) f _ _ (conv_const _) hc (fun k=>(hb k).1),conv_le f (fun _=>e n) _ _ hc (conv_const _) (fun k=>(hb k).2)⟩
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.poisson_poly_converges
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weight_one (x:K):weight x 1=x:=by
 simp only[weight]
 have h:((1:Nat):K)=1:=by grind
 rw[h];grind
theorem weight_recur (x:K)(n:Nat):((n+1:Nat):K)*weight x (n+1)=x*weight x n:=by
 have h:=Field.mul_inv_cancel (cast_succ_nonzero (K:=K) n)
 change ((n+1:Nat):K)*(weight x n*x*((n+1:Nat):K)⁻¹)=_
 grind
theorem weight_taylor (x y L:K)(hx:0≤x)(hy:0≤y)(hxL:x≤L)(hyL:y≤L)(n:Nat):
 Bound (((2:K)⁻¹)*weight L n*((x-y)*(x-y)))
   (weight x (n+2)-weight y (n+2)-(x-y)*weight y (n+1)):=by
 let d:=x-y
 have hd:0≤d*d:=by
   by_cases h:0≤d
   · exact OrderedRing.mul_nonneg h h
   · have h':0≤-d:=by grind
     have hh:=OrderedRing.mul_nonneg h' h'
     grind
 have h2p:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have h2c:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hL:0≤L:=by grind
 induction n with
 |zero=>
   have hrecx:=weight_recur x 1
   have hrecy:=weight_recur y 1
   rw[weight_one] at hrecx hrecy
   have hcast:((2:Nat):K)=(2:K):=by grind
   rw[hcast] at hrecx hrecy
   have h:weight x 2-weight y 2-(x-y)*weight y 1=(2:K)⁻¹*(d*d):=by
     rw[weight_one];unfold d;grind
   rw[h];simp only[weight]
   unfold Bound d
   have hp:=OrderedRing.mul_nonneg h2p hd
   change 0≤(x-y)*(x-y) at hd
   grind
 |succ n ih=>
   let r:=weight x (n+2)-weight y (n+2)-d*weight y (n+1)
   let R:K:=(2:K)⁻¹*weight L n*(d*d)
   have hR:0≤R:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h2p (weight_nonneg L hL n)) hd
   have hB:Bound R r:=ih
   let S:K:=(2:K)⁻¹*weight L (n+1)*(d*d)
   have hS:0≤S:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h2p (weight_nonneg L hL (n+1))) hd
   have hRecX:=weight_recur x (n+2)
   have hRecY:=weight_recur y (n+2)
   have hRecY':=weight_recur y (n+1)
   have hRecL:=weight_recur L n
   have hrec:((n+3:Nat):K)*(weight x (n+3)-weight y (n+3)-d*weight y (n+2))=
       x*r+(d*d)*weight y (n+1):=by
     unfold r d
     have hcast:((n+3:Nat):K)=((n+2:Nat):K)+1:=by grind
     grind
   have hUpper:=OrderedRing.mul_le_mul_of_nonneg_left hB.2 hx
   have hLower:=OrderedRing.mul_le_mul_of_nonneg_left hB.1 hx
   have hMon:=weight_monotone y L hy hyL (n+1)
   have hY:=weight_nonneg y hy (n+1)
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hMon hd
   have hN:=OrderedRing.mul_nonneg hd hY
   have hXR:=OrderedRing.mul_le_mul_of_nonneg_right hxL hR
   have hEq: L*R+(d*d)*weight L (n+1)=((n+3:Nat):K)*S:=by
     unfold R S
     have hcast:((n+3:Nat):K)=((n+1:Nat):K)+2:=by grind
     grind
   let z:=weight x (n+3)-weight y (n+3)-d*weight y (n+2)
   have hhi:((n+3:Nat):K)*z≤((n+3:Nat):K)*S:=by
     change ((n+3:Nat):K)*z=x*r+(d*d)*weight y (n+1) at hrec
     rw[hrec,←hEq];grind
   have hlo:-(((n+3:Nat):K)*S)≤((n+3:Nat):K)*z:=by
     change ((n+3:Nat):K)*z=x*r+(d*d)*weight y (n+1) at hrec
     rw[hrec,←hEq];grind
   have hPos:0<((n+3:Nat):K):=cast_succ_positive (n+2)
   change Bound S z
   unfold Bound
   constructor
   · by_cases h: -S≤z
     · exact h
     · have h' := OrderedRing.mul_lt_mul_of_pos_left (show z < -S by grind) hPos
       grind
   · by_cases h:z≤S
     · exact h
     · have h' := OrderedRing.mul_lt_mul_of_pos_left (show S<z by grind) hPos
       grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.weight_taylor
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem series_scale (a:Nat→K)(c:K)(n:Nat):series (fun i=>c*a i) n=c*series a n:=by
 unfold series;rw[sumV_scale]
theorem series_bound (a b:Nat→K)(n:Nat)(h:∀i,i<n→Bound (b i) (a i)):Bound (series b n) (series a n):=by
 induction n with
 |zero=>change -(0:K)≤0∧(0:K)≤0;grind
 |succ n ih=>
   have hn:=h n (by omega)
   have hp:=ih (fun i hi=>h i (by omega))
   rw[series_succ,series_succ]
   unfold Bound at *;grind
theorem bound_product (a b A B:K)(_hA:0≤A)(hB:0≤B)(ha:Bound A a)(hb:Bound B b):Bound (A*B) (a*b):=by
 unfold Bound at *
 by_cases h:0≤a
 · have h1:=OrderedRing.mul_le_mul_of_nonneg_left hb.1 h
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb.2 h
   have hp:=OrderedRing.mul_le_mul_of_nonneg_right ha.2 hB
   grind
 · have hn:0≤-a:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hb.1 hn
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb.2 hn
   have hp:=OrderedRing.mul_le_mul_of_nonneg_right (show -a≤A by grind) hB
   grind
theorem poisson_trunc_taylor (x y L M:K)(hx:0≤x)(hy:0≤y)(hxL:x≤L)(hyL:y≤L)(hM:0≤M)
 (φ:Nat→K)(hφ:∀k,bounded M (φ k))(n:Nat):
 Bound (((2:K)⁻¹)*M*((x-y)*(x-y))*poissonPoly L (fun _=>1) n)
   (poissonPoly x φ (n+2)-poissonPoly y φ (n+2)-(x-y)*poissonPoly y (fun k=>φ (k+1)) (n+1)):=by
 let d:=x-y
 let a:=fun k=>(weight x (k+2)-weight y (k+2)-d*weight y (k+1))*φ (k+2)
 let C:K:=(2:K)⁻¹*M*(d*d)
 have hd:0≤d*d:=by
   by_cases h:0≤d
   · exact OrderedRing.mul_nonneg h h
   · have h':0≤-d:=by grind
     have hh:=OrderedRing.mul_nonneg h' h';grind
 have h2:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hL:0≤L:=by grind
 have ht:∀k,Bound (C*weight L k) (a k):=by
   intro k
   have hb:=weight_taylor x y L hx hy hxL hyL k
   have hR:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h2 (weight_nonneg L hL k)) hd
   have hh:=bound_product _ _ _ _ hR hM hb (hφ (k+2))
   unfold C a d at *
   unfold Bound at *;grind
 have h:=series_bound a (fun i=>C*weight L i) n (fun i _=>ht i)
 rw[series_scale] at h
 have he:series (weight L) n=poissonPoly L (fun _=>1) n:=by
   unfold poissonPoly;congr 1;funext i;grind
 rw[he] at h
 have ha:series a n=poissonPoly x φ (n+2)-poissonPoly y φ (n+2)-d*poissonPoly y (fun k=>φ (k+1)) (n+1):=by
   have hpoint:a=(fun k=>(weight x (k+2)*φ (k+2)-weight y (k+2)*φ (k+2))-d*(weight y (k+1)*φ (k+2))):=by
     funext k;unfold a;grind
   rw[hpoint,series_sub,series_sub,series_scale]
   unfold poissonPoly
   rw[series_shift (fun k=>weight x k*φ k) (n+1),series_shift (fun k=>weight y k*φ k) (n+1)]
   rw[series_shift (fun i=>weight x (i+1)*φ (i+1)) n,series_shift (fun i=>weight y (i+1)*φ (i+1)) n,
      series_shift (fun k=>weight y k*φ (k+1)) n]
   rw[weight_one,weight_one]
   simp only[weight]
   unfold d
   grind
 rwa[ha] at h
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.poisson_trunc_taylor
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem poisson_series_taylor (x y L M:K)(hx:0≤x)(hy:0≤y)(hxL:x≤L)(hyL:y≤L)(hM:0≤M)
 (φ:Nat→K)(hφ:∀k,bounded M (φ k))(X Y D E:K)
 (hX:Conv (poissonPoly x φ) X)(hY:Conv (poissonPoly y φ) Y)
 (hD:Conv (poissonPoly y (fun k=>φ (k+1))) D)
 (hE:Conv (poissonPoly L (fun _=>1)) E):
 Bound (((2:K)⁻¹)*M*((x-y)*(x-y))*E) (X-Y-(x-y)*D):=by
 let C:K:=(2:K)⁻¹*M*((x-y)*(x-y))
 let a:=fun n=>poissonPoly x φ (n+2)-poissonPoly y φ (n+2)-(x-y)*poissonPoly y (fun k=>φ (k+1)) (n+1)
 let b:=fun n=>C*poissonPoly L (fun _=>1) n
 have ha:Conv a (X-Y-(x-y)*D):=
   conv_sub _ _ _ _ (conv_sub _ _ _ _ (conv_reindex_ge _ _ hX (fun n=>n+2) (fun n=>by omega))
     (conv_reindex_ge _ _ hY (fun n=>n+2) (fun n=>by omega)))
     (conv_mul _ _ _ _ (conv_const (x-y)) (conv_reindex_ge _ _ hD (fun n=>n+1) (fun n=>by omega)))
 have hb:Conv b (C*E):=conv_mul _ _ _ _ (conv_const C) hE
 have hBound:∀n,Bound (b n) (a n):=fun n=>poisson_trunc_taylor x y L M hx hy hxL hyL hM φ hφ n
 exact ⟨conv_le (fun n=> -b n) a _ _ (conv_neg _ _ hb) ha (fun n=>(hBound n).1),
   conv_le a b _ _ ha hb (fun n=>(hBound n).2)⟩
noncomputable def SeriesValue (_sup:SupExists (K:=K))(lam:K)(φ:Nat→K):K:=open Classical in
 if h:∃a,Conv (poissonPoly lam φ) a then Classical.choose h else 0
theorem series_value_conv (sup:SupExists (K:=K))(lam M:K)(hlam:0≤lam)(hM:0≤M)(φ:Nat→K)
 (hφ:∀k,bounded M (φ k)):Conv (poissonPoly lam φ) (SeriesValue sup lam φ):=by
 obtain ⟨a,ha,_⟩:=poisson_poly_converges sup lam lam M hlam (Std.le_refl _) hM φ hφ
 have h:∃a,Conv (poissonPoly lam φ) a:=⟨a,ha⟩
 unfold SeriesValue
 rw[dif_pos h]
 exact Classical.choose_spec h
theorem series_value_taylor (sup:SupExists (K:=K))(x y L M:K)(hx:0≤x)(hy:0≤y)(hxL:x≤L)(hyL:y≤L)(hM:0≤M)
 (φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 Bound (((2:K)⁻¹)*M*((x-y)*(x-y))*SeriesValue sup L (fun _=>1))
 (SeriesValue sup x φ-SeriesValue sup y φ-(x-y)*SeriesValue sup y (fun k=>φ (k+1))):=by
 apply poisson_series_taylor x y L M hx hy hxL hyL hM φ hφ
 · exact series_value_conv sup x M hx hM φ hφ
 · exact series_value_conv sup y M hy hM φ hφ
 · exact series_value_conv sup y M hy hM _ (fun k=>hφ (k+1))
 · exact series_value_conv sup L 1 (by grind) (by grind) _ (fun k=>by unfold bounded;grind)
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.series_value_taylor
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution SmartSubgradient SmartCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem series_value_sub (sup:SupExists (K:=K))(lam M:K)(hlam:0≤lam)(hM:0≤M)(φ ψ:Nat→K)
 (hφ:∀k,bounded M (φ k))(hψ:∀k,bounded M (ψ k)):
 SeriesValue sup lam (fun k=>φ k-ψ k)=SeriesValue sup lam φ-SeriesValue sup lam ψ:=by
 have hB:∀k,bounded (2*M) (φ k-ψ k):=by
   intro k
   have ha:=hφ k
   have hb:=hψ k
   unfold bounded at *
   grind
 have h1:=series_value_conv sup lam (2*M) hlam (by grind) _ hB
 have h2:=conv_sub _ _ _ _ (series_value_conv sup lam M hlam hM φ hφ) (series_value_conv sup lam M hlam hM ψ hψ)
 have he:∀n,poissonPoly lam (fun k=>φ k-ψ k) n=poissonPoly lam φ n-poissonPoly lam ψ n:=by
   intro n;unfold poissonPoly
   have h:(fun k=>weight lam k*(φ k-ψ k))=(fun k=>weight lam k*φ k-weight lam k*ψ k):=by funext k;grind
   rw[h,series_sub]
 have hh:(fun n=>poissonPoly lam φ n-poissonPoly lam ψ n)=poissonPoly lam (fun k=>φ k-ψ k):=by funext n;exact (he n).symm
 rw[hh] at h2
 exact conv_unique _ _ _ h1 h2
theorem partition_ge_one (sup:SupExists (K:=K))(lam:K)(hlam:0≤lam):
 1≤SeriesValue sup lam (fun _=>1):=by
 have h:∀n,1≤poissonPoly lam (fun _=>1) (n+1):=by
   intro n;induction n with
   |zero=>unfold poissonPoly series;change (1:K)≤0+weight lam 0*1;unfold weight;grind
   |succ n ih=>
     unfold poissonPoly at *
     rw[series_succ]
     have h1:=weight_nonneg lam hlam (n+1)
     grind
 have hConv:=series_value_conv sup lam 1 hlam (by grind) (fun _=>1) (fun k=>by unfold bounded;grind)
 exact conv_le (fun _=>1) (fun n=>poissonPoly lam (fun _=>1) (n+1)) _ _ (conv_const _) (conv_reindex_ge _ _ hConv (fun n=>n+1) (fun n=>by omega)) h
-- Sequential derivative on the nonnegative interval, including one-sided
-- derivative at zero. This is an actual limit of difference quotients.
def DerivativeOn (F:K→K)(y D L:K):Prop:=
 ∀xs:Nat→K,Conv xs y→(∀n,0≤xs n∧xs n≤L∧xs n≠y)→
 Conv (fun n=>(F (xs n)-F y)/(xs n-y)) D
theorem series_derivative (sup:SupExists (K:=K))(y L M:K)(hy:0≤y)(hyL:y≤L)(hM:0≤M)
 (φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 DerivativeOn (fun x=>SeriesValue sup x φ) y (SeriesValue sup y (fun k=>φ (k+1))) L:=by
 intro xs hxs hx
 let D:=SeriesValue sup y (fun k=>φ (k+1))
 let C:K:=(2:K)⁻¹*M*SeriesValue sup L (fun _=>1)
 have hC:0≤C:=by
   have hE:=partition_ge_one sup L (by grind)
   have h1:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h1 hM) (by grind)
 have ht:∀n,Bound (C*posPart (xs n-y)+C*posPart (y-xs n)) ((SeriesValue sup (xs n) φ-SeriesValue sup y φ)/(xs n-y)-D):=by
   intro n
   let d:=xs n-y
   let r:=SeriesValue sup (xs n) φ-SeriesValue sup y φ-d*D
   have hd:d≠0:=by unfold d;have h:=(hx n).2.2;grind
   have hc:=Field.mul_inv_cancel hd
   have hb:=series_value_taylor sup (xs n) y L M (hx n).1 hy (hx n).2.1 hyL hM φ hφ
   have hB:Bound (C*(d*d)) r:=by
     unfold C r D d Bound at *
     grind
   have hEq:(SeriesValue sup (xs n) φ-SeriesValue sup y φ)/(xs n-y)-D=r*d⁻¹:=by unfold r d D;grind
   rw[hEq]
   have hneg:y-xs n= -d:=by unfold d;grind
   change Bound (C*posPart d+C*posPart (y-xs n)) (r*d⁻¹)
   rw[hneg]
   unfold Bound at *
   by_cases h:0≤d
   · have hi:0≤d⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr h
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right hB.1 hi
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right hB.2 hi
     have hc1:(C*(d*d))*d⁻¹=C*d:=by calc
       _=(C*d)*(d*d⁻¹):=by grind
       _=_:=by rw[hc];grind
     have hc2:-(C*(d*d))*d⁻¹= -(C*d):=by grind
     rw[hc2] at h1
     rw[hc1] at h2
     unfold posPart
     rw[if_pos h,if_neg (by grind)]
     grind
   · have hi:0≤-d⁻¹:=by
       have hn: d⁻¹≤0:=by
         by_cases hp:0<d⁻¹
         · have hh:=Field.IsOrdered.inv_pos_iff.mp hp;grind
         · grind
       grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right hB.1 hi
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right hB.2 hi
     have hc1:(C*(d*d))*(-d⁻¹)= -(C*d):=by calc
       _= -(C*d)*(d*d⁻¹):=by grind
       _=_:=by rw[hc];grind
     have hc2:-(C*(d*d))*(-d⁻¹)= C*d:=by grind
     rw[hc2] at h1
     rw[hc1] at h2
     unfold posPart
     rw[if_neg h,if_pos (by grind)]
     grind
 have hzero:Conv (fun n=>xs n-y) 0:=by
   have h:=conv_sub _ _ _ _ hxs (conv_const y)
   have he:y-y=0:=by grind
   rwa[he] at h
 have hz2:Conv (fun n=>y-xs n) 0:=by
   have h:=conv_sub _ _ _ _ (conv_const y) hxs
   have he:y-y=0:=by grind
   rwa[he] at h
 have hp:=conv_posPart _ _ hzero
 have hp2:=conv_posPart _ _ hz2
 have heq:posPart (0:K)=0:=by unfold posPart;rw[if_pos (by grind)]
 rw[heq] at hp hp2
 have hE:=conv_add _ _ _ _ (conv_mul _ _ _ _ (conv_const C) hp) (conv_mul _ _ _ _ (conv_const C) hp2)
 have hz:C*0+C*0=0:=by grind
 rw[hz] at hE
 exact conv_by_bound _ _ D hE ht
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.series_derivative
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def PoissonExpectation (sup:SupExists (K:=K))(lam:K)(φ:Nat→K):K:=
 SeriesValue sup lam φ / SeriesValue sup lam (fun _=>1)
theorem poisson_expectation_derivative (sup:SupExists (K:=K))(y L M:K)(hy:0≤y)(hyL:y≤L)(hM:0≤M)
 (φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 DerivativeOn (fun x=>PoissonExpectation sup x φ) y
     (PoissonExpectation sup y (fun k=>φ (k+1)-φ k)) L:=by
 intro xs hxs hx
 let A:=fun x=>SeriesValue sup x φ
 let B:=fun x=>SeriesValue sup x (fun _=>1)
 let D:=SeriesValue sup y (fun k=>φ (k+1))
 let qa:=fun n=>(A (xs n)-A y)/(xs n-y)
 let qb:=fun n=>(B (xs n)-B y)/(xs n-y)
 have hA:Conv qa D:=series_derivative sup y L M hy hyL hM φ hφ xs hxs hx
 have hB:Conv qb (B y):=series_derivative sup y L 1 hy hyL (by grind) (fun _=>1) (fun k=>by unfold bounded;grind) xs hxs hx
 have hPos:∀n,0<B (xs n):=by intro n;have h:=partition_ge_one sup (xs n) (hx n).1;unfold B;grind
 have hP:0<B y:=by have h:=partition_ge_one sup y hy;unfold B;grind
 have hd:Conv (fun n=>xs n-y) 0:=by
   have h:=conv_sub _ _ _ _ hxs (conv_const y)
   have he:y-y=0:=by grind
   rwa[he] at h
 have hEq:(fun n=>B (xs n))=(fun n=>B y+(xs n-y)*qb n):=by
   funext n
   have hn:xs n-y≠0:=by have h:=(hx n).2.2;grind
   have hc:=Field.mul_inv_cancel hn
   unfold qb;grind
 have hBc:Conv (fun n=>B (xs n)) (B y):=by
   rw[hEq]
   have hh:=conv_add _ _ _ _ (conv_const (B y)) (conv_mul _ _ _ _ hd hB)
   have he:B y+0*B y=B y:=by grind
   rwa[he] at hh
 have hBi:=conv_inv_positive (fun n=>B (xs n)) (B y) hP hBc
 have hQ:Conv (fun n=>(B (xs n))⁻¹*(qa n-(A y/B y)*qb n)) ((B y)⁻¹*(D-(A y/B y)*B y)):=
   conv_mul _ _ _ _ hBi (conv_sub _ _ _ _ hA (conv_mul _ _ _ _ (conv_const _) hB))
 have he:(fun n=>(PoissonExpectation sup (xs n) φ-PoissonExpectation sup y φ)/(xs n-y))=
       (fun n=>(B (xs n))⁻¹*(qa n-(A y/B y)*qb n)):=by
   funext n
   have hn:xs n-y≠0:=by have h:=(hx n).2.2;grind
   have hc:=Field.mul_inv_cancel hn
   have hb:=Field.mul_inv_cancel (show B y≠0 by grind)
   have hbn:=Field.mul_inv_cancel (show B (xs n)≠0 by have h:=hPos n;grind)
   change (A (xs n)/B (xs n)-A y/B y)/(xs n-y)=_
   unfold qa qb;grind
 have hEnd:(B y)⁻¹*(D-(A y/B y)*B y)=PoissonExpectation sup y (fun k=>φ (k+1)-φ k):=by
   unfold PoissonExpectation
   rw[series_value_sub sup y M hy hM (fun k=>φ (k+1)) φ (fun k=>hφ (k+1)) hφ]
   change (B y)⁻¹*(D-(A y/B y)*B y)=(D-A y)/B y
   have hb:=Field.mul_inv_cancel (show B y≠0 by grind)
   grind
 rw[he,←hEnd]
 exact hQ
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.poisson_expectation_derivative
