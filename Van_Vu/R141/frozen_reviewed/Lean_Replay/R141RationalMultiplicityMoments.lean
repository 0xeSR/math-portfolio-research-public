
import R141WeightedDimensionStep
namespace R141RationalMoments
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def pPow (sup:SupExists (K:=K))(d:Nat)(x:K):K:=
 x*x*posRoot sup (denom d) x
noncomputable def pRoot (sup:SupExists (K:=K))(d:Nat)(x:K):K:=
 power (posRoot sup (2*denom d+1) x) (denom d)
theorem root_zero (sup:SupExists (K:=K))(n:Nat):posRoot sup n (0:K)=0:=by
 unfold posRoot;rw[dif_neg (by grind)]
theorem root_nonnegative (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x:K)(hx:0≤x):0≤posRoot sup n x:=by
 by_cases h:x=0
 · rw[h,root_zero];grind
 · exact Std.le_of_lt (root_spec sup n hn x (by grind)).1
theorem root_mono_nonneg (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x y:K)(hx:0≤x)(hxy:x≤y):
 posRoot sup n x≤posRoot sup n y:=by
 by_cases h:x=0
 · rw[h,root_zero];exact root_nonnegative sup n hn y (by grind)
 · exact root_mono sup n hn x y (by grind) hxy
theorem pPow_nonneg (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:0≤x):0≤pPow sup d x:=
 OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hx hx) (root_nonnegative sup _ (denom_pos d) x hx)
theorem pPow_positive (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:0<x):0<pPow sup d x:=
 OrderedRing.mul_pos (OrderedRing.mul_pos hx hx) (root_spec sup _ (denom_pos d) x hx).1
theorem pPow_zero (sup:SupExists (K:=K))(d:Nat):pPow sup d (0:K)=0:=by unfold pPow;grind
theorem pPow_mono (sup:SupExists (K:=K))(d:Nat)(x y:K)(hx:0≤x)(hxy:x≤y):pPow sup d x≤pPow sup d y:=by
 have hy:0≤y:=by grind
 have hR:=root_mono_nonneg sup (denom d) (denom_pos d) x y hx hxy
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hxy hx
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hxy hy
 have hsq:x*x≤y*y:=by grind
 have hX:=root_nonnegative sup _ (denom_pos d) x hx
 have hY:=root_nonnegative sup _ (denom_pos d) y hy
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right hsq hX
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hR (OrderedRing.mul_nonneg hy hy)
 unfold pPow;grind
theorem pPow_mul (sup:SupExists (K:=K))(d:Nat)(x y:K)(hx:0≤x)(hy:0≤y):
 pPow sup d (x*y)=pPow sup d x*pPow sup d y:=by
 by_cases h:x=0
 · subst x
   have e:(0:K)*y=0:=by grind
   rw[e,pPow_zero];grind
 · by_cases h':y=0
   · subst y
     have e:x*0=0:=by grind
     rw[e,pPow_zero];grind
   · unfold pPow;rw[root_mul sup _ (denom_pos d) x y (by grind) (by grind)];grind
theorem pRoot_positive (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:0<x):0<pRoot sup d x:=
 R141PoissonAnalytic.power_positive _ (root_spec sup _ (by omega : 0<2*denom d+1) x hx).1 _
theorem pPow_pRoot (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:0<x):pPow sup d (pRoot sup d x)=x:=by
 let q:=denom d
 let r:=posRoot sup (2*q+1) x
 have hq:0<q:=denom_pos d
 have hr:0<r:=(root_spec sup _ (by omega : 0<2*q+1) x hx).1
 have hrP:power r (2*q+1)=x:=(root_spec sup _ (by omega : 0<2*q+1) x hx).2
 have hRoot:posRoot sup q (power r q)=r:=root_eq sup q hq _ _ hr rfl
 unfold pPow pRoot
 change power r q*power r q*posRoot sup q (power r q)=x
 rw[hRoot]
 have e:power r q*power r q*r=power r (2*q+1):=by
   rw[show 2*q+1=q+q+1 by omega,power_add,power_add]
   simp only[power];grind
 rw[e,hrP]
theorem pPow_over_linear (sup:SupExists (K:=K))(d:Nat)(x r:K)(hx:0≤x)(hr:0<r):
 x≤r+pPow sup d x*(r*posRoot sup (denom d) r)⁻¹:=by
 have hR:0<posRoot sup (denom d) r:=(root_spec sup _ (denom_pos d) r hr).1
 have hRprod:0<r*posRoot sup (denom d) r:=OrderedRing.mul_pos hr hR
 have hInv:0<(r*posRoot sup (denom d) r)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hRprod
 have hP:0≤pPow sup d x:=pPow_nonneg sup d x hx
 have hN:=OrderedRing.mul_nonneg hP (show 0≤(r*posRoot sup (denom d) r)⁻¹ by grind)
 by_cases h:x≤r
 · grind
 · have hh:=root_mono sup _ (denom_pos d) r x hr (by grind)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show r≤x by grind) (show 0≤posRoot sup (denom d) r by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hh hx
   have h3:r*posRoot sup (denom d) r≤x*posRoot sup (denom d) x:=by grind
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left h3 hx
   have h5:=OrderedRing.mul_le_mul_of_nonneg_right h4 (show 0≤(r*posRoot sup (denom d) r)⁻¹ by grind)
   have hne:r*posRoot sup (denom d) r≠0:=by grind
   have e:x*(r*posRoot sup (denom d) r)*(r*posRoot sup (denom d) r)⁻¹=x:=by grind
   rw[e] at h5
   unfold pPow
   grind
theorem pPow_min23 (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:0≤x):
 (x≤1→x*x*x≤pPow sup d x)∧(1≤x→x*x≤pPow sup d x):=by
 constructor
 · intro h
   by_cases hz:x=0
   · rw[hz,pPow_zero];grind
   · have hp:0<x:=by grind
     have hP:=power_index_antitone x hp h 1 (denom d) (by have hq:=denom_pos d;omega)
     have he:power x 1=x:=by simp only[power];grind
     rw[he] at hP
     have hR:=root_mono sup (denom d) (denom_pos d) (power x (denom d)) x (R141PoissonAnalytic.power_positive _ hp _) hP
     rw[root_eq sup _ (denom_pos d) _ x hp rfl] at hR
     have hM:=OrderedRing.mul_le_mul_of_nonneg_left hR (OrderedRing.mul_nonneg hx hx)
     exact hM
 · intro h
   have hR:=root_mono sup (denom d) (denom_pos d) 1 x (by grind) h
   have he:posRoot sup (denom d) (1:K)=1:=root_eq sup _ (denom_pos d) _ _ (by grind) (power_one _)
   rw[he] at hR
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hR (OrderedRing.mul_nonneg hx hx)
   unfold pPow
   grind
end R141RationalMoments
#print axioms R141RationalMoments.pPow_pRoot
#print axioms R141RationalMoments.pPow_over_linear
#print axioms R141RationalMoments.pPow_min23

namespace R141RationalMoments
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing R141Gram SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem multiplicity_linear_from_power (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(N X C c:K)
 (_hN:0≤N)(hX:0<X)(hC:0<C)(hc:0<c)(hCX:c≤X)
 (h:power N d≤C*power X (d-1)):
 N≤posRoot sup d (C*c⁻¹)*X:=by
 have hCi:0<C*c⁻¹:=OrderedRing.mul_pos hC (Field.IsOrdered.inv_pos_iff.mpr hc)
 have hR:=root_spec sup d hd _ hCi
 have hB:0<posRoot sup d (C*c⁻¹)*X:=OrderedRing.mul_pos hR.1 hX
 by_cases hq:N≤posRoot sup d (C*c⁻¹)*X
 · exact hq
 · have hP:=power_strict _ N hB (by grind) d hd
   rw[power_product,hR.2] at hP
   have he:d=(d-1)+1:=by omega
   have hXpow:power X d=X*power X (d-1):=by rw[he];rfl
   rw[hXpow] at hP
   have hi:0<c⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hc
   have hcn:c≠0:=by grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hCX (show 0≤c⁻¹ by grind)
   have hCX':1≤c⁻¹*X:=by grind
   have hMult:=OrderedRing.mul_le_mul_of_nonneg_left hCX' (OrderedRing.mul_nonneg (show 0≤C by grind)
     (Std.le_of_lt (R141PoissonAnalytic.power_positive _ hX (d-1))))
   grind
theorem weighted_multiplicity_moments (sup:SupExists (K:=K)){Ω:Type}(P:Volume Ω K)(d:Nat)
 (N X w:Ω→K)(hN:∀x,0≤N x)(hX:∀x,0<X x)(hW:∀x,w x=posRoot sup (denom d) (X x))
 (hNv:P.valid N)(hwv:P.valid w)(hpv:P.valid (fun x=>pPow sup d (N x)))
 (C c M:K)(hC:0<C)(hc:0<c)(_hM:0≤M)
 (hBound:∀x,0<N x→N x≤C*X x∧c≤X x)
 (hEnergy:energy P w N≤M):
 P.I (fun x=>N x*N x)≤(posRoot sup (denom d) c)⁻¹*M∧
 P.I (fun x=>pPow sup d (N x))≤posRoot sup (denom d) C*M:=by
 let r:=posRoot sup (denom d) c
 let a:=posRoot sup (denom d) C
 have hr:0<r:=(root_spec sup _ (denom_pos d) _ hc).1
 have ha:0<a:=(root_spec sup _ (denom_pos d) _ hC).1
 have hrI:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
 have hrN:r≠0:=by grind
 have hSq:P.valid (fun x=>N x*N x):=P.mul _ _ hNv hNv
 have hEnergyV:P.valid (fun x=>w x*(N x*N x)):=P.mul _ _ hwv hSq
 have hPoint2:∀x,N x*N x≤r⁻¹*(w x*(N x*N x)):=by
   intro x
   by_cases h:N x=0
   · rw[h];grind
   · have hB:0<N x:=by have h':=hN x;grind
     have hh:=root_mono sup _ (denom_pos d) c (X x) hc (hBound x hB).2
     rw[←hW x] at hh
     change r≤w x at hh
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right hh (OrderedRing.mul_nonneg (hN x) (hN x))
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0≤r⁻¹ by grind)
     have e:r⁻¹*(r*(N x*N x))=N x*N x:=by grind
     rwa[e] at h2
 have h2:=P.monotone _ _ hSq (P.scale r⁻¹ _ hEnergyV) hPoint2
 rw[P.linear_scale _ _ hEnergyV] at h2
 have h2':=OrderedRing.mul_le_mul_of_nonneg_left hEnergy (show 0≤r⁻¹ by grind)
 have hPointP:∀x,pPow sup d (N x)≤a*(w x*(N x*N x)):=by
   intro x
   by_cases h:N x=0
   · rw[h,pPow_zero];grind
   · have hB:0<N x:=by have h':=hN x;grind
     have hR:=root_mono sup _ (denom_pos d) (N x) (C*X x) hB (hBound x hB).1
     rw[root_mul sup _ (denom_pos d) C (X x) hC (hX x),←hW x] at hR
     have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hR (OrderedRing.mul_nonneg (hN x) (hN x))
     unfold pPow a at *
     grind
 have hp:=P.monotone _ _ hpv (P.scale a _ hEnergyV) hPointP
 rw[P.linear_scale _ _ hEnergyV] at hp
 have hp':=OrderedRing.mul_le_mul_of_nonneg_left hEnergy (show 0≤a by grind)
 exact ⟨Std.le_trans h2 h2',Std.le_trans hp hp'⟩

theorem localized_row_pbound (sup:SupExists (K:=K)){Ω:Type}(P:Volume Ω K)(d:Nat)
 (N:Ω→K)(D:Ω→Prop)(hN:∀x,0≤N x)(hNv:P.valid N)(hD:P.valid (indicator D))
 (hpv:P.valid (fun x=>pPow sup d (N x)))
 (m s C M:K)(hm:0<m)(_hs:0<s)(_hC:0≤C)(_hM:0≤M)
 (hVol:vol P D≤C*s)(hMoment:P.I (fun x=>pPow sup d (N x))≤M*m*s):
 P.I (fun x=>indicator (K:=K) D x*N x)≤(C+M)*pRoot sup d m*s:=by
 let r:=pRoot sup d m
 let u:= (r*posRoot sup (denom d) r)⁻¹
 have hr:0<r:=pRoot_positive sup d m hm
 have hR:0<posRoot sup (denom d) r:=(root_spec sup _ (denom_pos d) _ hr).1
 have hRI:0<u:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos hr hR)
 have hN0:0≤r*posRoot sup (denom d) r:=OrderedRing.mul_nonneg (by grind) (by grind)
 have hNne:r*posRoot sup (denom d) r≠0:=by grind
 have hEq:m*u=r:=by
   have h:=pPow_pRoot sup d m hm
   change r*r*posRoot sup (denom d) r=m at h
   unfold u;grind
 have hPoint:∀x,indicator (K:=K) D x*N x≤r*indicator D x+u*pPow sup d (N x):=by
   intro x
   classical
   by_cases h:D x
   · rw[ind_eq_one _ _ h]
     have hP:=pPow_over_linear sup d (N x) r (hN x) hr
     unfold u;grind
   · rw[ind_eq_zero _ _ h]
     have hp:=pPow_nonneg sup d (N x) (hN x)
     have hm:=OrderedRing.mul_nonneg (show 0≤u by grind) hp
     grind
 have hRight:=P.add _ _ (P.scale r _ hD) (P.scale u _ hpv)
 have h:=P.monotone _ _ (P.mul _ _ hD hNv) hRight hPoint
 rw[P.linear_add _ _ (P.scale r _ hD) (P.scale u _ hpv),P.linear_scale _ _ hD,P.linear_scale _ _ hpv] at h
 have hV:=OrderedRing.mul_le_mul_of_nonneg_left hVol (show 0≤r by grind)
 have hM1:=OrderedRing.mul_le_mul_of_nonneg_left hMoment (show 0≤u by grind)
 have he:u*(M*m*s)=M*r*s:=by grind
 rw[he] at hM1
 unfold vol at hV
 change P.I (fun x=>indicator (K:=K) D x*N x)≤(C+M)*r*s
 grind
end R141RationalMoments
#print axioms R141RationalMoments.multiplicity_linear_from_power
#print axioms R141RationalMoments.weighted_multiplicity_moments
#print axioms R141RationalMoments.localized_row_pbound

namespace R141RationalMoments
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing R141Gram SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem count_nonnegative {Ω:Type}{m:Nat}(D:Fin m→Ω→Prop)(x:Ω):0≤countSet (K:=K) D x:=by
 unfold countSet
 have h:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>indicator (D i) x) (fun i=>ind_pos _ _)
 rwa[sum_zero] at h
theorem count_first_moment {Ω:Type}{m:Nat}(P:Volume Ω K)(D:Fin m→Ω→Prop)(hD:∀i,P.valid (indicator (D i)))(s C:K)
 (hV:∀i,vol P (D i)≤C*s):P.I (countSet (K:=K) D)≤C*(m:K)*s:=by
 unfold countSet
 rw[finite_sum_integral P _ hD]
 have h:=R141Packing.sum_le (fun i=>vol P (D i)) (fun _=>C*s) hV
 rw[sum_const] at h
 unfold vol at h
 grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gram_row_count {Ω:Type}{m:Nat}(P:Volume Ω K)(D:Fin m→Ω→Prop)(hD:∀i,P.valid (indicator (D i)))(i:Fin m):
 sumV (gram P (fun _=>1) (fun j=>indicator (D j)) i)=P.I (fun x=>indicator (K:=K) (D i) x*countSet D x):=by
 let F:=fun j=>indicator (K:=K) (D j)
 have h:=bilinear_finite_sum P (fun _=>1) (F i) (P.const 1) (hD i) F hD (fun _=>1)
 have he:(fun x=>sumV (fun j=> (1:K)*F j x))=countSet (K:=K) D:=by
   funext x
   unfold countSet F
   congr 1;funext j;grind
 rw[he] at h
 have hh:(fun j=>(1:K)*bilinear P (fun _=>1) (F i) (F j))=(gram P (fun _=>1) F i):=by funext j;unfold gram;grind
 rw[hh] at h
 change sumV (gram P (fun _=>1) F i)=_
 rw[←h]
 unfold bilinear F
 congr 1;funext x;grind
theorem cap_gram_operator_pbound (sup:SupExists (K:=K)){Ω:Type}{m:Nat}(P:Volume Ω K)(d:Nat)
 (D:Fin m→Ω→Prop)(hD:∀i,P.valid (indicator (D i)))
 (hpv:P.valid (fun x=>pPow sup d (countSet (K:=K) D x)))
 (s C M:K)(hs:0<s)(hC:0≤C)(hM:0≤M)
 (hVol:∀i,vol P (D i)≤C*s)(hMoment:P.I (fun x=>pPow sup d (countSet D x))≤M*(m:K)*s)
 (f:Ω→K)(hf:P.valid f):
 energy P (fun _=>1)
   (synthesize (fun i=>indicator (D i)) (analysis P (fun _=>1) f (fun i=>indicator (D i))))≤
 ((C+M)*pRoot sup d (m:K)*s)*((C+M)*pRoot sup d (m:K)*s)*energy P (fun _=>1) f:=by
 let R:K:=(C+M)*pRoot sup d (m:K)*s
 have hR:0≤R:=by
   by_cases hm:m=0
   · subst m
     have e:pRoot sup d ((0:Nat):K)=0:=by
       unfold pRoot
       have h0:((0:Nat):K)=0:=by grind
       rw[h0,root_zero]
       have hp:0<denom d:=denom_pos d
       cases h:denom d with
       |zero=>omega
       |succ n=>simp only[power];grind
     unfold R;rw[e];grind
   · have hmp:0<(m:K):=by
       cases m with
       |zero=>exact False.elim (hm rfl)
       |succ n=>exact cast_succ_positive n
     exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (pRoot_positive sup d _ hmp))) (by grind)
 have hNv:P.valid (countSet (K:=K) D):=finite_sum_valid P.toDomain _ hD
 have hRow:∀i,sumV (gram P (fun _=>1) (fun j=>indicator (D j)) i)≤R:=by
   intro i
   rw[gram_row_count P D hD i]
   have hmp:0<(m:K):=by
     cases m with
     |zero=>exact Fin.elim0 i
     |succ n=>exact cast_succ_positive n
   exact localized_row_pbound sup P d _ (D i) (count_nonnegative D) hNv (hD i) hpv (m:K) s C M hmp hs hC hM (hVol i) hMoment
 exact kernel_gram_operator P (fun _=>1) f (P.const 1) hf (fun _=>by grind) (fun j=>indicator (D j)) hD (fun i x=>ind_pos _ _) R hR hRow
end R141RationalMoments
#print axioms R141RationalMoments.count_first_moment
#print axioms R141RationalMoments.cap_gram_operator_pbound

