
import R141DyadicSliceAssembly
namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem fin_interval_count {n:Nat}(l u:Nat)(hlu:l≤u):
 sumV (fun i:Fin n=>indicator (K:=K) (fun _:Unit=>l≤i.val∧i.val≤u) ())≤((u+1-l:Nat):K):=by
 let a:=min n l
 let b:=min n (u+1)
 have hab:a≤b:=by unfold a b;omega
 have ha:a≤n:=by unfold a;omega
 have hb:b≤n:=by unfold b;omega
 have e:(fun i:Fin n=>indicator (K:=K) (fun _:Unit=>l≤i.val∧i.val≤u) ())=
  (fun i=>indicator (fun _:Unit=>i.val<b) ()+(-1:K)*indicator (fun _:Unit=>i.val<a) ()):=by
   funext i
   classical
   have hi:i.val<n:=i.isLt
   by_cases h1:i.val<b <;> by_cases h2:i.val<a
   · have hN:¬(l≤i.val∧i.val≤u):=by unfold a b at *;omega
     rw[ind_eq_zero (fun _:Unit=>l≤i.val∧i.val≤u) () hN,ind_eq_one (fun _:Unit=>i.val<b) () h1,ind_eq_one (fun _:Unit=>i.val<a) () h2]
     grind
   · have hY:l≤i.val∧i.val≤u:=by unfold a b at *;omega
     rw[ind_eq_one (fun _:Unit=>l≤i.val∧i.val≤u) () hY,ind_eq_one (fun _:Unit=>i.val<b) () h1,ind_eq_zero (fun _:Unit=>i.val<a) () h2]
     grind
   · exfalso;omega
   · have hN:¬(l≤i.val∧i.val≤u):=by unfold a b at *;omega
     rw[ind_eq_zero (fun _:Unit=>l≤i.val∧i.val≤u) () hN,ind_eq_zero (fun _:Unit=>i.val<b) () h1,ind_eq_zero (fun _:Unit=>i.val<a) () h2]
     grind
 rw[e,sumV_add,sumV_scale,threshold_sum n b hb,threshold_sum n a ha]
 have hN:b-a≤u+1-l:=by unfold a b;omega
 have hCast:=SmartRealCompactness.nat_le (K:=K) hN
 have hBA:b=a+(b-a):=by omega
 have hCA:((b:Nat):K)=(a:K)+((b-a:Nat):K):=by
   have hh:=congrArg (fun n:Nat=>(n:K)) hBA
   grind
 grind

def widthScale (W:K)(q i:Nat):K:=W*power (2:K)⁻¹ (q*i)
theorem width_index_distance (sup:SupExists (K:=K))(q j k:Nat)(hq:0<q)(hjk:j≤k)
 (W A B:K)(_hW:0<W)(hA:0<A)(_hB:0<B)
 (hUpper:widthScale W q j≤B)(hLower:A≤widthScale W q k):
 ((k-j:Nat):K)≤posRoot sup q (B*A⁻¹):=by
 let r:K:=power (2:K)⁻¹ (q*(k-j))
 let s:K:=power (2:K) (q*(k-j))
 have hr:0<r:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have hs:0<s:=power_positive _ (by grind) _
 have hEq:widthScale W q k=widthScale W q j*r:=by
   unfold widthScale r
   have h:q*k=q*j+q*(k-j):=by
     have he:k=j+(k-j):=by omega
     have h:=congrArg (fun a=>q*a) he
     rwa[Nat.mul_add] at h
   rw[h,power_add];grind
 have hRS:r*s=1:=by
   unfold r s
   rw[←power_product]
   have e:(2:K)⁻¹*2=1:=by grind
   rw[e,power_one]
 rw[hEq] at hLower
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hUpper (show 0≤r by grind)
 have hL:=Std.le_trans hLower hM
 have hM2:=OrderedRing.mul_le_mul_of_nonneg_right hL (show 0≤s by grind)
 have hEq2:B*r*s=B:=by grind
 rw[hEq2] at hM2
 have hI:0<A⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hA
 have hne:A≠0:=by grind
 have hM3:=OrderedRing.mul_le_mul_of_nonneg_right hM2 (show 0≤A⁻¹ by grind)
 have hEq3:A*s*A⁻¹=s:=by grind
 rw[hEq3] at hM3
 have hRoot:=root_mono sup q hq s (B*A⁻¹) hs hM3
 have hS:posRoot sup q s=power (2:K) (k-j):=by
   apply root_eq sup q hq _ _ (R141PoissonAnalytic.power_positive _ (by grind) _)
   unfold s
   rw[power_iterate,Nat.mul_comm (k-j) q]
 rw[hS] at hRoot
 have hBern:=bernoulli_power_lower (2:K) (by grind) (k-j)
 grind
theorem width_active_count {n:Nat}(sup:SupExists (K:=K))(q:Nat)(hq:0<q)(W A B:K)(hW:0<W)(hA:0<A)(hAB:A≤B)
 (S:Fin n→Prop)(hRange:∀i,S i→A≤widthScale W q i.val∧widthScale W q i.val≤B):
 countSet (K:=K) (fun i (_:Unit)=>S i) ()≤5*posRoot sup q (B*A⁻¹):=by
 let R:=posRoot sup q (B*A⁻¹)
 have hi:0<A⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hA
 have hB:0<B:=by grind
 have hBA:0<B*A⁻¹:=OrderedRing.mul_pos hB hi
 have hR:0<R:=(root_spec sup q hq _ hBA).1
 have hAne:A≠0:=by grind
 have hRat:1≤B*A⁻¹:=by have h:=OrderedRing.mul_le_mul_of_nonneg_right hAB (show 0≤A⁻¹ by grind);grind
 have hR1:1≤R:=by
   have h:=root_mono sup q hq 1 _ (by grind) hRat
   have e:posRoot sup q (1:K)=1:=root_eq sup q hq _ _ (by grind) (power_one q)
   rw[e] at h;exact h
 classical
 by_cases hNe:∃i,S i
 · obtain ⟨j,hj⟩:=hNe
   obtain ⟨N,hN,hN1⟩:=nat_ceiling_strict sup R (by grind)
   have hSpread:∀i,S i→j.val-N≤i.val∧i.val≤j.val+N:=by
     intro i hi
     by_cases hji:j.val≤i.val
     · have h:=width_index_distance sup q j.val i.val hq hji W A B hW hA hB (hRange j hj).2 (hRange i hi).1
       have hN':i.val-j.val<N:=by
         by_cases hh:i.val-j.val<N
         · exact hh
         · have hm:=SmartRealCompactness.nat_le (K:=K) (show N≤i.val-j.val by omega)
           grind
       omega
     · have hij:i.val≤j.val:=by omega
       have h:=width_index_distance sup q i.val j.val hq hij W A B hW hA hB (hRange i hi).2 (hRange j hj).1
       have hN':j.val-i.val<N:=by
         by_cases hh:j.val-i.val<N
         · exact hh
         · have hm:=SmartRealCompactness.nat_le (K:=K) (show N≤j.val-i.val by omega)
           grind
       omega
   have hCount:countSet (K:=K) (fun i (_:Unit)=>S i) ()≤
       sumV (fun i:Fin n=>indicator (fun _:Unit=>j.val-N≤i.val∧i.val≤j.val+N) ()):=by
     unfold countSet
     apply R141Packing.sum_le
     intro i
     by_cases h:S i
     · rw[ind_eq_one (fun _:Unit=>S i) () h,ind_eq_one (fun _:Unit=>j.val-N≤i.val∧i.val≤j.val+N) () (hSpread i h)]
       grind
     · rw[ind_eq_zero (fun _:Unit=>S i) () h];exact ind_pos _ ()
   have hI:=fin_interval_count (K:=K) (n:=n) (j.val-N) (j.val+N) (by omega)
   have hNat: j.val+N+1-(j.val-N)≤2*N+1:=by omega
   have hCast:=SmartRealCompactness.nat_le (K:=K) hNat
   have hC:((2*N+1:Nat):K)=2*(N:K)+1:=by grind
   rw[hC] at hCast
   have hF:=Std.le_trans (Std.le_trans hCount hI) hCast
   change countSet (K:=K) (fun i (_:Unit)=>S i) ()≤5*R
   grind
 · rw[count_zero (K:=K) _ () (fun i hi=>hNe ⟨i,hi⟩)]
   change 0≤5*R
   grind
end R141WeightedDyadic
#print axioms R141WeightedDyadic.width_active_count

namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem width_group_root_absorption (sup:SupExists (K:=K)){Ω:Type}{n:Nat}(P:Volume Ω K)
 (d:Nat)(ratio w:Ω→K)(hRatio:∀x,0<ratio x)(hWdef:∀x,w x=posRoot sup (denom d) (ratio x))
 (hw:P.valid w)
 (F:Fin n→Ω→K)(hF:∀i,P.valid (F i))(S:Ω→Fin n→Prop)(hzero:∀x i,¬S x i→F i x=0)
 (W G:K)(hW:0<W)(hG:0<G)(lo hi:Ω→K)(hLo:∀x,0<lo x)(hLH:∀x,lo x≤hi x)
 (hRange:∀x i,S x i→lo x≤widthScale W (denom d) i.val∧widthScale W (denom d) i.val≤hi x)
 (hRatioBound:∀x,hi x*(lo x)⁻¹≤G*ratio x)
 (B:V (K:=K) n)(hB:∀i,energy P (fun x=>w x*w x) (F i)≤B i):
 energy P w (fun x=>sumV (fun i=>F i x))≤5*posRoot sup (denom d) G*sumV B:=by
 let C:=5*posRoot sup (denom d) G
 have hq:0<denom d:=denom_pos d
 have hC:0≤C:=by unfold C;have h:=(root_spec sup _ hq G hG).1;grind
 have hw0:∀x,0≤w x:=by intro x;rw[hWdef];exact Std.le_of_lt (root_spec sup _ hq _ (hRatio x)).1
 have hCount:∀x,sumV (indicator (S x))≤C*w x:=by
   intro x
   have h:=width_active_count sup (denom d) hq W (lo x) (hi x) hW (hLo x) (hLH x) (S x) (hRange x)
   have hPos:0<hi x*(lo x)⁻¹:=OrderedRing.mul_pos (by have h:=hLo x;have hh:=hLH x;grind) (Field.IsOrdered.inv_pos_iff.mpr (hLo x))
   have hR:=root_mono sup _ hq _ _ hPos (hRatioBound x)
   rw[root_mul sup _ hq G (ratio x) hG (hRatio x)] at hR
   have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hR (show 0≤(5:K) by grind)
   have he:countSet (K:=K) (fun i (_:Unit)=>S x i) ()=sumV (indicator (S x)):=by rfl
   rw[he] at h
   rw[hWdef x]
   unfold C
   grind
 exact width_groups_energy P w hw hw0 F hF S hzero C hC hCount B hB

theorem width_group_range_from_active_caps {Ω:Type}{n:Nat}(d:Nat)(W C:K)(_hW:0<W)(_hC:0<C)
 (X L:Ω→K)(_hX:∀x,0<X x)(_hL:∀x,0<L x)
 (S:Ω→Fin n→Prop)
 (hCaps:∀x i,S x i→∃v:K,L x≤2*v∧v≤C*X x*L x∧
    power (2:K)⁻¹ (denom d)*widthScale W (denom d) i.val<v∧v≤widthScale W (denom d) i.val):
 ∀x i,S x i→L x/2≤widthScale W (denom d) i.val∧
 widthScale W (denom d) i.val≤(C*(power (2:K)⁻¹ (denom d))⁻¹)*X x*L x:=by
 intro x i hi
 obtain ⟨v,h1,h2,h3,h4⟩:=hCaps x i hi
 let r:=power (2:K)⁻¹ (denom d)
 have hr:0<r:=R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have hri:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
 have hne:r≠0:=by grind
 have h:=OrderedRing.mul_lt_mul_of_pos_right h3 hri
 change r*widthScale W (denom d) i.val*r⁻¹<v*r⁻¹ at h
 have e:r*widthScale W (denom d) i.val*r⁻¹=widthScale W (denom d) i.val:=by grind
 rw[e] at h
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right h2 (show 0≤r⁻¹ by grind)
 exact ⟨by grind,by grind⟩
end R141WeightedDyadic
#print axioms R141WeightedDyadic.width_group_root_absorption
#print axioms R141WeightedDyadic.width_group_range_from_active_caps

