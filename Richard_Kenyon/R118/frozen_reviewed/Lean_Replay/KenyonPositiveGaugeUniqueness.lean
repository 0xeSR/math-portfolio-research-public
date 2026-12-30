import KenyonFullGaugeSpectrum
import KenyonPositiveInterior
namespace KenyonRootLinearization
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness SmartCovarianceRealization KenyonRealRootStability KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber KenyonRimFiber
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def sroot (sup:SupExists (K:=K))(x:K):K:=open Classical in if h:0≤x then Classical.choose (roots_from_sup sup x h) else 0
theorem sroot_spec (sup:SupExists (K:=K))(x:K)(hx:0≤x):0≤sroot sup x∧sroot sup x*sroot sup x=x:=by
 unfold sroot
 rw[dif_pos hx]
 exact Classical.choose_spec (roots_from_sup sup x hx)
theorem sroot_pos (sup:SupExists (K:=K))(x:K)(hx:0<x):0<sroot sup x:=by
 obtain ⟨h1,h2⟩:=sroot_spec sup x (Std.le_of_lt hx)
 by_cases h:0<sroot sup x
 · exact h
 · have hz:sroot sup x=0:=by grind
   rw[hz] at h2
   have he:x=0:=by grind
   rw[he] at hx
   exact False.elim (Std.lt_irrefl hx)
theorem square_injective (a b:K)(ha:0≤a)(hb:0≤b)(h:a*a=b*b):a=b:=by
 by_cases h0:a+b=0
 · grind
 · have h1:(a-b)*(a+b)=0:=by grind
   grind
theorem sroot_one (sup:SupExists (K:=K)):sroot sup (1:K)=1:=by
 obtain ⟨h1,h2⟩:=sroot_spec sup (1:K) (by grind)
 exact square_injective _ _ h1 (by grind) (by grind)
theorem sroot_mul (sup:SupExists (K:=K))(x y:K)(hx:0≤x)(hy:0≤y):
 sroot sup (x*y)=sroot sup x*sroot sup y:=by
 obtain ⟨hx1,hx2⟩:=sroot_spec sup x hx
 obtain ⟨hy1,hy2⟩:=sroot_spec sup y hy
 obtain ⟨h1,h2⟩:=sroot_spec sup (x*y) (OrderedRing.mul_nonneg hx hy)
 apply square_injective _ _ h1 (OrderedRing.mul_nonneg hx1 hy1)
 grind
theorem sroot_lt_one (sup:SupExists (K:=K))(x:K)(hx:0≤x)(h:x<1):sroot sup x<1:=by
 obtain ⟨h1,h2⟩:=sroot_spec sup x hx
 by_cases hh:sroot sup x<1
 · exact hh
 · exfalso
   have h3:=OrderedRing.mul_nonneg (show 0≤sroot sup x-1 by grind) (show 0≤sroot sup x+1 by grind)
   grind
theorem sroot_gt_one (sup:SupExists (K:=K))(x:K)(h:1<x):1<sroot sup x:=by
 obtain ⟨h1,h2⟩:=sroot_spec sup x (by grind)
 by_cases hh:1<sroot sup x
 · exact hh
 · exfalso
   have h3:=OrderedRing.mul_nonneg (show 0≤1-sroot sup x by grind) (show 0≤1+sroot sup x by grind)
   grind
noncomputable def rootIter (sup:SupExists (K:=K))(x:K):Nat→K
 |0=>x
 |n+1=>sroot sup (rootIter sup x n)
theorem rootIter_pos (sup:SupExists (K:=K))(x:K)(hx:0<x)(n:Nat):0<rootIter sup x n:=by
 induction n with
 |zero=>exact hx
 |succ n ih=>exact sroot_pos sup _ ih
theorem rootIter_one (sup:SupExists (K:=K))(n:Nat):rootIter sup (1:K) n=1:=by
 induction n with
 |zero=>rfl
 |succ n ih=>unfold rootIter;rw[ih,sroot_one]
theorem rootIter_mul (sup:SupExists (K:=K))(x y:K)(hx:0<x)(hy:0<y)(n:Nat):
 rootIter sup (x*y) n=rootIter sup x n*rootIter sup y n:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   unfold rootIter
   rw[ih,sroot_mul]
   · exact Std.le_of_lt (rootIter_pos sup x hx n)
   · exact Std.le_of_lt (rootIter_pos sup y hy n)
theorem rootIter_lt_one (sup:SupExists (K:=K))(x:K)(hx:0<x)(h:x<1)(n:Nat):rootIter sup x n<1:=by
 induction n with
 |zero=>exact h
 |succ n ih=>exact sroot_lt_one sup _ (Std.le_of_lt (rootIter_pos sup x hx n)) ih
theorem rootIter_gt_one (sup:SupExists (K:=K))(x:K)(h:1<x)(n:Nat):1<rootIter sup x n:=by
 induction n with
 |zero=>exact h
 |succ n ih=>exact sroot_gt_one sup _ ih
theorem rootIter_square (sup:SupExists (K:=K))(x:K)(hx:0<x)(n:Nat):
 rootIter sup x (n+1)*rootIter sup x (n+1)=rootIter sup x n:=
 (sroot_spec sup _ (Std.le_of_lt (rootIter_pos sup x hx n))).2
theorem rootIter_converges_one (sup:SupExists (K:=K))(x:K)(hx:0<x):Conv (rootIter sup x) 1:=by
 by_cases h1:x=1
 · subst x
   have he:rootIter sup (1:K)=(fun _=>1):=funext (rootIter_one sup)
   rw[he];exact conv_const 1
 · let f:=rootIter sup x
   have hLim:∃a:K,0<a∧Conv f a:=by
     by_cases hlt:x<1
     · have hMon:MonotoneSeq f:=by
         apply steps_monotone
         intro n
         have h0:=rootIter_pos sup x hx (n+1)
         have h2:=rootIter_lt_one sup x hx hlt (n+1)
         have h3:=rootIter_square sup x hx n
         have h4:=OrderedRing.mul_nonneg (show 0≤rootIter sup x (n+1) by grind)
           (show 0≤1-rootIter sup x (n+1) by grind)
         unfold f;grind
       obtain ⟨a,ha⟩:=monotone_converges sup f hMon ⟨1,fun n=>Std.le_of_lt (rootIter_lt_one sup x hx hlt n)⟩
       have hLow:∀i,x≤f i:=by
         intro i
         have h:=hMon 0 i (by omega)
         exact h
       have hPos:=conv_le (fun _=>x) f x a (conv_const x) ha hLow
       exact ⟨a,by grind,ha⟩
     · have hgt:1<x:=by grind
       have hAnti:AntitoneSeq f:=by
         intro i j hij
         induction j with
         |zero=>
           have h:i=0:=by omega
           subst i
           exact Std.le_refl _
         |succ j ih=>
           by_cases he:i=j+1
           · rw[he];exact Std.le_refl _
           · have hPrev:=ih (by omega)
             have h0:=rootIter_gt_one sup x hgt (j+1)
             have h2:=rootIter_square sup x hx j
             have h3:=OrderedRing.mul_nonneg (show 0≤rootIter sup x (j+1) by grind)
               (show 0≤rootIter sup x (j+1)-1 by grind)
             have hStep:f (j+1)≤f j:=by unfold f;grind
             exact Std.le_trans hStep hPrev
       obtain ⟨a,ha⟩:=antitone_converges sup f hAnti ⟨1,fun n=>Std.le_of_lt (rootIter_gt_one sup x hgt n)⟩
       have hPos:=conv_le (fun _=>1) f 1 a (conv_const 1) ha (fun n=>Std.le_of_lt (rootIter_gt_one sup x hgt n))
       exact ⟨a,by grind,ha⟩
   obtain ⟨a,ha,hConv⟩:=hLim
   have hShift:Conv (fun n=>f (n+1)) a:=conv_reindex_ge _ _ hConv _ (fun n=>by omega)
   have hSquare:=conv_mul _ _ _ _ hShift hShift
   have he:(fun n=>f (n+1)*f (n+1))=f:=funext (rootIter_square sup x hx)
   rw[he] at hSquare
   have heq:=conv_unique _ _ _ hSquare hConv
   have ha1:a=1:=by
     have h0:a≠0:=by grind
     have hc:a*a⁻¹=1:=Field.mul_inv_cancel h0
     have hh:=congrArg (fun z=>z*a⁻¹) heq
     grind
   rw[ha1] at hConv
   exact hConv
end KenyonRootLinearization
#print axioms KenyonRootLinearization.rootIter_converges_one

namespace KenyonNormalizedRootLimits
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartCommonTrace SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability KenyonRootLinearization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def absK (x:K):K:=posPart x+posPart (-x)
theorem absK_nonneg (x:K):0≤absK x:=by unfold absK posPart;split <;> split <;> grind
theorem absK_bounds (x:K): -absK x≤x∧x≤absK x:=by unfold absK posPart;split <;> split <;> grind
theorem absK_pos (x:K)(hx:x≠0):0<absK x:=by
 have h:=absK_nonneg x
 have hh:=absK_bounds x
 grind
theorem absK_zero :absK (0:K)=0:=by unfold absK posPart;split <;> split <;> grind
theorem conv_absK (f:Nat→K)(a:K)(h:Conv f a):Conv (fun k=>absK (f k)) (absK a):=
 conv_add _ _ _ _ (conv_posPart _ _ h) (conv_posPart _ _ (conv_neg _ _ h))
theorem absK_of_nonneg (x:K)(hx:0≤x):absK x=x:=by
 unfold absK posPart;rw[if_pos hx];split <;> grind
theorem absK_of_nonpos (x:K)(hx:x≤0):absK x= -x:=by
 unfold absK posPart
 have hp:0≤ -x:=by grind
 rw[if_pos hp];split <;> grind
theorem absK_div (x d:K)(hd:0<d):absK (x/d)=absK x/d:=by
 have hi:0<d⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hd
 have he:x/d=x*d⁻¹:=by grind
 by_cases hx:0≤x
 · have hp:0≤x/d:=by rw[he];exact OrderedRing.mul_nonneg hx (Std.le_of_lt hi)
   rw[absK_of_nonneg _ hp,absK_of_nonneg _ hx]
 · have hn:x<0:=by grind
   have hp:x/d<0:=by
     rw[he]
     have h:=OrderedRing.mul_pos (show 0< -x by grind) hi
     grind
   rw[absK_of_nonpos _ (Std.le_of_lt hp),absK_of_nonpos _ (Std.le_of_lt hn)]
   grind
theorem normalized_root_limits {n:Nat}(sup:SupExists (K:=K))(f:Fin n→K)(hf:∀i,0<f i)(hne:∃i,f i≠1):
 ∃a:V (K:=K) n,∃φ:Nat→Nat,Increasing φ∧
 ∃δ:Nat→K,∃g:Fin n→Nat→K,
 (∀k,0<δ k)∧Conv δ 0∧(∀i,Conv (g i) (a i))∧
 (∀i k,rootIter sup (f i) (φ k)=1+δ k*g i k)∧sumV (fun i=>absK (a i))=1:=by
 let z:Fin n→Nat→K:=fun i k=>rootIter sup (f i) k-1
 let D:Nat→K:=fun k=>sumV (fun i=>absK (z i k))
 have hZ:∀i,Conv (z i) 0:=by
   intro i
   have h:=conv_sub _ _ _ _ (rootIter_converges_one sup (f i) (hf i)) (conv_const (1:K))
   have he:(1:K)-1=0:=by grind
   rw[he] at h;exact h
 have hDpos:∀k,0<D k:=by
   intro k
   obtain ⟨i,hi⟩:=hne
   have hz:z i k≠0:=by
     unfold z
     by_cases h:f i<1
     · have h1:=rootIter_lt_one sup _ (hf i) h k;grind
     · have h1:=rootIter_gt_one sup (f i) (by grind) k;grind
   have hp:=absK_pos _ hz
   have h:=sum_ge_each (fun j=>absK (z j k)) (fun j=>absK_nonneg _) i
   exact Std.lt_of_lt_of_le hp h
 have hD:Conv D 0:=by
   have h:=conv_sum (fun i k=>absK (z i k)) (fun i=>absK (0:K)) (fun i=>conv_absK _ _ (hZ i))
   simp only[absK_zero,sum_zero] at h
   exact h
 let g:Fin n→Nat→K:=fun i k=>z i k/D k
 have hB:∀i k,Bound 1 (g i k):=by
   intro i k
   have h1:=sum_ge_each (fun j=>absK (z j k)) (fun j=>absK_nonneg _) i
   change absK (z i k)≤D k at h1
   have h2:=absK_bounds (z i k)
   have hi:0<(D k)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (hDpos k)
   have hcan:D k*(D k)⁻¹=1:=Field.mul_inv_cancel (by have h:=hDpos k;grind)
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show -D k≤z i k by grind) (Std.le_of_lt hi)
   have h4:=OrderedRing.mul_le_mul_of_nonneg_right (show z i k≤D k by grind) (Std.le_of_lt hi)
   unfold Bound g;grind
 obtain ⟨a,φ,hφ,ha⟩:=vector_bw g 1 (by grind) hB (scalar_bw_from_sup sup)
 let δ:=fun k=>D (φ k)
 let G:=fun i k=>g i (φ k)
 have hδ:Conv δ 0:=conv_subseq D 0 hD φ hφ
 have hEq:∀i k,rootIter sup (f i) (φ k)=1+δ k*G i k:=by
   intro i k
   unfold δ G g z
   have hh:=hDpos (φ k)
   grind
 have hSum:∀k,sumV (fun i=>absK (G i k))=1:=by
   intro k
   unfold G g
   have he:(fun i=>absK (z i (φ k)/D (φ k)))=(fun i=>(D (φ k))⁻¹*absK (z i (φ k))):=by
     funext i;rw[absK_div _ _ (hDpos _)];grind
   rw[he,sum_scale]
   change (D (φ k))⁻¹*D (φ k)=1
   have h:=hDpos (φ k)
   grind
 have hConv:=conv_sum (fun i k=>absK (G i k)) (fun i=>absK (a i)) (fun i=>conv_absK _ _ (ha i))
 have hF:(fun k=>sumV (fun i=>absK (G i k)))=(fun _=>1):=funext hSum
 rw[hF] at hConv
 have hA:=conv_unique _ _ _ hConv (conv_const 1)
 exact ⟨a,φ,hφ,δ,G,fun k=>hDpos (φ k),hδ,ha,hEq,hA⟩
end KenyonNormalizedRootLimits
#print axioms KenyonNormalizedRootLimits.normalized_root_limits

namespace KenyonWeightedLinearLimits
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartCommonTrace SmartMatrixLimit SmartCompactSequence SmartRealCompactness SmartCovarianceBlock KenyonRealRootStability KenyonRootLinearization KenyonNormalizedRootLimits KenyonPositiveWeights
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem scaled_product2 (d a b:Nat→K)(A B:K)(hd:∀k,0<d k)(hD:Conv d 0)(hA:Conv a A)(hB:Conv b B):
 Conv (fun k=>((1+d k*a k)*(1+d k*b k)-1)/d k) (A+B):=by
 have he:(fun k=>((1+d k*a k)*(1+d k*b k)-1)/d k)=(fun k=>a k+b k+d k*(a k*b k)):=by
   funext k;have h:=hd k;grind
 rw[he]
 have h:=conv_add _ _ _ _ (conv_add _ _ _ _ hA hB) (conv_mul _ _ _ _ hD (conv_mul _ _ _ _ hA hB))
 have hh:A+B+0*(A*B)=A+B:=by grind
 rw[hh] at h
 exact h
theorem scaled_product3 (d a b c:Nat→K)(A B C:K)(hd:∀k,0<d k)(hD:Conv d 0)(hA:Conv a A)(hB:Conv b B)(hC:Conv c C):
 Conv (fun k=>((1+d k*a k)*(1+d k*b k)*(1+d k*c k)-1)/d k) (A+B+C):=by
 have he:(fun k=>((1+d k*a k)*(1+d k*b k)*(1+d k*c k)-1)/d k)=
   (fun k=>a k+b k+c k+d k*(a k*b k+a k*c k+b k*c k)+d k*d k*(a k*b k*c k)):=by
   funext k;have h:=hd k;grind
 rw[he]
 have h1:=conv_add _ _ _ _ (conv_add _ _ _ _ hA hB) hC
 have h2:=conv_mul _ _ _ _ hD (conv_add _ _ _ _ (conv_add _ _ _ _ (conv_mul _ _ _ _ hA hB) (conv_mul _ _ _ _ hA hC)) (conv_mul _ _ _ _ hB hC))
 have h3:=conv_mul _ _ _ _ (conv_mul _ _ _ _ hD hD) (conv_mul _ _ _ _ (conv_mul _ _ _ _ hA hB) hC)
 have h:=conv_add _ _ _ _ (conv_add _ _ _ _ h1 h2) h3
 have hh:A+B+C+0*(A*B+A*C+B*C)+0*0*(A*B*C)=A+B+C:=by grind
 rw[hh] at h
 exact h
theorem root_deviation_sign (sup:SupExists (K:=K))(x y d:K)(hx:0<x)(hy:0<y)(hd:0<d)(n:Nat):
 0≤(x-y)*((rootIter sup (x/y) n-1)/d):=by
 have hRat:=div_positive x y hx hy
 have hi:0<d⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hd
 by_cases he:x=y
 · rw[he];grind
 · by_cases h:x<y
   · have h1:=rootIter_lt_one sup _ hRat (div_lt_one x y h hy) n
     have h2:0≤ -(x-y):=by grind
     have h3:0≤ -(rootIter sup (x/y) n-1):=by grind
     have h4:=OrderedRing.mul_nonneg h2 (OrderedRing.mul_nonneg h3 (Std.le_of_lt hi))
     grind
   · have h1:=rootIter_gt_one sup _ (div_gt_one x y (by grind) hy) n
     have h2:0≤x-y:=by grind
     have h3:0≤rootIter sup (x/y) n-1:=by grind
     have h4:=OrderedRing.mul_nonneg h2 (OrderedRing.mul_nonneg h3 (Std.le_of_lt hi))
     grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem row_col_triangle_sum_zero {m:Nat}(D:Fin m→Fin m→K)(a b:Fin m→K)(t:K)
 (hR:∀i,sumV (D i)=0)(hC:∀j,sumV (fun i=>D i j)=0)
 (hT:sumV (fun i=>sumV (fun j=>if j.val<i.val then D i j else 0))=0):
 sumV (fun i=>sumV (fun j=>D i j*(a i+b j+(if j.val<i.val then t else 0))))=0:=by
 have hExp:(fun i=>sumV (fun j=>D i j*(a i+b j+(if j.val<i.val then t else 0))))=
  (fun i=>sumV (fun j=>a i*D i j)+sumV (fun j=>b j*D i j)+t*sumV (fun j=>if j.val<i.val then D i j else 0)):=by
   funext i
   have he:(fun j=>D i j*(a i+b j+(if j.val<i.val then t else 0)))=
     (fun j=>a i*D i j+b j*D i j+t*(if j.val<i.val then D i j else 0)):=by
     funext j;split <;> grind
   rw[he,sum_add,sum_add,sum_scale,sum_scale]
 rw[hExp,sum_add,sum_add,sum_scale,hT]
 have hFirst:sumV (fun i=>sumV (fun j=>a i*D i j))=0:=by
   have he:(fun i=>sumV (fun j=>a i*D i j))=(fun _:Fin m=>0):=by
     funext i;rw[sum_scale,hR];grind
   rw[he,sum_zero]
 have hSecond:sumV (fun i=>sumV (fun j=>b j*D i j))=0:=by
   rw[sum_comm]
   have he:(fun j=>sumV (fun i=>b j*D i j))=(fun _:Fin m=>0):=by
     funext j;rw[sum_scale,hC];grind
   rw[he,sum_zero]
 rw[hFirst,hSecond];grind
theorem nonnegative_matrix_each_zero {m:Nat}(M:Fin m→Fin m→K)(h:∀i j,0≤M i j)(h0:sumV (fun i=>sumV (M i))=0):
 ∀i j,M i j=0:=by
 intro i j
 have hRow:∀i,0≤sumV (M i):=fun i=>sum_nonnegative (M i) (h i)
 have h1:=sum_ge_each (fun i=>sumV (M i)) hRow i
 rw[h0] at h1
 have h2:=sum_ge_each (M i) (h i) j
 have h3:=h i j
 grind
end KenyonWeightedLinearLimits
#print axioms KenyonWeightedLinearLimits.row_col_triangle_sum_zero

namespace KenyonPositiveTableUniqueness
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartCommonTrace SmartMatrixLimit SmartCompactSequence SmartRealCompactness SmartCovarianceBlock KenyonRealRootStability KenyonRootLinearization KenyonNormalizedRootLimits KenyonWeightedLinearLimits KenyonPositiveWeights
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def rowIndex {m:Nat}(i:Fin m):Fin (2*m+1):=⟨i.val,by have h:=i.isLt;omega⟩
def colIndex {m:Nat}(i:Fin m):Fin (2*m+1):=⟨m+i.val,by have h:=i.isLt;omega⟩
def tIndex (m:Nat):Fin (2*m+1):=⟨2*m,by omega⟩
def factorVec {m:Nat}(A B:Fin m→K)(C:K)(i:Fin (2*m+1)):K:=
 if h:i.val<m then A ⟨i.val,h⟩ else if h':i.val<2*m then B ⟨i.val-m,by omega⟩ else C
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem factor_row {m:Nat}(A B:Fin m→K)(C:K)(i:Fin m):factorVec A B C (rowIndex i)=A i:=by
 unfold factorVec rowIndex
 rw[dif_pos i.isLt]
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem factor_col {m:Nat}(A B:Fin m→K)(C:K)(i:Fin m):factorVec A B C (colIndex i)=B i:=by
 unfold factorVec colIndex
 simp only
 rw[dif_neg (by omega),dif_pos (by have h:=i.isLt;omega)]
 congr
 omega
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem factor_t {m:Nat}(A B:Fin m→K)(C:K):factorVec A B C (tIndex m)=C:=by
 unfold factorVec tIndex
 simp only
 rw[dif_neg (by omega),dif_neg (by omega)]
theorem multiplicative_table_unique (sup:SupExists (K:=K))(m:Nat)(hm:2≤m)(U V:Fin m→Fin m→K)
 (hU:∀i j,0<U i j)(hV:∀i j,0<V i j)(A B:Fin m→K)(C:K)
 (hA:∀i,0<A i)(hB:∀j,0<B j)(hC:0<C)(hA0:A ⟨0,by omega⟩=1)
 (hRatio:∀i j,U i j/V i j=A i*B j*(if j.val<i.val then C else 1))
 (hR:∀i,sumV (fun j=>U i j-V i j)=0)(hCol:∀j,sumV (fun i=>U i j-V i j)=0)
 (hT:sumV (fun i=>sumV (fun j=>if j.val<i.val then U i j-V i j else 0))=0):U=V:=by
 let f:=factorVec A B C
 have hf:∀i,0<f i:=by intro i;unfold f factorVec;split;exact hA _;split;exact hB _;exact hC
 by_cases hne:∃i,f i≠1
 · obtain ⟨a,φ,hφ,d,g,hd,hD,hConv,hExact,hSum⟩:=normalized_root_limits sup f hf hne
   let L:Fin m→Fin m→K:=fun i j=>a (rowIndex i)+a (colIndex j)+(if j.val<i.val then a (tIndex m) else 0)
   have hRootA:∀i k,rootIter sup (A i) (φ k)=1+d k*g (rowIndex i) k:=by
     intro i k
     have h:=hExact (rowIndex i) k
     unfold f at h;rw[factor_row] at h
     exact h
   have hRootB:∀i k,rootIter sup (B i) (φ k)=1+d k*g (colIndex i) k:=by
     intro i k
     have h:=hExact (colIndex i) k
     unfold f at h;rw[factor_col] at h
     exact h
   have hRootC:∀k,rootIter sup C (φ k)=1+d k*g (tIndex m) k:=by
     intro k
     have h:=hExact (tIndex m) k
     unfold f at h;rw[factor_t] at h
     exact h
   have hL:∀i j,Conv (fun k=>(rootIter sup (U i j/V i j) (φ k)-1)/d k) (L i j):=by
     intro i j
     by_cases hj:j.val<i.val
     · have he:∀k,rootIter sup (U i j/V i j) (φ k)=
         (1+d k*g (rowIndex i) k)*(1+d k*g (colIndex j) k)*(1+d k*g (tIndex m) k):=by
         intro k
         rw[hRatio i j,if_pos hj,rootIter_mul sup (A i*B j) C (OrderedRing.mul_pos (hA i) (hB j)) hC,
            rootIter_mul sup (A i) (B j) (hA i) (hB j),hRootA,hRootB,hRootC]
       have hE:(fun k=>(rootIter sup (U i j/V i j) (φ k)-1)/d k)=
         (fun k=>((1+d k*g (rowIndex i) k)*(1+d k*g (colIndex j) k)*(1+d k*g (tIndex m) k)-1)/d k):=by
         funext k;rw[he]
       rw[hE]
       unfold L;rw[if_pos hj]
       exact scaled_product3 d (g (rowIndex i)) (g (colIndex j)) (g (tIndex m)) _ _ _ hd hD (hConv _) (hConv _) (hConv _)
     · have he:∀k,rootIter sup (U i j/V i j) (φ k)=(1+d k*g (rowIndex i) k)*(1+d k*g (colIndex j) k):=by
         intro k
         have hEq:U i j/V i j=A i*B j:=by rw[hRatio i j,if_neg hj];grind
         rw[hEq,rootIter_mul sup (A i) (B j) (hA i) (hB j),hRootA,hRootB]
       have hE:(fun k=>(rootIter sup (U i j/V i j) (φ k)-1)/d k)=
         (fun k=>((1+d k*g (rowIndex i) k)*(1+d k*g (colIndex j) k)-1)/d k):=by
         funext k;rw[he]
       rw[hE]
       unfold L;rw[if_neg hj]
       have h:=scaled_product2 d (g (rowIndex i)) (g (colIndex j)) _ _ hd hD (hConv _) (hConv _)
       have hEq:a (rowIndex i)+a (colIndex j)+0=a (rowIndex i)+a (colIndex j):=by grind
       rw[hEq];exact h
   let D:Fin m→Fin m→K:=fun i j=>U i j-V i j
   have hNon:∀i j,0≤D i j*L i j:=by
     intro i j
     have h:=conv_mul _ _ _ _ (conv_const (D i j)) (hL i j)
     exact conv_le _ _ _ _ (conv_const 0) h (fun k=>root_deviation_sign sup _ _ _ (hU i j) (hV i j) (hd k) (φ k))
   have hZero:sumV (fun i=>sumV (fun j=>D i j*L i j))=0:=row_col_triangle_sum_zero D _ _ _ hR hCol hT
   have hZ:∀i j,D i j*L i j=0:=nonnegative_matrix_each_zero _ hNon hZero
   have hL0:∀i j,L i j=0:=by
     intro i j
     by_cases h:D i j=0
     · have he:U i j/V i j=1:=by unfold D at h;have hh:=hV i j;grind
       have hF:(fun k=>(rootIter sup (U i j/V i j) (φ k)-1)/d k)=(fun _=>0):=by
         funext k;rw[he,rootIter_one];grind
       have hConv':=hL i j
       rw[hF] at hConv'
       exact conv_unique _ _ _ hConv' (conv_const 0)
     · have h0:=hZ i j
       grind
   let i0:Fin m:=⟨0,by omega⟩
   let i1:Fin m:=⟨1,by omega⟩
   have h0a:a (rowIndex i0)=0:=by
     have hG:∀k,g (rowIndex i0) k=0:=by
       intro k
       have hh:=hRootA i0 k
       change A i0=1 at hA0
       rw[hA0,rootIter_one] at hh
       have hpos:=hd k
       grind
     have hF:g (rowIndex i0)=(fun _=>0):=funext hG
     have h:=hConv (rowIndex i0)
     rw[hF] at h
     exact conv_unique _ _ _ h (conv_const 0)
   have hB0:∀j,a (colIndex j)=0:=by
     intro j
     have h:=hL0 i0 j
     unfold L at h
     have hn:¬j.val<i0.val:=by change ¬j.val<0;omega
     rw[if_neg hn,h0a] at h
     grind
   have hA0':∀i,a (rowIndex i)=0:=by
     intro i
     have h:=hL0 i i
     unfold L at h
     rw[if_neg (by omega),hB0] at h
     grind
   have hT0:a (tIndex m)=0:=by
     have h:=hL0 i1 i0
     unfold L at h
     have hp:i0.val<i1.val:=by change 0<1;omega
     rw[if_pos hp,hA0',hB0] at h
     grind
   have hAll:∀i,a i=0:=by
     intro i
     by_cases hi:i.val<m
     · have h:i=rowIndex (⟨i.val,hi⟩:Fin m):=by apply Fin.ext;rfl
       rw[h,hA0']
     · by_cases hj:i.val<2*m
       · have h:i=colIndex (⟨i.val-m,by omega⟩:Fin m):=by apply Fin.ext;unfold colIndex;simp;omega
         rw[h,hB0]
       · have h:i=tIndex m:=by apply Fin.ext;unfold tIndex;have hh:=i.isLt;simp;omega
         rw[h,hT0]
   have he:(fun i=>absK (a i))=(fun _:Fin (2*m+1)=>0):=by funext i;rw[hAll,absK_zero]
   rw[he,sum_zero] at hSum
   grind
 · have hOne:∀i,f i=1:=by
     intro i
     by_cases h:f i=1
     · exact h
     · exact False.elim (hne ⟨i,h⟩)
   have hA':∀i,A i=1:=by intro i;have h:=hOne (rowIndex i);unfold f at h;rw[factor_row] at h;exact h
   have hB':∀i,B i=1:=by intro i;have h:=hOne (colIndex i);unfold f at h;rw[factor_col] at h;exact h
   have hC':C=1:=by have h:=hOne (tIndex m);unfold f at h;rw[factor_t] at h;exact h
   funext i j
   have h:=hRatio i j
   rw[hA',hB',hC'] at h
   have hVj:=hV i j
   split at h <;> grind
end KenyonPositiveTableUniqueness
#print axioms KenyonPositiveTableUniqueness.multiplicative_table_unique

namespace KenyonPositiveRimUniqueness
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber KenyonRimFiber KenyonPositiveInterior KenyonPositiveWeights KenyonPositiveTableUniqueness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def PositiveRim (m:Nat)(w:Rim K):Prop:=
 ∀i,i<m→0<w.a i∧0<w.b i∧0<w.r i∧0<w.c i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_pre (f:Nat→K)(m:Nat):sumV (fun i:Fin m=>f i.val)=pre f m:=by
 induction m with
 |zero=>rfl
 |succ m ih=>
   change sumV (fun i:Fin m=>f i.val)+f m=pre f m+f m
   rw[ih]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_sub {m:Nat}(f g:Fin m→K):sumV (fun i=>f i-g i)=sumV f-sumV g:=by
 induction m with
 |zero=>change 0=0-0;grind
 |succ m ih=>
   unfold sumV
   rw[ih]
   grind
theorem sumOn_range_positive (f:Nat→K)(m:Nat)(hm:0<m)(h:∀i,i<m→0<f i):
 0<sumOn (List.range m) f:=by
 rw[←prefix_range,←sumV_pre]
 let i0:Fin m:=⟨0,hm⟩
 have h1:=sum_ge_each (fun i:Fin m=>f i.val) (fun i=>Std.le_of_lt (h i.val i.isLt)) i0
 exact Std.lt_of_lt_of_le (h 0 hm) h1
theorem matching_positive (m:Nat)(w:Rim K)(h:PositiveRim m w)(i j:Nat)(hi:i<m)(hj:j<m):
 0<matchingWeight w.a w.b w.r w.c m i j:=by
 unfold matchingWeight
 apply OrderedRing.mul_pos
 · exact OrderedRing.mul_pos (h i hi).2.2.1 (h j hj).2.2.2
 · apply product_positive
   intro k hk
   apply OrderedRing.mul_pos <;> unfold chooseFactor
   · split;exact (h k hk).1;grind
   · split;exact (h k hk).2.1;grind
theorem normalized_matching_positive (m:Nat)(hm:0<m)(w:Rim K)(h:PositiveRim m w)(i j:Nat)(hi:i<m)(hj:j<m):
 0<normalizedMatching w.a w.b w.r w.c m i j:=by
 unfold normalizedMatching
 apply div_positive _ _ (matching_positive m w h i j hi hj)
 unfold matchingTotal
 apply sumOn_range_positive _ m hm
 intro k hk
 exact sumOn_range_positive _ m hm (fun l hl=>matching_positive m w h k l hk hl)
theorem positive_table_parameters (m:Nat)(hm:2≤m)(w:Rim K)(hNon:NonzeroRim w.a w.b w.r w.c m)(hPos:PositiveRim m w):
 ∃r c:Nat→K,∃t:K,0<t∧(∀i,i<m→0<r i∧0<c i)∧
 (∀i j (hi:i<m)(hj:j<m),rimTable m w ⟨i,hi⟩ ⟨j,hj⟩=table r c t i j):=by
 obtain ⟨r,c,t,ht,hNZ,hEq,hN⟩:=every_rim_weight_table_is_canonical w.a w.b w.r w.c m (by omega)
   (fun i hi=>(hNon.1 i hi).1) (fun i hi=>(hNon.1 i hi).2.1) (fun i hi=>(hNon.1 i hi).2.2.1) (fun i hi=>(hNon.1 i hi).2.2.2) hNon.2
 have hTable:∀i j,i<m→j<m→0<table r c t i j:=by
   intro i j hi hj
   rw[←hEq i j hi hj]
   exact normalized_matching_positive m (by omega) w hPos i j hi hj
 have hT:0<t:=by
   have h00:=hTable 0 0 (by omega) (by omega)
   have h01:=hTable 0 1 (by omega) (by omega)
   have h10:=hTable 1 0 (by omega) (by omega)
   have h11:=hTable 1 1 (by omega) (by omega)
   have hCross:table r c t 1 0*table r c t 0 1/(table r c t 0 0*table r c t 1 1)=t:=by
     unfold table
     have hr0: r 0≠0:=(hNZ 0 (by omega)).1
     have hr1: r 1≠0:=(hNZ 1 (by omega)).1
     have hc0: c 0≠0:=(hNZ 0 (by omega)).2
     have hc1: c 1≠0:=(hNZ 1 (by omega)).2
     grind
   rw[←hCross]
   exact div_positive _ _ (OrderedRing.mul_pos h10 h01) (OrderedRing.mul_pos h00 h11)
 let rr:Nat→K:=fun i=>table r c t i 0/(if 0<i then t else 1)
 let cc:Nat→K:=fun j=>table r c t 0 j/table r c t 0 0
 have hrEq:∀i,rr i=r i*c 0:=by
   intro i;unfold rr table
   have h:(if 0<i then t else 1)≠0:=by split <;> grind
   grind
 have hcEq:∀j,cc j=c j/c 0:=by
   intro j;unfold cc table
   simp
   have hr0: r 0≠0:=(hNZ 0 (by omega)).1
   have hc0: c 0≠0:=(hNZ 0 (by omega)).2
   have hprod:r 0*c 0≠0:=by grind
   grind
 refine ⟨rr,cc,t,hT,?_,?_⟩
 · intro i hi
   constructor
   · unfold rr;apply div_positive _ _ (hTable i 0 hi (by omega))
     split;exact hT;grind
   · exact div_positive _ _ (hTable 0 i (by omega) hi) (hTable 0 0 (by omega) (by omega))
 · intro i j hi hj
   change normalizedMatching w.a w.b w.r w.c m i j=table rr cc t i j
   rw[hEq i j hi hj]
   unfold table
   rw[hrEq i,hcEq j]
   have h0: c 0≠0:=(hNZ 0 (by omega)).2
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rim_row_sum (m:Nat)(w:Rim K)(i:Fin m):sumV (rimTable m w i)=normalizedRow w.a w.b w.r w.c m i.val:=by
 change sumV (fun j:Fin m=>normalizedMatching w.a w.b w.r w.c m i.val j.val)=_
 rw[sumV_pre,prefix_range]
 rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rim_col_sum (m:Nat)(w:Rim K)(j:Fin m):sumV (fun i=>rimTable m w i j)=normalizedCol w.a w.b w.r w.c m j.val:=by
 change sumV (fun i:Fin m=>normalizedMatching w.a w.b w.r w.c m i.val j.val)=_
 rw[sumV_pre (fun i=>normalizedMatching w.a w.b w.r w.c m i j.val) m,prefix_range]
 rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rim_tri_sum (m:Nat)(w:Rim K):sumV (fun i=>sumV (fun j=>if j.val<i.val then rimTable m w i j else 0))=normalizedTriangular w.a w.b w.r w.c m:=by
 have h:(fun i:Fin m=>sumV (fun j:Fin m=>if j.val<i.val then rimTable m w i j else 0))=
   (fun i:Fin m=>sumOn (List.range m) (fun j=>if j<i.val then normalizedMatching w.a w.b w.r w.c m i.val j else 0)):=by
   funext i
   change sumV (fun j:Fin m=>if j.val<i.val then normalizedMatching w.a w.b w.r w.c m i.val j.val else 0)=_
   rw[sumV_pre (fun j=>if j<i.val then normalizedMatching w.a w.b w.r w.c m i.val j else 0) m,prefix_range]
 rw[h,sumV_pre (fun i=>sumOn (List.range m) (fun j=>if j<i then normalizedMatching w.a w.b w.r w.c m i j else 0)) m,prefix_range]
 rfl
theorem positive_original_gauge_unique (sup:SupExists (K:=K))(m:Nat)(hm:2≤m)(v:Margins K)(w w':Rim K)
 (hw:RimTarget m v w)(hw':RimTarget m v w')
 (hp:PositiveRim m w)(hp':PositiveRim m w'):SameGauge m w w':=by
 obtain ⟨r,c,t,ht,hRC,hW⟩:=positive_table_parameters m hm w hw.1 hp
 obtain ⟨R,C,T,hT,hRC',hW'⟩:=positive_table_parameters m hm w' hw'.1 hp'
 let d:K:=r 0/R 0
 have hd:0<d:=div_positive _ _ (hRC 0 (by omega)).1 (hRC' 0 (by omega)).1
 let A:Fin m→K:=fun i=>(r i.val/R i.val)/d
 let B:Fin m→K:=fun j=>(c j.val/C j.val)*d
 let E:=t/T
 have hA:∀i,0<A i:=fun i=>div_positive _ _ (div_positive _ _ (hRC i.val i.isLt).1 (hRC' i.val i.isLt).1) hd
 have hB:∀j,0<B j:=fun j=>OrderedRing.mul_pos (div_positive _ _ (hRC j.val j.isLt).2 (hRC' j.val j.isLt).2) hd
 have hE:0<E:=div_positive _ _ ht hT
 have hA0:A ⟨0,by omega⟩=1:=by
   change d/d=1
   grind
 have hRatio:∀i j,rimTable m w i j/rimTable m w' i j=A i*B j*(if j.val<i.val then E else 1):=by
   intro i j
   rw[hW i.val j.val i.isLt j.isLt,hW' i.val j.val i.isLt j.isLt]
   unfold A B E table
   have hd0:d≠0:=by grind
   have hR:R i.val≠0:=by have h:=(hRC' i.val i.isLt).1;grind
   have hC:C j.val≠0:=by have h:=(hRC' j.val j.isLt).2;grind
   split <;> grind
 have hrow:∀i,sumV (fun j=>rimTable m w i j-rimTable m w' i j)=0:=by
   intro i;rw[sumV_sub,rim_row_sum,rim_row_sum,(hw.2.1 i.val i.isLt).1,(hw'.2.1 i.val i.isLt).1];grind
 have hcol:∀j,sumV (fun i=>rimTable m w i j-rimTable m w' i j)=0:=by
   intro j;rw[sumV_sub,rim_col_sum,rim_col_sum,(hw.2.1 j.val j.isLt).2,(hw'.2.1 j.val j.isLt).2];grind
 have htri:sumV (fun i=>sumV (fun j=>if j.val<i.val then rimTable m w i j-rimTable m w' i j else 0))=0:=by
   have he:(fun i=>sumV (fun j=>if j.val<i.val then rimTable m w i j-rimTable m w' i j else 0))=
      (fun i=>sumV (fun j=>if j.val<i.val then rimTable m w i j else 0)-sumV (fun j=>if j.val<i.val then rimTable m w' i j else 0)):=by
     funext i
     have h:(fun j=>if j.val<i.val then rimTable m w i j-rimTable m w' i j else 0)=
        (fun j=>(if j.val<i.val then rimTable m w i j else 0)-(if j.val<i.val then rimTable m w' i j else 0)):=by
       funext j;split <;> grind
     rw[h,sumV_sub]
   rw[he,sumV_sub,rim_tri_sum,rim_tri_sum,hw.2.2,hw'.2.2]
   grind
 have heq:=multiplicative_table_unique sup m hm (rimTable m w) (rimTable m w')
   (fun i j=>normalized_matching_positive m (by omega) w hp i.val j.val i.isLt j.isLt)
   (fun i j=>normalized_matching_positive m (by omega) w' hp' i.val j.val i.isLt j.isLt)
   A B E hA hB hE hA0 hRatio hrow hcol htri
 apply (gauge_iff_same_table w.a w.b w.r w.c w'.a w'.b w'.r w'.c m hm hw.1 hw'.1).mpr
 intro i j hi hj
 exact congrFun (congrFun heq ⟨i,hi⟩) ⟨j,hj⟩
end KenyonPositiveRimUniqueness
#print axioms KenyonPositiveRimUniqueness.positive_original_gauge_unique


namespace KenyonPositivePhysicalGauge
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber KenyonRimFiber KenyonComplexCompact KenyonComplexEmbedding KenyonComplexUniformBase KenyonComplexCounting KenyonFullComplexRootSpectrum KenyonComplexGaugeBridge KenyonFullGaugeSpectrum KenyonPositiveRoot KenyonPositiveWeights
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
def PositiveRim (m:Nat)(w:Rim K):Prop:=
 ∀i,i<m→0<w.a i∧0<w.b i∧0<w.r i∧0<w.c i
theorem safe_algebraic (m:Nat)(v:Margins K)(hs:ChartSafe m v):AlgebraicSafe m v:=by
 refine ⟨?_,?_,?_,?_⟩
 · intro i hi;have h:=hs.1 i hi;grind
 · intro i j hi hj;have h:=hs.2.1 i j hi hj;grind
 · intro i hi;have h:=hs.2.2.1 i hi;grind
 · intro i hi;have h:=hs.2.2.2 i hi;grind
theorem positive_rim_target (sup:SupExists (K:=K))(m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)
 (hLead:FPoly v.R v.C m v.T (m-1)≠0):∃w:Rim K,RimTarget m v w∧PositiveRim m w:=by
 obtain ⟨k,hRoot,hOuter⟩:=positive_outer_root sup m hm v hn hs hLead
 obtain ⟨hP,hQ,hD⟩:=chart_safe_root m (by omega) v hn hs k hRoot
 obtain ⟨hT,hPos⟩:=inverse_positive_from_outer m (by omega) v hs k hQ hOuter
 refine ⟨rimOfRoot m v k,(root_rim_target m hm v hn (safe_algebraic m v hs) k hRoot).1,?_⟩
 intro i hi
 have hb:0<canonicalB m (inverseT v.R v.C m k) i:=by unfold canonicalB;split;exact hT;grind
 exact ⟨by change 0<(1:K);grind,hb,(hPos i hi).1,(hPos i hi).2⟩
end KenyonPositivePhysicalGauge
#print axioms KenyonPositivePhysicalGauge.positive_rim_target


namespace KenyonFullGaugeSpectrum
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber KenyonRimFiber KenyonComplexCompact KenyonComplexEmbedding KenyonComplexUniformBase KenyonComplexCounting KenyonFullComplexRootSpectrum KenyonComplexGaugeBridge
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
theorem full_open_gauge_spectrum_plus_positive (sup:SupExists (K:=K))(c:Coords K F)(splitter:SplitAll F)(m s:Nat)(hm:2*s+2≤m):
 ∃u:Margins K,Normalized m u∧(∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i)∧0<u.T∧
 ∃e:K,0<e∧∀v:Margins K,Normalized m v→MarginClose m u v e→
 (∃w:Rim K,RimTarget m v w∧KenyonPositivePhysicalGauge.PositiveRim m w∧∀w',RimTarget m v w'→KenyonPositivePhysicalGauge.PositiveRim m w'→SameGauge m w w')∧
 ∃xs:List F,xs.Nodup∧xs.length=m-1∧
 (∀k,k∈xs→RimTarget m (embedMargins c v) (rimOfRoot m (embedMargins c v) k))∧
 (∀k l,k∈xs→l∈xs→(SameGauge m (rimOfRoot m (embedMargins c v) k) (rimOfRoot m (embedMargins c v) l)↔k=l))∧
 (∀w:Rim F,RimTarget m (embedMargins c v) w→∃k,k∈xs∧SameGauge m w (rimOfRoot m (embedMargins c v) k))∧
 (open Classical in (xs.filter (fun k=>decide (RealRimGauge c m (rimOfRoot m (embedMargins c v) k)))).length=m-1-2*s)∧
 (open Classical in (xs.filter (fun k=>decide (¬RealRimGauge c m (rimOfRoot m (embedMargins c v) k)))).length=2*s):=by
 classical
 obtain ⟨u,hn,hU,ht,e,he,hNear⟩:=full_open_complex_root_spectrum sup c splitter m s hm
 refine ⟨u,hn,hU,ht,e,he,?_⟩
 intro v hv hclose
 obtain ⟨hCount,hSafe,hSimple,xs,hnd,hlen,hMem,hReal,hNon⟩:=hNear v hv hclose
 obtain ⟨w,hw,hp⟩:=KenyonPositivePhysicalGauge.positive_rim_target sup m (by omega) v hv hSafe hCount.1.2
 refine ⟨⟨w,hw,hp,fun w' hw' hp'=>KenyonPositiveRimUniqueness.positive_original_gauge_unique sup m (by omega) v w w' hw hw' hp hp'⟩,?_⟩
 let V:=embedMargins c v
 have hNorm:Normalized m V:=embed_normalized c m v hv
 have hAlgebraic:AlgebraicSafe m V:=embed_chart_safe c m v hSafe
 have hLead:FPoly V.R V.C m V.T (m-1)≠0:=by
   change FPoly (embedMargins c v).R (embedMargins c v).C m (embedMargins c v).T (m-1)≠0
   rw[←embed_poly_margin c m v]
   exact (map_exact_degree c _ _ hCount.1).2
 have hRoots:∀k,evalPoly (FPoly V.R V.C m V.T) (m-1) k=0↔k∈xs:=by
   intro k
   change evalPoly (FPoly (embedMargins c v).R (embedMargins c v).C m (embedMargins c v).T) (m-1) k=0↔k∈xs
   rw[←embed_poly_margin c m v]
   exact hMem k
 have hRim:∀k,k∈xs→RimTarget m V (rimOfRoot m V k):=
   fun k h=>(root_rim_target m (by omega) V hNorm hAlgebraic k ((hRoots k).mpr h)).1
 have hGauge:∀k,k∈xs→(RealRimGauge c m (rimOfRoot m V k)↔IsRealImage (embed c) k):=by
   intro k hk
   exact (root_real_gauge c m (by omega) v hNorm hAlgebraic k ((hRoots k).mpr hk)).symm
 refine ⟨xs,hnd,hlen,hRim,?_,?_,?_,?_⟩
 · intro k l hk hl;exact roots_gauge_unique m (by omega) V hNorm hAlgebraic k l ((hRoots k).mpr hk) ((hRoots l).mpr hl)
 · intro w hw
   obtain ⟨k,hk,hg⟩:=all_original_gauges m (by omega) V hNorm hAlgebraic hLead w hw
   exact ⟨k,(hRoots k).mp hk,hg⟩
 · have heq:xs.filter (fun k=>decide (RealRimGauge c m (rimOfRoot m V k)))=
       xs.filter (fun k=>decide (IsRealImage (embed c) k)):=by
     apply List.filter_congr
     intro k hk;rw[hGauge k hk]
   rw[heq];exact hReal
 · have heq:xs.filter (fun k=>decide (¬RealRimGauge c m (rimOfRoot m V k)))=
       xs.filter (fun k=>decide (¬IsRealImage (embed c) k)):=by
     apply List.filter_congr
     intro k hk;rw[hGauge k hk]
   rw[heq];exact hNon
end KenyonFullGaugeSpectrum
#print axioms KenyonFullGaugeSpectrum.full_open_gauge_spectrum_plus_positive
