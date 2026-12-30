import Std
namespace LogPerturbation
open Lean.Grind
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
theorem sq_nonneg (x:K):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have hn:0≤ -x:=by grind
   have h0:=OrderedRing.mul_nonneg hn hn
   grind
theorem mul_pos_cancel_left (x y z:K)(hx:0<x)(h:x*y≤x*z):y≤z:=by
 by_cases h0:y≤z
 · exact h0
 · have hh:z<y:=by grind
   have hlt:=OrderedRing.mul_lt_mul_of_pos_left hh hx
   grind
theorem inv_pos (x:K)(h:0<x):0<x⁻¹:=Field.IsOrdered.inv_pos_iff.mpr h
theorem low_gradient_bound (q k σ neps R:K)(hq:0≤q)(hk:0<k)(hs:0<σ)(he:0≤neps)(hek:neps≤k)
 (hR:0≤R)(hP:(σ*(q+k))*(σ*(q+k))≤(q+neps)*R):
 σ*σ*(q+k)≤R:=by
 have ha:0<q+k:=by grind
 have h:=OrderedRing.mul_le_mul_of_nonneg_right (show q+neps≤q+k by grind) hR
 have h1:(q+k)*(σ*σ*(q+k))≤(q+k)*R:=by grind
 exact mul_pos_cancel_left (q+k) _ _ ha h1

-- A rational slackened bound sufficient for the high-gradient barrier.
theorem high_bracket (t ell b:K)(ht:0≤t)(he:0≤ell)(he2:ell≤4/100)
 (hb:b*(1+t+ell)=1):4/5≤b+2*t*t:=by
 let D:=1+t+ell
 have hD:0<D:=by dsimp[D];grind
 have hb0:0<b:=by
   by_cases hp:0<b
   · exact hp
   · have hn:0≤ -b:=by grind
     have h:=OrderedRing.mul_nonneg hn (Std.le_of_lt hD)
     dsimp[D] at h;grind
 have hsq:=sq_nonneg (t-1/5)
 have ht2:=sq_nonneg t
 have ht3:=OrderedRing.mul_nonneg ht2 ht
 have hpos:0≤(1+2*t*t*(26/25+t))-(4/5)*(26/25+t):=by
   have h1:=OrderedRing.mul_nonneg (show (0:K)≤2 by grind) hsq
   have h2:=OrderedRing.mul_nonneg (show (0:K)≤2/25 by grind) ht2
   have h3:=OrderedRing.mul_nonneg (show (0:K)≤2 by grind) ht3
   grind
 -- b >= inverse of 26/25+t, and adding a nonnegative quadratic gives the bound.
 have hE:0<26/25+t:=by grind
 have hDE:D≤26/25+t:=by dsimp[D];grind
 have hmult:=OrderedRing.mul_le_mul_of_nonneg_left hDE (Std.le_of_lt hb0)
 have hBE:1≤b*(26/25+t):=by dsimp[D] at hmult;grind
 have hgoal:(26/25+t)*(4/5)≤(26/25+t)*(b+2*t*t):=by grind
 exact mul_pos_cancel_left (26/25+t) _ _ hE hgoal

-- Exact relation ell=128*y*sigma with y^2=8. The log gap lower
-- uses -F' at the larger argument and no numerical transcendental evaluation.
theorem patch_log_gap (y σ:K)(hy:0<y)(hy2:y*y=8)(hs:0<σ)(hsUpper:σ≤1/10000):
 120 < (4*4096)/(130*(1+130*y*σ)):=by
 have h3:y≤3:=by
   by_cases hp:y≤3
   · exact hp
   · have h1:3<y:=by grind
     have h2:=OrderedRing.mul_lt_mul_of_pos_right h1 hy
     have h3:=OrderedRing.mul_lt_mul_of_pos_left h1 (show (0:K)<3 by grind)
     grind
 have hyσ:=OrderedRing.mul_le_mul_of_nonneg_right h3 (Std.le_of_lt hs)
 have hσ:=OrderedRing.mul_le_mul_of_nonneg_left hsUpper (show (0:K)≤3 by grind)
 have h0:130*y*σ≤39/1000:=by grind
 have hd:0<130*(1+130*y*σ):=by
   have h:=OrderedRing.mul_pos hy hs
   grind
 have hi:0<(130*(1+130*y*σ))⁻¹:=inv_pos _ hd
 have hI:(130*(1+130*y*σ))*(130*(1+130*y*σ))⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hn:120*(130*(1+130*y*σ))<4*4096:=by grind
 have hh:=OrderedRing.mul_lt_mul_of_pos_right hn hi
 rw[Field.div_eq_mul_inv]
 grind

theorem high_gradient_numeric (t y σ κ ell tau b:K)
 (ht:0<t)(hy:0<y)(hy2:y*y=8)(hs:0<σ)(hsU:σ≤1/10000)
 (htlow:y*σ≤t)(hk:0≤κ)(hkU:κ≤σ*σ/100)
 (hell:ell=128*y*σ)(htau:tau=t+ell)(hb:b*(1+tau)=1):
  0<b ∧ b≤1 ∧ ell≤4/100 ∧ 8*σ*σ≤t*t ∧
  κ≤t*t/800 ∧ 4*tau*t/4096≤127*t*t/1000 ∧
  2*σ*κ/t≤t*t/1000 :=by
 have hy3:y≤3:=by
   by_cases hp:y≤3
   · exact hp
   · have h1:3<y:=by grind
     have h2:=OrderedRing.mul_lt_mul_of_pos_right h1 hy
     have h3:=OrderedRing.mul_lt_mul_of_pos_left h1 (show (0:K)<3 by grind)
     grind
 have hy5:5/2≤y:=by
   by_cases hp:5/2≤y
   · exact hp
   · have h1:y<5/2:=by grind
     have h2:=OrderedRing.mul_lt_mul_of_pos_right h1 hy
     have h3:=OrderedRing.mul_lt_mul_of_pos_left h1 (show (0:K)<5/2 by grind)
     grind
 have hys:0<y*σ:=OrderedRing.mul_pos hy hs
 have hEl0:0≤ell:=by rw[hell];have h:=OrderedRing.mul_nonneg (show (0:K)≤128 by grind) (Std.le_of_lt hys);grind
 have hEl:ell≤4/100:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hy3 (Std.le_of_lt hs)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hsU (show (0:K)≤3 by grind)
   grind
 have hTau:0<tau:=by grind
 have hD:0<1+tau:=by grind
 have hb0:0<b:=by
   by_cases hp:0<b
   · exact hp
   · have hn:0≤ -b:=by grind
     have hh:=OrderedRing.mul_nonneg hn (Std.le_of_lt hD);grind
 have hb1:b≤1:=by
   have hh:=OrderedRing.mul_nonneg (Std.le_of_lt hb0) (Std.le_of_lt hTau)
   grind
 have hS1:=OrderedRing.mul_le_mul_of_nonneg_right htlow (Std.le_of_lt hys)
 have hS2:=OrderedRing.mul_le_mul_of_nonneg_left htlow (Std.le_of_lt ht)
 have hQ:8*σ*σ≤t*t:=by
   have he:y*σ*(y*σ)=8*σ*σ:=by
     calc
       _=(y*y)*σ*σ:=by grind
       _=_:=by rw[hy2]
   rw[he] at hS1
   exact Std.le_trans hS1 hS2
 have hκ:κ≤t*t/800:=by grind
 have hTu:tau≤129*t:=by grind
 have hTu2:=OrderedRing.mul_le_mul_of_nonneg_right hTu (Std.le_of_lt ht)
 have hTauBound:4*tau*t/4096≤127*t*t/1000:=by grind
 have h5:=OrderedRing.mul_le_mul_of_nonneg_right hy5 (Std.le_of_lt hs)
 have ht5:5/2*σ≤t:=by grind
 have hσ2:=OrderedRing.mul_pos hs hs
 have hL:=OrderedRing.mul_le_mul_of_nonneg_right ht5 (Std.le_of_lt hσ2)
 have hQ2:=OrderedRing.mul_le_mul_of_nonneg_right hQ (Std.le_of_lt ht)
 have hκ2:=OrderedRing.mul_le_mul_of_nonneg_left hkU (Std.le_of_lt hs)
 have hprod:2*σ*κ≤t*t*t/1000:=by grind
 have hti:=Field.mul_inv_cancel (show t≠0 by grind)
 have hi:=inv_pos t ht
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hprod (Std.le_of_lt hi)
 have hEq:t*t*t/1000*t⁻¹=t*t/1000:=by rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv];grind
 rw[←Field.div_eq_mul_inv,hEq] at hmul
 exact ⟨hb0,hb1,hEl,hQ,hκ,hTauBound,hmul⟩
end LogPerturbation
#print axioms LogPerturbation.low_gradient_bound
#print axioms LogPerturbation.high_bracket
#print axioms LogPerturbation.patch_log_gap
#print axioms LogPerturbation.high_gradient_numeric
namespace LogPerturbation
open Lean.Grind
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
theorem young_absorb (a x J:K)(ha:0<a)(hx:0≤x)(hJ:x*x≤J):
 2*x≤a*J+a⁻¹:=by
 have hsq:=sq_nonneg (a*x-1)
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hJ (show 0≤a*a from sq_nonneg a)
 have hi:0<a⁻¹:=inv_pos _ ha
 have he:a*a⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hc:a*(2*x)≤a*(a*J+a⁻¹):=by grind
 exact mul_pos_cancel_left a _ _ ha hc

-- Algebraic high barrier after exact chain rules and uniform o(1)(1+J) bounds.
theorem high_aggregate (t ell b σ A J e lF lB lU:K)
 (ht:0<t)(he:0≤ell)(he2:ell≤4/100)(hb:b*(1+t+ell)=1)(hb0:0≤b)
 (hs:0≤σ)(hsU:σ≤1/10000)(hA:0<A)(hJ:0≤J)
 (herr:0≤e)(heA:e≤A/4)(heQ:e≤t*t/20)
 (hF:lF≤ -A*J+(13/100)*b*(t*t)+(e/3)*(1+J))
 (hB:lB≤ -(87/100)*b*(t*t)+(1/4+1/(2*4096))*A*J+(e/3)*(1+J))
 (hU:lU≤ -2*(t*t)*(t*t)+5*σ*(t*t)+(e/3)*(1+J)):
 lF+lB+lU≤ -(t*t)/2:=by
 let q:=t*t
 have hq:0≤q:=sq_nonneg t
 have hbr:=high_bracket t ell b (Std.le_of_lt ht) he he2 hb
 have hbr2:4/5≤b+2*q:=by dsimp[q];grind
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hbr2 (show 0≤(73/100:K)*q from OrderedRing.mul_nonneg (by grind) hq)
 have hbq:=OrderedRing.mul_nonneg hb0 hq
 have hq2:=sq_nonneg q
 have hAj:=OrderedRing.mul_nonneg (Std.le_of_lt hA) hJ
 have hEJ:=OrderedRing.mul_le_mul_of_nonneg_right heA hJ
 have hσq:=OrderedRing.mul_le_mul_of_nonneg_right hsU hq
 dsimp[q] at hmul hbq hq2 hσq
 grind

-- Piecewise upper-touch envelope and exact crossing signs. F is the explicit
-- nonnegative decreasing logarithmic function; its derivative/integral is
-- handled in the written argument and patch_log_gap.
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def Vhigh (F b ρ u:K):K:=4*(F-b*ρ-u*u)+18
def Vlow (F2 q σ:K):K:=4*F2+51-q/(σ*σ)
theorem high_range (F b ρ u:K)(hF:0≤F)(hb:0≤b)(hb1:b≤1)
 (hρ:0≤ρ)(hρ1:ρ≤1/2)(hu:0≤u)(hu2:u≤2):
 4*F≤Vhigh F b ρ u ∧ Vhigh F b ρ u≤4*F+18:=by
 have h1:=OrderedRing.mul_nonneg hb hρ
 have h2:=sq_nonneg u
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right hb1 hρ
 have h4:=OrderedRing.mul_le_mul_of_nonneg_right hu2 hu
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left hu2 (show (0:K)≤2 by grind)
 unfold Vhigh;grind
theorem ratio_at (y σ:K)(hy:y*y=8)(hs:0<σ):
 (y*σ)*(y*σ)/(σ*σ)=8 ∧ (2*y*σ)*(2*y*σ)/(σ*σ)=32:=by
 have hσ:0<σ*σ:=OrderedRing.mul_pos hs hs
 have hi:σ*σ*(σ*σ)⁻¹=1:=Field.mul_inv_cancel (by grind)
 rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv]
 have h1:y*σ*(y*σ)=(y*y)*(σ*σ):=by grind
 have h2:2*y*σ*(2*y*σ)=4*(y*y)*(σ*σ):=by grind
 rw[h1,h2,hy];grind
theorem patch_crossings (F1 F2 b ρ u y σ:K)(hf1:0≤F1)(hf2:0≤F2)
 (hgap:120<4*F1-4*F2)(hb:0≤b)(hb1:b≤1)
 (hρ:0≤ρ)(hρ1:ρ≤1/2)(hu:0≤u)(hu2:u≤2)
 (hy:y*y=8)(hs:0<σ):
 Vlow F2 ((y*σ)*(y*σ)) σ < Vhigh F1 b ρ u ∧
 Vhigh F2 b ρ u < Vlow F2 ((2*y*σ)*(2*y*σ)) σ:=by
 have hg1:=high_range F1 b ρ u hf1 hb hb1 hρ hρ1 hu hu2
 have hg2:=high_range F2 b ρ u hf2 hb hb1 hρ hρ1 hu hu2
 have hRatio:=ratio_at y σ hy hs
 unfold Vlow
 rw[hRatio.1,hRatio.2]
 grind
def patch (t yσ VH VL:K):K:=
 if t≤yσ then VL else if 2*yσ≤t then VH else if VH≤VL then VH else VL
theorem patch_active (t yσ VH VL:K)(hy:0<yσ)
 (hLeft:t=yσ→VL<VH)(hRight:t=2*yσ→VH<VL):
 (patch t yσ VH VL=VL ∧ t≤2*yσ)∨
 (patch t yσ VH VL=VH ∧ yσ≤t):=by
 unfold patch
 by_cases h1:t≤yσ
 · rw[if_pos h1];left;constructor <;> grind
 · rw[if_neg h1]
   by_cases h2:2*yσ≤t
   · rw[if_pos h2];right;constructor <;> grind
   · rw[if_neg h2]
     by_cases h3:VH≤VL
     · rw[if_pos h3];right;constructor <;> grind
     · rw[if_neg h3];left;constructor <;> grind
theorem patch_bounds (t yσ VH VL C:K)(hy:0<yσ)
 (hH:yσ≤t→0≤VH∧VH≤C)(hL:t≤2*yσ→0≤VL∧VL≤C)
 (hLeft:t=yσ→VL<VH)(hRight:t=2*yσ→VH<VL):
 0≤patch t yσ VH VL ∧ patch t yσ VH VL≤C:=by
 rcases patch_active t yσ VH VL hy hLeft hRight with ⟨h,hcond⟩|⟨h,hcond⟩
 · rw[h];exact hL hcond
 · rw[h];exact hH hcond
end

-- Exact finite dyadic sum closure (G = sum 2^-j, H = sum j 2^-j).
def geom : Nat→K
 | 0=>0
 | n+1=>1+geom n/2
def weightedGeom : Nat→K
 | 0=>0
 | n+1=>(weightedGeom n+geom n)/2
theorem geom_bound (n:Nat):0≤geom (K:=K) n∧geom (K:=K) n≤2:=by
 induction n with
 | zero => simp [geom];grind
 | succ n ih =>
   rw[geom];grind
theorem weighted_geom_bound (n:Nat):0≤weightedGeom (K:=K) n∧weightedGeom (K:=K) n≤2:=by
 induction n with
 | zero => simp [weightedGeom];grind
 | succ n ih =>
   rw[weightedGeom];have h:=geom_bound (K:=K) n;grind
theorem dyadic_sum_closed (n:Nat)(a L:K)(ha:0≤a)(hL:0≤L):
 a*geom n+L*weightedGeom n≤2*a+2*L:=by
 have hG:=(geom_bound (K:=K) n).2
 have hH:=(weighted_geom_bound (K:=K) n).2
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hG ha
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hH hL
 grind
end LogPerturbation
#print axioms LogPerturbation.young_absorb
#print axioms LogPerturbation.high_aggregate
#print axioms LogPerturbation.patch_crossings
#print axioms LogPerturbation.patch_bounds
#print axioms LogPerturbation.dyadic_sum_closed
namespace LogPerturbation
open Lean.Grind
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem patch_strict_active (t yσ VH VL:K)(hy:0<yσ):
 (patch t yσ VH VL=VL ∧ t<2*yσ)∨
 (patch t yσ VH VL=VH ∧ yσ<t):=by
 unfold patch
 by_cases h1:t≤yσ
 · rw[if_pos h1];left;constructor <;> grind
 · rw[if_neg h1]
   by_cases h2:2*yσ≤t
   · rw[if_pos h2];right;constructor <;> grind
   · rw[if_neg h2]
     by_cases h3:VH≤VL
     · rw[if_pos h3];right;constructor <;> grind
     · rw[if_neg h3];left;constructor <;> grind
theorem patch_le_low (t yσ VH VL:K)(ht:t<2*yσ):
 patch t yσ VH VL≤VL:=by
 unfold patch
 by_cases h1:t≤yσ
 · rw[if_pos h1];grind
 · rw[if_neg h1,if_neg (show ¬2*yσ≤t by grind)]
   split <;> grind
theorem patch_le_high (t yσ VH VL:K)(ht:yσ<t):
 patch t yσ VH VL≤VH:=by
 unfold patch
 rw[if_neg (show ¬t≤yσ by grind)]
 split
 · grind
 · split <;> grind

-- Explicit compact maximum and local differential maximum interfaces; no
-- comparison conclusion assumed. Lz=-f, LV branches strict, low/high
-- piecewise selection determined by continuous gradient magnitude t.
theorem regularized_envelope_comparison {X:Type}
 (D I:X→Prop)(dist:X→X→K)(t z VH VL Lz LH LL f:X→K)(yσ:K)(hy:0<yσ)
 (hUpper:∀x a,D x→t x<a→∃r:K,0<r∧∀w,D w→dist x w<r→t w<a)
 (hLower:∀x a,D x→a<t x→∃r:K,0<r∧∀w,D w→dist x w<r→a<t w)
 (hBoundary:∀x,D x→¬I x→z x≤patch (t x) yσ (VH x) (VL x))
 (hMax:∀x,D x→patch (t x) yσ (VH x) (VL x)<z x→
  ∃v,D v∧patch (t v) yσ (VH v) (VL v)<z v∧
   ∀w,D w→z w-patch (t w) yσ (VH w) (VL w)≤z v-patch (t v) yσ (VH v) (VL v))
 (hEq:∀x,I x→Lz x= -f x)
 (hH:∀x,I x→yσ<t x→LH x< -f x)
 (hL:∀x,I x→t x<2*yσ→LL x< -f x)
 (hMPH:∀x,I x→(∃r:K,0<r∧∀w,D w→dist x w<r→z w-VH w≤z x-VH x)→Lz x≤LH x)
 (hMPL:∀x,I x→(∃r:K,0<r∧∀w,D w→dist x w<r→z w-VL w≤z x-VL x)→Lz x≤LL x):
 ∀x,D x→z x≤patch (t x) yσ (VH x) (VL x):=by
 intro x hx
 by_cases hh:z x≤patch (t x) yσ (VH x) (VL x)
 · exact hh
 · obtain ⟨v,hDv,hPos,hM⟩:=hMax x hx (by grind)
   have hIv:I v:=by
     by_cases hi:I v
     · exact hi
     · have hb:=hBoundary v hDv hi;grind
   rcases patch_strict_active (t v) yσ (VH v) (VL v) hy with ⟨hActive,hSmall⟩|⟨hActive,hLarge⟩
   · obtain ⟨r,hr,hN⟩:=hUpper v (2*yσ) hDv hSmall
     have hLoc:∃r:K,0<r∧∀w,D w→dist v w<r→z w-VL w≤z v-VL v:=by
       refine ⟨r,hr,?_⟩
       intro w hw hd
       have hh:=hN w hw hd
       have hp:=patch_le_low (t w) yσ (VH w) (VL w) hh
       have hm:=hM w hw
       rw[hActive] at hm
       grind
     have hmp:=hMPL v hIv hLoc
     have hl:=hL v hIv hSmall
     have hz:=hEq v hIv
     grind
   · obtain ⟨r,hr,hN⟩:=hLower v yσ hDv hLarge
     have hLoc:∃r:K,0<r∧∀w,D w→dist v w<r→z w-VH w≤z v-VH v:=by
       refine ⟨r,hr,?_⟩
       intro w hw hd
       have hh:=hN w hw hd
       have hp:=patch_le_high (t w) yσ (VH w) (VL w) hh
       have hm:=hM w hw
       rw[hActive] at hm
       grind
     have hmp:=hMPH v hIv hLoc
     have hl:=hH v hIv hLarge
     have hz:=hEq v hIv
     grind

-- Same pointwise principal comparison with finite algebraic high & low
-- inequalities. All real derivative/maximum interfaces explicit above.
theorem regularized_derivative_bound {X:Type}
 (D I:X→Prop)(dist:X→X→K)(t z VH VL Lz LH LL:X→K)(yσ σ κ C:K)
 (hy:0<yσ)(hs:0<σ)(hk:0<κ)
 (hQ:∀x,yσ<t x→8*σ*σ≤t x*t x)
 (hKap:κ≤σ*σ/100)
 (hUpper:∀x a,D x→t x<a→∃r:K,0<r∧∀w,D w→dist x w<r→t w<a)
 (hLower:∀x a,D x→a<t x→∃r:K,0<r∧∀w,D w→dist x w<r→a<t w)
 (hBound:∀x,D x→0≤patch (t x) yσ (VH x) (VL x)∧patch (t x) yσ (VH x) (VL x)≤C)
 (hBoundary:∀x,D x→¬I x→z x=0)
 (hMax:∀x,D x→patch (t x) yσ (VH x) (VL x)<z x→
  ∃v,D v∧patch (t v) yσ (VH v) (VL v)<z v∧
   ∀w,D w→z w-patch (t w) yσ (VH w) (VL w)≤z v-patch (t v) yσ (VH v) (VL v))
 (hEq:∀x,I x→Lz x= -(t x*t x+κ))
 (hH:∀x,I x→yσ<t x→LH x≤ -2*(t x*t x))
 (hL:∀x,I x→t x<2*yσ→LL x≤ -2*(t x*t x+κ))
 (hMPH:∀x,I x→(∃r:K,0<r∧∀w,D w→dist x w<r→z w-VH w≤z x-VH x)→Lz x≤LH x)
 (hMPL:∀x,I x→(∃r:K,0<r∧∀w,D w→dist x w<r→z w-VL w≤z x-VL x)→Lz x≤LL x):
 ∀x,D x→z x≤C:=by
 have hBd:∀x,D x→¬I x→z x≤patch (t x) yσ (VH x) (VL x):=by intro x hd hi;rw[hBoundary x hd hi];exact (hBound x hd).1
 have hHs:∀x,I x→yσ<t x→LH x< -(t x*t x+κ):=by
   intro x hi ht
   have h:=hH x hi ht
   have hq:=hQ x ht
   have hs2:=OrderedRing.mul_pos hs hs
   grind
 have hLs:∀x,I x→t x<2*yσ→LL x< -(t x*t x+κ):=by
   intro x hi ht
   have h:=hL x hi ht
   have hq:=sq_nonneg (t x);grind
 have hC:=regularized_envelope_comparison D I dist t z VH VL Lz LH LL (fun x=>t x*t x+κ) yσ hy
   hUpper hLower hBd hMax hEq hHs hLs hMPH hMPL
 intro x hx
 exact Std.le_trans (hC x hx) (hBound x hx).2
end
end LogPerturbation
#print axioms LogPerturbation.regularized_envelope_comparison
#print axioms LogPerturbation.regularized_derivative_bound
