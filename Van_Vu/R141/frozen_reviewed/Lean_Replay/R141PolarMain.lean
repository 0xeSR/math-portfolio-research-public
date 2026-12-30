import R141Packing
namespace R141PolarMain
open Lean.Grind R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem vol_mono {Ω:Type}(P:Volume Ω K)(A B:Ω→Prop)(hA:P.valid (indicator A))(hB:P.valid (indicator B))
 (h:∀x,A x→B x):vol P A≤vol P B:=by
 apply P.monotone _ _ hA hB
 intro x
 classical
 by_cases ha:A x
 · rw[ind_eq_one _ _ ha,ind_eq_one _ _ (h x ha)];grind
 · rw[ind_eq_zero _ _ ha];exact ind_pos B x
def DualCap {n:Nat}(S:V (K:=K) n→Prop)(b:V (K:=K) n)(p:V (K:=K) n):Prop:=PBody S p∧dot p b≤2
def WetPart {n:Nat}(P:Volume (V (K:=K) n) K)(S:V (K:=K) n→Prop)(c:K)(p:V (K:=K) n):Prop:=
 ∃b,DualCap S b p∧vol P (DualCap S b)≤c
theorem E_wet {n:Nat}(P:Volume (V (K:=K) n) K)
 (S B:V (K:=K) n→Prop)(hS:Convex S)(h0:S zeroV)(u b p:V (K:=K) n)(c:K)
 (hlow:∀y,S y→-1≤dot u y)(hb:Capped S u 1 b)(hp:EBody S u p)
 (hsection:∀v,B v→S (add b v)∧S (sub b v))
 (hd:P.valid (indicator (DualCap S b)))(hpolar:P.valid (indicator (PolarRadius B 4)))
 (hvolume:vol P (PolarRadius B 4)≤c):
 WetPart P S c p:=by
 have hcap:=E_in_polar_cap S hS h0 u p b hlow hb hp
 have hsub:∀q,DualCap S b q→PolarRadius B 4 q:=by
   intro q hq
   exact polar_cap_in_section_polar S B b q hq.1 hq.2 hsection
 have hbound:=vol_mono P _ _ hd hpolar hsub
 exact ⟨b,hcap,by grind⟩
theorem polar_overlap_count {n m:Nat}(P:Volume (V (K:=K) n) K)
 (S:V (K:=K) n→Prop)(hS:Convex S)(h0:S zeroV)
 (u:Fin m→V (K:=K) n)(a:Fin m→K)(part:Fin m→V (K:=K) n→Prop)
 (ha:∀i,a i≤1)(hpart:∀i y,part i y→Capped S (u i) (a i) y)
 (hdis:∀i j y,i≠j→part i y→¬part j y)
 (hvalid:∀i,P.valid (indicator (part i)))
 (hstar:∀i,P.valid (indicator (Star S (u i))))
 (l M:K)(hl:0<l)(hM:0≤M)(hlow:∀i,l≤vol P (part i))(hhigh:∀i,vol P (Star S (u i))≤M)
 (p:V (K:=K) n):
 countSet (K:=K) (fun i=>EBody S (u i)) p≤M*l⁻¹:=by
 classical
 by_cases h:∃i,EBody S (u i) p
 · obtain ⟨i,hi⟩:=h
   have hsub:∀j y,EBody S (u j) p→part j y→Star S (u i) y:=by
     intro j y hj hy
     have hh:=overlap_cap_containment S hS h0 (u i) (u j) p (a j) (ha j) hi hj y (hpart j y hy)
     exact ⟨hh.1,by have hv:=hh.2;grind⟩
   have hh:=disjoint_selected_bound P part (fun j=>EBody S (u j)) p (Star S (u i)) hvalid (hstar i) hsub hdis l hlow
   have hh2:=hhigh i
   apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hl).2
   grind
 · rw[count_zero (K:=K) _ p (fun i hi=>h ⟨i,hi⟩)]
   exact OrderedRing.mul_nonneg hM (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
theorem polar_multiplicity_main {n m:Nat}(Pr Pd:Volume (V (K:=K) n) K)
 (S:V (K:=K) n→Prop)(hS:Convex S)(h0:S zeroV)
 (u b:Fin m→V (K:=K) n)(a:Fin m→K)(part B:Fin m→V (K:=K) n→Prop)
 (ha:∀i,a i≤1)(hpart:∀i y,part i y→Capped S (u i) (a i) y)
 (hdis:∀i j y,i≠j→part i y→¬part j y)
 (hvalid:∀i,Pr.valid (indicator (part i)))(hstar:∀i,Pr.valid (indicator (Star S (u i))))
 (l M ell c W:K)(hl:0<l)(hM:0≤M)(hell:0<ell)
 (hlow:∀i,l≤vol Pr (part i))(hhigh:∀i,vol Pr (Star S (u i))≤M)
 (hu:∀i y,S y→-1≤dot (u i) y)(hb:∀i,Capped S (u i) 1 (b i))
 (hsection:∀i v,B i v→S (add (b i) v)∧S (sub (b i) v))
 (hcap:∀i,Pd.valid (indicator (DualCap S (b i))))
 (hpolar:∀i,Pd.valid (indicator (PolarRadius (B i) 4)))
 (hcapVol:∀i,vol Pd (PolarRadius (B i) 4)≤c)
 (hE:∀i,Pd.valid (indicator (EBody S (u i))))
 (hElower:∀i,ell≤vol Pd (EBody S (u i)))
 (hwet:Pd.valid (indicator (WetPart Pd S c)))(hwetVol:vol Pd (WetPart Pd S c)≤W):
 (m:K)≤(M*l⁻¹)*W*ell⁻¹:=by
 have hsub:∀i p,EBody S (u i) p→WetPart Pd S c p:=by
   intro i p hp
   exact E_wet Pd S (B i) hS h0 (u i) (b i) p c (hu i) (hb i) hp (hsection i) (hcap i) (hpolar i) (hcapVol i)
 have hB:0≤M*l⁻¹:=OrderedRing.mul_nonneg hM (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
 have hcount:=integrated_multiplicity Pd (fun i=>EBody S (u i)) (WetPart Pd S c) hE hwet hsub (M*l⁻¹) ell hB
    (fun p=>polar_overlap_count Pr S hS h0 u a part ha hpart hdis hvalid hstar l M hl hM hlow hhigh p) hElower
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left hwetVol hB
 apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hell).2
 grind
end R141PolarMain
#print axioms R141PolarMain.vol_mono
#print axioms R141PolarMain.E_wet
#print axioms R141PolarMain.polar_overlap_count
#print axioms R141PolarMain.polar_multiplicity_main
