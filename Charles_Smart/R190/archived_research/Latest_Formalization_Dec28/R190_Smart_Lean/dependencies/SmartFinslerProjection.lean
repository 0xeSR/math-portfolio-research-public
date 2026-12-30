import SmartFinslerJet
namespace SmartFinslerProjection
open Lean.Grind SmartFinsler SmartFinslerCone
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Compare {X:Type}(S B:X→Prop)(u C:X→K):Prop:=
 ∀x,S x→∃y,B y∧u x-C x≤u y-C y
def CylinderCompare {X:Type}(S B:X→Prop)(u:X→K)(F:X→K→K)(T:K):Prop:=
 ∀x t,S x→-T≤t→t≤T→∃y s,S y∧-T≤s∧s≤T∧
   (B y∨s=-T∨s=T)∧u x+t-F x t≤u y+s-F y s
theorem cylinder_projection {X:Type}(S B:X→Prop)(u C:X→K)(F:X→K→K)
 (c U L T:K)(hc:0<c)(_hT:0<T)(hgap:U-c*T<L)
 (hU:∀x,S x→u x≤U)(hL:∀x,S x→L≤u x-C x)
 (hcone:∀x,S x→(∀t,C x≤F x t-t)∧∃t,F x t-t=C x)
 (hcoerc:∀x t,S x→c*t≤F x t-t∧-(c*t)≤F x t-t)
 (hcmp:CylinderCompare S B u F T):
 Compare S B u C:=by
 intro x hx
 obtain ⟨t,ht⟩:=(hcone x hx).2
 have hu:=hU x hx
 have hl:=hL x hx
 have hco:=hcoerc x t hx
 have h1:-T≤t:=by
   by_cases h:-T≤t
   · exact h
   · have hh:=OrderedRing.mul_lt_mul_of_pos_left (show t< -T by grind) hc
     have he:c*(-T)=-(c*T):=by grind
     rw[he] at hh
     grind
 have h2:t≤T:=by
   by_cases h:t≤T
   · exact h
   · have hh:=OrderedRing.mul_lt_mul_of_pos_left (show T<t by grind) hc
     grind
 obtain ⟨y,s,hy,_,_,hb,hval⟩:=hcmp x t hx h1 h2
 have hh:=hU y hy
 have hd:=hcoerc y s hy
 have hbound:(u y+s-F y s)≤u y-C y:=by
   have h3:=(hcone y hy).1 s
   grind
 have hb':B y:=by
   rcases hb with h|h|h
   · exact h
   · rw[h] at hd hval
     have he:c*(-T)=-(c*T):=by grind
     rw[he] at hd
     grind
   · rw[h] at hd hval
     grind
 exact ⟨y,hb',by grind⟩
theorem cylinder_projection_exists {X:Type}(S B:X→Prop)(u C:X→K)(F:X→K→K)
 (c U L:K)(hc:0<c)
 (hU:∀x,S x→u x≤U)(hL:∀x,S x→L≤u x-C x)
 (hcone:∀x,S x→(∀t,C x≤F x t-t)∧∃t,F x t-t=C x)
 (hcoerc:∀x t,S x→c*t≤F x t-t∧-(c*t)≤F x t-t)
 (hcmp:∀T,0<T→CylinderCompare S B u F T):
 Compare S B u C:=by
 classical
 let T:K:= 1+(if 0≤U-L then U-L else 0)*c⁻¹
 have hi:0≤c⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hnonneg:0≤(if 0≤U-L then U-L else 0):=by split <;> grind
 have hp:=OrderedRing.mul_nonneg hnonneg hi
 have hT:0<T:=by unfold T;grind
 have he:c*T=c+(if 0≤U-L then U-L else 0):=by
   unfold T
   have h1:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 have hg:U-c*T<L:=by rw[he];split <;> grind
 exact cylinder_projection S B u C F c U L T hc hT hg hU hL hcone hcoerc (hcmp T hT)
def Approximates {X:Type}(S:X→Prop)(f g:X→K)(ε:K):Prop:=
 ∀x,S x→f x-g x≤ε∧g x-f x≤ε
theorem compare_limit {X:Type}(S B:X→Prop)(u C:X→K)
 (hmax:∃y,B y∧∀z,B z→u z-C z≤u y-C y)
 (happrox:∀ε,0<ε→∃v D,Approximates S u v ε∧Approximates B u v ε∧
   Approximates S C D ε∧Approximates B C D ε∧Compare S B v D):
 Compare S B u C:=by
 obtain ⟨y,hy,hm⟩:=hmax
 intro x hx
 refine ⟨y,hy,?_⟩
 by_cases h:u x-C x≤u y-C y
 · exact h
 · let gap:=u x-C x-(u y-C y)
   let ε:K:=gap*(8:K)⁻¹
   have hg:0<gap:=by unfold gap;grind
   have hi:0<(8:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have he:0<ε:=OrderedRing.mul_pos hg hi
   obtain ⟨v,D,h1,h2,h3,h4,hc⟩:=happrox ε he
   obtain ⟨z,hz,hv⟩:=hc x hx
   have hh1:=h1 x hx
   have hh2:=h2 z hz
   have hh3:=h3 x hx
   have hh4:=h4 z hz
   have hh5:=hm z hz
   have heq:8*ε=gap:=by
     unfold ε
     have hh:(8:K)*(8:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
     grind
   unfold gap at heq hg
   grind
theorem compare_limit_fixed_cone {X:Type}(S B:X→Prop)(u C:X→K)
 (hmax:∃y,B y∧∀z,B z→u z-C z≤u y-C y)
 (happrox:∀ε,0<ε→∃v,Approximates S u v ε∧Approximates B u v ε∧Compare S B v C):
 Compare S B u C:=by
 apply compare_limit S B u C hmax
 intro ε he
 obtain ⟨v,h1,h2,h3⟩:=happrox ε he
 refine ⟨v,C,h1,h2,?_,?_,h3⟩
 · intro x _;grind
 · intro x _;grind
theorem compare_limit_fixed_function {X:Type}(S B:X→Prop)(u C:X→K)
 (hmax:∃y,B y∧∀z,B z→u z-C z≤u y-C y)
 (happrox:∀ε,0<ε→∃D,Approximates S C D ε∧Approximates B C D ε∧Compare S B u D):
 Compare S B u C:=by
 apply compare_limit S B u C hmax
 intro ε he
 obtain ⟨D,h1,h2,h3⟩:=happrox ε he
 refine ⟨u,D,?_,?_,h1,h2,h3⟩
 · intro x _;grind
 · intro x _;grind
end SmartFinslerProjection
#print axioms SmartFinslerProjection.cylinder_projection
#print axioms SmartFinslerProjection.cylinder_projection_exists
#print axioms SmartFinslerProjection.compare_limit
#print axioms SmartFinslerProjection.compare_limit_fixed_cone
#print axioms SmartFinslerProjection.compare_limit_fixed_function
