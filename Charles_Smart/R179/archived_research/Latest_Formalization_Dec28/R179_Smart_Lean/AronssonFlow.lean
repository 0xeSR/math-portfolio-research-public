import AronssonRoots
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

theorem inverse_mono_pos (a b:K) (ha:0<a) (hab:a≤b) : b⁻¹≤a⁻¹ := by
  have hai:=positive_inv a ha
  have hbi:=positive_inv b (by grind)
  have hp:=OrderedRing.mul_nonneg (by grind:0≤a⁻¹) (by grind:0≤b⁻¹)
  have hm:=OrderedRing.mul_le_mul_of_nonneg_right hab hp
  have e1:a*(a⁻¹*b⁻¹)=b⁻¹:=by grind
  have e2:b*(a⁻¹*b⁻¹)=a⁻¹:=by grind
  rw [e1,e2] at hm
  exact hm

theorem cancel_fraction (a c : K) (hc:0<c) : c*(a/c)=a := by grind

theorem d_sqrt_positive (x:K) (hx:0<x) : HasD sqrtK x ((2*sqrtK x)⁻¹) := by
  apply hasD_of_ab
  intro ε he
  let r:=sqrtK x
  let C:K:=(2*r*r*r)⁻¹
  have hr:0<r:=sqrt_positive x hx
  have hr2:0<r*r:=OrderedRing.mul_pos hr hr
  have hr3:0<2*r*r*r:=by
    have hm:=OrderedRing.mul_pos hr2 hr
    grind
  have hC:0<C:=positive_inv _ hr3
  obtain ⟨δ,hδ,hδx,hδε⟩:=minpos (x/2) (ε/C)
    (positive_div _ _ hx (by grind)) (positive_div _ _ he hC)
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  have hp:0<x+h:=by grind
  let s:=sqrtK (x+h)
  have hs:0<s:=sqrt_positive _ hp
  have hsr:0<s+r:=by grind
  have hss: s*s=x+h:=(sqrt_spec _ (by grind)).2
  have hrr: r*r=x:=(sqrt_spec _ (by grind)).2
  let D:K:=2*r*(s+r)*(s+r)
  have hD:0<D:=by
    unfold D
    exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind:0<2*r) hsr) hsr
  have hA:0<2*r:=by grind
  have hM:=OrderedRing.mul_nonneg (by grind:0≤s) (by grind:0≤s+2*r)
  have hB:r*r≤(s+r)*(s+r):=by grind
  have hB':=OrderedRing.mul_le_mul_of_nonneg_left hB (by grind:0≤2*r)
  have hE:2*r*r*r≤D:=by unfold D;grind
  have hi:=inverse_mono_pos _ _ hr3 hE
  have hDi:=positive_inv D hD
  have herror:s-r-(2*r)⁻¹*h= -(h*h)*D⁻¹:=by
    have hDInv:D*D⁻¹=1:=by grind
    have hAInv:(2*r)*(2*r)⁻¹=1:=by grind
    have hfact:(s-r)*(s+r)=h:=by grind
    unfold D at hDInv ⊢
    grind
  have habh:=ab_nonneg h
  have hhh:=sq_nonneg h
  have hpos:=OrderedRing.mul_nonneg hhh (by grind:0≤D⁻¹)
  have hprod:=OrderedRing.mul_le_mul_of_nonneg_left hi hhh
  have habSmall:=ab_small h δ hδ hl hu
  have habε:ab h<ε/C:=by grind
  have hm:=OrderedRing.mul_lt_mul_of_pos_left habε hC
  have hCe:C*(ε/C)=ε:=cancel_fraction ε C hC
  rw [hCe] at hm
  have hfin:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:C*ab h≤ε) habh
  change ab (s-r-(2*r)⁻¹*h)≤ε*ab h
  rw [herror,show -(h*h)*D⁻¹=-((h*h)*D⁻¹) by grind,ab_neg,ab_eq_nonneg _ hpos]
  have hEq: (h*h)*(2*r*r*r)⁻¹=C*ab h*ab h:=by
    unfold C
    rw [show (2*r*r*r)⁻¹*ab h*ab h=(2*r*r*r)⁻¹*(ab h*ab h) by grind,ab_sq]
    grind
  rw [hEq] at hprod
  grind

noncomputable def pow3half (x:K) : K := cube (sqrtK x)

theorem pow3half_square (x:K) (hx:0≤x) : pow3half (x*x)=cube x := by
  unfold pow3half
  rw [sqrt_square x hx]

theorem pow3half_mono (a b:K) (ha:0≤a) (h:a≤b) : pow3half a≤pow3half b := by
  exact cube_mono _ _ (sqrt_spec a ha).1 (sqrt_mono a b ha h)

theorem pow3half_nonneg (a:K) (ha:0≤a) : 0≤pow3half a :=
  cube_nonneg _ (sqrt_spec a ha).1

theorem d_pow3half (x:K) (hx:0<x) : HasD pow3half x ((3/2)*sqrtK x) := by
  have h:=d_sqrt_positive x hx
  have hr:=sqrt_positive x hx
  have h2:=d_mul sqrtK sqrtK x ((2*sqrtK x)⁻¹) ((2*sqrtK x)⁻¹) h h
  have h3:=d_mul (fun t=>sqrtK t*sqrtK t) sqrtK x _ ((2*sqrtK x)⁻¹) h2 h
  have hEq : ((2*sqrtK x)⁻¹*sqrtK x+(2*sqrtK x)⁻¹*sqrtK x)*sqrtK x+
      (2*sqrtK x)⁻¹*(sqrtK x*sqrtK x)=(3/2)*sqrtK x:=by grind
  rw [hEq] at h3
  exact h3

theorem sqrt_negative (x:K) (hx:x<0) : sqrtK x=0 := by
  classical
  unfold sqrtK
  rw [dif_neg (by grind)]

theorem pow3half_zero : pow3half (0:K)=0 := by
  have h:=pow3half_square (0:K) (by grind)
  unfold cube at h
  grind

theorem d_pow3half_zero : HasD pow3half (0:K) ((3/2)*sqrtK 0) := by
  apply hasD_of_ab
  intro ε he
  have hd:0<ε*ε:=OrderedRing.mul_pos he he
  refine ⟨ε*ε,hd,?_⟩
  intro h hl hu hn
  have hz:sqrtK (0:K)=0:=by
    have hh:=sqrt_square (0:K) (by grind)
    rw [show (0:K)*0=0 by grind] at hh
    exact hh
  rw [pow3half_zero,hz]
  have hE:pow3half (0+h)-(0:K)-(3/2)*0*h=pow3half h:=by grind
  rw [hE]
  by_cases hh:0≤h
  · have hs:=sqrt_spec h hh
    have hR:=sqrt_mono h (ε*ε) hh (by grind)
    rw [sqrt_square ε (by grind)] at hR
    have hp:=pow3half_nonneg h hh
    have hm:=OrderedRing.mul_le_mul_of_nonneg_left hR hh
    rw [ab_eq_nonneg _ hp,ab_eq_nonneg h hh]
    unfold pow3half cube
    rw [hs.2]
    grind
  · have hneg:sqrtK h=0:=sqrt_negative h (by grind)
    have hpz:pow3half h=0:=by unfold pow3half cube;rw [hneg];grind
    rw [hpz,ab_eq_nonneg 0 (by grind)]
    exact OrderedRing.mul_nonneg (by grind) (ab_nonneg h)

theorem d_pow3half_nonnegative (x:K) (hx:0≤x) :
    HasD pow3half x ((3/2)*sqrtK x) := by
  by_cases he:x=0
  · rw [he]
    exact d_pow3half_zero
  · exact d_pow3half x (by grind)

noncomputable def arcX (a t:K) : K := pow3half (a*a+(8/9)*t)
noncomputable def arcY (b σ t:K) : K := σ*pow3half (b*b-(8/9)*t)
noncomputable def arc (a b σ t:K) : K×K := (arcX a t,arcY b σ t)
def hitTime (b:K) : K := (9/8)*b*b

theorem arc_start (a b σ:K) (ha:0≤a) (hb:0≤b) :
    arc a b σ 0=(cube a,σ*cube b) := by
  unfold arc arcX arcY
  have e1:a*a+(8/9)*0=a*a:=by grind
  have e2:b*b-(8/9)*0=b*b:=by grind
  rw [e1,e2,pow3half_square a ha,pow3half_square b hb]

theorem arc_hit (a b σ:K) :
    arc a b σ (hitTime b)=(pow3half (a*a+b*b),0) := by
  unfold arc arcX arcY hitTime
  have e1:a*a+(8/9)*(9/8*b*b)=a*a+b*b:=by grind
  have e2:b*b-(8/9)*(9/8*b*b)=0*0:=by grind
  rw [e1,e2,pow3half_square 0 (by grind)]
  unfold cube
  congr
  grind

theorem d_arcX (a t:K) (h:0<a*a+(8/9)*t) :
    HasD (arcX a) t ((4/3)*cbrtSigned (arcX a t)) := by
  have h1:=d_pow3half _ h
  have h2:=d_linear (8/9) (a*a) t
  have earg:(8/9)*t+a*a=a*a+(8/9)*t:=by grind
  rw [←earg] at h1
  have h3:=d_comp pow3half (fun s=>(8/9)*s+a*a) t _ _ h1 h2
  have efun:(fun s:K=>pow3half ((8/9)*s+a*a))=arcX a:=by
    funext s
    unfold arcX
    congr 1
    grind
  rw [efun] at h3
  have hRoot:cbrtSigned (arcX a t)=sqrtK (a*a+(8/9)*t):=by
    unfold arcX pow3half
    exact cbrtSigned_cube _
  rw [hRoot,earg] at *
  have hEq:(3/2)*sqrtK (a*a+(8/9)*t)*(8/9)=(4/3)*sqrtK (a*a+(8/9)*t):=by grind
  rw [hEq] at h3
  exact h3

theorem signed_cube (σ x:K) (hσ:σ=1∨σ= -1) : cube (σ*x)=σ*cube x := by
  rcases hσ with hs|hs <;> rw [hs] <;> unfold cube <;> grind

theorem d_arcY (b σ t:K) (hσ:σ=1∨σ= -1) (h:0≤b*b-(8/9)*t) :
    HasD (arcY b σ) t (-(4/3)*cbrtSigned (arcY b σ t)) := by
  have h1:=d_pow3half_nonnegative _ h
  have h2:=d_linear (-(8/9)) (b*b) t
  have earg:-(8/9)*t+b*b=b*b-(8/9)*t:=by grind
  rw [←earg] at h1
  have h3:=d_comp pow3half (fun s=>-(8/9)*s+b*b) t _ _ h1 h2
  have h4:=d_linear σ 0 (pow3half (-(8/9)*t+b*b))
  have h5:=d_comp (fun s=>σ*s+0) (fun s=>pow3half (-(8/9)*s+b*b)) t _ _ h4 h3
  have efun:(fun s:K=>σ*pow3half (-(8/9)*s+b*b)+0)=arcY b σ:=by
    funext s
    unfold arcY
    have ee:-(8/9)*s+b*b=b*b-(8/9)*s:=by grind
    rw [ee]
    grind
  rw [efun] at h5
  have hRoot:cbrtSigned (arcY b σ t)=σ*sqrtK (b*b-(8/9)*t):=by
    unfold arcY pow3half
    rw [←signed_cube σ _ hσ,cbrtSigned_cube]
  rw [hRoot]
  rw [earg] at h5
  have hEq:σ*((3/2)*sqrtK (b*b-(8/9)*t)*(-(8/9)))=-(4/3)*(σ*sqrtK (b*b-(8/9)*t)):=by grind
  rw [hEq] at h5
  exact h5

end
end R179Aronsson
