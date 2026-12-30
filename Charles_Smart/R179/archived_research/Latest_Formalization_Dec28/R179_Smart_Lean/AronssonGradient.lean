import AronssonCollapse
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

theorem cbrtSigned_nonneg (x:K) (hx:0≤x) : 0≤cbrtSigned x := by
  classical
  unfold cbrtSigned
  rw [if_pos hx]
  exact (cbrtPos_spec x hx).1

theorem cbrtSigned_positive (x:K) (hx:0<x) : 0<cbrtSigned x := by
  have hn:=cbrtSigned_nonneg x (by grind)
  have h:=cube_cbrtSigned x
  by_cases he:cbrtSigned x=0
  · rw [he] at h
    unfold cube at h
    grind
  · grind

theorem cbrtSigned_neg (x:K) : cbrtSigned (-x)=-(cbrtSigned x) := by
  have h:=cube_cbrtSigned x
  have he:cube (-(cbrtSigned x))=-x:=by rw [cube_neg,h]
  have hh:=cbrtSigned_cube (-(cbrtSigned x))
  rw [he] at hh
  exact hh

theorem cbrtSigned_zero : cbrtSigned (0:K)=0 := by
  have h:=cbrtSigned_cube (0:K)
  rw [show cube (0:K)=0 by unfold cube;grind] at h
  exact h

noncomputable def pow4third (x:K) : K :=
  let r:=cbrtSigned x
  r*r*r*r

theorem pow4third_as_product (x:K) : pow4third x=x*cbrtSigned x := by
  have h:=cube_cbrtSigned x
  unfold cube at h
  change cbrtSigned x*cbrtSigned x*cbrtSigned x*cbrtSigned x=x*cbrtSigned x
  rw [h]

theorem pow4third_neg (x:K) : pow4third (-x)=pow4third x := by
  unfold pow4third
  rw [cbrtSigned_neg]
  grind

theorem pow4third_zero : pow4third (0:K)=0 := by
  rw [pow4third_as_product,cbrtSigned_zero]
  grind

theorem cube_diff_factor (s r:K) : cube s-cube r=(s-r)*(s*s+s*r+r*r) := by
  unfold cube
  grind

theorem fourth_diff_remainder (s r:K) :
    s*s*s*s-r*r*r*r-(4/3)*r*(cube s-cube r)=
      (s-r)*(s-r)*(s*s+(2/3)*s*r+(1/3)*r*r) := by
  unfold cube
  grind

theorem d_pow4third_positive (x:K) (hx:0<x) :
    HasD pow4third x ((4/3)*cbrtSigned x) := by
  apply hasD_of_ab
  intro ε he
  let r:=cbrtSigned x
  have hr:0<r:=cbrtSigned_positive x hx
  have hr2:0<r*r:=OrderedRing.mul_pos hr hr
  have hDε:0<ε*(r*r):=OrderedRing.mul_pos he hr2
  obtain ⟨δ,hδ,hδx,hδε⟩:=minpos x (ε*(r*r)) hx hDε
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  have hxh:0<x+h:=by grind
  let s:=cbrtSigned (x+h)
  have hs:0<s:=cbrtSigned_positive _ hxh
  have hsr:=OrderedRing.mul_nonneg (by grind:0≤s) (by grind:0≤r)
  have hss:=sq_nonneg s
  let D:=s*s+s*r+r*r
  let Q:=s*s+(2/3)*s*r+(1/3)*r*r
  have hD:0<D:=by unfold D;grind
  have hDr:r*r≤D:=by unfold D;grind
  have hQ:0≤Q:=by unfold Q;grind
  have hQD:Q≤D:=by unfold Q D;grind
  have hCs:cube s=x+h:=cube_cbrtSigned _
  have hCr:cube r=x:=cube_cbrtSigned _
  have hfact:=cube_diff_factor s r
  rw [hCs,hCr] at hfact
  have hh:h=(s-r)*D:=by unfold D;grind
  have habh:ab h=ab (s-r)*D:=by
    rw [hh,ab_mul,ab_eq_nonneg _ (by grind:0≤D)]
  have habhr:=OrderedRing.mul_le_mul_of_nonneg_left hDr (ab_nonneg (s-r))
  rw [←habh] at habhr
  have hsmall:=ab_small h δ hδ hl hu
  have hLess:ab (s-r)<ε:=by
    by_cases hh':ab (s-r)<ε
    · exact hh'
    · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:ε≤ab (s-r)) (by grind:0≤r*r)
      grind
  have hR:=fourth_diff_remainder s r
  rw [hCs,hCr] at hR
  have herror:pow4third (x+h)-pow4third x-(4/3)*cbrtSigned x*h =
      (s-r)*(s-r)*Q:=by
    unfold pow4third Q
    change s*s*s*s-r*r*r*r-(4/3)*r*h=_
    grind
  have hsq:=sq_nonneg (s-r)
  have hpos:=OrderedRing.mul_nonneg hsq hQ
  have hm:=OrderedRing.mul_le_mul_of_nonneg_left hQD hsq
  have hAbs:=ab_sq (s-r)
  have heq:(s-r)*(s-r)*D=ab h*ab (s-r):=by
    rw [habh,show (ab (s-r)*D)*ab (s-r)=(ab (s-r)*ab (s-r))*D by grind,hAbs]
  rw [heq] at hm
  have hfin:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:ab (s-r)≤ε) (ab_nonneg h)
  rw [herror,ab_eq_nonneg _ hpos]
  grind

theorem d_pow4third_zero : HasD pow4third (0:K) ((4/3)*cbrtSigned 0) := by
  apply hasD_of_ab
  intro ε he
  have hδ:0<cube ε:=by
    have h:=cube_lt 0 ε (by grind) he
    unfold cube at *
    grind
  refine ⟨cube ε,hδ,?_⟩
  intro h hl hu hn
  have habh:=ab_small h (cube ε) hδ hl hu
  have hC:=cube_cbrtSigned h
  have hA:=abs_cube (cbrtSigned h)
  rw [hC] at hA
  have hR:ab (cbrtSigned h)≤ε:=cube_reflect_le _ _ (by grind) (by grind)
  have hm:=OrderedRing.mul_le_mul_of_nonneg_left hR (ab_nonneg h)
  rw [cbrtSigned_zero,pow4third_zero]
  have hE:pow4third (0+h)-(0:K)-(4/3)*0*h=h*cbrtSigned h:=by
    rw [show (0:K)+h=h by grind,pow4third_as_product]
    grind
  rw [hE,ab_mul]
  grind

theorem d_pow4third_all (x:K) : HasD pow4third x ((4/3)*cbrtSigned x) := by
  by_cases hx:0<x
  · exact d_pow4third_positive x hx
  · by_cases h0:x=0
    · rw [h0]
      exact d_pow4third_zero
    · apply hasD_of_ab
      intro ε he
      obtain ⟨δ,hδ,H⟩:=hasD_to_ab _ _ _ (d_pow4third_positive (-x) (by grind)) ε he
      refine ⟨δ,hδ,?_⟩
      intro h hl hu hn
      have hh:=H (-h) (by grind) (by grind) (by grind)
      rw [show -x + -h= -(x+h) by grind,pow4third_neg,pow4third_neg,cbrtSigned_neg,ab_neg h] at hh
      have hEq:pow4third (x+h)-pow4third x-(4/3)*(-cbrtSigned x)*(-h)=
        pow4third (x+h)-pow4third x-(4/3)*cbrtSigned x*h:=by grind
      rw [hEq] at hh
      exact hh

theorem aronsson_as_difference (x y:K) : aronsson (x,y)=pow4third x-pow4third y := rfl

theorem aronsson_partial_x (x y:K) :
    HasD (fun t=>aronsson (t,y)) x ((4/3)*cbrtSigned x) := by
  apply hasD_of_ab
  intro ε he
  obtain ⟨δ,hδ,H⟩:=hasD_to_ab _ _ _ (d_pow4third_all x) ε he
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  change ab (aronsson (x+h,y)-aronsson (x,y)-(4/3)*cbrtSigned x*h)≤ε*ab h
  rw [aronsson_as_difference,aronsson_as_difference]
  have hEq:pow4third (x+h)-pow4third y-(pow4third x-pow4third y)-(4/3)*cbrtSigned x*h=
      pow4third (x+h)-pow4third x-(4/3)*cbrtSigned x*h:=by grind
  rw [hEq]
  exact H h hl hu hn

theorem aronsson_partial_y (x y:K) :
    HasD (fun t=>aronsson (x,t)) y (-(4/3)*cbrtSigned y) := by
  apply hasD_of_ab
  intro ε he
  obtain ⟨δ,hδ,H⟩:=hasD_to_ab _ _ _ (d_pow4third_all y) ε he
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  change ab (aronsson (x,y+h)-aronsson (x,y)-(-(4/3)*cbrtSigned y)*h)≤ε*ab h
  rw [aronsson_as_difference,aronsson_as_difference]
  have hEq:pow4third x-pow4third (y+h)-(pow4third x-pow4third y)-(-(4/3)*cbrtSigned y)*h=
      -(pow4third (y+h)-pow4third y-(4/3)*cbrtSigned y*h):=by grind
  rw [hEq,ab_neg]
  exact H h hl hu hn

end
end R179Aronsson
