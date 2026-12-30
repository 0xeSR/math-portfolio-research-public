import TugGeometry
import SmartExpMinimal
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def cube (x : K) : K := x*x*x

theorem cube_nonneg (x : K) (hx:0≤x) : 0≤cube x := by
  unfold cube
  exact OrderedRing.mul_nonneg (sq_nonneg x) hx

theorem cube_lt (a b : K) (ha:0≤a) (hab:a<b) : cube a<cube b := by
  have h1:0<b:=by grind
  have h2:0<b*b:=OrderedRing.mul_pos h1 h1
  have h3:0≤b*a:=OrderedRing.mul_nonneg (by grind) ha
  have h4:=sq_nonneg a
  have h5:0<(b-a)*(b*b+b*a+a*a):=OrderedRing.mul_pos (by grind) (by grind)
  unfold cube
  grind

theorem cube_mono (a b : K) (ha:0≤a) (hab:a≤b) : cube a≤cube b := by
  by_cases he:a=b
  · grind
  · have h:=cube_lt a b ha (by grind)
    grind

theorem cube_reflect_le (a b : K) (hb:0≤b) (h:cube a≤cube b) : a≤b := by
  by_cases hh:a≤b
  · exact hh
  · have ht:=cube_lt b a hb (by grind)
    grind

theorem cube_unique (a b : K) (ha:0≤a) (hb:0≤b) (h:cube a=cube b) : a=b := by
  have h1:=cube_reflect_le a b hb (by grind)
  have h2:=cube_reflect_le b a ha (by grind)
  grind

theorem cube_neg (x : K) : cube (-x)=-(cube x) := by unfold cube;grind

theorem cube_root_exists [CompleteOrder K] (a:K) (ha:0≤a) :
    ∃r:K,0≤r∧cube r=a := by
  let P : K→Prop := fun t=>0≤t∧cube t≤a
  have h0:P 0:=by unfold P cube;grind
  have hb:∀t:K,P t→t≤a+1:=by
    intro t ht
    by_cases he:t≤a+1
    · exact he
    · have hp:0<t*(t-1):=OrderedRing.mul_pos (by grind) (by grind)
      have hq:0<(t*t)*(t-1):=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (by grind)
      unfold P cube at ht
      grind
  obtain ⟨r,hu,hl⟩:=CompleteOrder.supremum P ⟨0,h0⟩ ⟨a+1,hb⟩
  have hr:0≤r:=hu 0 h0
  refine ⟨r,hr,?_⟩
  by_cases he:cube r=a
  · exact he
  · by_cases hlt:cube r<a
    · let gap:=a-cube r
      let D:=3*r*r+3*r+1
      have hg:0<gap:=by unfold gap;grind
      have hD:0<D:=by unfold D;have h:=sq_nonneg r;grind
      obtain ⟨d,hd,hd1,hdgap⟩:=minpos 1 (gap/D) (by grind) (positive_div _ _ hg hD)
      have hm:=OrderedRing.mul_lt_mul_of_pos_left hdgap hD
      have heq:D*(gap/D)=gap:=by grind
      rw [heq] at hm
      have h2:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:d≤1) (by grind:0≤d)
      have h3:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:d*d≤d) (by grind:0≤d)
      have h4:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:d*d≤d) (by grind:0≤3*r)
      have hP:P (r+d):=by unfold P cube;unfold D gap cube at hm;grind
      have hx:=hu (r+d) hP
      grind
    · have hgt:a<cube r:=by grind
      have hrp:0<r:=by unfold cube at hgt;grind
      let gap:=cube r-a
      let D:=3*r*r
      have hg:0<gap:=by unfold gap;grind
      have hD:0<D:=by unfold D;have h:=OrderedRing.mul_pos hrp hrp;grind
      obtain ⟨d,hd,hdr,hdgap⟩:=minpos r (gap/D) hrp (positive_div _ _ hg hD)
      have hm:=OrderedRing.mul_lt_mul_of_pos_left hdgap hD
      have heq:D*(gap/D)=gap:=by grind
      rw [heq] at hm
      have h2:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:d≤r) (sq_nonneg d)
      have hp:=OrderedRing.mul_nonneg hr (sq_nonneg d)
      have hsq:a<cube (r-d):=by unfold gap D cube at *;grind
      have hUpper:∀t:K,P t→t≤r-d:=by
        intro t ht
        by_cases hh:t≤r-d
        · exact hh
        · have hlt:=cube_lt (r-d) t (by grind) (by grind)
          unfold P at ht
          grind
      have hh:=hl (r-d) hUpper
      grind

noncomputable def cbrtPos [CompleteOrder K] (a:K) : K := by
  classical
  exact if h:0≤a then Classical.choose (cube_root_exists a h) else 0

theorem cbrtPos_spec [CompleteOrder K] (a:K) (ha:0≤a) : 0≤cbrtPos a∧cube (cbrtPos a)=a := by
  classical
  unfold cbrtPos
  rw [dif_pos ha]
  exact Classical.choose_spec (cube_root_exists a ha)

theorem cbrtPos_cube [CompleteOrder K] (x:K) (hx:0≤x) : cbrtPos (cube x)=x := by
  have h:=cbrtPos_spec (cube x) (cube_nonneg x hx)
  exact cube_unique _ _ h.1 hx h.2

noncomputable def cbrtSigned [CompleteOrder K] (a:K) : K := by
  classical
  exact if 0≤a then cbrtPos a else -cbrtPos (-a)

theorem cbrtSigned_cube [CompleteOrder K] (x:K) : cbrtSigned (cube x)=x := by
  classical
  by_cases hx:0≤x
  · unfold cbrtSigned
    rw [if_pos (cube_nonneg x hx)]
    exact cbrtPos_cube x hx
  · have hn:0≤-x:=by grind
    have hp:=cube_lt 0 (-x) (by grind) (by grind)
    have he:=cube_neg x
    have hnC:¬0≤cube x:=by unfold cube at hp ⊢;grind
    unfold cbrtSigned
    rw [if_neg hnC,←cube_neg,cbrtPos_cube _ hn]
    grind

theorem cube_cbrtSigned [CompleteOrder K] (a:K) : cube (cbrtSigned a)=a := by
  classical
  unfold cbrtSigned
  split
  · exact (cbrtPos_spec _ (by assumption)).2
  · rw [cube_neg,(cbrtPos_spec (-a) (by grind)).2]
    grind

theorem sqrt_square [CompleteOrder K] (a:K) (ha:0≤a) : sqrtK (a*a)=a := by
  have h:=sqrt_spec (a*a) (sq_nonneg a)
  exact root_unique _ _ h.1 ha h.2

theorem sqrt_positive [CompleteOrder K] (a:K) (ha:0<a) : 0<sqrtK a := by
  have h:=sqrt_spec a (by grind)
  by_cases he:sqrtK a=0
  · rw [he] at h;grind
  · grind

theorem sqrt_mono [CompleteOrder K] (a b:K) (ha:0≤a) (h:a≤b) : sqrtK a≤sqrtK b := by
  have h1:=sqrt_spec a ha
  have h2:=sqrt_spec b (by grind)
  exact sq_le_sign _ _ h2.1 (by grind)

end
end R179Aronsson
