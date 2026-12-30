import AronssonAxes
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

theorem cbrt_global_holder (x y:K) :
    cube (ab (cbrtSigned x-cbrtSigned y))≤4*ab (x-y) := by
  let s:=cbrtSigned x
  let r:=cbrtSigned y
  let D:=s*s+s*r+r*r
  have hfact:=cube_diff_factor s r
  have hs:cube s=x:=cube_cbrtSigned x
  have hr:cube r=y:=cube_cbrtSigned y
  rw [hs,hr] at hfact
  have hD: (s-r)*(s-r)≤4*D:=by unfold D;have h:=sq_nonneg (s+r);grind
  have hDp:0≤D:=by have h:=sq_nonneg (s-r);grind
  have hA:ab (x-y)=ab (s-r)*D:=by
    rw [hfact,←show (s-r)*D=(s-r)*(s*s+s*r+r*r) by rfl,ab_mul,ab_eq_nonneg _ hDp]
  have hm:=OrderedRing.mul_le_mul_of_nonneg_left hD (ab_nonneg (s-r))
  have hC:cube (ab (s-r))=ab (s-r)*((s-r)*(s-r)):=by
    unfold cube
    have he:=ab_sq (s-r)
    grind
  change cube (ab (s-r))≤4*ab (x-y)
  rw [hC,hA]
  grind

def ScalarContinuous (f:K→K) (x:K) : Prop :=
  ∀ε:K,0<ε→∃δ:K,0<δ∧∀y:K,ab (y-x)<δ→ab (f y-f x)<ε

theorem cbrt_continuous (x:K) : ScalarContinuous cbrtSigned x := by
  intro ε he
  have hC:0<cube ε:=by
    have h:=cube_lt 0 ε (by grind) he
    unfold cube at *
    grind
  refine ⟨cube ε/4,positive_div _ _ hC (by grind),?_⟩
  intro y hy
  have h:=cbrt_global_holder y x
  have hh:cube (ab (cbrtSigned y-cbrtSigned x))<cube ε:=by grind
  by_cases he':ab (cbrtSigned y-cbrtSigned x)<ε
  · exact he'
  · have hm:=cube_mono ε (ab (cbrtSigned y-cbrtSigned x)) (by grind) (by grind)
    grind

def GradientAt (A:K×K→K) (p:K×K) (gx gy:K) : Prop :=
  ∀ε:K,0<ε→∃δ:K,0<δ∧∀h:K×K,ab h.1<δ→ab h.2<δ→
    ab (A (p.1+h.1,p.2+h.2)-A p-gx*h.1-gy*h.2)≤ε*(ab h.1+ab h.2)

theorem scalar_error_including_zero (f:K→K) (x d ε:K) (he:0<ε) (H:HasD f x d) :
    ∃δ:K,0<δ∧∀h:K,ab h<δ→ab (f (x+h)-f x-d*h)≤ε*ab h := by
  obtain ⟨δ,hδ,hD⟩:=hasD_to_ab _ _ _ H ε he
  refine ⟨δ,hδ,?_⟩
  intro h hh
  by_cases h0:h=0
  · rw [h0,show x+0=x by grind,show d*(0:K)=0 by grind,show f x-f x-0=0 by grind]
    rw [ab_eq_nonneg 0 (by grind)]
    grind
  · obtain ⟨hlo,hhi⟩:=ab_from_small h δ hδ hh
    exact hD h hlo hhi h0

theorem aronsson_gradient (p:K×K) :
    GradientAt aronsson p ((4/3)*cbrtSigned p.1) (-(4/3)*cbrtSigned p.2) := by
  intro ε he
  obtain ⟨δ1,hd1,H1⟩:=scalar_error_including_zero pow4third p.1 _ ε he (d_pow4third_all p.1)
  obtain ⟨δ2,hd2,H2⟩:=scalar_error_including_zero pow4third p.2 _ ε he (d_pow4third_all p.2)
  obtain ⟨δ,hδ,hδ1,hδ2⟩:=minpos δ1 δ2 hd1 hd2
  refine ⟨δ,hδ,?_⟩
  intro h hx hy
  have h1:=H1 h.1 (by grind)
  have h2:=H2 h.2 (by grind)
  let e1:=pow4third (p.1+h.1)-pow4third p.1-(4/3)*cbrtSigned p.1*h.1
  let e2:=pow4third (p.2+h.2)-pow4third p.2-(4/3)*cbrtSigned p.2*h.2
  have hA:=ab_sub e1 e2
  have hP:aronsson p=pow4third p.1-pow4third p.2:=rfl
  rw [aronsson_as_difference,hP]
  have hEq:pow4third (p.1+h.1)-pow4third (p.2+h.2)-
    (pow4third p.1-pow4third p.2)-(4/3)*cbrtSigned p.1*h.1-
    (-(4/3)*cbrtSigned p.2)*h.2=e1-e2:=by unfold e1 e2;grind
  rw [hEq]
  change ab e1≤ε*ab h.1 at h1
  change ab e2≤ε*ab h.2 at h2
  grind

def EuclideanOpen (U:K×K→Prop) : Prop :=
  ∀p:K×K,U p→∃δ:K,0<δ∧∀q:K×K,
    (q.1-p.1)*(q.1-p.1)+(q.2-p.2)*(q.2-p.2)<δ*δ→U q

theorem euclideanOpen_iff_boxOpen (U:K×K→Prop) :
    EuclideanOpen U ↔ BoxOpen U := by
  constructor
  · intro H p hp
    obtain ⟨δ,hδ,h⟩:=H p hp
    refine ⟨δ/2,positive_div _ _ hδ (by grind),?_⟩
    intro q hx hy
    have h1:=sq_lt_of_between (ab (q.1-p.1)) (δ/2) (ab_nonneg _) hx
    have h2:=sq_lt_of_between (ab (q.2-p.2)) (δ/2) (ab_nonneg _) hy
    rw [ab_sq] at h1 h2
    apply h
    have hd:=sq_nonneg δ
    grind
  · intro H p hp
    obtain ⟨δ,hδ,h⟩:=H p hp
    refine ⟨δ,hδ,?_⟩
    intro q hsum
    have hx:=sq_nonneg (q.1-p.1)
    have hy:=sq_nonneg (q.2-p.2)
    have h1:(q.1-p.1)*(q.1-p.1)<δ*δ:=by grind
    have h2:(q.2-p.2)*(q.2-p.2)<δ*δ:=by grind
    apply h
    · by_cases he:ab (q.1-p.1)<δ
      · exact he
      · have hm:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:δ≤ab (q.1-p.1)) (by grind:0≤δ)
        have hh:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:δ≤ab (q.1-p.1)) (ab_nonneg (q.1-p.1))
        have hab:=ab_sq (q.1-p.1)
        grind
    · by_cases he:ab (q.2-p.2)<δ
      · exact he
      · have hm:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:δ≤ab (q.2-p.2)) (by grind:0≤δ)
        have hh:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:δ≤ab (q.2-p.2)) (ab_nonneg (q.2-p.2))
        have hab:=ab_sq (q.2-p.2)
        grind

end
end R179Aronsson
