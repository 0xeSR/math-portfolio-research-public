import SmartTight
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R176TugGeometry
open Lean.Grind SmartTight
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Nonnegative square roots constructed from order completeness, rather
    than imported as an analytic interface. -/
theorem root_exists [CompleteOrder K] (a : K) (ha : 0≤a) :
    ∃ r:K,0≤r∧r*r=a := by
  let P : K→Prop := fun t=>0≤t∧t*t≤a
  have h0 : P 0 := by unfold P;grind
  have hb : ∀t:K,P t→t≤a+1 := by
    intro t ht
    by_cases he:t≤a+1
    · exact he
    · have hp:0<t*(t-1):=OrderedRing.mul_pos (by grind) (by grind)
      unfold P at ht
      grind
  obtain ⟨r,hu,hl⟩:=CompleteOrder.supremum P ⟨0,h0⟩ ⟨a+1,hb⟩
  have hr : 0≤r:=hu 0 h0
  refine ⟨r,hr,?_⟩
  by_cases he:r*r=a
  · exact he
  · by_cases hlt:r*r<a
    · let gap:=a-r*r
      have hg:0<gap:=by unfold gap;grind
      have hden:0<2*r+1:=by grind
      obtain ⟨d,hd,hd1,hdgap⟩:=minpos 1 (gap/(2*r+1)) (by grind)
        (positive_div _ _ hg hden)
      have hm:=OrderedRing.mul_lt_mul_of_pos_left hdgap hden
      have hEq:(2*r+1)*(gap/(2*r+1))=gap:=by grind
      rw [hEq] at hm
      have hD:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:d≤1) (by grind:0≤d)
      have hP : P (r+d) := by unfold P gap at *;grind
      have hx:=hu (r+d) hP
      grind
    · have hgt:a<r*r:=by grind
      have hrp:0<r:=by grind
      let gap:=r*r-a
      have hg:0<gap:=by unfold gap;grind
      have hden:0<2*r:=by grind
      obtain ⟨d,hd,hdr,hdgap⟩:=minpos r (gap/(2*r)) hrp
        (positive_div _ _ hg hden)
      have hm:=OrderedRing.mul_lt_mul_of_pos_left hdgap hden
      have hEq:(2*r)*(gap/(2*r))=gap:=by grind
      rw [hEq] at hm
      have hD:=sq_nonneg d
      have hsq:a<(r-d)*(r-d):=by unfold gap at hm;grind
      have hUpper:∀t:K,P t→t≤r-d:=by
        intro t ht
        by_cases hh:t≤r-d
        · exact hh
        · have hlt:=sq_lt_of_between (r-d) t (by grind) (by grind)
          unfold P at ht
          grind
      have hh:=hl (r-d) hUpper
      grind

noncomputable def sqrtK [CompleteOrder K] (a : K) : K := by
  classical
  exact if ha:0≤a then Classical.choose (root_exists a ha) else 0

theorem sqrt_spec [CompleteOrder K] (a : K) (ha : 0≤a) :
    0≤sqrtK a∧sqrtK a*sqrtK a=a := by
  classical
  unfold sqrtK
  rw [dif_pos ha]
  exact Classical.choose_spec (root_exists a ha)

theorem root_unique (a b : K) (ha:0≤a) (hb:0≤b) (he:a*a=b*b) : a=b := by
  have h1:=sq_le_sign a b hb (by grind)
  have h2:=sq_le_sign b a ha (by grind)
  grind

noncomputable def dist [CompleteOrder K] {n : Nat} (x y : Vec (K:=K) n) : K :=
  sqrtK (distSq x y)

theorem dist_spec [CompleteOrder K] {n : Nat} (x y : Vec (K:=K) n) :
    0≤dist x y∧dist x y*dist x y=distSq x y := sqrt_spec _ (distSq_nonneg x y)

theorem dist_from_square [CompleteOrder K] {n : Nat} (x y : Vec (K:=K) n)
    (r : K) (hr:0≤r) (he:r*r=distSq x y) : dist x y=r :=
  root_unique _ _ (dist_spec x y).1 hr (by rw [(dist_spec x y).2,he])

theorem dist_same [CompleteOrder K] {n : Nat} (x : Vec (K:=K) n) : dist x x=0 :=
  dist_from_square x x 0 (by grind) (by rw [distSq_same];grind)

theorem dist_symm [CompleteOrder K] {n : Nat} (x y : Vec (K:=K) n) :
    dist x y=dist y x := by
  unfold dist
  have he : distSq x y=distSq y x := by
    unfold distSq
    congr
    funext i
    grind
  rw [he]

def translate {n : Nat} (x y z : Vec (K:=K) n) : Vec (K:=K) n :=
  fun i=>z i+y i-x i

/-- Exact translated ball and exact displacement, not assumed transport. -/
theorem translate_ball_dist [CompleteOrder K] {n : Nat}
    (x y z : Vec (K:=K) n) :
    dist y (translate x y z)=dist x z ∧ dist z (translate x y z)=dist x y := by
  constructor
  · unfold dist
    have he : distSq y (translate x y z)=distSq x z := by
      unfold distSq translate
      congr
      funext i
      grind
    rw [he]
  · unfold dist
    have he : distSq z (translate x y z)=distSq x y := by
      unfold distSq translate
      congr
      funext i
      grind
    rw [he]

def segment {n : Nat} (x z : Vec (K:=K) n) (t : K) : Vec (K:=K) n :=
  fun i=>x i+t*(z i-x i)

theorem segment_zero {n : Nat} (x z : Vec (K:=K) n) : segment x z 0=x := by
  funext i
  unfold segment
  grind

theorem segment_one {n : Nat} (x z : Vec (K:=K) n) : segment x z 1=z := by
  funext i
  unfold segment
  grind

theorem segment_distSq {n : Nat} (x z : Vec (K:=K) n) (s t : K) :
    distSq (segment x z s) (segment x z t)=(s-t)*(s-t)*distSq x z := by
  unfold distSq
  rw [←sumV_mul_left]
  congr
  funext i
  unfold segment
  grind

theorem segment_dist_sorted [CompleteOrder K] {n : Nat} (x z : Vec (K:=K) n)
    (s t : K) (h:t≤s) :
    dist (segment x z s) (segment x z t)=(s-t)*dist x z := by
  have hp:=OrderedRing.mul_nonneg (by grind:0≤s-t) (dist_spec x z).1
  apply dist_from_square _ _ _ hp
  have he:=segment_distSq x z s t
  have hdist:dist x z*dist x z=distSq x z:=(dist_spec x z).2
  grind

theorem segment_from_start [CompleteOrder K] {n : Nat} (x z : Vec (K:=K) n)
    (t : K) (ht:0≤t) : dist x (segment x z t)=t*dist x z := by
  have h:=segment_dist_sorted x z t 0 ht
  rw [segment_zero] at h
  rw [dist_symm]
  grind

def IsOpenDomain [CompleteOrder K] {n : Nat} (O : Vec (K:=K) n→Prop) : Prop :=
  ∀x,O x→∃r:K,0<r∧∀y,dist x y<r→O y

def closure [CompleteOrder K] {n : Nat} (O : Vec (K:=K) n→Prop)
    (x : Vec (K:=K) n) : Prop :=
  ∀r:K,0<r→∃y,O y∧dist x y<r

def boundary [CompleteOrder K] {n : Nat} (O : Vec (K:=K) n→Prop)
    (x : Vec (K:=K) n) : Prop := closure O x∧¬O x

theorem inside_closure [CompleteOrder K] {n : Nat} (O : Vec (K:=K) n→Prop)
    (x : Vec (K:=K) n) (hx:O x) : closure O x := by
  intro r hr
  exact ⟨x,hx,by rw [dist_same];grind⟩

/-- A straight segment from an interior point to any exterior point
    crosses the actual metric boundary, with no larger distance. -/
theorem boundary_crossing [CompleteOrder K] {n : Nat}
    (O : Vec (K:=K) n→Prop) (hOpen:IsOpenDomain O)
    (x z : Vec (K:=K) n) (hx:O x) (hz:¬O z) :
    ∃b,boundary O b∧dist x b≤dist x z := by
  let T : K→Prop := fun t=>0≤t∧t≤1∧O (segment x z t)
  have hT0:T 0:=⟨by grind,by grind,by rw [segment_zero];exact hx⟩
  obtain ⟨s,hu,hl⟩:=CompleteOrder.supremum T ⟨0,hT0⟩ ⟨1,fun t ht=>ht.2.1⟩
  have hs0:0≤s:=hu 0 hT0
  have hs1:s≤1:=hl 1 (fun t ht=>ht.2.1)
  let b:=segment x z s
  let D:=dist x z
  have hD:0≤D:=(dist_spec x z).1
  have hApprox:∀η:K,0<η→∃t,T t∧s-η<t:=by
    intro η hη
    apply Classical.byContradiction
    intro hn
    have hU:∀t,T t→t≤s-η:=by
      intro t ht
      apply Classical.byContradiction
      intro hb
      exact hn ⟨t,ht,by grind⟩
    have hh:=hl (s-η) hU
    grind
  have hClosure:closure O b:=by
    intro r hr
    let η:=r/(D+1)
    have hη:0<η:=positive_div _ _ hr (by grind)
    obtain ⟨t,ht,hta⟩:=hApprox η hη
    have hts:t≤s:=hu t ht
    refine ⟨segment x z t,ht.2.2,?_⟩
    change dist (segment x z s) (segment x z t)<r
    rw [segment_dist_sorted x z s t hts]
    have h1:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:D≤D+1) (by grind:0≤s-t)
    have h2:=OrderedRing.mul_lt_mul_of_pos_right (by grind:s-t<η) (by grind:0<D+1)
    have he:η*(D+1)=r:=by unfold η;grind
    change (s-t)*D<r
    grind
  have hNot:¬O b:=by
    intro hb
    by_cases he:s=1
    · unfold b at hb
      rw [he,segment_one] at hb
      exact hz hb
    · obtain ⟨r,hr,hBall⟩:=hOpen b hb
      obtain ⟨η,hη,hη1,hη2⟩:=minpos (1-s) (r/(D+1)) (by grind)
        (positive_div _ _ hr (by grind))
      have hnear:dist b (segment x z (s+η))<r:=by
        unfold b
        rw [dist_symm,segment_dist_sorted x z (s+η) s (by grind)]
        have h1:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:D≤D+1) (by grind:0≤η)
        have h2:=OrderedRing.mul_lt_mul_of_pos_right hη2 (by grind:0<D+1)
        have he:r/(D+1)*(D+1)=r:=by grind
        rw [he] at h2
        change (s+η-s)*D<r
        grind
      have hNew:T (s+η):=⟨by grind,by grind,hBall _ hnear⟩
      have hh:=hu (s+η) hNew
      grind
  refine ⟨b,⟨hClosure,hNot⟩,?_⟩
  unfold b
  rw [segment_from_start x z s hs0]
  have h:=OrderedRing.mul_le_mul_of_nonneg_right hs1 hD
  change s*D≤D
  grind

/-- Actual far-from-boundary condition implies the full closed step ball
    lies in the open domain; no assumed transport or compactness. -/
theorem full_ball_from_boundary_clearance [CompleteOrder K] {n : Nat}
    (O : Vec (K:=K) n→Prop) (hOpen:IsOpenDomain O)
    (x : Vec (K:=K) n) (hx:O x) (eps : K)
    (hfar:∀b,boundary O b→eps<dist x b) :
    ∀z,dist x z≤eps→O z := by
  intro z hdist
  apply Classical.byContradiction
  intro hz
  obtain ⟨b,hb,hnear⟩:=boundary_crossing O hOpen x z hx hz
  have hh:=hfar b hb
  grind

#print axioms root_exists
#print axioms translate_ball_dist
#print axioms boundary_crossing
#print axioms full_ball_from_boundary_clearance
end
end R176TugGeometry
