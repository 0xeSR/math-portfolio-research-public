import SandpileFloor
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
namespace R188SandpileLattice
open Lean.Grind SandpileArc SandpileArea R188SandpileFloor

abbrev Pt := Int×Int

def height (Y : Int) (v : V) (j : Nat) : Int := Y+v.y*(j:Int)/v.x

def columnPoints (X Y : Int) (v : V) (j : Nat) : List Pt :=
  (List.range ((height Y v j+1).toNat)).map (fun k : Nat=>(X-(j:Int),(k:Int)))

def columns (X Y : Int) (v : V) : Nat→List Pt
  | 0=>[]
  | n+1=>columns X Y v n++columnPoints X Y v n

def arcPoints (X Y : Int) : List V→List Pt
  | []=>[]
  | v::l=>columns X Y v v.x.toNat++arcPoints (X-v.x) (Y+v.y) l

/-- Algebraic lattice membership under a half-open straight segment:
    x coordinate decreases by j in [0,s), including the right endpoint
    column and excluding the next segment's column. -/
def underSegment (X Y : Int) (v : V) (p : Pt) : Prop :=
  ∃ j : Nat,j<v.x.toNat ∧ p.1=X-(j:Int) ∧ 0≤p.2 ∧
    v.x*(p.2-Y)≤v.y*(j:Int)

def underArc (X Y : Int) : List V→Pt→Prop
  | [],_=>False
  | v::l,p=>underSegment X Y v p ∨ underArc (X-v.x) (Y+v.y) l p

def positiveSteps (l : List V) : Prop := ∀v∈l,0<v.x∧0<v.y

def primitiveSteps (l : List V) : Prop := ∀v∈l,∃w:V,det v w=1

theorem height_nonneg (Y : Int) (v : V) (j : Nat)
    (hY:0≤Y) (hx:0<v.x) (hy:0≤v.y) : 0≤height Y v j := by
  unfold height
  have hm:=Int.mul_nonneg hy (by omega:0≤(j:Int))
  have hd:=Int.ediv_nonneg hm (by omega:0≤v.x)
  omega

theorem column_length (X Y : Int) (v : V) (j : Nat)
    (_hY:0≤Y) (_hx:0<v.x) (_hy:0≤v.y) :
    (columnPoints X Y v j).length = (height Y v j+1).toNat := by
  simp [columnPoints]

theorem column_length_int (X Y : Int) (v : V) (j : Nat)
    (hY:0≤Y) (hx:0<v.x) (hy:0≤v.y) :
    ((columnPoints X Y v j).length:Int)=height Y v j+1 := by
  rw [column_length X Y v j hY hx hy]
  exact Int.toNat_of_nonneg (by have h:=height_nonneg Y v j hY hx hy;omega)

theorem column_mem (X Y : Int) (v : V) (j : Nat) (p : Pt)
    (hY:0≤Y) (hx:0<v.x) (hy:0≤v.y) :
    p∈columnPoints X Y v j ↔ p.1=X-(j:Int)∧0≤p.2∧p.2≤height Y v j := by
  have hH:=height_nonneg Y v j hY hx hy
  have hcast:=Int.toNat_of_nonneg (by omega:0≤height Y v j+1)
  constructor
  · intro hp
    obtain ⟨k,hk,he⟩:=List.mem_map.mp hp
    have hlt:=List.mem_range.mp hk
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    change X-(j:Int)=p.1 at h1
    change (k:Int)=p.2 at h2
    exact ⟨h1.symm,by omega,by omega⟩
  · intro hp
    refine List.mem_map.mpr ⟨p.2.toNat,?_,?_⟩
    · apply List.mem_range.mpr
      have h2:=Int.toNat_of_nonneg hp.2.1
      omega
    · apply Prod.ext
      · exact hp.1.symm
      · exact Int.toNat_of_nonneg hp.2.1

theorem columns_mem (X Y : Int) (v : V) (n : Nat) (p : Pt) :
    p∈columns X Y v n ↔ ∃j<n,p∈columnPoints X Y v j := by
  induction n with
  | zero=>simp [columns]
  | succ n ih=>
    simp only [columns,List.mem_append,ih]
    constructor
    · rintro (⟨j,hj,hp⟩|hp)
      · exact ⟨j,by omega,hp⟩
      · exact ⟨n,by omega,hp⟩
    · rintro ⟨j,hj,hp⟩
      by_cases he:j=n
      · subst j
        exact Or.inr hp
      · exact Or.inl ⟨j,by omega,hp⟩

theorem columns_length_int (X Y : Int) (v : V) (n : Nat)
    (hY:0≤Y) (hx:0<v.x) (hy:0≤v.y) :
    ((columns X Y v n).length:Int)=sumRange n (fun j=>height Y v j+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [columns,List.length_append,sumRange]
    rw [Int.natCast_add,ih,column_length_int X Y v n hY hx hy]

theorem column_nodup (X Y : Int) (v : V) (j : Nat) :
    (columnPoints X Y v j).Nodup := by
  unfold columnPoints
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
  intro a b hab he
  have h:=congrArg Prod.snd he
  exact hab (Int.ofNat_inj.mp h)

theorem columns_x_bounds (X Y : Int) (v : V) (n : Nat) (p : Pt)
    (hY:0≤Y) (hx:0<v.x) (hy:0≤v.y) (hp:p∈columns X Y v n) :
    X-(n:Int)<p.1 ∧ p.1≤X := by
  obtain ⟨j,hj,hp⟩:=(columns_mem X Y v n p).mp hp
  have h:= (column_mem X Y v j p hY hx hy).mp hp
  omega

theorem columns_nodup (X Y : Int) (v : V) (n : Nat)
    (hY:0≤Y) (hx:0<v.x) (hy:0≤v.y) :
    (columns X Y v n).Nodup := by
  induction n with
  | zero=>simp [columns]
  | succ n ih=>
    rw [columns,List.nodup_append]
    refine ⟨ih,column_nodup X Y v n,?_⟩
    intro a ha b hb he
    subst b
    have h1:=columns_x_bounds X Y v n a hY hx hy ha
    have h2:=(column_mem X Y v n a hY hx hy).mp hb
    omega

theorem segment_mem_iff (X Y : Int) (v : V) (p : Pt)
    (hY:0≤Y) (hx:0<v.x) (hy:0≤v.y) :
    p∈columns X Y v v.x.toNat ↔ underSegment X Y v p := by
  rw [columns_mem]
  constructor
  · rintro ⟨j,hj,hp⟩
    have h:=(column_mem X Y v j p hY hx hy).mp hp
    have hn : p.2-Y≤v.y*(j:Int)/v.x := by unfold height at h;omega
    have hm:=(Int.le_ediv_iff_mul_le hx).mp hn
    refine ⟨j,hj,h.1,h.2.1,?_⟩
    grind
  · rintro ⟨j,hj,hx',hy',hh⟩
    have hm : (p.2-Y)*v.x≤v.y*(j:Int) := by grind
    have hd:=(Int.le_ediv_iff_mul_le hx).mpr hm
    refine ⟨j,hj,(column_mem X Y v j p hY hx hy).mpr ⟨hx',hy',?_⟩⟩
    unfold height
    omega

theorem arc_mem_iff (X Y : Int) (l : List V) (p : Pt) (hY:0≤Y)
    (hp:positiveSteps l) : p∈arcPoints X Y l↔underArc X Y l p := by
  induction l generalizing X Y with
  | nil=>simp [arcPoints,underArc]
  | cons v l ih=>
    have hv:=hp v (by simp)
    have ht : positiveSteps l := fun a ha=>hp a (by simp [ha])
    simp only [arcPoints,List.mem_append,underArc]
    rw [segment_mem_iff X Y v p hY hv.1 (by omega),ih (X-v.x) (Y+v.y) (by omega) ht]

theorem vsum_x_nonneg (l : List V) (hp:positiveSteps l) : 0≤(vsum l).x := by
  induction l with
  | nil=>simp [vsum,zero]
  | cons v l ih=>
    have hv:=hp v (by simp)
    have ht:=ih (fun a ha=>hp a (by simp [ha]))
    simp [vsum,add]
    omega

theorem arc_x_bounds (X Y : Int) (l : List V) (p : Pt) (hY:0≤Y)
    (hp:positiveSteps l) (hm:p∈arcPoints X Y l) :
    X-(vsum l).x<p.1∧p.1≤X := by
  induction l generalizing X Y with
  | nil=>simp [arcPoints] at hm
  | cons v l ih=>
    have hv:=hp v (by simp)
    have ht : positiveSteps l := fun a ha=>hp a (by simp [ha])
    have hSum:=vsum_x_nonneg l ht
    simp only [arcPoints,List.mem_append] at hm
    simp only [vsum,add]
    rcases hm with hm|hm
    · have h:=columns_x_bounds X Y v v.x.toNat p hY hv.1 (by omega) hm
      rw [Int.toNat_of_nonneg (by omega:0≤v.x)] at h
      omega
    · have h:=ih (X-v.x) (Y+v.y) (by omega) ht hm
      omega

theorem arc_nodup (X Y : Int) (l : List V) (hY:0≤Y) (hp:positiveSteps l) :
    (arcPoints X Y l).Nodup := by
  induction l generalizing X Y with
  | nil=>simp [arcPoints]
  | cons v l ih=>
    have hv:=hp v (by simp)
    have ht : positiveSteps l := fun a ha=>hp a (by simp [ha])
    rw [arcPoints,List.nodup_append]
    refine ⟨columns_nodup X Y v v.x.toNat hY hv.1 (by omega),
      ih (X-v.x) (Y+v.y) (by omega) ht,?_⟩
    intro a ha b hb he
    subst b
    have h1:=columns_x_bounds X Y v v.x.toNat a hY hv.1 (by omega) ha
    rw [Int.toNat_of_nonneg (by omega:0≤v.x)] at h1
    have h2:=arc_x_bounds (X-v.x) (Y+v.y) l a (by omega) ht hb
    omega

theorem segment_length_twice (X Y : Int) (v : V) (w : V)
    (hY:0≤Y) (hx:0<v.x) (hy:0<v.y) (hdet:det v w=1) :
    2*((columns X Y v v.x.toNat).length:Int)=
      2*v.x*Y+v.x*v.y+v.x-v.y+1 := by
  rw [columns_length_int X Y v v.x.toNat hY hx (by omega)]
  let F : Nat→Int := fun j=>v.y*(j:Int)/v.x
  have hsum : sumRange v.x.toNat (fun j=>height Y v j+1)=
      v.x*(Y+1)+sumRange v.x.toNat F := by
    have he:=sumRange_congr v.x.toNat (fun j=>height Y v j+1) (fun j=>Y+1+F j)
      (by intro j _;unfold height F;omega)
    rw [he,sumRange_add,sumRange_const,Int.toNat_of_nonneg (by omega:0≤v.x)]
  rw [hsum]
  have hfloor:=primitive_floor_sum v.x v.y w.x w.y hx hdet
  change 2*sumRange v.x.toNat F=(v.x-1)*(v.y-1) at hfloor
  grind

/-- Exact count formula for any positive primitive path, derived directly
    by counting physical lattice columns rather than assuming Pick. -/
theorem arc_length_twice (X Y : Int) (l : List V) (hY:0≤Y)
    (hp:positiveSteps l) (hprim:primitiveSteps l) :
    2*((arcPoints X Y l).length:Int)=
      2*Y*(vsum l).x+(vsum l).x*(vsum l).y-gapSum l+
      (vsum l).x-(vsum l).y+(l.length:Int) := by
  induction l generalizing X Y with
  | nil=>simp [arcPoints,vsum,zero,gapSum]
  | cons v l ih=>
    have hv:=hp v (by simp)
    obtain ⟨w,hw⟩:=hprim v (by simp)
    have ht : positiveSteps l := fun a ha=>hp a (by simp [ha])
    have htP : primitiveSteps l := fun a ha=>hprim a (by simp [ha])
    have h1:=segment_length_twice X Y v w hY hv.1 hv.2 hw
    have h2:=ih (X-v.x) (Y+v.y) (by omega) ht htP
    simp only [arcPoints,List.length_append,Int.natCast_add,vsum,add,gapSum,List.length_cons]
    unfold det
    grind

/-- Every integral column between the two endpoints is actually present
    (at least its axis point), with no gap in the half-open enumeration. -/
theorem arc_all_columns (X Y : Int) (l : List V) (x : Int)
    (hY:0≤Y) (hp:positiveSteps l)
    (hxlo:X-(vsum l).x<x) (hxhi:x≤X) :
    (x,0)∈arcPoints X Y l := by
  induction l generalizing X Y with
  | nil=>simp [vsum,zero] at hxlo;omega
  | cons v l ih=>
    have hv:=hp v (by simp)
    have ht : positiveSteps l := fun a ha=>hp a (by simp [ha])
    simp only [vsum,add] at hxlo
    simp only [arcPoints,List.mem_append]
    by_cases he:X-v.x<x
    · apply Or.inl
      let j:Nat:=(X-x).toNat
      have hjcast:(j:Int)=X-x:=Int.toNat_of_nonneg (by omega)
      have hvc:=Int.toNat_of_nonneg (by omega:0≤v.x)
      have hj:j<v.x.toNat:=by omega
      apply (columns_mem X Y v v.x.toNat (x,0)).mpr
      refine ⟨j,hj,(column_mem X Y v j (x,0) hY hv.1 (by omega)).mpr ?_⟩
      have hH:=height_nonneg Y v j hY hv.1 (by omega)
      exact ⟨by simp;omega,by omega,by omega⟩
    · apply Or.inr
      exact ih (X-v.x) (Y+v.y) (by omega) ht (by omega) (by omega)

def stdA : V := ⟨1,0⟩
def stdB : V := ⟨0,1⟩

theorem standard_steps_positive (l : List Nat) : positiveSteps (steps l stdA stdB) := by
  intro v hv
  obtain ⟨r,s,hr,hs,he⟩:=cone_coeff l stdA stdB v hv
  rw [he]
  simp [stdA,stdB,add,smul]
  omega

theorem standard_steps_primitive (l : List Nat) : primitiveSteps (steps l stdA stdB) :=
  primitive_certificate l stdA stdB (by decide)

def actualPolygon (l : List Nat) : List Pt :=
  arcPoints (q l:Int) 0 (steps l stdA stdB)

def polygonLattice (l : List Nat) (p : Pt) : Prop :=
  underArc (q l:Int) 0 (steps l stdA stdB) p

theorem actual_polygon_nodup (l : List Nat) : (actualPolygon l).Nodup :=
  arc_nodup _ 0 _ (by omega) (standard_steps_positive l)

theorem actual_polygon_membership (l : List Nat) (p : Pt) :
    p∈actualPolygon l↔polygonLattice l p :=
  arc_mem_iff _ 0 _ p (by omega) (standard_steps_positive l)

theorem standard_vsum (l : List Nat) :
    (vsum (steps l stdA stdB)).x=(q l:Int)∧
    (vsum (steps l stdA stdB)).y=(q l:Int) := by
  have h:=step_sum l stdA stdB
  rw [h]
  simp [stdA,stdB,add,smul]

theorem actual_polygon_x_range (l : List Nat) (p : Pt) (hp:p∈actualPolygon l) :
    1≤p.1∧p.1≤(q l:Int) := by
  have h:=arc_x_bounds (q l:Int) 0 (steps l stdA stdB) p (by omega)
    (standard_steps_positive l) hp
  rw [(standard_vsum l).1] at h
  omega

theorem actual_polygon_all_columns (l : List Nat) (x : Int)
    (hx:1≤x) (hxu:x≤(q l:Int)) : (x,0)∈actualPolygon l := by
  apply arc_all_columns _ 0 _ x (by omega) (standard_steps_positive l)
  · rw [(standard_vsum l).1]
    omega
  · exact hxu

/-- Principal actual lattice-count identity: the enumerated distinct
    physical integer points under the specified recursive arc have exactly
    the earlier arithmetic recurrence count f, not just a formal variable. -/
theorem actual_polygon_count (l : List Nat) (hl:∀e∈l,e≤2) :
    (actualPolygon l).length=f l := by
  have h:=arc_length_twice (q l:Int) 0 (steps l stdA stdB) (by omega)
    (standard_steps_positive l) (standard_steps_primitive l)
  have hsum:=standard_vsum l
  have hgap:=step_gap l stdA stdB
  have hdet:det stdA stdB=1:=by decide
  rw [hdet,show (gap l:Int)*1=(gap l:Int) by omega] at hgap
  rw [hsum.1,hsum.2,hgap,step_count] at h
  change 2*((actualPolygon l).length:Int)=_ at h
  have hF:=lattice_count_identity l hl
  have hpow : (q l:Int)^2=(q l:Int)*(q l:Int) := by grind
  rw [hpow] at hF
  omega

/-- Every odd positive side index obtains the exact physical lattice count
    by the uniquely prescribed ternary digit recursion. -/
theorem actual_all_odd_count (n : Nat) :
    (actualPolygon (digits n)).length=f (digits n) :=
  actual_polygon_count _ (digits_small n)

theorem actual_odd_error_bounds (n : Nat) (hn:0<n) :
    0≤14*((actualPolygon (digits n)).length:Int)-(2*(n:Int)+1)^2∧
    14*((actualPolygon (digits n)).length:Int)-(2*(n:Int)+1)^2≤13*(n:Int) := by
  have hcount:=actual_all_odd_count n
  have he:=error_upper (digits n) (digits_small n)
  have hlow : 0≤countError (digits n) := by
    cases hd:digits n with
    | nil =>
      have h:=q_digits n
      rw [hd] at h
      simp [q] at h
      omega
    | cons e l =>
      exact nonempty_error e l (by rw [←hd];exact digits_small n)
  unfold countError at he hlow
  rw [q_digits] at he hlow
  rw [hcount]
  exact ⟨hlow,he⟩

/-- Exact power-three lattice formula for the genuine enumerated polygon. -/
theorem actual_power_three_count (k : Nat) :
    2*q (List.replicate k 0)+1=3^k ∧
    14*((actualPolygon (List.replicate k 0)).length:Int)=9^k+6*(2^k:Int)-7 := by
  have hD:∀e∈List.replicate k 0,e≤2:=by
    intro e he
    have h: e=0:=(List.mem_replicate.mp he).2
    omega
  rw [actual_polygon_count _ hD]
  exact ⟨power_three_size k,power_three_count k⟩

/-- Existing recursive area balance is now linked to the actual physical
    arc lattice-point count rather than a purely formal recurrence. -/
theorem actual_odd_area_balance (n : Nat) :
    4*area (digits n) root+4*((actualPolygon (digits n)).length:Int)+1=(2*(n:Int)+1)^2 := by
  rw [actual_all_odd_count]
  exact all_odd_area n

theorem actual_even_area_balance (n : Nat) :
    4*area (digits n) root+4*((actualPolygon (digits n)).length+(n:Int)+1)=(2*(n:Int)+2)^2 := by
  rw [actual_all_odd_count]
  exact all_even_area n

/-- Literal kernel reductions for the two displayed side lengths in
    the owner's archived square illustrations. These are arc counts,
    not verification of the entire square tiling/odometer image. -/
theorem digits39_exact : digits 39=[2,2,2] := by simp [digits]
theorem digits40_exact : digits 40=[0,0,0,0] := by simp [digits]
theorem literal_side79_count : (actualPolygon (digits 39)).length=474 := by
  rw [digits39_exact]
  decide
theorem literal_side81_count : (actualPolygon (digits 40)).length=475 := by
  rw [digits40_exact]
  decide

#print axioms arc_mem_iff
#print axioms arc_nodup
#print axioms arc_length_twice
#print axioms actual_polygon_count
#print axioms actual_odd_error_bounds
#print axioms actual_power_three_count
#print axioms actual_odd_area_balance
#print axioms literal_side79_count
#print axioms literal_side81_count
end R188SandpileLattice
