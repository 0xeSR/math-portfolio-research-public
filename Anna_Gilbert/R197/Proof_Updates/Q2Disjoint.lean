import Q2Offsets
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2Disjoint
open Q2TraceBuild Q2ChosenTrace Q2Offsets

def D (p : State) (i : Fin 3) : Int := p (false,i)
def R (p : State) (i : Fin 3) : Int := -p (true,i)

def Norm (p : State) : Prop :=
  (∀ i,0≤R p i ∧ R p i≤D p i) ∧
  (∀ i j k : Fin 3,i≠j→i≠k→j≠k→D p i≤D p j+D p k) ∧
  (∀ i j k : Fin 3,i≠j→i≠k→j≠k→R p i≥R p j-D p k)

theorem other_ne_cap (c i : Fin 3) (h : i≠c) : other c i≠c := by
  unfold other
  split
  · rename_i hh
    exact Ne.symm hh.1
  · split
    · rename_i hh
      exact Ne.symm hh.1
    · intro hc
      subst c
      rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> simp_all

theorem third_unique (a b c : Fin 3) (ha : a≠b) (hb : a≠c) (hc : b≠c)
    (x : Fin 3) (hx : x≠a) (hy : x≠b) : x=c := by
  have ha' : a.val≠b.val := fun h=>ha (Fin.ext h)
  have hb' : a.val≠c.val := fun h=>hb (Fin.ext h)
  have hc' : b.val≠c.val := fun h=>hc (Fin.ext h)
  have hx' : x.val≠a.val := fun h=>hx (Fin.ext h)
  have hy' : x.val≠b.val := fun h=>hy (Fin.ext h)
  have A := a.isLt
  have B := b.isLt
  have C := c.isLt
  have X := x.isLt
  apply Fin.ext
  omega

theorem other_eq_third (c i j : Fin 3) (hci : c≠i) (hcj : c≠j) (hij : i≠j) :
    other c i=j :=
  third_unique c i j hci hcj hij _ (other_ne_cap c i hci.symm) (other_ne c i hci)

theorem upperD (c : Fin 3) (w : Int) (p : State) (i : Fin 3) :
    D (update (.upper c w) p) i =
      if i=c then min (D p i) w else min (D p i) (D p (other c i)+w) := by
  by_cases h : i=c <;> simp [D,update,origins,ordinaryArcs,freshArcs,evalOrigin,h,List.min?_cons]

theorem upperR (c : Fin 3) (w : Int) (p : State) (i : Fin 3) :
    R (update (.upper c w) p) i =
      if i=c then R p i else max (R p i) (R p (other c i)-w) := by
  by_cases h : i=c <;> simp [R,update,origins,ordinaryArcs,freshArcs,evalOrigin,h,List.min?_cons] <;> omega

theorem lowerD (c : Fin 3) (q : Int) (p : State) (i : Fin 3) :
    D (update (.lower c q) p) i = D p i := by
  simp [D,update,origins,ordinaryArcs,freshArcs,evalOrigin,List.min?_cons]

theorem lowerR_ge (c : Fin 3) (q : Int) (p : State) (i : Fin 3) :
    R p i≤R (update (.lower c q) p) i := by
  by_cases h : i=c <;> simp [R,update,origins,ordinaryArcs,freshArcs,evalOrigin,h,List.min?_cons] <;> omega

theorem upper_bounds (c : Fin 3) (w : Int) (p : State) :
    D (update (.upper c w) p) c≤w ∧
    (∀ i,D (update (.upper c w) p) i≤D p i) ∧
    (∀ i,R p i≤R (update (.upper c w) p) i) := by
  refine ⟨?_,?_,?_⟩
  · rw [upperD,if_pos rfl]
    omega
  · intro i
    rw [upperD]
    split <;> omega
  · intro i
    rw [upperR]
    split <;> omega

theorem keep_bounds (c : Fin 3) (w : Int) (p : State) (i : Fin 3) :
    D (update (.keep c w) p) i≤D p i+motion (.keep c w) i ∧
    R p i-motion (.keep c w) i≤R (update (.keep c w) p) i := by
  by_cases h : i=c <;>
    simp [D,R,motion,update,origins,ordinaryArcs,freshArcs,evalOrigin,h,List.min?_cons] <;> omega

def Ordinary (ops : Nat→Op) (init : State) (t : Nat) (s : Bool) (i j : Fin 3) (d : Int) : Prop :=
  selectedOrigin ops init t (s,j)=Origin.ordinary i d

theorem ordinary_available {ops : Nat→Op} {init : State} {t : Nat} {s : Bool} {i j : Fin 3} {d : Int}
    (h : Ordinary ops init t s i j d) : Origin.ordinary i d∈ordinaryArcs (ops t) j := by
  have hh := (selected_origin_spec ops init t (s,j)).1
  rw [h] at hh
  exact (ordinary_shared _ _ _ _ _).mp hh

theorem ordinary_value {ops : Nat→Op} {init : State} {t : Nat} {s : Bool} {i j : Fin 3} {d : Int}
    (h : Ordinary ops init t s i j d) :
    numerical ops init (t+1) (s,j)=numerical ops init t (s,i)+d := by
  have he := (Q2Priority.chosen_ordinary_eq ops init s t i j d h).1
  have hh := congrArg Label.value he
  change (rows ops init (t+1) (s,j)).value=(rows ops init t (s,i)).value+d at hh
  rwa [rows_numeric,rows_numeric] at hh

theorem switch_upper {o : Op} {i j : Fin 3} {d : Int}
    (h : Origin.ordinary i d∈ordinaryArcs o j) (hne : i≠j) :
    ∃ c w,o=.upper c w ∧ i≠c ∧ j≠c ∧ d=w := by
  cases o with
  | idle => simp [ordinaryArcs,hne] at h
  | lower c q => simp [ordinaryArcs,hne] at h
  | keep c w => simp [ordinaryArcs,hne] at h
  | remove c q K io =>
    by_cases hc : j=c
    · simp [ordinaryArcs,hc] at h
      exact False.elim (hne (h.1.trans hc.symm))
    · simp [ordinaryArcs,hc] at h
  | upper c w =>
    by_cases hc : j=c
    · simp [ordinaryArcs,hc] at h
      exact False.elim (hne (h.1.trans hc.symm))
    · simp [ordinaryArcs,hne,hc] at h
      exact ⟨c,w,rfl,by rw [h.1];exact other_ne_cap c j hc,hc,h.2⟩

theorem cap_attains {ops : Nat→Op} {init : State} {t : Nat} {s : Bool} {i j c : Fin 3} {d w : Int}
    (hop : ops t=.upper c w) (h : Ordinary ops init t s i j d) (hne : i≠j)
    (hn : Norm (numerical ops init t)) :
    D (numerical ops init (t+1)) c=w := by
  have hmem := ordinary_available h
  rw [hop] at hmem
  obtain ⟨c',w',he,hi,hj,hd⟩ := switch_upper hmem hne
  cases he
  have hv := ordinary_value h
  have hb := upper_bounds c w (numerical ops init t)
  have hU : numerical ops init (t+1)=update (.upper c w) (numerical ops init t) := by rw [numerical,hop]
  rw [←hU] at hb
  have hval : w≤D (numerical ops init t) c := by
    cases s
    · have hc := hn.2.1 j i c hne.symm hj hi
      have hh := hb.2.1 j
      change D (numerical ops init (t+1)) j=D (numerical ops init t) i+d at hv
      rw [hd] at hv
      change D (numerical ops init (t+1)) j≤_ at hh
      omega
    · have hc := hn.2.2 j i c hne.symm hj hi
      have hh := hb.2.2 j
      rw [hd] at hv
      unfold R at hc hh
      omega
  change D (update (ops t) (numerical ops init t)) c=w
  rw [hop,upperD]
  simp
  omega

theorem cap_dist_no_stay {ops : Nat→Op} {init : State} {t : Nat} {c : Fin 3} {d w : Int}
    (hop : ops t=.upper c w) (h : Ordinary ops init t false c c d)
    (hc : D (numerical ops init (t+1)) c=w) : False := by
  have hm := ordinary_available h
  rw [hop] at hm
  have hd := ordinary_stay_motion (.upper c w) c d hm
  change d=0 at hd
  have hE := (Q2Priority.chosen_ordinary_eq ops init false t c c d h).1
  have hB : Origin.born w∈origins (ops t) (false,c) := by
    rw [hop]
    simp [origins,freshArcs,ordinaryArcs]
  have hpre := cand_label ((chosen_spec (ops t) (rows ops init t) t (false,c)).2 _ hB)
  have hp : (rows ops init (t+1) (false,c)).prefer (makeBirth (false,c) w (t+1)) := hpre
  have hval := rows_numeric ops init (t+1) (false,c)
  change D (numerical ops init (t+1)) c=w at hc
  unfold D at hc
  have hval' := hval.trans hc
  obtain ⟨_,htrace⟩ := selected_trace ops init t (false,c)
  have hb := (trace_timestamp_bound htrace).1
  have hm0 := (distance_no_marks htrace rfl).2
  rw [hE] at hp hval'
  unfold Label.prefer makeBirth addOrd at hp
  dsimp at hp
  change (rows ops init t (false,c)).value+d=w at hval'
  omega

theorem upper_path {ops : Nat→Op} {init : State} {t : Nat} {s : Bool} {i j c : Fin 3} {d w : Int}
    (hop : ops t=.upper c w) (h : Ordinary ops init t s i j d) :
    (i=j ∧ d=0) ∨ (i≠j ∧ i≠c ∧ j≠c ∧ d=w) := by
  have hm := ordinary_available h
  rw [hop] at hm
  by_cases he : i=j
  · subst j
    exact Or.inl ⟨rfl,ordinary_stay_motion _ _ _ hm⟩
  · obtain ⟨c',w',hop',h1,h2,h3⟩ := switch_upper hm he
    cases hop'
    exact Or.inr ⟨he,h1,h2,h3⟩

theorem cap_geometry (c x y z X Y Z : Fin 3)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hXY : X≠Y) (hXZ : X≠Z) (hYZ : Y≠Z)
    (hx : x=X ∨ x≠c ∧ X≠c) (hy : y=Y ∨ y≠c ∧ Y≠c)
    (move : x≠X ∨ y≠Y) :
    (X=z ∧ Y=y ∧ Z=x ∧ c=y) ∨
      (X=x ∧ Y=z ∧ Z=y ∧ c=x) ∨
      (X=y ∧ Y=x ∧ Z=z ∧ c=z) := by
  rcases move with hm|hm
  · have hxc : x≠c ∧ X≠c := hx.resolve_left hm
    by_cases hs : y=Y
    · subst Y
      have hc : c=y := third_unique x X y hm hxy hXY _ (Ne.symm hxc.1) (Ne.symm hxc.2)
      have hX : X=z := third_unique x y z hxy hxz hyz X (Ne.symm hm) hXY
      subst X
      have hZ : Z=x := third_unique z y x (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) Z
        (Ne.symm hXZ) (Ne.symm hYZ)
      exact Or.inl ⟨rfl,rfl,hZ,hc⟩
    · have hyc : y≠c ∧ Y≠c := hy.resolve_left hs
      have hc : c=z := third_unique x y z hxy hxz hyz c (Ne.symm hxc.1) (Ne.symm hyc.1)
      have hX : X=y := third_unique x z y hxz hxy (Ne.symm hyz) X (Ne.symm hm)
        (fun h => hxc.2 (h.trans hc.symm))
      have hY : Y=x := third_unique y z x hyz (Ne.symm hxy) (Ne.symm hxz) Y (Ne.symm hs)
        (fun h=>hyc.2 (h.trans hc.symm))
      have hZ : Z=z := third_unique x y z hxy hxz hyz Z
        (fun h=>hYZ (hY.trans h.symm)) (fun h=>hXZ (hX.trans h.symm))
      exact Or.inr (Or.inr ⟨hX,hY,hZ,hc⟩)
  · by_cases hs : x=X
    · subst X
      have hyc := hy.resolve_left hm
      have hc : c=x := third_unique y Y x hm (Ne.symm hxy) (Ne.symm hXY) c
        (Ne.symm hyc.1) (Ne.symm hyc.2)
      have hY : Y=z := third_unique x y z hxy hxz hyz Y (Ne.symm hXY) (Ne.symm hm)
      subst Y
      have hZ : Z=y := third_unique x z y hxz hxy (Ne.symm hyz) Z
        (Ne.symm hXZ) (Ne.symm hYZ)
      exact Or.inr (Or.inl ⟨rfl,rfl,hZ,hc⟩)
    · have hxc := hx.resolve_left hs
      have hyc := hy.resolve_left hm
      have hc : c=z := third_unique x y z hxy hxz hyz c (Ne.symm hxc.1) (Ne.symm hyc.1)
      have hX : X=y := third_unique x z y hxz hxy (Ne.symm hyz) X (Ne.symm hs)
        (fun h=>hxc.2 (h.trans hc.symm))
      have hY : Y=x := third_unique y z x hyz (Ne.symm hxy) (Ne.symm hxz) Y (Ne.symm hm)
        (fun h=>hyc.2 (h.trans hc.symm))
      have hZ : Z=z := third_unique x y z hxy hxz hyz Z
        (fun h=>hYZ (hY.trans h.symm)) (fun h=>hXZ (hX.trans h.symm))
      exact Or.inr (Or.inr ⟨hX,hY,hZ,hc⟩)

structure Frame where
  x : Fin 3
  y : Fin 3
  z : Fin 3
  xy : x≠y
  xz : x≠z
  yz : y≠z

def moved (a b : Frame) : Prop := a.x≠b.x ∨ a.y≠b.y

def Geometry (c : Fin 3) (a b : Frame) : Prop :=
  (b.x=a.z ∧ b.y=a.y ∧ b.z=a.x ∧ c=a.y) ∨
  (b.x=a.x ∧ b.y=a.z ∧ b.z=a.y ∧ c=a.x) ∨
  (b.x=a.y ∧ b.y=a.x ∧ b.z=a.z ∧ c=a.z)

structure CapFacts (p q : State) (s r : Bool) (a b : Frame) (c : Fin 3) (w : Int) : Prop where
  positive : 0<w
  geom : Geometry c a b
  cap : D q c=w
  down : ∀ i,D q i≤D p i
  up : ∀ i,R p i≤R q i
  valx : q (s,b.x)=p (s,a.x)+(if a.x=b.x then 0 else w)
  valy : q (r,b.y)=p (r,a.y)+(if a.y=b.y then 0 else w)
  noX : s=false→a.x=b.x→a.x≠c
  noY : r=false→a.y=b.y→a.y≠c

theorem cap_facts {ops : Nat→Op} {init : State} {t : Nat} {s r : Bool}
    {a b : Frame} {dx dy : Int}
    (hx : Ordinary ops init t s a.x b.x dx) (hy : Ordinary ops init t r a.y b.y dy)
    (hm : moved a b) (hp : Norm (numerical ops init t))
    (hpos : ∀ c w,ops t=.upper c w→0<w) :
    ∃ c w,CapFacts (numerical ops init t) (numerical ops init (t+1)) s r a b c w := by
  have hcap : ∃ c w,ops t=.upper c w ∧ D (numerical ops init (t+1)) c=w := by
    rcases hm with hm|hm
    · obtain ⟨c,w,he,_,_,_⟩ := switch_upper (ordinary_available hx) hm
      exact ⟨c,w,he,cap_attains he hx hm hp⟩
    · obtain ⟨c,w,he,_,_,_⟩ := switch_upper (ordinary_available hy) hm
      exact ⟨c,w,he,cap_attains he hy hm hp⟩
  obtain ⟨c,w,he,hc⟩ := hcap
  have hX := upper_path he hx
  have hY := upper_path he hy
  have hgeom : Geometry c a b := cap_geometry c a.x a.y a.z b.x b.y b.z a.xy a.xz a.yz b.xy b.xz b.yz
    (hX.elim (fun h=>Or.inl h.1) (fun h=>Or.inr ⟨h.2.1,h.2.2.1⟩))
    (hY.elim (fun h=>Or.inl h.1) (fun h=>Or.inr ⟨h.2.1,h.2.2.1⟩)) hm
  have hb := upper_bounds c w (numerical ops init t)
  have hU : numerical ops init (t+1)=update (.upper c w) (numerical ops init t) := by rw [numerical,he]
  rw [←hU] at hb
  refine ⟨c,w,hpos c w he,hgeom,hc,hb.2.1,hb.2.2,?_,?_,?_,?_⟩
  · have hv := ordinary_value hx
    rcases hX with h|h
    · rw [if_pos h.1]
      rw [h.2] at hv
      exact hv
    · rw [if_neg h.1]
      rw [h.2.2.2] at hv
      exact hv
  · have hv := ordinary_value hy
    rcases hY with h|h
    · rw [if_pos h.1]
      rw [h.2] at hv
      exact hv
    · rw [if_neg h.1]
      rw [h.2.2.2] at hv
      exact hv
  · intro hs hstay hxc
    subst s
    have h1 : Ordinary ops init t false c c dx := by
      rw [←hstay,hxc] at hx
      exact hx
    exact cap_dist_no_stay he h1 hc
  · intro hs hstay hyc
    subst r
    have h1 : Ordinary ops init t false c c dy := by
      rw [←hstay,hyc] at hy
      exact hy
    exact cap_dist_no_stay he h1 hc

def DemandInv (p : State) (a : Frame) : Prop :=
  R p a.z≥R p a.x+R p a.y
def MixedInv (p : State) (a : Frame) : Prop :=
  D p a.x≥D p a.z+R p a.y ∧ D p a.x+R p a.x≥D p a.y+R p a.y

theorem two_distance_no_switch {p q : State} {a b : Frame} {c : Fin 3} {w : Int}
    (h : CapFacts p q false false a b c w) : False := by
  rcases h.geom with ⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩
  · exact h.noY rfl hy.symm hc.symm
  · exact h.noX rfl hx.symm hc.symm
  · have h1 := h.valx
    have h2 := h.valy
    rw [hx,if_neg a.xy] at h1
    rw [hy,if_neg (Ne.symm a.xy)] at h2
    have h3 := h.down a.y
    have h4 := h.down a.x
    have hw := h.positive
    unfold D at h3 h4
    omega

theorem two_demand_exchange_impossible {p q : State} {a b : Frame} {c : Fin 3} {w : Int}
    (h : CapFacts p q true true a b c w) (hx : b.x=a.y) (hy : b.y=a.x) : False := by
  have h1 := h.valx
  have h2 := h.valy
  rw [hx,if_neg a.xy] at h1
  rw [hy,if_neg (Ne.symm a.xy)] at h2
  have h3 := h.up a.y
  have h4 := h.up a.x
  have hw := h.positive
  unfold R at h3 h4
  omega

theorem demand_after_switch {p q : State} {a b : Frame} {c : Fin 3} {w : Int}
    (h : CapFacts p q true true a b c w) (hq : Norm q) : DemandInv q b := by
  rcases h.geom with ⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩
  · have h1 := h.valx
    rw [hx,if_neg a.xz] at h1
    have h2 := h.cap
    rw [hc] at h2
    have h3 := (hq.1 a.y).2
    have h4 := h.up a.x
    unfold DemandInv
    rw [hx,hy,hz]
    unfold D R at *
    omega
  · have h1 := h.valy
    rw [hy,if_neg a.yz] at h1
    have h2 := h.cap
    rw [hc] at h2
    have h3 := (hq.1 a.x).2
    have h4 := h.up a.y
    unfold DemandInv
    rw [hx,hy,hz]
    unfold D R at *
    omega
  · exact False.elim (two_demand_exchange_impossible h hx hy)

theorem demand_forbidden {p q : State} {a b : Frame} {c : Fin 3} {w : Int}
    (h : CapFacts p q true true a b c w) (hp : Norm p) (hinv : DemandInv p a) : False := by
  rcases h.geom with ⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩
  · have h1 := h.valx
    rw [hx,if_neg a.xz] at h1
    have h2 := h.up a.z
    have h3 := (hp.1 a.y).1
    have hw := h.positive
    unfold DemandInv R at *
    omega
  · have h1 := h.valy
    rw [hy,if_neg a.yz] at h1
    have h2 := h.up a.z
    have h3 := (hp.1 a.x).1
    have hw := h.positive
    unfold DemandInv R at *
    omega
  · exact two_demand_exchange_impossible h hx hy

theorem mixed_after_switch {p q : State} {a b : Frame} {c : Fin 3} {w : Int}
    (h : CapFacts p q false true a b c w) (hq : Norm q) : MixedInv q b := by
  rcases h.geom with ⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩
  · have h1 := h.valx
    rw [hx,if_neg a.xz] at h1
    have h2 := h.cap
    rw [hc] at h2
    have h3 := h.down a.x
    have h4 := (hq.1 a.y).2
    have h5 := hq.2.2 b.x b.y b.z b.xy b.xz b.yz
    unfold MixedInv
    rw [hx,hy,hz] at h5 ⊢
    unfold D R at *
    omega
  · exact False.elim (h.noX rfl hx.symm hc.symm)
  · have h1 := h.valx
    have h2 := h.valy
    rw [hx,if_neg a.xy] at h1
    rw [hy,if_neg (Ne.symm a.xy)] at h2
    have h3 := h.cap
    rw [hc] at h3
    have h4 := h.down a.x
    have h5 := h.up a.y
    have h6 := (hq.1 a.x).2
    have hw := h.positive
    unfold MixedInv
    rw [hx,hy,hz]
    unfold D R at *
    omega

theorem mixed_forbidden {p q : State} {a b : Frame} {c : Fin 3} {w : Int}
    (h : CapFacts p q false true a b c w) (hp : Norm p) (hinv : MixedInv p a) : False := by
  rcases h.geom with ⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩|⟨hx,hy,hz,hc⟩
  · have h1 := h.valx
    rw [hx,if_neg a.xz] at h1
    have h2 := h.down a.z
    have h3 := (hp.1 a.y).1
    have hw := h.positive
    unfold MixedInv D R at *
    omega
  · exact h.noX rfl hx.symm hc.symm
  · have h1 := h.valx
    have h2 := h.valy
    rw [hx,if_neg a.xy] at h1
    rw [hy,if_neg (Ne.symm a.xy)] at h2
    have h3 := h.down a.y
    have h4 := h.up a.x
    have hw := h.positive
    unfold MixedInv D R at *
    omega

theorem remove_stay_only (c : Fin 3) (q K : Int) (io : Bool) (i : Fin 3) (d : Int)
    (h : Origin.ordinary i d∈ordinaryArcs (.remove c q K io) i) : i=c := by
  by_cases hc : i=c
  · exact hc
  · simp [ordinaryArcs,hc] at h

theorem quiet_bounds {ops : Nat→Op} {init : State} {t : Nat} {s r : Bool} {a b : Frame} {dx dy : Int}
    (hx : Ordinary ops init t s a.x b.x dx) (hy : Ordinary ops init t r a.y b.y dy)
    (hm : ¬moved a b) (hpos : ∀ c w,ops t=.keep c w→0≤w) :
    let p := numerical ops init t
    let q := numerical ops init (t+1)
    let M := motion (ops t)
    a.x=b.x ∧ a.y=b.y ∧ a.z=b.z ∧
    M a.z≤M a.x+M a.y ∧
    (∀ i,D q i≤D p i+M i ∧ R p i-M i≤R q i) ∧
    q (s,b.x)=p (s,a.x)+M a.x ∧ q (r,b.y)=p (r,a.y)+M a.y := by
  have hxx : a.x=b.x := by by_cases h : a.x=b.x; exact h; exact False.elim (hm (Or.inl h))
  have hyy : a.y=b.y := by by_cases h : a.y=b.y; exact h; exact False.elim (hm (Or.inr h))
  have hzz : a.z=b.z := by
    apply third_unique b.x b.y b.z b.xy b.xz b.yz a.z
    · rw [←hxx]; exact Ne.symm a.xz
    · rw [←hyy]; exact Ne.symm a.yz
  have hX := ordinary_available hx
  have hY := ordinary_available hy
  rw [←hxx] at hX
  rw [←hyy] at hY
  have hdx := ordinary_stay_motion _ _ _ hX
  have hdy := ordinary_stay_motion _ _ _ hY
  have hvalx := ordinary_value hx
  have hvaly := ordinary_value hy
  rw [hdx] at hvalx
  rw [hdy] at hvaly
  refine ⟨hxx,hyy,hzz,?_,?_,hvalx,hvaly⟩
  · cases he : ops t with
    | idle => simp [motion]
    | upper c w => simp [motion]
    | lower c w => simp [motion]
    | remove c q K io =>
      rw [he] at hX hY
      exact False.elim (a.xy ((remove_stay_only c q K io a.x dx hX).trans (remove_stay_only c q K io a.y dy hY).symm))
    | keep c w =>
      have hw := hpos c w he
      unfold motion
      by_cases hz : a.z=c <;> by_cases hx : a.x=c <;> by_cases hy : a.y=c <;>
        simp [hz,hx,hy] <;> try omega
      exact False.elim (a.xy (hx.trans hy.symm))
  · intro i
    change D (update (ops t) (numerical ops init t)) i≤D (numerical ops init t) i+motion (ops t) i ∧
      R (numerical ops init t) i-motion (ops t) i≤R (update (ops t) (numerical ops init t)) i
    cases he : ops t with
    | idle => simp [D,R,motion,update,origins,ordinaryArcs,freshArcs,evalOrigin,List.min?_cons]
    | upper c w =>
      have hh := upper_bounds c w (numerical ops init t)
      simpa [motion] using And.intro (hh.2.1 i) (hh.2.2 i)
    | lower c w =>
      have hh := lowerD c w (numerical ops init t) i
      have hr := lowerR_ge c w (numerical ops init t) i
      simp only [motion,Int.add_zero,Int.sub_zero]
      exact ⟨by omega,hr⟩
    | keep c w => exact keep_bounds c w _ i
    | remove c q K io =>
      rw [he] at hX hY
      exact False.elim (a.xy ((remove_stay_only c q K io a.x dx hX).trans (remove_stay_only c q K io a.y dy hY).symm))

theorem quiet_demand_preserve {ops : Nat→Op} {init : State} {t : Nat} {a b : Frame} {dx dy : Int}
    (hx : Ordinary ops init t true a.x b.x dx) (hy : Ordinary ops init t true a.y b.y dy)
    (hm : ¬moved a b) (hpos : ∀ c w,ops t=.keep c w→0≤w)
    (hinv : DemandInv (numerical ops init t) a) : DemandInv (numerical ops init (t+1)) b := by
  obtain ⟨hxx,hyy,hzz,hM,hb,hxv,hyv⟩ := quiet_bounds hx hy hm hpos
  have hz := (hb a.z).2
  unfold DemandInv R at *
  rw [←hxx,←hyy,←hzz]
  rw [←hxx] at hxv
  rw [←hyy] at hyv
  omega

theorem quiet_mixed_preserve {ops : Nat→Op} {init : State} {t : Nat} {a b : Frame} {dx dy : Int}
    (hx : Ordinary ops init t false a.x b.x dx) (hy : Ordinary ops init t true a.y b.y dy)
    (hm : ¬moved a b) (hpos : ∀ c w,ops t=.keep c w→0≤w)
    (hinv : MixedInv (numerical ops init t) a) : MixedInv (numerical ops init (t+1)) b := by
  obtain ⟨hxx,hyy,hzz,hM,hb,hxv,hyv⟩ := quiet_bounds hx hy hm hpos
  have hz := (hb a.z).1
  have hxr := (hb a.x).2
  have hyd := (hb a.y).1
  unfold MixedInv D R at *
  rw [←hxx,←hyy,←hzz]
  rw [←hxx] at hxv
  rw [←hyy] at hyv
  omega

def flip (a : Frame) : Frame := ⟨a.y,a.x,a.z,Ne.symm a.xy,a.yz,a.xz⟩

theorem moved_flip (a b : Frame) : moved (flip a) (flip b)↔moved a b := by
  exact Or.comm

def Barrier (s r : Bool) (p : State) (a : Frame) : Prop :=
  if s then (if r then DemandInv p a else MixedInv p (flip a))
  else (if r then MixedInv p a else False)

theorem barrier_after {ops : Nat→Op} {init : State} {t : Nat} {s r : Bool} {a b : Frame} {dx dy : Int}
    (hx : Ordinary ops init t s a.x b.x dx) (hy : Ordinary ops init t r a.y b.y dy)
    (hm : moved a b) (hp : Norm (numerical ops init t)) (hq : Norm (numerical ops init (t+1)))
    (hpos : ∀ c w,ops t=.upper c w→0<w) :
    Barrier s r (numerical ops init (t+1)) b := by
  cases s <;> cases r
  · obtain ⟨c,w,h⟩ := cap_facts hx hy hm hp hpos
    exact two_distance_no_switch h
  · obtain ⟨c,w,h⟩ := cap_facts hx hy hm hp hpos
    exact mixed_after_switch h hq
  · obtain ⟨c,w,h⟩ := cap_facts (a:=flip a) (b:=flip b) hy hx ((moved_flip a b).mpr hm) hp hpos
    exact mixed_after_switch h hq
  · obtain ⟨c,w,h⟩ := cap_facts hx hy hm hp hpos
    exact demand_after_switch h hq

theorem barrier_forbidden {ops : Nat→Op} {init : State} {t : Nat} {s r : Bool} {a b : Frame} {dx dy : Int}
    (hx : Ordinary ops init t s a.x b.x dx) (hy : Ordinary ops init t r a.y b.y dy)
    (hm : moved a b) (hp : Norm (numerical ops init t))
    (hpos : ∀ c w,ops t=.upper c w→0<w) (hinv : Barrier s r (numerical ops init t) a) : False := by
  cases s <;> cases r
  · exact hinv
  · obtain ⟨c,w,h⟩ := cap_facts hx hy hm hp hpos
    exact mixed_forbidden h hp hinv
  · obtain ⟨c,w,h⟩ := cap_facts (a:=flip a) (b:=flip b) hy hx ((moved_flip a b).mpr hm) hp hpos
    exact mixed_forbidden h hp hinv
  · obtain ⟨c,w,h⟩ := cap_facts hx hy hm hp hpos
    exact demand_forbidden h hp hinv

theorem barrier_preserve {ops : Nat→Op} {init : State} {t : Nat} {s r : Bool} {a b : Frame} {dx dy : Int}
    (hx : Ordinary ops init t s a.x b.x dx) (hy : Ordinary ops init t r a.y b.y dy)
    (hm : ¬moved a b) (hpos : ∀ c w,ops t=.keep c w→0≤w)
    (hinv : Barrier s r (numerical ops init t) a) : Barrier s r (numerical ops init (t+1)) b := by
  cases s <;> cases r
  · exact hinv
  · exact quiet_mixed_preserve hx hy hm hpos hinv
  · exact quiet_mixed_preserve (a:=flip a) (b:=flip b) hy hx (fun h=>hm ((moved_flip a b).mp h)) hpos hinv
  · exact quiet_demand_preserve hx hy hm hpos hinv

instance (a b : Frame) : Decidable (moved a b) := by unfold moved; infer_instance

def events (a : Nat→Frame) : Nat→Nat
| 0 => 0
| k+1 => events a k + if moved (a k) (a (k+1)) then 1 else 0

theorem actual_disjoint_one_switch (ops : Nat→Op) (init : State) (s r : Bool)
    (start len : Nat) (a : Nat→Frame) (dx dy : Nat→Int)
    (hx : ∀ k,k<len→Ordinary ops init (start+k) s (a k).x (a (k+1)).x (dx k))
    (hy : ∀ k,k<len→Ordinary ops init (start+k) r (a k).y (a (k+1)).y (dy k))
    (hn : ∀ k,k≤len→Norm (numerical ops init (start+k)))
    (hu : ∀ k<len,∀ c w,ops (start+k)=.upper c w→0<w)
    (hk : ∀ k<len,∀ c w,ops (start+k)=.keep c w→0≤w) :
    events a len≤1 := by
  have inv (j : Nat) (hj : j≤len) :
      events a j≤1 ∧ (0<events a j→Barrier s r (numerical ops init (start+j)) (a j)) := by
    induction j with
    | zero => simp [events]
    | succ j ih =>
      have hlt : j<len := by omega
      have hprev := ih (by omega)
      by_cases hm : moved (a j) (a (j+1))
      · have hn0 : events a j=0 := by
          by_cases h0 : events a j=0
          · exact h0
          · exact False.elim (barrier_forbidden (hx j hlt) (hy j hlt) hm (hn j (by omega))
              (hu j hlt) (hprev.2 (by omega)))
        have hnew := barrier_after (hx j hlt) (hy j hlt) hm (hn j (by omega)) (hn (j+1) hj) (hu j hlt)
        simp [events,hm,hn0]
        simpa [Nat.add_assoc] using hnew
      · rw [events,if_neg hm,Nat.add_zero]
        refine ⟨hprev.1,?_⟩
        intro h
        exact barrier_preserve (hx j hlt) (hy j hlt) hm (hk j hlt) (hprev.2 h)
  exact (inv len (Nat.le_refl _)).1

#print axioms barrier_after
#print axioms barrier_forbidden
#print axioms barrier_preserve
#print axioms actual_disjoint_one_switch
#print axioms quiet_bounds
#print axioms quiet_demand_preserve
#print axioms quiet_mixed_preserve
#print axioms two_distance_no_switch
#print axioms demand_after_switch
#print axioms demand_forbidden
#print axioms mixed_after_switch
#print axioms mixed_forbidden
#print axioms cap_facts
#print axioms cap_dist_no_stay
#print axioms upper_path
#print axioms cap_geometry
#print axioms upperD
#print axioms upperR
#print axioms switch_upper
#print axioms cap_attains
end Q2Disjoint
