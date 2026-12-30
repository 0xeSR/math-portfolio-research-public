import Q2RawDecomp
import Q2Principal
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2Profiles
open Q2GraphGlue GilbertQ2Repair

structure Band where
  lo : Int
  hi : Int

def Band.ok (p : Band) : Prop := 0≤p.lo ∧ p.lo≤p.hi
def Band.fit (p : Band) (x : Int) : Prop := p.lo≤x ∧ x≤p.hi

structure Bounds where
  a : Band
  b : Band
  c : Band

structure Triangle where
  a : Int
  b : Int
  c : Int

def Triangle.valid (t : Triangle) : Prop := Tri t.a t.b t.c
def Bounds.fit (p : Bounds) (t : Triangle) : Prop :=
  t.valid ∧ p.a.fit t.a ∧ p.b.fit t.b ∧ p.c.fit t.c

def upperC (p : Bounds) (w : Int) : Bounds :=
  ⟨⟨max p.a.lo (p.b.lo-w),min p.a.hi (p.b.hi+w)⟩,
   ⟨max p.b.lo (p.a.lo-w),min p.b.hi (p.a.hi+w)⟩,
   ⟨p.c.lo,min p.c.hi w⟩⟩

def lowerC (p : Bounds) (w : Int) : Bounds :=
  ⟨⟨max p.a.lo (w-p.b.hi),p.a.hi⟩,
   ⟨max p.b.lo (w-p.a.hi),p.b.hi⟩,
   ⟨max p.c.lo w,p.c.hi⟩⟩

theorem upperC_exact (p : Bounds) (t : Triangle) (w : Int) :
    (upperC p w).fit t ↔ p.fit t ∧ t.c≤w := by
  unfold upperC Bounds.fit Band.fit Triangle.valid Tri
  dsimp
  omega

theorem lowerC_exact (p : Bounds) (t : Triangle) (w : Int) :
    (lowerC p w).fit t ↔ p.fit t ∧ w≤t.c := by
  unfold lowerC Bounds.fit Band.fit Triangle.valid Tri
  dsimp
  omega

def intersect (p q : Band) : Band := ⟨max p.lo q.lo,min p.hi q.hi⟩
def pairBand (p q : Band) : Band := ⟨max 0 (max (p.lo-q.hi) (q.lo-p.hi)),p.hi+q.hi⟩

def star (p : Bounds) (x y z : Band) : Bounds :=
  ⟨intersect p.a (pairBand x y),intersect p.b (pairBand x z),intersect p.c (pairBand y z)⟩

def slide (p : Bounds) (w : Band) : Bounds :=
  ⟨pairBand p.a w,pairBand p.b w,intersect p.c (pairBand p.a p.b)⟩

theorem pairBand_exact (p q : Band) (v : Int) (hv : 0≤v) :
    (pairBand p q).fit v ↔ PairOK p.lo p.hi q.lo q.hi v := by
  unfold pairBand Band.fit PairOK
  dsimp
  omega

theorem intersect_exact (p q : Band) (v : Int) :
    (intersect p q).fit v ↔ p.fit v ∧ q.fit v := by
  unfold intersect Band.fit
  dsimp
  omega

theorem star_exact (p : Bounds) (x y z : Band) (hx : x.ok) (hy : y.ok) (hz : z.ok)
    (t : Triangle) :
    (star p x y z).fit t ↔ p.fit t ∧
      ∃ a b c : Int,x.fit a ∧ y.fit b ∧ z.fit c ∧
      Tri a b t.a ∧ Tri a c t.b ∧ Tri b c t.c := by
  by_cases hv : t.valid
  · have hv' := hv
    unfold Triangle.valid Tri at hv'
    have h := extension_iff x.lo x.hi y.lo y.hi z.lo z.hi t.a t.b t.c
      hx.1 hy.1 hz.1 hx.2 hy.2 hz.2 hv
    change (star p x y z).fit t ↔ p.fit t ∧
      ∃ a b c : Int,Arm x.lo x.hi a ∧ Arm y.lo y.hi b ∧ Arm z.lo z.hi c ∧
      Tri a b t.a ∧ Tri a c t.b ∧ Tri b c t.c
    rw [h]
    unfold star Bounds.fit
    rw [intersect_exact,intersect_exact,intersect_exact,pairBand_exact x y t.a hv'.1,
      pairBand_exact x z t.b hv'.2.1,pairBand_exact y z t.c hv'.2.2.1]
    constructor
    · rintro ⟨ht,⟨ha,hp1⟩,⟨hb,hp2⟩,hc,hp3⟩
      exact ⟨⟨ht,ha,hb,hc⟩,hp1,hp2,hp3⟩
    · rintro ⟨⟨ht,ha,hb,hc⟩,hp1,hp2,hp3⟩
      exact ⟨ht,⟨ha,hp1⟩,⟨hb,hp2⟩,hc,hp3⟩
  · simp [Bounds.fit,hv]

theorem slide_exact (p : Bounds) (w : Band) (ha : p.a.ok) (hb : p.b.ok) (hw : w.ok)
    (t : Triangle) :
    (slide p w).fit t ↔ t.valid ∧ p.c.fit t.c ∧
      ∃ a b d : Int,p.a.fit a ∧ p.b.fit b ∧ w.fit d ∧
      Tri a b t.c ∧ Tri a d t.a ∧ Tri b d t.b := by
  by_cases hv : t.valid
  · have hv' := hv
    unfold Triangle.valid Tri at hv'
    have ht : Tri t.c t.a t.b := by unfold Tri; omega
    have h := extension_iff p.a.lo p.a.hi p.b.lo p.b.hi w.lo w.hi t.c t.a t.b
      ha.1 hb.1 hw.1 ha.2 hb.2 hw.2 ht
    change (slide p w).fit t ↔ t.valid ∧ p.c.fit t.c ∧
      ∃ a b d : Int,Arm p.a.lo p.a.hi a ∧ Arm p.b.lo p.b.hi b ∧ Arm w.lo w.hi d ∧
      Tri a b t.c ∧ Tri a d t.a ∧ Tri b d t.b
    rw [h]
    unfold slide Bounds.fit
    rw [intersect_exact,pairBand_exact p.a w t.a hv'.1,
      pairBand_exact p.b w t.b hv'.2.1,pairBand_exact p.a p.b t.c hv'.2.2.1]
    constructor
    · rintro ⟨ht,hp1,hp2,hc,hp3⟩
      exact ⟨ht,hc,hp3,hp1,hp2⟩
    · rintro ⟨ht,hc,hp3,hp1,hp2⟩
      exact ⟨ht,hp1,hp2,hc,hp3⟩
  · simp [Bounds.fit,hv]

def normalized (p : Bounds) : Prop :=
  p.c.lo≥p.a.lo-p.b.hi ∧ p.c.lo≥p.b.lo-p.a.hi ∧ p.c.hi≤p.a.hi+p.b.hi

theorem slide_stationary (p : Bounds) (w : Band) (h : normalized p) (h0 : 0≤p.c.lo) :
    (slide p w).c=p.c := by
  cases p with
  | mk a b c =>
    cases c with
    | mk l u =>
      unfold slide intersect pairBand normalized at *
      dsimp at *
      congr 1 <;> omega

theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hi := i.isLt
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases h with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

def triDist (t : Triangle) (i j : Fin 3) : Int :=
  if i=j then 0 else if i.val+j.val=1 then t.a else if i.val+j.val=2 then t.b else t.c

theorem tri_metric (t : Triangle) (ht : t.valid) : PMetric (triDist t) := by
  unfold Triangle.valid Tri at ht
  constructor
  · intro i j
    rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl <;>
      simp [triDist] <;> omega
  · intro i
    simp [triDist]
  · intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp [triDist,h,Ne.symm h,Nat.add_comm i.val j.val]
  · intro i j k
    rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl <;>
      rcases fin3_cases k with rfl|rfl|rfl <;> simp [triDist] <;> omega

theorem tri_of_metric {V : Type} {d : V→V→Int} (hd : PMetric d) (a b c : V) :
    Tri (d a b) (d a c) (d b c) := by
  have h1 := hd.nonneg a b
  have h2 := hd.nonneg a c
  have h3 := hd.nonneg b c
  have t1 := hd.triangle a c b
  have t2 := hd.triangle a b c
  have t3 := hd.triangle b a c
  have hs := hd.symm b a
  have hs' := hd.symm c b
  unfold Tri
  omega

def oldT (d : Option (Fin 3)→Option (Fin 3)→Int) : Triangle :=
  ⟨d (some 0) (some 1),d (some 0) (some 2),d (some 1) (some 2)⟩
def newT (d : Option (Fin 3)→Option (Fin 3)→Int) : Triangle :=
  ⟨d none (some 1),d none (some 2),d (some 1) (some 2)⟩

theorem four_exists (t : Triangle) (a b c : Int) (ht : t.valid)
    (ha : Tri a b t.a) (hb : Tri a c t.b) (hc : Tri b c t.c) :
    ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ oldT d=t ∧
      d none (some 0)=a ∧ d none (some 1)=b ∧ d none (some 2)=c := by
  let d := triDist t
  have hD := tri_metric t ht
  have hArms : Arms d 0 1 2 a b c := by
    unfold Arms
    unfold d
    simp [triDist]
    unfold Tri at ha hb hc
    omega
  let d' := extended d 0 1 2 a b c
  have hA := arm_at hD hArms
  refine ⟨d',extend_metric hD hArms,?_,hA.1,hA.2.1,hA.2.2⟩
  cases t
  simp [oldT,d',d,extended,triDist]

theorem star_graph_exact (p : Bounds) (x y z : Band) (hx : x.ok) (hy : y.ok) (hz : z.ok)
    (t : Triangle) :
    (star p x y z).fit t ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ (oldT d=t) ∧
      p.fit (oldT d) ∧ x.fit (d none (some 0)) ∧ y.fit (d none (some 1)) ∧ z.fit (d none (some 2)) := by
  rw [star_exact p x y z hx hy hz t]
  constructor
  · rintro ⟨hp,a,b,c,ha,hb,hc,hta,htb,htc⟩
    obtain ⟨d,hd,he,h1,h2,h3⟩ := four_exists t a b c hp.1 hta htb htc
    exact ⟨d,hd,he,he.symm ▸ hp,h1.symm ▸ ha,h2.symm ▸ hb,h3.symm ▸ hc⟩
  · rintro ⟨d,hd,rfl,hp,hx',hy',hz'⟩
    exact ⟨hp,_,_,_,hx',hy',hz',tri_of_metric hd none (some 0) (some 1),
      tri_of_metric hd none (some 0) (some 2),tri_of_metric hd none (some 1) (some 2)⟩

def swap0 : Option (Fin 3)→Option (Fin 3)
| none => some 0
| some i => if i=0 then none else some i

theorem slide_graph_exact (p : Bounds) (w : Band) (ha : p.a.ok) (hb : p.b.ok) (hw : w.ok)
    (t : Triangle) :
    (slide p w).fit t ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ newT d=t ∧
      p.fit (oldT d) ∧ w.fit (d none (some 0)) := by
  rw [slide_exact p w ha hb hw t]
  constructor
  · rintro ⟨ht,hc,a,b,z,ha',hb',hz,htc,hta,htb⟩
    have hza : Tri z a t.a := by unfold Tri at *; omega
    have hzb : Tri z b t.b := by unfold Tri at *; omega
    obtain ⟨d,hd,he,h1,h2,h3⟩ := four_exists t z a b ht hza hzb htc
    let d' := fun i j => d (swap0 i) (swap0 j)
    have hd' : PMetric d' := pullback hd swap0
    have hnew : newT d'=t := by
      change oldT d=t
      exact he
    have hold : oldT d'=⟨a,b,t.c⟩ := by
      have hh := congrArg Triangle.c he
      change d (some 1) (some 2)=t.c at hh
      change Triangle.mk (d none (some 1)) (d none (some 2)) (d (some 1) (some 2)) = _
      rw [h2,h3,hh]
    refine ⟨d',hd',hnew,?_,?_⟩
    · rw [hold]
      exact ⟨htc,ha',hb',hc⟩
    · change w.fit (d (some 0) none)
      rw [hd.symm (some 0) none,h1]
      exact hz
  · rintro ⟨d,hd,rfl,hp,hw'⟩
    refine ⟨tri_of_metric hd none (some 1) (some 2),hp.2.2.2,
      d (some 0) (some 1),d (some 0) (some 2),d none (some 0),
      hp.2.1,hp.2.2.1,hw',hp.1,?_,?_⟩
    · have h := tri_of_metric hd (some 0) (some 1) none
      have h1 := hd.symm (some 0) none
      have h2 := hd.symm (some 1) none
      unfold Tri at *
      change Tri (d (some 0) (some 1)) (d none (some 0)) (d none (some 1))
      unfold Tri
      omega
    · have h := tri_of_metric hd (some 0) (some 2) none
      have h1 := hd.symm (some 0) none
      have h2 := hd.symm (some 2) none
      unfold Tri at *
      change Tri (d (some 0) (some 2)) (d none (some 0)) (d none (some 2))
      unfold Tri
      omega

def FullNorm (p : Bounds) : Prop :=
  p.a.ok ∧ p.b.ok ∧ p.c.ok ∧
  p.a.hi≤p.b.hi+p.c.hi ∧ p.b.hi≤p.a.hi+p.c.hi ∧ p.c.hi≤p.a.hi+p.b.hi ∧
  p.a.lo≥p.b.lo-p.c.hi ∧ p.a.lo≥p.c.lo-p.b.hi ∧
  p.b.lo≥p.a.lo-p.c.hi ∧ p.b.lo≥p.c.lo-p.a.hi ∧
  p.c.lo≥p.a.lo-p.b.hi ∧ p.c.lo≥p.b.lo-p.a.hi

theorem fullNorm_feasible (p : Bounds) (h : FullNorm p) :
    p.fit ⟨p.a.hi,p.b.hi,p.c.hi⟩ := by
  unfold FullNorm Band.ok at h
  unfold Bounds.fit Band.fit Triangle.valid Tri
  dsimp
  omega

theorem upperC_norm (p : Bounds) (w : Int) (h : FullNorm p) (hw : p.c.lo≤w) :
    FullNorm (upperC p w) := by
  unfold FullNorm Band.ok at *
  unfold upperC
  dsimp
  omega

theorem lowerC_norm (p : Bounds) (w : Int) (h : FullNorm p) (hw : w≤p.c.hi) :
    FullNorm (lowerC p w) := by
  unfold FullNorm Band.ok at *
  unfold lowerC
  dsimp
  omega

theorem slide_norm (p : Bounds) (w : Band) (hp : FullNorm p) (hw : w.ok) :
    FullNorm (slide p w) := by
  unfold FullNorm Band.ok at *
  unfold slide pairBand intersect
  dsimp
  omega

theorem upper_reject_iff (p : Bounds) (w : Int) (h : FullNorm p) :
    (∃ t,(upperC p w).fit t) ↔ p.c.lo≤w := by
  constructor
  · rintro ⟨t,ht⟩
    have hh := (upperC_exact p t w).mp ht
    have hc := hh.1.2.2.2.1
    omega
  · intro hw
    exact ⟨_,fullNorm_feasible _ (upperC_norm p w h hw)⟩

theorem lower_reject_iff (p : Bounds) (w : Int) (h : FullNorm p) :
    (∃ t,(lowerC p w).fit t) ↔ w≤p.c.hi := by
  constructor
  · rintro ⟨t,ht⟩
    have hh := (lowerC_exact p t w).mp ht
    have hc := hh.1.2.2.2.2
    omega
  · intro hw
    exact ⟨_,fullNorm_feasible _ (lowerC_norm p w h hw)⟩

def capMetric {V : Type} (H : Int) (d : V→V→Int) : V→V→Int :=
  fun u v => min H (d u v)

theorem cap_metric_exact {V : Type} (H : Int) {d : V→V→Int}
    (hH : 0≤H) (hd : PMetric d) :
    PMetric (capMetric H d) := by
  constructor
  · intro u v
    have h := hd.nonneg u v
    unfold capMetric
    omega
  · intro u
    unfold capMetric
    rw [hd.refl]
    omega
  · intro u v
    unfold capMetric
    rw [hd.symm u v]
  · intro u v w
    have h1 := hd.nonneg u v
    have h2 := hd.nonneg v w
    have h3 := hd.triangle u v w
    unfold capMetric
    omega

theorem cap_cost {V : Type} (E : List (Edge V)) (d : V→V→Int) (H : Int)
    (hH : ∀ e∈E,e.weight≤H) : totalCost E (capMetric H d)≤totalCost E d := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have hh := hH e (by simp)
    have htail := ih (fun a ha => hH a (by simp [ha]))
    have hone : changeCost (capMetric H d) e ≤ changeCost d e := by
      unfold changeCost capMetric
      by_cases h : d e.left e.right=e.weight
      · simp [h]
        omega
      · simp [h]
        split <;> omega
    simp only [totalCost,List.map_cons,List.sum_cons] at *
    omega

theorem cap_mode {V : Type} (E : List (Edge V)) (d : V→V→Int) (H : Int) (io : Bool)
    (hH : ∀ e∈E,e.weight≤H) (h : ModeOK io E d) : ModeOK io E (capMetric H d) := by
  intro hi e he
  have hh := h hi e he
  have hh' := hH e he
  unfold capMetric
  omega

theorem cap_budget_exact {V : Type} (E : List (Edge V)) (H : Int) (io : Bool) (budget : Nat)
    (hH : 1≤H) (hweight : ∀ e∈E,e.weight≤H) :
    (∃ d : V→V→Int,PMetric d ∧ (∀ u v,u≠v→0<d u v) ∧
      totalCost E d≤budget ∧ ModeOK io E d) ↔
    ∃ d : V→V→Int,PMetric d ∧ (∀ u v,u≠v→0<d u v) ∧
      totalCost E d≤budget ∧ ModeOK io E d ∧ ∀ u v,d u v≤H := by
  constructor
  · rintro ⟨d,hd,hpos,hc,hm⟩
    refine ⟨capMetric H d,cap_metric_exact H (by omega) hd,?_,?_,
      cap_mode E d H io hweight hm,?_⟩
    · intro u v huv
      have hh := hpos u v huv
      unfold capMetric
      omega
    · exact Nat.le_trans (cap_cost E d H hweight) hc
    · intro u v
      unfold capMetric
      omega
  · rintro ⟨d,hd,hpos,hc,hm,_⟩
    exact ⟨d,hd,hpos,hc,hm⟩

#print axioms fullNorm_feasible
#print axioms upperC_norm
#print axioms lowerC_norm
#print axioms slide_norm
#print axioms upper_reject_iff
#print axioms lower_reject_iff
#print axioms cap_budget_exact
#print axioms tri_metric
#print axioms four_exists
#print axioms star_graph_exact
#print axioms slide_graph_exact
#print axioms upperC_exact
#print axioms lowerC_exact
#print axioms star_exact
#print axioms slide_exact
#print axioms slide_stationary
end Q2Profiles
