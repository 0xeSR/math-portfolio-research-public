import Q2LocalChoices
import Q2RetainedActual
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2StarProgram
open Q2Profiles Q2LocalChoices Q2GraphGlue Q2RetainedActual GilbertQ2JointReplay

def bounds (p : P) : Bounds := ⟨⟨p.ra,p.da⟩,⟨p.rb,p.db⟩,⟨p.rc,p.dc⟩⟩
def fits (p : P) (t : Triangle) : Prop := (bounds p).fit t
def value (t : Triangle) (i : Fin 3) : Int := if i=0 then t.a else if i=1 then t.b else t.c
def capOp (i : Fin 3) (w : Int) : Op := if i=0 then .capA w else if i=1 then .capB w else .capC w
def lowerOp (i : Fin 3) (w : Int) : Op := if i=0 then .lowA w else if i=1 then .lowB w else .lowC w

theorem cap_exact (K : Int) (p : P) (t : Triangle) (i : Fin 3) (w : Int) :
    (legal p (capOp i w) ∧ fits (advance K p (capOp i w)) t) ↔ fits p t ∧ value t i≤w := by
  rcases fin3_cases i with rfl|rfl|rfl <;>
  simp [capOp,legal,fits,advance,bounds,Bounds.fit,Band.fit,Triangle.valid,GilbertQ2Repair.Tri,value] <;> omega

theorem lower_exact (K : Int) (p : P) (t : Triangle) (i : Fin 3) (w : Int) :
    (legal p (lowerOp i w) ∧ fits (advance K p (lowerOp i w)) t) ↔ fits p t ∧ w≤value t i := by
  rcases fin3_cases i with rfl|rfl|rfl <;>
  simp [lowerOp,legal,fits,advance,bounds,Bounds.fit,Band.fit,Triangle.valid,GilbertQ2Repair.Tri,value] <;> omega

def upperPad (K : Int) (i : Fin 3) (w : Int) : Op := if w<K then capOp i w else .ident
def lowerPad (i : Fin 3) (w : Int) : Op := if 0<w then lowerOp i w else .ident

theorem value_nonneg (p : P) (t : Triangle) (i : Fin 3) (h : fits p t) : 0≤value t i := by
  have hh:=h.1
  unfold Triangle.valid GilbertQ2Repair.Tri at hh
  rcases fin3_cases i with rfl|rfl|rfl <;> simp [value] <;> omega

theorem value_capped (K : Int) (t : Triangle) (i : Fin 3) (h : capTriangle K t) : value t i≤K := by
  unfold capTriangle at h
  rcases fin3_cases i with rfl|rfl|rfl <;> simp [value] <;> omega

theorem upperPad_exact (K : Int) (p : P) (t : Triangle) (i : Fin 3) (w : Int)
    (h : capTriangle K t) :
    (legal p (upperPad K i w) ∧ fits (advance K p (upperPad K i w)) t) ↔ fits p t ∧ value t i≤w := by
  unfold upperPad
  split
  · exact cap_exact K p t i w
  · rename_i hh
    simp only [legal,advance,true_and]
    exact ⟨fun hp=>⟨hp,by have hv:=value_capped K t i h;omega⟩,fun hp=>hp.1⟩

theorem lowerPad_exact (K : Int) (p : P) (t : Triangle) (i : Fin 3) (w : Int) :
    (legal p (lowerPad i w) ∧ fits (advance K p (lowerPad i w)) t) ↔ fits p t ∧ w≤value t i := by
  unfold lowerPad
  split
  · exact lower_exact K p t i w
  · rename_i hh
    simp only [legal,advance,true_and]
    exact ⟨fun hp=>⟨hp,by have hv:=value_nonneg p t i hp;omega⟩,fun hp=>hp.1⟩

def pairOps (K : Int) (i : Fin 3) (b : Band) : List Op :=
  [upperPad K i b.hi,lowerPad i b.lo]
def starOps (K : Int) (x y z : Band) : List Op :=
  pairOps K 0 (pairBand x y)++pairOps K 1 (pairBand x z)++pairOps K 2 (pairBand y z)

theorem run_append (K : Int) (p : P) (a b : List Op) : run K p (a++b)=run K (run K p a) b := by
  induction a generalizing p with
  | nil=>rfl
  | cons o a ih=> exact ih (advance K p o)

theorem legal_append (K : Int) (p : P) (a b : List Op) :
    legalRun K p (a++b) ↔ legalRun K p a ∧ legalRun K (run K p a) b := by
  induction a generalizing p with
  | nil=>simp [legalRun,run]
  | cons o a ih=>
    simp only [List.cons_append,legalRun,run,ih]
    exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h=>⟨h.1.1,h.1.2,h.2⟩⟩

theorem pairOps_exact (K : Int) (p : P) (t : Triangle) (i : Fin 3) (b : Band)
    (h : capTriangle K t) :
    (legalRun K p (pairOps K i b) ∧ fits (run K p (pairOps K i b)) t) ↔
      fits p t ∧ b.fit (value t i) := by
  unfold pairOps
  simp only [legalRun,run,and_true]
  have hl:=lowerPad_exact K (advance K p (upperPad K i b.hi)) t i b.lo
  have hu:=upperPad_exact K p t i b.hi h
  unfold Band.fit
  constructor
  · rintro ⟨⟨hu',hl'⟩,hf⟩
    obtain ⟨hx,hy⟩:=hl.mp ⟨hl',hf⟩
    obtain ⟨hz,hq⟩:=hu.mp ⟨hu',hx⟩
    exact ⟨hz,hy,hq⟩
  · rintro ⟨hp,hlo,hhi⟩
    obtain ⟨hu',hx⟩:=hu.mpr ⟨hp,hhi⟩
    obtain ⟨hl',hf⟩:=hl.mpr ⟨hx,hlo⟩
    exact ⟨⟨hu',hl'⟩,hf⟩

theorem starOps_graph_exact (K : Int) (p : P) (t : Triangle) (x y z : Band)
    (hx : x.ok) (hy : y.ok) (hz : z.ok) (hK : capTriangle K t) :
    (legalRun K p (starOps K x y z) ∧ fits (run K p (starOps K x y z)) t) ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ oldT d=t ∧
        (bounds p).fit (oldT d) ∧ x.fit (d none (some 0)) ∧ y.fit (d none (some 1)) ∧ z.fit (d none (some 2)) := by
  rw [←star_graph_exact (bounds p) x y z hx hy hz t]
  unfold starOps
  let a:=pairOps K 0 (pairBand x y)
  let b:=pairOps K 1 (pairBand x z)
  let c:=pairOps K 2 (pairBand y z)
  change (legalRun K p (a++b++c) ∧ fits (run K p (a++b++c)) t) ↔ _
  rw [legal_append,run_append,legal_append,run_append]
  have h1:=pairOps_exact K p t 0 (pairBand x y) hK
  have h2:=pairOps_exact K (run K p a) t 1 (pairBand x z) hK
  have h3:=pairOps_exact K (run K (run K p a) b) t 2 (pairBand y z) hK
  change (legalRun K p a ∧ fits (run K p a) t ↔ fits p t ∧ (pairBand x y).fit t.a) at h1
  change (legalRun K (run K p a) b ∧ fits (run K (run K p a) b) t ↔
    fits (run K p a) t ∧ (pairBand x z).fit t.b) at h2
  change (legalRun K (run K (run K p a) b) c ∧ fits (run K (run K (run K p a) b) c) t ↔
    fits (run K (run K p a) b) t ∧ (pairBand y z).fit t.c) at h3
  unfold star Bounds.fit
  rw [intersect_exact,intersect_exact,intersect_exact]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hf⟩
    obtain ⟨hxyc,hc'⟩:=h3.mp ⟨hc,hf⟩
    obtain ⟨hxyb,hb'⟩:=h2.mp ⟨hb,hxyc⟩
    obtain ⟨hp,ha'⟩:=h1.mp ⟨ha,hxyb⟩
    exact ⟨hp.1,⟨hp.2.1,ha'⟩,⟨hp.2.2.1,hb'⟩,hp.2.2.2,hc'⟩
  · rintro ⟨ht,⟨ha,ha'⟩,⟨hb,hb'⟩,hc,hc'⟩
    obtain ⟨ha0,hpa⟩:=h1.mpr ⟨⟨ht,ha,hb,hc⟩,ha'⟩
    obtain ⟨hb0,hpb⟩:=h2.mpr ⟨hpa,hb'⟩
    obtain ⟨hc0,hf⟩:=h3.mpr ⟨hpb,hc'⟩
    exact ⟨⟨⟨ha0,hb0⟩,hc0⟩,hf⟩

inductive SlideChoice where
| kept (w : Int)
| changed (q : Int)

def middle (c : SlideChoice) : Op := match c with
| .kept w => .keepC w
| .changed q => .dropC q

def middleBand (K : Int) (c : SlideChoice) : Band := match c with
| .kept w => ⟨w,w⟩
| .changed q => ⟨q,K⟩

def capRow (K : Int) (p : P) : Prop := p.da≤K ∧ p.db≤K ∧ p.dc≤K

theorem keep_bounds_eq (K : Int) (p : P) (w : Int)
    (hp : FullNorm (bounds p)) (hcap : capRow K p) (_hw : 0≤w) :
    bounds (advance K p (.keepC w))=capBounds K (slide (bounds p) ⟨w,w⟩) := by
  unfold FullNorm Band.ok bounds at hp
  unfold capRow at hcap
  unfold bounds advance capBounds capBand slide pairBand intersect
  dsimp at *
  congr 1 <;> congr 1 <;> omega

theorem drop_bounds_eq (K : Int) (p : P) (q : Int) :
    bounds (advance K p (.dropC q))=Q2TraceBuild.removed (bounds p) q K true := by
  rfl

theorem middle_exact (K : Int) (p : P) (t : Triangle) (c : SlideChoice)
    (hp : FullNorm (bounds p)) (hcap : capRow K p) (hK : 0≤K)
    (hw : (middleBand K c).ok) (ht : capTriangle K t) :
    fits (advance K p (middle c)) t ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ newT d=t ∧
        (bounds p).fit (oldT d) ∧ (middleBand K c).fit (d none (some 0)) := by
  cases c with
  | kept w =>
    unfold fits middle
    change 0≤w ∧ w≤w at hw
    rw [keep_bounds_eq K p w hp hcap hw.1,keep_clip_graph K w (bounds p) t hp hw.1]
    simp only [ht,true_and,middleBand,Band.fit]
    constructor
    · rintro ⟨d,hd,he,hh,hx⟩
      exact ⟨d,hd,he,hh,by omega,by omega⟩
    · rintro ⟨d,hd,he,hh,hx,hy⟩
      exact ⟨d,hd,he,hh,by omega⟩
  | changed q =>
    unfold fits middle
    change 0≤q ∧ q≤K at hw
    have ha : (bounds p).a.lo≤K := by unfold capRow at hcap; exact Int.le_trans hp.1.2 hcap.1
    have hb : (bounds p).b.lo≤K := by unfold capRow at hcap; exact Int.le_trans hp.2.1.2 hcap.2.1
    rw [drop_bounds_eq,removed_graph_exact K q (bounds p) t true hp hK hw.1 hw.2 ha hb hcap.2.2]
    simp only [ht,true_and,middleBand,Band.fit,if_true]

def slideOps (K : Int) (c : SlideChoice) (x y : Band) : List Op :=
  [middle c]++pairOps K 0 x++pairOps K 1 y

theorem slideOps_graph_exact (K : Int) (p : P) (t : Triangle) (c : SlideChoice) (x y : Band)
    (hp : FullNorm (bounds p)) (hcap : capRow K p) (hK : 0≤K)
    (hw : (middleBand K c).ok) (ht : capTriangle K t) :
    (legalRun K p (slideOps K c x y) ∧ fits (run K p (slideOps K c x y)) t) ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ newT d=t ∧
        (bounds p).fit (oldT d) ∧ (middleBand K c).fit (d none (some 0)) ∧
        x.fit (d none (some 1)) ∧ y.fit (d none (some 2)) := by
  let a:=pairOps K 0 x
  let b:=pairOps K 1 y
  let p0:=advance K p (middle c)
  have hleg : legal p (middle c) := by cases c <;> trivial
  unfold slideOps
  change (legalRun K p ([middle c]++a++b) ∧ fits (run K p ([middle c]++a++b)) t) ↔ _
  rw [legal_append,run_append,legal_append,run_append]
  simp only [legalRun,run,and_true,hleg,true_and]
  have hx:=pairOps_exact K p0 t 0 x ht
  have hy:=pairOps_exact K (run K p0 a) t 1 y ht
  change (legalRun K p0 a ∧ fits (run K p0 a) t ↔ fits p0 t ∧ x.fit t.a) at hx
  change (legalRun K (run K p0 a) b ∧ fits (run K (run K p0 a) b) t ↔
    fits (run K p0 a) t ∧ y.fit t.b) at hy
  change ( (legalRun K p0 a ∧ legalRun K (run K p0 a) b) ∧ fits (run K (run K p0 a) b) t) ↔ _
  constructor
  · rintro ⟨⟨ha,hb⟩,hf⟩
    obtain ⟨hpa,hy'⟩:=hy.mp ⟨hb,hf⟩
    obtain ⟨hp0,hx'⟩:=hx.mp ⟨ha,hpa⟩
    obtain ⟨d,hd,he,hp',hm⟩:=(middle_exact K p t c hp hcap hK hw ht).mp hp0
    have h1:=congrArg Triangle.a he
    have h2:=congrArg Triangle.b he
    change d none (some 1)=t.a at h1
    change d none (some 2)=t.b at h2
    exact ⟨d,hd,he,hp',hm,h1.symm ▸ hx',h2.symm ▸ hy'⟩
  · rintro ⟨d,hd,he,hp',hm,hx',hy'⟩
    have h1:=congrArg Triangle.a he
    have h2:=congrArg Triangle.b he
    change d none (some 1)=t.a at h1
    change d none (some 2)=t.b at h2
    have hp0:fits p0 t := (middle_exact K p t c hp hcap hK hw ht).mpr ⟨d,hd,he,hp',hm⟩
    obtain ⟨ha,hpa⟩:=hx.mpr ⟨hp0,h1 ▸ hx'⟩
    obtain ⟨hb,hf⟩:=hy.mpr ⟨hpa,h2 ▸ hy'⟩
    exact ⟨⟨ha,hb⟩,hf⟩

theorem starOps_length (K : Int) (x y z : Band) : (starOps K x y z).length=6 := rfl
theorem slideOps_length (K : Int) (c : SlideChoice) (x y : Band) : (slideOps K c x y).length=5 := rfl

#print axioms keep_bounds_eq
#print axioms middle_exact
#print axioms slideOps_graph_exact
#print axioms starOps_length
#print axioms slideOps_length
#print axioms cap_exact
#print axioms lower_exact
#print axioms pairOps_exact
#print axioms starOps_graph_exact
end Q2StarProgram
