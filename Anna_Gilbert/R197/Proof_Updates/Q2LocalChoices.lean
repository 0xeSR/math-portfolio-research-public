import Q2TraceBuild
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2LocalChoices
open Q2Profiles Q2TraceBuild Q2GraphGlue GilbertQ2Repair

def capTriangle (K : Int) (t : Triangle) : Prop := t.a≤K ∧ t.b≤K ∧ t.c≤K
def capBand (K : Int) (p : Band) : Band := ⟨p.lo,min p.hi K⟩
def capBounds (K : Int) (p : Bounds) : Bounds := ⟨capBand K p.a,capBand K p.b,capBand K p.c⟩

theorem cap_fit (K : Int) (p : Bounds) (t : Triangle) :
    (capBounds K p).fit t ↔ p.fit t ∧ capTriangle K t := by
  unfold capBounds capBand Bounds.fit Band.fit capTriangle Triangle.valid Tri
  dsimp
  omega

theorem keep_clip_graph (K w : Int) (p : Bounds) (t : Triangle)
    (hp : FullNorm p) (hw : 0≤w) :
    (capBounds K (slide p ⟨w,w⟩)).fit t ↔
      capTriangle K t ∧ ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ newT d=t ∧
        p.fit (oldT d) ∧ d none (some 0)=w := by
  rw [cap_fit,slide_graph_exact p ⟨w,w⟩ hp.1 hp.2.1 ⟨hw,Int.le_refl _⟩]
  constructor
  · rintro ⟨⟨d,hd,ht,hp',hz⟩,hc⟩
    change w≤d none (some 0) ∧ d none (some 0)≤w at hz
    exact ⟨hc,d,hd,ht,hp',by omega⟩
  · rintro ⟨hc,d,hd,ht,hp',hz⟩
    refine ⟨⟨d,hd,ht,hp',?_⟩,hc⟩
    change w≤d none (some 0) ∧ d none (some 0)≤w
    omega

theorem remove_slide_clip (K q : Int) (p : Bounds) (t : Triangle) (io : Bool)
    (hp : FullNorm p) (hK : 0≤K) (hq : 0≤q) (hqK : q≤K)
    (hpa : p.a.lo≤K) (hpb : p.b.lo≤K) (hpc : p.c.hi≤K) :
    (removed p q K io).fit t ↔ (capBounds K (slide p ⟨if io then q else 0,K⟩)).fit t := by
  cases io <;> simp only [removed,Bool.false_eq_true,if_false,if_true,
    capBounds,capBand,slide,pairBand,intersect,Bounds.fit,Band.fit] <;>
    unfold FullNorm Band.ok at hp <;> unfold Triangle.valid Tri <;> omega

theorem removed_graph_exact (K q : Int) (p : Bounds) (t : Triangle) (io : Bool)
    (hp : FullNorm p) (hK : 0≤K) (hq : 0≤q) (hqK : q≤K)
    (hpa : p.a.lo≤K) (hpb : p.b.lo≤K) (hpc : p.c.hi≤K) :
    (removed p q K io).fit t ↔
      capTriangle K t ∧ ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ newT d=t ∧
        p.fit (oldT d) ∧ (if io then q else 0)≤d none (some 0) ∧ d none (some 0)≤K := by
  rw [remove_slide_clip K q p t io hp hK hq hqK hpa hpb hpc,cap_fit,
    slide_graph_exact p _ hp.1 hp.2.1 (by cases io <;> simp [Band.ok] <;> omega)]
  simp only [Band.fit]
  constructor
  · rintro ⟨⟨d,hd,ht,hp',hz⟩,hc⟩
    exact ⟨hc,d,hd,ht,hp',hz.1,hz.2⟩
  · rintro ⟨hc,d,hd,ht,hp',hl,hu⟩
    exact ⟨⟨d,hd,ht,hp',hl,hu⟩,hc⟩

def choiceOK {V : Type} (io : Bool) (d : V→V→Int) (e : Edge V) (changed : Bool) : Prop :=
  (changed=false→d e.left e.right=e.weight) ∧
  (io=true→e.weight≤d e.left e.right)

def chosenCost (flags : List Bool) : Nat := (flags.map fun b=>if b then 1 else 0).sum

inductive Choices {V : Type} (io : Bool) (d : V→V→Int) : List (Edge V)→List Bool→Prop
| nil : Choices io d [] []
| cons {e es b bs} : choiceOK io d e b → Choices io d es bs → Choices io d (e::es) (b::bs)

theorem choices_sound {V : Type} (io : Bool) (d : V→V→Int) (es : List (Edge V)) (bs : List Bool)
    (h : Choices io d es bs) : totalCost es d≤chosenCost bs ∧ ModeOK io es d := by
  induction h with
  | nil => simp [totalCost,chosenCost,ModeOK]
  | @cons e es b bs h1 h2 ih =>
    have hc : changeCost d e≤(if b then 1 else 0) := by
      cases b
      · simp [changeCost,h1.1 rfl]
      · simp only [if_true]; unfold changeCost; split <;> omega
    constructor
    · simp only [totalCost,chosenCost,List.map_cons,List.sum_cons] at *
      omega
    · intro hi x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h1.2 hi
      · exact ih.2 hi _ hx

theorem choices_complete {V : Type} (io : Bool) (d : V→V→Int) (es : List (Edge V))
    (h : ModeOK io es d) : ∃ bs,Choices io d es bs ∧ chosenCost bs=totalCost es d := by
  induction es with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons e es ih =>
    obtain ⟨bs,hb,hc⟩:=ih (fun hi x hx=>h hi x (List.mem_cons_of_mem _ hx))
    by_cases he : d e.left e.right=e.weight
    · refine ⟨false::bs,.cons ⟨fun _=>he,fun hi=>h hi e (by simp)⟩ hb,?_⟩
      simp [chosenCost,totalCost,changeCost,he] at *
      exact hc
    · refine ⟨true::bs,.cons ⟨by simp,fun hi=>h hi e (by simp)⟩ hb,?_⟩
      simp [chosenCost,totalCost,changeCost,he] at *
      exact hc

theorem chosen_budget_exact {V : Type} (io : Bool) (d : V→V→Int) (es : List (Edge V))
    (budget : Nat) :
    (totalCost es d≤budget ∧ ModeOK io es d) ↔ ∃ bs,Choices io d es bs ∧ chosenCost bs≤budget := by
  constructor
  · rintro ⟨hc,hm⟩
    obtain ⟨bs,hb,he⟩:=choices_complete io d es hm
    exact ⟨bs,hb,he.symm ▸ hc⟩
  · rintro ⟨bs,hb,hc⟩
    obtain ⟨hc',hm⟩:=choices_sound io d es bs hb
    exact ⟨Nat.le_trans hc' hc,hm⟩

#print axioms cap_fit
#print axioms keep_clip_graph
#print axioms remove_slide_clip
#print axioms removed_graph_exact
#print axioms choices_sound
#print axioms choices_complete
#print axioms chosen_budget_exact
end Q2LocalChoices
