import Q2StarProgram
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2LegChoices
open Q2Profiles Q2LocalChoices Q2StarProgram Q2GraphGlue GilbertQ2JointReplay
abbrev Legs := Fin 3→Option Int
abbrev Flags := Fin 3→Bool

def legBand (K : Int) (io : Bool) (w : Option Int) (b : Bool) : Band :=
  match w with
  | none => ⟨0,K⟩
  | some w => if b then ⟨if io then w else 0,K⟩ else ⟨w,w⟩

def chosenLeg (io : Bool) (w : Option Int) (b : Bool) (x : Int) : Prop :=
  match w with
  | none=>True
  | some w=>(b=false→x=w) ∧ (io=true→w≤x)

def flagCost (w : Option Int) (b : Bool) : Nat := if w.isSome && b then 1 else 0
def legCost (w : Option Int) (x : Int) : Nat := match w with
| none=>0
| some w=>if x=w then 0 else 1

def flagsCost (W : Legs) (b : Flags) : Nat :=
  flagCost (W 0) (b 0)+flagCost (W 1) (b 1)+flagCost (W 2) (b 2)
def actualCost (W : Legs) (x : Fin 3→Int) : Nat :=
  legCost (W 0) (x 0)+legCost (W 1) (x 1)+legCost (W 2) (x 2)

def mode (io : Bool) (W : Legs) (x : Fin 3→Int) : Prop :=
  io=true→∀ i w,W i=some w→w≤x i

theorem band_ok (K : Int) (io : Bool) (w : Option Int) (b : Bool)
    (hK : 0≤K) (hw : ∀ v,w=some v→0<v∧v≤K) :
    (legBand K io w b).ok := by
  cases w with
  | none=> exact ⟨Int.le_refl _,hK⟩
  | some w=>
    have h := hw w rfl
    cases b <;> cases io <;> simp [legBand,Band.ok] <;> omega

theorem band_exact (K : Int) (io : Bool) (w : Option Int) (b : Bool) (x : Int)
    (hx : 0≤x) (hxK : x≤K) :
    (legBand K io w b).fit x ↔ chosenLeg io w b x := by
  cases w <;> cases b <;> cases io <;> simp [legBand,chosenLeg,Band.fit] <;> omega

theorem flag_sound (io : Bool) (w : Option Int) (b : Bool) (x : Int)
    (h : chosenLeg io w b x) : legCost w x≤flagCost w b := by
  cases w with
  | none=>simp [legCost,flagCost]
  | some w=>
    cases b
    · have he : x=w := h.1 rfl
      simp [legCost,flagCost,he]
    · simp [legCost,flagCost]; split <;> omega

def exactFlag (W : Legs) (x : Fin 3→Int) (i : Fin 3) : Bool :=
  match W i with
  | none=>false
  | some w=>decide (x i≠w)

theorem exactFlag_ok (io : Bool) (W : Legs) (x : Fin 3→Int) (h : mode io W x) :
    ∀ i,chosenLeg io (W i) (exactFlag W x i) (x i) := by
  intro i
  cases he:W i with
  | none=>trivial
  | some w=>
    simp [exactFlag,chosenLeg,he]
    exact fun hi=>h hi i w he

theorem exactFlag_cost (W : Legs) (x : Fin 3→Int) :
    flagsCost W (exactFlag W x)=actualCost W x := by
  have hh (i : Fin 3) : flagCost (W i) (exactFlag W x i)=legCost (W i) (x i) := by
    cases he:W i with
    | none=>simp [exactFlag,he,flagCost,legCost]
    | some w=>by_cases h:x i=w <;> simp [exactFlag,he,flagCost,legCost,h]
  unfold flagsCost actualCost
  rw [hh,hh,hh]

theorem flags_budget_exact (io : Bool) (W : Legs) (x : Fin 3→Int) (budget : Nat) :
    (mode io W x ∧ actualCost W x≤budget) ↔
      ∃ b:Flags,flagsCost W b≤budget ∧ ∀ i,chosenLeg io (W i) (b i) (x i) := by
  constructor
  · rintro ⟨hm,hc⟩
    exact ⟨exactFlag W x,by rwa [exactFlag_cost],exactFlag_ok io W x hm⟩
  · rintro ⟨b,hb,hx⟩
    constructor
    · intro hi i w he
      have h:=hx i
      rw [he] at h
      exact h.2 hi
    · have h0:=flag_sound io (W 0) (b 0) (x 0) (hx 0)
      have h1:=flag_sound io (W 1) (b 1) (x 1) (hx 1)
      have h2:=flag_sound io (W 2) (b 2) (x 2) (hx 2)
      unfold actualCost flagsCost at *
      omega

def flagOf (a b c : Bool) (i : Fin 3) : Bool := if i=0 then a else if i=1 then b else c
def allFlags : List Flags :=
  [flagOf false false false,flagOf false false true,flagOf false true false,flagOf false true true,
   flagOf true false false,flagOf true false true,flagOf true true false,flagOf true true true]

theorem flag_complete (b : Flags) : b∈allFlags := by
  have he:b=flagOf (b 0) (b 1) (b 2) := by
    funext i
    rcases fin3_cases i with rfl|rfl|rfl <;> simp [flagOf]
  rw [he]
  cases h0:b 0 <;> cases h1:b 1 <;> cases h2:b 2 <;> simp [allFlags]

theorem flags_length : allFlags.length=8 := rfl

def starCode (K : Int) (io : Bool) (W : Legs) (b : Flags) : List Op :=
  starOps K (legBand K io (W 0) (b 0)) (legBand K io (W 1) (b 1)) (legBand K io (W 2) (b 2))

def slideChoice (io : Bool) (w : Option Int) (b : Bool) : SlideChoice :=
  match w with
  | none=>.changed 0
  | some w=>if b then .changed (if io then w else 0) else .kept w

theorem middleBand_exact (K : Int) (io : Bool) (w : Option Int) (b : Bool) :
    middleBand K (slideChoice io w b)=legBand K io w b := by
  cases w <;> cases b <;> cases io <;> rfl

def slideCode (K : Int) (io : Bool) (W : Legs) (b : Flags) : List Op :=
  slideOps K (slideChoice io (W 0) (b 0)) (legBand K io (W 1) (b 1)) (legBand K io (W 2) (b 2))

def legValues (d : Option (Fin 3)→Option (Fin 3)→Int) : Fin 3→Int := fun i=>d none (some i)

theorem starFlags_graph_exact (K : Int) (io : Bool) (p : P) (t : Triangle) (W : Legs) (budget : Nat)
    (hK : 0≤K) (hW : ∀ i w,W i=some w→0<w∧w≤K) (ht : capTriangle K t) :
    (∃ b∈allFlags,flagsCost W b≤budget ∧ legalRun K p (starCode K io W b) ∧ fits (run K p (starCode K io W b)) t) ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ oldT d=t ∧
        (bounds p).fit (oldT d) ∧ (∀ i,legValues d i≤K) ∧
        mode io W (legValues d) ∧ actualCost W (legValues d)≤budget := by
  constructor
  · rintro ⟨b,_,hc,hl,hf⟩
    have h0:=band_ok K io (W 0) (b 0) hK (hW 0)
    have h1:=band_ok K io (W 1) (b 1) hK (hW 1)
    have h2:=band_ok K io (W 2) (b 2) hK (hW 2)
    obtain ⟨d,hd,he,hp,hx,hy,hz⟩:=(starOps_graph_exact K p t _ _ _ h0 h1 h2 ht).mp ⟨hl,hf⟩
    have hall : ∀ i,(legBand K io (W i) (b i)).fit (legValues d i) := by
      intro i; rcases fin3_cases i with rfl|rfl|rfl
      · exact hx
      · exact hy
      · exact hz
    have hcap (i : Fin 3) : legValues d i≤K := by
      have hh:=(hall i).2
      cases hw:W i with
      | none=>simpa [legBand,hw] using hh
      | some w=>
        have hww:=hW i w hw
        cases hb:b i <;> simp [legBand,hw,hb] at hh <;> omega
    have hleg : ∀ i,chosenLeg io (W i) (b i) (legValues d i) :=
      fun i=>(band_exact K io (W i) (b i) (legValues d i) (hd.nonneg _ _) (hcap i)).mp (hall i)
    obtain ⟨hm,hcc⟩:=(flags_budget_exact io W (legValues d) budget).mpr ⟨b,hc,hleg⟩
    exact ⟨d,hd,he,hp,hcap,hm,hcc⟩
  · rintro ⟨d,hd,he,hp,hcap,hm,hc⟩
    obtain ⟨b,hbc,hb⟩:=(flags_budget_exact io W (legValues d) budget).mp ⟨hm,hc⟩
    have h0:=band_ok K io (W 0) (b 0) hK (hW 0)
    have h1:=band_ok K io (W 1) (b 1) hK (hW 1)
    have h2:=band_ok K io (W 2) (b 2) hK (hW 2)
    have hall (i : Fin 3) : (legBand K io (W i) (b i)).fit (legValues d i) :=
      (band_exact K io (W i) (b i) _ (hd.nonneg _ _) (hcap i)).mpr (hb i)
    exact ⟨b,flag_complete b,hbc,(starOps_graph_exact K p t _ _ _ h0 h1 h2 ht).mpr ⟨d,hd,he,hp,hall 0,hall 1,hall 2⟩⟩

theorem slideFlags_graph_exact (K : Int) (io : Bool) (p : P) (t : Triangle) (W : Legs) (budget : Nat)
    (hK : 0≤K) (hW : ∀ i w,W i=some w→0<w∧w≤K) (ht : capTriangle K t)
    (hp : FullNorm (bounds p)) (hcap : capRow K p) :
    (∃ b∈allFlags,flagsCost W b≤budget ∧ legalRun K p (slideCode K io W b) ∧ fits (run K p (slideCode K io W b)) t) ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ newT d=t ∧
        (bounds p).fit (oldT d) ∧ (∀ i,legValues d i≤K) ∧
        mode io W (legValues d) ∧ actualCost W (legValues d)≤budget := by
  constructor
  · rintro ⟨b,_,hc,hl,hf⟩
    have h0 : (middleBand K (slideChoice io (W 0) (b 0))).ok := by rw [middleBand_exact]; exact band_ok K io (W 0) (b 0) hK (hW 0)
    obtain ⟨d,hd,he,hp',hx,hy,hz⟩:=(slideOps_graph_exact K p t _ _ _ hp hcap hK h0 ht).mp ⟨hl,hf⟩
    rw [middleBand_exact] at hx
    have hall : ∀ i,(legBand K io (W i) (b i)).fit (legValues d i) := by
      intro i; rcases fin3_cases i with rfl|rfl|rfl
      · exact hx
      · exact hy
      · exact hz
    have hcap' (i : Fin 3) : legValues d i≤K := by
      have hh:=(hall i).2
      cases hw:W i with
      | none=>simpa [legBand,hw] using hh
      | some w=>
        have hww:=hW i w hw
        cases hb:b i <;> simp [legBand,hw,hb] at hh <;> omega
    have hleg : ∀ i,chosenLeg io (W i) (b i) (legValues d i) :=
      fun i=>(band_exact K io (W i) (b i) (legValues d i) (hd.nonneg _ _) (hcap' i)).mp (hall i)
    obtain ⟨hm,hcc⟩:=(flags_budget_exact io W (legValues d) budget).mpr ⟨b,hc,hleg⟩
    exact ⟨d,hd,he,hp',hcap',hm,hcc⟩
  · rintro ⟨d,hd,he,hp',hcap',hm,hc⟩
    obtain ⟨b,hbc,hb⟩:=(flags_budget_exact io W (legValues d) budget).mp ⟨hm,hc⟩
    have h0 : (middleBand K (slideChoice io (W 0) (b 0))).ok := by rw [middleBand_exact]; exact band_ok K io (W 0) (b 0) hK (hW 0)
    have hall (i : Fin 3) : (legBand K io (W i) (b i)).fit (legValues d i) :=
      (band_exact K io (W i) (b i) _ (hd.nonneg _ _) (hcap' i)).mpr (hb i)
    have hx : (middleBand K (slideChoice io (W 0) (b 0))).fit (legValues d 0) := by rw [middleBand_exact]; exact hall 0
    exact ⟨b,flag_complete b,hbc,(slideOps_graph_exact K p t _ _ _ hp hcap hK h0 ht).mpr ⟨d,hd,he,hp',hx,hall 1,hall 2⟩⟩

#print axioms starFlags_graph_exact
#print axioms slideFlags_graph_exact
#print axioms band_ok
#print axioms band_exact
#print axioms flags_budget_exact
#print axioms flag_complete
#print axioms flags_length
end Q2LegChoices
