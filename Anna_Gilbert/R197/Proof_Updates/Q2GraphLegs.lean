import Q2GlobalProgram
import Q2StarPlan
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2GraphLegs
open Q2GraphGlue Q2GraphNames Q2StarPlan Q2PlanConstruct Q2Profiles Q2LegChoices Q2GlobalProgram Q2LocalChoices

abbrev E := Edge (Option (Fin 3))
def starEdge (e : E) : Prop := ∃ i,(e.left=none ∧ e.right=some i) ∨ (e.right=none ∧ e.left=some i)
def slot (e : E) : Fin 3 := if e.left=none then e.right.getD 0 else e.left.getD 0

theorem star_slot (e : E) (h : starEdge e) :
    (e.left=none ∧ e.right=some (slot e)) ∨ (e.right=none ∧ e.left=some (slot e)) := by
  obtain ⟨i,h|h⟩:=h
  · left; simp [slot,h.1,h.2]
  · right; simp [slot,h.1,h.2]

def legsOf : List E→Legs
| [],_=>none
| e::es,i=>if i=slot e then some e.weight else legsOf es i

def slotDistinct (es : List E) : Prop := es.Pairwise (fun e f=>slot e≠slot f)

theorem absent (es : List E) (i : Fin 3) (h : ∀ e∈es,slot e≠i) : legsOf es i=none := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    have he : i≠slot e := Ne.symm (h e (by simp))
    simp [legsOf,he,ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))]

theorem legs_some (es : List E) (i : Fin 3) (w : Int) (h : legsOf es i=some w) :
    ∃ e∈es,slot e=i ∧ e.weight=w := by
  induction es with
  | nil=>simp [legsOf] at h
  | cons e es ih=>
    by_cases he:i=slot e
    · have hw:e.weight=w := by simpa [legsOf,he] using h
      exact ⟨e,by simp,he.symm,hw⟩
    · obtain ⟨f,hf,hfi,hfw⟩:=ih (by simpa [legsOf,he] using h)
      exact ⟨f,List.mem_cons_of_mem _ hf,hfi,hfw⟩

theorem legs_mem (es : List E) (e : E) (h : e∈es) (hn : slotDistinct es) :
    legsOf es (slot e)=some e.weight := by
  induction es with
  | nil=>simp at h
  | cons f es ih=>
    have hpair:=List.pairwise_cons.mp hn
    rcases List.mem_cons.mp h with rfl|h
    · simp [legsOf]
    · have hne:slot e≠slot f := Ne.symm (hpair.1 e h)
      simp [legsOf,hne,ih h hpair.2]

theorem legs_positive (K : Int) (es : List E) (hK : ∀ e∈es,e.weight≤K) :
    ∀ i w,legsOf es i=some w→0<w∧w≤K := by
  intro i w h
  obtain ⟨e,he,_,rfl⟩:=legs_some es i w h
  exact ⟨e.positive,hK e he⟩

theorem distance_leg (d : Option (Fin 3)→Option (Fin 3)→Int) (hd : PMetric d) (e : E)
    (h : starEdge e) : d e.left e.right=legValues d (slot e) := by
  rcases star_slot e h with h|h
  · rw [h.1,h.2]
    rfl
  · rw [h.1,h.2,hd.symm]
    rfl

theorem mode_legs (io : Bool) (es : List E) (d : Option (Fin 3)→Option (Fin 3)→Int)
    (hd : PMetric d) (hs : ∀e∈es,starEdge e) (hn : slotDistinct es) :
    ModeOK io es d ↔ mode io (legsOf es) (legValues d) := by
  constructor
  · intro h hi i w hw
    obtain ⟨e,he,hslot,rfl⟩:=legs_some es i w hw
    rw [←hslot,←distance_leg d hd e (hs e he)]
    exact h hi e he
  · intro h hi e he
    rw [distance_leg d hd e (hs e he)]
    exact h hi (slot e) e.weight (legs_mem es e he hn)

theorem cost_legs (es : List E) (d : Option (Fin 3)→Option (Fin 3)→Int)
    (hd : PMetric d) (hs : ∀e∈es,starEdge e) (hn : slotDistinct es) :
    totalCost es d=actualCost (legsOf es) (legValues d) := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    have hpair:=List.pairwise_cons.mp hn
    have hnone:legsOf es (slot e)=none :=
      absent es (slot e) (fun f hf=>Ne.symm (hpair.1 f hf))
    have hev:=distance_leg d hd e (hs e (by simp))
    have htail:=ih (fun f hf=>hs f (List.mem_cons_of_mem _ hf)) hpair.2
    simp only [totalCost,List.map_cons,List.sum_cons] at *
    rw [htail]
    unfold changeCost
    rw [hev]
    rcases fin3_cases (slot e) with h|h|h
    all_goals
      rw [h] at hnone ⊢
      unfold actualCost
      simp [legsOf,h,legCost,hnone]
      omega

def distinctPair {U : Type} (e f : Edge U) : Prop :=
  ¬((e.left=f.left∧e.right=f.right)∨(e.left=f.right∧e.right=f.left))

theorem distinctPair_symm {U : Type} (e f : Edge U) : distinctPair e f→distinctPair f e := by
  unfold distinctPair
  intro h h'
  apply h
  rcases h' with h'|h'
  · exact Or.inl ⟨h'.1.symm,h'.2.symm⟩
  · exact Or.inr ⟨h'.2.symm,h'.1.symm⟩

theorem slots_distinct_of_simple (es : List E) (hs : ∀e∈es,starEdge e)
    (hn : es.Pairwise distinctPair) : slotDistinct es := by
  induction es with
  | nil=>exact .nil
  | cons e es ih=>
    have hh:=List.pairwise_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (fun f hf=>hs f (List.mem_cons_of_mem _ hf)) hh.2⟩
    intro f hf he
    have he' := star_slot e (hs e (by simp))
    have hf' := star_slot f (hs f (List.mem_cons_of_mem _ hf))
    apply hh.1 f hf
    rcases he' with h1|h1 <;> rcases hf' with h2|h2
    all_goals simp [h1.1,h1.2,h2.1,h2.2,he]

theorem reflect_distinct {U V : Type} (f : U→V) (a b : Edge U)
    (h : distinctPair (Edge.map f a) (Edge.map f b)) : distinctPair a b := by
  intro he
  apply h
  rcases he with h|h
  · exact Or.inl ⟨congrArg f h.1,congrArg f h.2⟩
  · exact Or.inr ⟨congrArg f h.1,congrArg f h.2⟩

theorem map_distinct {U V : Type} (f : U→V) (hf : ∀u v,f u=f v→u=v) (a b : Edge U)
    (h : distinctPair a b) : distinctPair (Edge.map f a) (Edge.map f b) := by
  intro he
  apply h
  rcases he with h|h
  · exact Or.inl ⟨hf _ _ h.1,hf _ _ h.2⟩
  · exact Or.inr ⟨hf _ _ h.1,hf _ _ h.2⟩

noncomputable def compiled {U : Type} : {A : Fin 3→U}→(p : NamedPlan U A)→StarGood p→List Stage
| _,.base _,_=>[]
| _,.step p _ es _,h=>⟨Classical.choose h.2.1,legsOf es⟩::compiled p h.1

theorem stage_list_valid {U : Type} {A : Fin 3→U} (K : Int) (p : NamedPlan U A) (h : StarGood p)
    (hw : ∀ e∈p.edges,e.weight≤K) : ∀ s∈compiled p h,s.valid K := by
  induction p with
  | base=>simp [compiled]
  | @step A p fresh es out ih =>
    have hprev : ∀ e∈p.edges,e.weight≤K := by
      intro e he
      apply hw
      simp [NamedPlan.edges,he]
    have hlocal : ∀ e∈es,e.weight≤K := by
      intro e he
      have hh : Edge.map (NamedLift A fresh) e∈(p.step fresh es out).edges := by
        simp only [NamedPlan.edges,List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩)
      exact hw _ hh
    intro s hs
    unfold compiled at hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact legs_positive K es hlocal
    · exact ih h.1 hprev s hs

theorem compiled_steps {U : Type} {A : Fin 3→U} (p : NamedPlan U A) (h : StarGood p) :
    (compiled p h).length+3=p.names.length := by
  induction p with
  | base=>simp [compiled,NamedPlan.names]
  | step p fresh es out ih =>
    simp only [compiled,List.length_cons,NamedPlan.names]
    have hh:=ih h.1
    omega

def triangleOf (d : Fin 3→Fin 3→Int) : Triangle := ⟨d 0 1,d 0 2,d 1 2⟩

theorem triDist_of_metric (d : Fin 3→Fin 3→Int) (hd : PMetric d) : triDist (triangleOf d)=d := by
  funext i j
  rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl
  all_goals simp [triDist,triangleOf,hd.refl]
  all_goals apply hd.symm

theorem old_triangle (d : Option (Fin 3)→Option (Fin 3)→Int) :
    triangleOf (fun i j=>d (some i) (some j))=oldT d := rfl

theorem stage_out_triangle (drop : Option (Fin 3)) (W : Legs)
    (d : Option (Fin 3)→Option (Fin 3)→Int) :
    triangleOf (fun i j=>d (outOf drop i) (outOf drop j))=(Stage.mk drop W).out d := by
  cases drop <;> rfl

theorem band_capped (K : Int) (io : Bool) (w : Option Int) (b : Bool) (x : Int)
    (hw : ∀ v,w=some v→v≤K) (h : (legBand K io w b).fit x) : x≤K := by
  cases w with
  | none=>exact h.2
  | some v=>
    have hv:=hw v rfl
    cases b <;> cases io <;> simp [legBand,Band.fit] at h <;> omega

theorem bands_cost (K : Int) (io : Bool) (es : List E) (b : Flags)
    (d : Option (Fin 3)→Option (Fin 3)→Int) (hd : PMetric d)
    (hs : ∀ e∈es,starEdge e) (hn : slotDistinct es) (hw : ∀e∈es,e.weight≤K)
    (hb : ∀ i,(legBand K io (legsOf es i) (b i)).fit (legValues d i)) :
    totalCost es d≤flagsCost (legsOf es) b ∧ ModeOK io es d := by
  have hChosen (i : Fin 3) : chosenLeg io (legsOf es i) (b i) (legValues d i) :=
    (band_exact K io (legsOf es i) (b i) _ (hd.nonneg _ _)
      (band_capped K io (legsOf es i) (b i) _ (fun v hv=>(legs_positive K es hw i v hv).2) (hb i))).mp (hb i)
  obtain ⟨hm,hc⟩:=(flags_budget_exact io (legsOf es) (legValues d) (flagsCost (legsOf es) b)).mpr
    ⟨b,Nat.le_refl _,hChosen⟩
  exact ⟨(cost_legs es d hd hs hn).symm ▸ hc,(mode_legs io es d hd hs hn).mpr hm⟩

theorem geom_to_reach {U : Type} {A : Fin 3→U} (K : Int) (io : Bool) (p : NamedPlan U A)
    (hstar : StarGood p) (hsimple : p.edges.Pairwise distinctPair) (hw : ∀e∈p.edges,e.weight≤K)
    (c : Nat) (t : Triangle) (h : GeomReach K io (compiled p hstar) c t) :
    ∃ c'≤c,Reach (p.schedule.toSchedule io) c' (triDist t) := by
  induction p generalizing c t with
  | base A =>
    have hh : c=0∧t.valid∧capTriangle K t:=h
    exact ⟨0,by omega,hh.1.symm.trans hh.1,tri_metric t hh.2.1⟩
  | @step A p fresh es out ih =>
    have hpair:=List.pairwise_append.mp hsimple
    have hlocal : es.Pairwise distinctPair :=
      (List.pairwise_map.mp hpair.2.1).imp (fun h=>reflect_distinct _ _ _ h)
    have hstarLocal : ∀ e∈es,starEdge e := hstar.2.2
    have hslots := slots_distinct_of_simple es hstarLocal hlocal
    have hwPrev : ∀ e∈p.edges,e.weight≤K := fun e he=>hw e (List.mem_append_left _ he)
    have hwLocal : ∀ e∈es,e.weight≤K := fun e he=>hw (Edge.map (NamedLift A fresh) e)
      (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))
    let drop:=Classical.choose hstar.2.1
    have hOut:out=outOf drop:=Classical.choose_spec hstar.2.1
    change GeomReach K io (Stage.mk drop (legsOf es)::compiled p hstar.1) c t at h
    obtain ⟨_,d,c0,b,hPrev,hd,hT,hb,hcost,hBands⟩:=h
    obtain ⟨c',hc',hr⟩:=ih hstar.1 hpair.1 hwPrev c0 (oldT d) hPrev
    obtain ⟨hcost',hm⟩:=bands_cost K io es b d hd hstarLocal hslots hwLocal hBands
    have hOld : ∀ i j,d (some i) (some j)=triDist (oldT d) i j := by
      intro i j
      have he:=triDist_of_metric (fun i j=>d (some i) (some j)) (pullback hd some)
      rw [old_triangle] at he
      exact (congrFun (congrFun he i) j).symm
    have hNew : ∀ i j,triDist t i j=d (out i) (out j) := by
      intro i j
      have he:=triDist_of_metric (fun i j=>d (out i) (out j)) (pullback hd out)
      rw [hOut,stage_out_triangle drop (legsOf es),hT] at he
      rw [hOut]
      exact congrFun (congrFun he i) j
    change c=c0+flagsCost (legsOf es) b at hcost
    refine ⟨c'+totalCost es d,by omega,?_⟩
    exact ⟨c',totalCost es d,triDist (oldT d),d,rfl,hr,hd,hOld,⟨rfl,hm⟩,hNew⟩

theorem satisfies_to_geom {U : Type} {A : Fin 3→U} (K : Int) (io : Bool) (p : NamedPlan U A)
    (hstar : StarGood p) (hsimple : p.edges.Pairwise distinctPair)
    (c : Nat) (d : p.vertices→p.vertices→Int) (hd : PMetric d)
    (hcap : ∀ u v,d u v≤K) (hS : Satisfies (p.schedule.toSchedule io) c d) :
    GeomReach K io (compiled p hstar) c (triangleOf (boundary d p.active)) := by
  induction p generalizing c with
  | base A =>
    have hc : c=0:=hS
    exact ⟨hc,tri_of_metric hd 0 1 2,hcap 0 1,hcap 0 2,hcap 1 2⟩
  | @step A p fresh es out ih =>
    have hpair:=List.pairwise_append.mp hsimple
    have hlocal : es.Pairwise distinctPair :=
      (List.pairwise_map.mp hpair.2.1).imp (fun h=>reflect_distinct _ _ _ h)
    have hstarLocal : ∀ e∈es,starEdge e := hstar.2.2
    have hslots := slots_distinct_of_simple es hstarLocal hlocal
    let drop:=Classical.choose hstar.2.1
    have hOut:out=outOf drop:=Classical.choose_spec hstar.2.1
    let d0 : p.vertices→p.vertices→Int := fun u v=>d (some u) (some v)
    let f := fourOf d p.active
    have hD0 : PMetric d0 := pullback hd some
    have hF : PMetric f := pullback hd (liftFour p.active)
    obtain ⟨c0,c1,hc,hPrev,hCond⟩:=hS
    change Satisfies (p.schedule.toSchedule io) c0 d0 at hPrev
    change c1=totalCost es f ∧ ModeOK io es f at hCond
    have hG := ih hstar.1 hpair.1 c0 d0 hD0 (fun u v=>hcap (some u) (some v)) hPrev
    change GeomReach K io (compiled p hstar.1) c0 (oldT f) at hG
    have hm := (mode_legs io es f hF hstarLocal hslots).mp hCond.2
    let b:=exactFlag (legsOf es) (legValues f)
    have hcost : flagsCost (legsOf es) b=c1 :=
      (exactFlag_cost (legsOf es) (legValues f)).trans ((cost_legs es f hF hstarLocal hslots).symm.trans hCond.1.symm)
    have hBands (i : Fin 3) : (legBand K io (legsOf es i) (b i)).fit (legValues f i) :=
      (band_exact K io (legsOf es i) (b i) _ (hF.nonneg _ _)
        (hcap (liftFour p.active none) (liftFour p.active (some i)))).mpr (exactFlag_ok io (legsOf es) (legValues f) hm i)
    let t := triangleOf (boundary d (p.step fresh es out).active)
    have ht:capTriangle K t := ⟨hcap _ _,hcap _ _,hcap _ _⟩
    have hNew:(Stage.mk drop (legsOf es)).out f=t := by
      rw [←stage_out_triangle,←hOut]
      rfl
    change GeomReach K io (Stage.mk drop (legsOf es)::compiled p hstar.1) c t
    exact ⟨ht,f,c0,b,hG,hF,hNew,flag_complete b,by change c=c0+flagsCost (legsOf es) b;omega,hBands⟩

theorem plan_program_equiv {U : Type} {A : Fin 3→U} (K : Int) (io : Bool) (p : NamedPlan U A)
    (hstar : StarGood p) (hsimple : p.edges.Pairwise distinctPair) (hK : 0≤K)
    (hw : ∀ e∈p.edges,e.weight≤K)
    (hW : ∀ s∈compiled p hstar,∀ b:Flags,∀ o∈(s.code K io b).map GilbertQ2TraceOpBridge.convert,0≤opWeight o∧opWeight o≤K)
    (budget : Nat) :
    (∃ c≤budget,∃ q,ProgramReach K io (compiled p hstar) c q) ↔
      ∃ c≤budget,∃ t,Reach (p.schedule.toSchedule io) c t := by
  have hs:=stage_list_valid K p hstar hw
  rw [stages_feasible K io (compiled p hstar) budget hK hs hW]
  constructor
  · rintro ⟨c,hc,t,ht⟩
    obtain ⟨c',hc',hr⟩:=geom_to_reach K io p hstar hsimple hw c t ht
    exact ⟨c',by omega,_,hr⟩
  · rintro ⟨c,hc,t,hr⟩
    obtain ⟨d,hd,hS,_⟩:=(reach_exact (p.schedule.toSchedule io) c t).mp hr
    let d' := capMetric K d
    have hd':PMetric d':=cap_metric_exact K hK hd
    have hSC: c=totalCost p.schedule.edges d ∧ ModeOK io p.schedule.edges d :=
      (satisfies_graph p.schedule io c d).mp hS
    have hw':∀ e∈p.schedule.edges,e.weight≤K := by
      intro e he
      have hm:Edge.map p.label e∈p.edges := by
        rw [←mapped_edges p]
        exact List.mem_map.mpr ⟨e,he,rfl⟩
      exact hw _ hm
    let c':=totalCost p.schedule.edges d'
    have hc':c'≤c:=hSC.1.symm ▸ cap_cost p.schedule.edges d K hw'
    have hS':Satisfies (p.schedule.toSchedule io) c' d' :=
      (satisfies_graph p.schedule io c' d').mpr ⟨rfl,cap_mode p.schedule.edges d K io hw' hSC.2⟩
    have hh:∀ u v,d' u v≤K := by intro u v; unfold d' capMetric; omega
    exact ⟨c',by omega,_,satisfies_to_geom K io p hstar hsimple c' d' hd' hh hS'⟩

#print axioms plan_program_equiv
#print axioms satisfies_to_geom
#print axioms triDist_of_metric
#print axioms bands_cost
#print axioms geom_to_reach
#print axioms stage_list_valid
#print axioms compiled_steps
#print axioms mode_legs
#print axioms cost_legs
#print axioms slots_distinct_of_simple
end Q2GraphLegs
