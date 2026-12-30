import Q2GraphLegs
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2ProgramWeights
open Q2GraphLegs Q2GlobalProgram Q2RawProgram Q2LegChoices Q2Profiles Q2StarProgram Q2StarPlan Q2GraphGlue Q2GraphNames Q2PlanConstruct Q2GraphWalk Q2RawDecomp Q2IntervalPlan
open Q2UnboundedNorm GilbertQ2TraceOpBridge GilbertQ2LocalConditions GilbertQ2JointReplay

def goodRaw (K B : Int) (o : Q2TraceBuild.Op) : Prop :=
  0≤localAmount o ∧ localAmount o≤2*B ∧ rightK K o ∧
    (∀ c w,o=.upper c w→0<w) ∧ (∀ c w,o=.keep c w→0≤w)

def smallBand (K B : Int) (p : Band) : Prop :=
  0≤p.lo ∧ p.lo≤B ∧ 0<p.hi ∧ (p.hi≤B ∨ p.hi=K)

theorem leg_small (K B : Int) (io : Bool) (w : Option Int) (b : Bool)
    (hK : 0<K) (hB : 0≤B) (hw : ∀ v,w=some v→0<v∧v≤B) : smallBand K B (legBand K io w b) := by
  cases w with
  | none=>
    change 0≤(0:Int) ∧ 0≤B ∧ 0<K ∧ (K≤B∨K=K)
    exact ⟨Int.le_refl _,hB,hK,Or.inr rfl⟩
  | some v=>
    have h:=hw v rfl
    cases b <;> cases io <;> simp [smallBand,legBand] <;> omega

theorem rawPair_good (K B : Int) (i : Fin 3) (b : Band)
    (hB : 0≤B) (hlo : b.lo≤2*B) (hhi : 0<b.hi) (hbound : b.hi<K→b.hi≤2*B) :
    ∀ o∈rawPair K i b,goodRaw K B o := by
  intro o ho
  unfold rawPair at ho
  split at ho <;> split at ho <;> simp at ho
  all_goals
    rcases ho with rfl|rfl
    all_goals simp [goodRaw,localAmount,rightK] <;> omega

theorem small_rawPair (K B : Int) (i : Fin 3) (p : Band) (hB : 0≤B) (hp : smallBand K B p) :
    ∀ o∈rawPair K i p,goodRaw K B o := by
  apply rawPair_good K B i p hB
  · have h:=hp.2.1;omega
  · exact hp.2.2.1
  · intro h
    rcases hp.2.2.2 with hh|hh <;> omega

theorem pairBand_good (K B : Int) (i : Fin 3) (p q : Band) (hB : 0≤B)
    (hp : smallBand K B p) (hq : smallBand K B q) :
    ∀ o∈rawPair K i (pairBand p q),goodRaw K B o := by
  apply rawPair_good K B i (pairBand p q) hB
  · unfold pairBand; dsimp
    unfold smallBand at *; omega
  · unfold pairBand;dsimp
    unfold smallBand at *;omega
  · intro h
    unfold pairBand at *; dsimp at *
    unfold smallBand at *
    omega

theorem rawMiddle_good (K B : Int) (c : Fin 3) (io : Bool) (w : Option Int) (b : Bool)
    (hB : 0≤B) (hw : ∀ v,w=some v→0<v∧v≤B) : goodRaw K B (rawMiddle K c io w b) := by
  cases w with
  | none=>simp [goodRaw,rawMiddle,localAmount,rightK];omega
  | some v=>
    have h:=hw v rfl
    cases b <;> simp [goodRaw,rawMiddle,localAmount,rightK] <;> omega

theorem stage_raw_good (K B : Int) (io : Bool) (s : Stage) (b : Flags)
    (hK : 0<K) (hB : 0≤B) (hW : ∀ i w,s.legs i=some w→0<w∧w≤B) :
    ∀ o∈s.code K io b,goodRaw K B o := by
  intro o ho
  cases hd:s.drop with
  | none=>
    simp only [Stage.code,hd,rawStar,List.mem_append] at ho
    rcases ho with (ho|ho)|ho
    · exact pairBand_good K B _ _ _ hB (leg_small K B io _ _ hK hB (hW 0)) (leg_small K B io _ _ hK hB (hW 1)) o ho
    · exact pairBand_good K B _ _ _ hB (leg_small K B io _ _ hK hB (hW 0)) (leg_small K B io _ _ hK hB (hW 2)) o ho
    · exact pairBand_good K B _ _ _ hB (leg_small K B io _ _ hK hB (hW 1)) (leg_small K B io _ _ hK hB (hW 2)) o ho
  | some d=>
    simp only [Stage.code,hd,rawSlide,List.mem_append,List.mem_singleton] at ho
    rcases ho with ((ho|ho)|ho)|ho
    · subst o
      exact rawMiddle_good K B _ io _ _ hB (hW (dropVertex d 0))
    · exact small_rawPair K B _ _ hB (leg_small K B io _ _ hK hB (hW (dropVertex d 1))) o ho
    · exact small_rawPair K B _ _ hB (leg_small K B io _ _ hK hB (hW (dropVertex d 2))) o ho
    · subst o; simp [goodRaw,localAmount,rightK];omega

theorem convert_weight (K B : Int) (o : Q2TraceBuild.Op) (hK : 0<K) (hBK : 2*B<K)
    (h : goodRaw K B o) : 0≤opWeight (convert o)∧opWeight (convert o)≤K := by
  have hh:=amount_converted K Q2RetainedActual.idPerm o hK ⟨h.1,by have he:=h.2.1;omega⟩
  rw [Q2RetainedActual.permOp_id] at hh
  exact ⟨hh.1,Int.le_of_lt hh.2⟩

theorem stage_converted_good (K B : Int) (io : Bool) (s : Stage) (b : Flags)
    (hK : 0<K) (hBK : 2*B<K) (hB : 0≤B) (hW : ∀ i w,s.legs i=some w→0<w∧w≤B) :
    ∀ o∈(s.code K io b).map convert,0≤opWeight o∧opWeight o≤K := by
  intro o ho
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ho
  exact convert_weight K B r hK hBK (stage_raw_good K B io s b hK hB hW r hr)

theorem raw_graph_program {U : Type} [DecidableEq U] (D : Raw U)
    (hSimple : D.edges.Pairwise distinctPair) (B K : Int) (hB : 0≤B) (hBK : 2*B<K)
    (hW : ∀ e∈D.edges,e.weight≤B) :
    ∃ ss : List Stage,ss.length=D.vertices.length ∧
      (∀ s∈ss,∀ b:Flags,∀ io:Bool,∀ o∈s.code K io b,goodRaw K B o) ∧
      ∀ io:Bool,∀ budget:Nat,
      (∃ c≤budget,∃ q,ProgramReach K io ss c q) ↔ ∃ w,WeightRepair io D.edges budget w := by
  have hK : 0<K := by omega
  obtain ⟨A,p,hg,hstar,hE,hlen⟩:=construct_star_plan D.toDecomp
  let ss:=compiled p hstar
  have hpl : ∀ e∈p.edges,e.weight≤B := by
    intro e he
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp (hE.mem_iff.mp he)
    exact hW f hf
  have hs:=stage_list_valid B p hstar hpl
  have hpSimple : p.edges.Pairwise distinctPair := by
    have hmap : (D.edges.map (Edge.map (Sum.inl : U→Sum U (Fin 3)))).Pairwise distinctPair :=
      List.pairwise_map.mpr (hSimple.imp (fun h=>map_distinct _ (fun _ _ h=>Sum.inl.inj h) _ _ h))
    exact hE.symm.pairwise hmap (fun h=>distinctPair_symm _ _ h)
  have hpNoLoop : ∀ e∈p.edges,e.left≠e.right := by
    intro e he hh
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp (hE.mem_iff.mp he)
    exact D.no_loops f hf (Sum.inl.inj hh)
  have hL:=compiled_steps p hstar
  refine ⟨ss,by change (compiled p hstar).length=D.vertices.length;change p.names.length=3+D.vertices.length at hlen;omega,?_,?_⟩
  · intro s hs' b io o ho
    exact stage_raw_good K B io s b hK hB (hs s hs') o ho
  · intro io budget
    have hW' : ∀ s∈ss,∀ b:Flags,∀ o∈(s.code K io b).map convert,0≤opWeight o∧opWeight o≤K :=
      fun s hs' b=>stage_converted_good K B io s b hK hBK hB (hs s hs')
    have hP:=plan_program_equiv K io p hstar hpSimple (by omega) (fun e he=>by have hh:=hpl e he;omega) hW' budget
    letI:=namedDecEq p
    have h1 := named_plan_graph_repair p hg io budget hpNoLoop
    have h2 : (∃ w,WeightRepair io p.edges budget w) ↔
        ∃ w,WeightRepair io (D.edges.map (Edge.map (Sum.inl : U→Sum U (Fin 3)))) budget w :=
      ⟨fun ⟨w,h⟩ => ⟨w,repair_perm hE io budget w h⟩,
        fun ⟨w,h⟩ => ⟨w,repair_perm hE.symm io budget w h⟩⟩
    have h3 := repair_map_equiv (Sum.inl : U→Sum U (Fin 3)) (fun a b h => Sum.inl.inj h) D.edges io budget
    have hEquiv : (∃ c≤budget,∃ t,Reach (p.schedule.toSchedule io) c t) ↔
        (∃ c t,c≤budget ∧ Reach (p.schedule.toSchedule io) c t) := by
      constructor
      · rintro ⟨c,hc,t,ht⟩; exact ⟨c,t,hc,ht⟩
      · rintro ⟨c,t,hc,ht⟩; exact ⟨c,hc,t,ht⟩
    exact hP.trans (hEquiv.trans (h1.trans (h2.trans h3.symm)))

#print axioms stage_raw_good
#print axioms stage_converted_good
#print axioms raw_graph_program
end Q2ProgramWeights
