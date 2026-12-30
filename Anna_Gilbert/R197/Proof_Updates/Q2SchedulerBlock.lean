import Q2FiniteScheduler
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2SchedulerBlock
open Q2FiniteScheduler Q2GlobalProgram Q2LegChoices Q2ReachTable Q2StarProgram Q2RetainedActual GilbertQ2JointReplay GilbertQ2TraceOpBridge GilbertQ2PermutationBridge

theorem branch_mem (budget : Nat) (s : Stage) (c f j : Nat)
    (hf:f<8) (hc:c+flagsCost s.legs (flagAt f)≤budget) :
    branchLabel s c f j∈List.range (9*(budget+1)) := by
  apply List.mem_range.mpr
  unfold branchLabel base pending
  split <;> try split
  all_goals omega

theorem pending_inj (s : Stage) (c f d g j : Nat)
    (hf:f<8) (hg:g<8) (hj:0<j) (hj':j<6)
    (h : branchLabel s c f j=branchLabel s d g j) : c=d ∧ f=g := by
  unfold branchLabel pending at h
  rw [if_neg (by omega : j≠0),if_neg (by omega : j≠6),if_neg (by omega : j≠0),if_neg (by omega : j≠6)] at h
  have hfg:f=g:=by omega
  subst g
  exact ⟨by omega,rfl⟩

def prefixCode (K : Int) (io : Bool) (s : Stage) (f j : Nat) : List GilbertQ2JointReplay.Op :=
  ((s.code K io (flagAt f)).take j).map convert

theorem prefix_succ (K : Int) (io : Bool) (s : Stage) (f j : Nat) (hj:j<6) :
    prefixCode K io s f (j+1)=prefixCode K io s f j++[convert (codeAt K io s f j)] := by
  unfold prefixCode codeAt
  have h:j<(s.code K io (flagAt f)).length := by rw [stage_len]; exact hj
  rw [List.take_add_one,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,List.map_append]
  rfl

theorem step_choice_spec (K : Int) (io : Bool) (ss : List Stage) (budget start j : Nat) (s : Stage)
    (hAt : stageAt ss (start+j)=some s) (hMod : (start+j)%6=j) (l m : Nat) (o : Q2TraceBuild.Op) :
    o∈(schedule K io ss budget).choices (start+j) l m ↔
      ∃ c f,c≤budget ∧ f<8 ∧ c+flagsCost s.legs (flagAt f)≤budget ∧ l=branchLabel s c f j ∧
        m=branchLabel s c f (j+1) ∧ o=codeAt K io s f j := by
  simp only [schedule,hAt,hMod]
  exact choices_spec K io s budget j l m o

theorem block_exact (K : Int) (io : Bool) (ss : List Stage) (budget start : Nat) (s : Stage)
    (hAt : ∀ j<6,stageAt ss (start+j)=some s ∧ (start+j)%6=j) :
    ∀ j,0<j→j≤6→∀ l q,
      q∈reachable K (schedule K io ss budget) idPerm (start+j) l ↔
      ∃ c f r, f<8 ∧ c+flagsCost s.legs (flagAt f)≤budget ∧
        l=branchLabel s c f j ∧ r∈reachable K (schedule K io ss budget) idPerm start (base c) ∧
        legalRun K r (prefixCode K io s f j) ∧ q=run K r (prefixCode K io s f j) := by
  intro j
  induction j with
  | zero=>intro h; omega
  | succ j ih=>
    intro _ hj l q
    have hj6:j<6:=by omega
    have hAt':=hAt j hj6
    constructor
    · intro h
      have h':q∈reachable K (schedule K io ss budget) idPerm (start+j+1) l := by simpa [Nat.add_assoc] using h
      obtain ⟨prev,hprev,o,ho,r,hr,hlegal,hEq⟩:=reach_prev K (schedule K io ss budget) idPerm (start+j) l q h'
      rw [permOp_id] at hlegal hEq
      obtain ⟨c,f,hc,hf,hcost,hp,hl,heo⟩:=(step_choice_spec K io ss budget start j s hAt'.1 hAt'.2 prev l o).mp ho
      subst o
      by_cases hzero:j=0
      · subst j
        have hp':prev=base c:=hp
        rw [hp',Nat.add_zero] at hr
        refine ⟨c,f,r,hf,hcost,hl,hr,?_,?_⟩
        · rw [prefix_succ K io s f 0 (by decide)]
          exact ⟨hlegal,True.intro⟩
        · rw [prefix_succ K io s f 0 (by decide)]
          exact hEq.symm
      · obtain ⟨d,g,r0,hg,hcost',hp',hr0,hlegal0,hEq0⟩:=(ih (by omega) (by omega) prev r).mp hr
        have he:=pending_inj s c f d g j hf hg (by omega) hj6 (hp.symm.trans hp')
        obtain ⟨rfl,rfl⟩:=he
        refine ⟨c,f,r0,hf,hcost,hl,hr0,?_,?_⟩
        · rw [prefix_succ K io s f j hj6,legal_append]
          exact ⟨hlegal0,by rw [←hEq0]; exact ⟨hlegal,True.intro⟩⟩
        · rw [prefix_succ K io s f j hj6,run_append,←hEq0]
          exact hEq.symm
    · rintro ⟨c,f,r,hf,hcost,rfl,hr,hlegal,rfl⟩
      let prev:=branchLabel s c f j
      have hc:c≤budget:=by omega
      have hPrev:prev∈(schedule K io ss budget).labels (start+j):=branch_mem budget s c f j hf hcost
      have hOp:codeAt K io s f j∈(schedule K io ss budget).choices (start+j) prev (branchLabel s c f (j+1)) :=
        (step_choice_spec K io ss budget start j s hAt'.1 hAt'.2 prev _ _).mpr ⟨c,f,hc,hf,hcost,rfl,rfl,rfl⟩
      rw [prefix_succ K io s f j hj6,legal_append] at hlegal
      have hReach : run K r (prefixCode K io s f j)∈reachable K (schedule K io ss budget) idPerm (start+j) prev := by
        by_cases hz:j=0
        · subst j; exact hr
        · exact (ih (by omega) (by omega) prev _).mpr ⟨c,f,r,hf,hcost,rfl,hr,hlegal.1,rfl⟩
      have hLegal : legal (run K r (prefixCode K io s f j)) (convert (permOp idPerm (codeAt K io s f j))) := by
        rw [permOp_id]; exact hlegal.2.1
      have hNext:=reach_next K (schedule K io ss budget) idPerm (start+j) prev (branchLabel s c f (j+1))
        (codeAt K io s f j) _ hPrev hOp hReach hLegal
      rw [permOp_id] at hNext
      rw [prefix_succ K io s f j hj6,run_append]
      exact hNext

theorem stageAt_stable (ss : List Stage) (s : Stage) (t : Nat) (ht:t<6*ss.length) :
    stageAt (s::ss) t=stageAt ss t := by
  unfold stageAt
  rw [List.reverse_cons,List.getElem?_append_left]
  rw [List.length_reverse]
  omega

theorem stageAt_final (ss : List Stage) (s : Stage) (j : Nat) (hj:j<6) :
    stageAt (s::ss) (6*ss.length+j)=some s ∧ (6*ss.length+j)%6=j := by
  constructor
  · unfold stageAt
    rw [List.reverse_cons,List.getElem?_append_right]
    · rw [List.length_reverse,show (6*ss.length+j)/6-ss.length=0 by omega]
      rfl
    · rw [List.length_reverse];omega
  · omega

theorem reach_stable (K : Int) (io : Bool) (ss : List Stage) (s : Stage) (budget t l : Nat) (q : P)
    (ht:t≤6*ss.length) :
    q∈reachable K (schedule K io (s::ss) budget) idPerm t l↔
    q∈reachable K (schedule K io ss budget) idPerm t l := by
  induction t generalizing l q with
  | zero=>rfl
  | succ t ih=>
    have he:∀ l m,(schedule K io (s::ss) budget).choices t l m=(schedule K io ss budget).choices t l m := by
      intro l m
      simp only [schedule,stageAt_stable ss s t (by omega)]
    constructor
    · intro h
      obtain ⟨l',hl,a,ha,r,hr,hlg,hEq⟩:=reach_prev K (schedule K io (s::ss) budget) idPerm t l q h
      rw [he] at ha
      have hr':r∈reachable K (schedule K io ss budget) idPerm t l' :=(ih l' r (by omega)).mp hr
      rw [←hEq]
      exact reach_next K (schedule K io ss budget) idPerm t l' l a r hl ha hr' hlg
    · intro h
      obtain ⟨l',hl,a,ha,r,hr,hlg,hEq⟩:=reach_prev K (schedule K io ss budget) idPerm t l q h
      rw [←he] at ha
      have hr':r∈reachable K (schedule K io (s::ss) budget) idPerm t l' :=(ih l' r (by omega)).mpr hr
      rw [←hEq]
      exact reach_next K (schedule K io (s::ss) budget) idPerm t l' l a r hl ha hr' hlg

theorem flagAt_mem (f : Nat) (hf:f<8) : flagAt f∈allFlags := by
  apply getD_mem_of_lt
  rw [flags_length];exact hf

theorem flagAt_surj (b : Flags) (hb:b∈allFlags) : ∃ f,f<8∧flagAt f=b := by
  obtain ⟨f,hf,he⟩:=List.mem_iff_getElem.mp hb
  have hf':f<8:=by rwa [flags_length] at hf
  refine ⟨f,hf',?_⟩
  unfold flagAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hf]
  exact he

theorem prefix_full (K : Int) (io : Bool) (s : Stage) (f : Nat) :
    prefixCode K io s f 6=(s.code K io (flagAt f)).map convert := by
  unfold prefixCode
  rw [List.take_of_length_le (by rw [stage_len]; exact Nat.le_refl _)]

theorem boundary_exact (K : Int) (io : Bool) (ss : List Stage) (budget c : Nat) (q : P) (hc:c≤budget) :
    q∈reachable K (schedule K io ss budget) idPerm (6*ss.length) (base c)↔ProgramReach K io ss c q := by
  induction ss generalizing c q with
  | nil=>
    change q∈reachable K (schedule K io [] budget) idPerm 0 (base c)↔c=0∧q=initP K
    by_cases h:c=0
    · subst c; simp [reachable,schedule,base]
    · have he:base c≠base 0:=by unfold base;omega
      simp [reachable,schedule,he,h]
  | cons s ss ih=>
    have ht:6*(s::ss).length=6*ss.length+6:=by simp;omega
    rw [ht,block_exact K io (s::ss) budget (6*ss.length) s (stageAt_final ss s) 6 (by decide) (by decide) (base c) q]
    constructor
    · rintro ⟨d,f,r,hf,hcost,he,hr,hl,hq⟩
      change base c=base (d+flagsCost s.legs (flagAt f)) at he
      unfold base at he
      have hc':c=d+flagsCost s.legs (flagAt f):=by omega
      have hr':r∈reachable K (schedule K io ss budget) idPerm (6*ss.length) (base d) :=
        (reach_stable K io ss s budget (6*ss.length) (base d) r (Nat.le_refl _)).mp hr
      rw [prefix_full] at hl hq
      exact ⟨r,d,flagAt f,(ih d r (by omega)).mp hr',flagAt_mem f hf,hc',hl,hq⟩
    · rintro ⟨r,d,b,hprev,hb,hcost,hl,hq⟩
      obtain ⟨f,hf,hfb⟩:=flagAt_surj b hb
      have hr':r∈reachable K (schedule K io ss budget) idPerm (6*ss.length) (base d):=(ih d r (by omega)).mpr hprev
      have hr: r∈reachable K (schedule K io (s::ss) budget) idPerm (6*ss.length) (base d) :=
        (reach_stable K io ss s budget (6*ss.length) (base d) r (Nat.le_refl _)).mpr hr'
      refine ⟨d,f,r,hf,by rw [hfb];omega,?_,hr,?_,?_⟩
      · change base c=base (d+flagsCost s.legs (flagAt f))
        rw [hfb,hcost]
      · rw [prefix_full,hfb]; exact hl
      · rw [prefix_full,hfb]; exact hq

theorem graph_scheduler_final {U : Type} [DecidableEq U] (D : Q2RawDecomp.Raw U)
    (hSimple : D.edges.Pairwise Q2GraphLegs.distinctPair) (B K : Int)
    (hB : 0≤B) (hBK : 2*B<K) (hW : ∀ e∈D.edges,e.weight≤B)
    (hTotal : GilbertQ2GeneratedTableCount.boundSum (fun _=>2*B) (6*D.vertices.length)<K) :
    ∃ ss : List Stage,ss.length=D.vertices.length ∧
      (∀ io:Bool,∀ budget:Nat,
        (∃ c≤budget,∃ q,q∈reachable K (schedule K io ss budget) idPerm (6*ss.length) (base c)) ↔
        ∃ w,Q2GraphWalk.WeightRepair io D.edges budget w) ∧
      (∀ io:Bool,∀ budget T l:Nat,∀ qs:List P,T≤6*ss.length→l∈(schedule K io ss budget).labels T→
        qs.Nodup→(∀ q∈qs,maximal (reachable K (schedule K io ss budget) idPerm T l) q)→
        qs.length≤Q2UniformCount.countBound (2*(7+T*(8*24)+(T+1)*((T+1)*3))) (T*((9*(budget+1))*(6*8)))) := by
  obtain ⟨ss,hLen,hLocal,hExact⟩:=Q2ProgramWeights.raw_graph_program D hSimple B K hB hBK hW
  refine ⟨ss,hLen,?_,?_⟩
  · intro io budget
    rw [←hExact io budget]
    constructor
    · rintro ⟨c,hc,q,hq⟩
      exact ⟨c,hc,q,(boundary_exact K io ss budget c q hc).mp hq⟩
    · rintro ⟨c,hc,q,hq⟩
      exact ⟨c,hc,q,(boundary_exact K io ss budget c q hc).mpr hq⟩
  · intro io budget T l qs hT hl hND hMax
    have hTotal' : GilbertQ2GeneratedTableCount.boundSum (fun _=>2*B) T<K := by
      have hm:=GilbertQ2GeneratedTableCount.bound_sum_mono (fun _=>2*B) (6*ss.length) (fun _ _=>by omega) T hT
      rw [hLen] at hm
      omega
    exact concrete_table_count K B io ss budget T l qs (by omega) hB hTotal'
      (fun s hs b=>hLocal s hs b io) hl hND hMax

#print axioms graph_scheduler_final
#print axioms boundary_exact
#print axioms block_exact
end Q2SchedulerBlock
