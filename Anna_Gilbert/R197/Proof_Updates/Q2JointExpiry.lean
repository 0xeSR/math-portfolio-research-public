import Q2JointThreshold
namespace GilbertQ2JointExpiry
open GilbertQ2JointReplay GilbertQ2JointThreshold
set_option autoImplicit false

def moveA : Op→Int
  | .keepB w | .keepC w => w
  | _ => 0

def bOrdinaryAllowed : Op→Prop
  | .dropA _ | .dropC _ => False
  | _ => True

def bOrdinaryRun : List Op→Prop
  | [] => True
  | o::t => bOrdinaryAllowed o ∧ bOrdinaryRun t

def sumA : List Op→Int
  | [] => 0
  | o::t => moveA o+sumA t

def sumB : List Op→Int
  | [] => 0
  | o::t => moveB o+sumB t

theorem allowance_zero_run (ops:List Op) (hw:weightsOK ops) :
    allowance 0 ops=0 := by
  induction ops with
  | nil => rfl
  | cons o t ih =>
    have hh:weightOK o∧weightsOK t:=hw
    have hz:nextAllowance 0 o=0 := by
      cases o <;> simp [nextAllowance,weightOK] at * <;> omega
    simp only [allowance,hz]
    exact ih hh.2

theorem allowance_zero_of_drop (ops:List Op) (u:Int)
    (hw:weightsOK ops) (hd:¬noDropsC ops) :
    allowance u ops=0 := by
  induction ops generalizing u with
  | nil => exact False.elim (hd True.intro)
  | cons o t ih =>
    have hh:weightOK o∧weightsOK t:=hw
    by_cases h:dropCContinuation o=true
    · have hz:nextAllowance u o=0 := by
        cases o <;> simp [dropCContinuation,nextAllowance] at *
      simp only [allowance,hz]
      exact allowance_zero_run t hh.2
    · have hf:dropCContinuation o=false := by cases h':dropCContinuation o <;> simp_all
      have hnt:¬noDropsC t := fun g=>hd ⟨hf,g⟩
      exact ih (nextAllowance u o) hh.2 hnt

theorem allowance_motion_formula (ops:List Op) (h L:Int)
    (hw:weightsOK ops) (hd:noDropsC ops) :
    allowance (max 0 (h-L)) ops=max 0 (h-(L+motionSum ops)) := by
  induction ops generalizing L with
  | nil => simp [allowance,motionSum]
  | cons o t ih =>
    have hh:weightOK o∧weightsOK t:=hw
    have hdd:dropCContinuation o=false∧noDropsC t:=hd
    simp only [allowance,motionSum]
    rw [next_formula h L o hh.1 hdd.1,ih (L+moveC o) hh.2 hdd.2]
    omega

theorem sum_motion_bounds (ops:List Op) (hw:weightsOK ops) :
    0≤sumB ops ∧ 0≤motionSum ops ∧ sumA ops≤sumB ops+motionSum ops := by
  induction ops with
  | nil => simp [sumA,sumB,motionSum]
  | cons o t ih =>
    have hh:weightOK o∧weightsOK t:=hw
    have ht:=ih hh.2
    have hm:0≤moveB o∧0≤moveC o∧moveA o≤moveB o+moveC o := by
      cases o <;> simp [moveA,moveB,moveC,weightOK] at * <;> omega
    simp only [sumA,sumB,motionSum]
    omega

theorem da_growth_step (K:Int) (p:P) (o:Op)
    (hd:dropCContinuation o=false) (hb:bOrdinaryAllowed o) :
    (advance K p o).da≤p.da+moveA o := by
  cases o <;> simp [advance,moveA,dropCContinuation,bOrdinaryAllowed] at * <;> omega

theorem da_growth_run (K:Int) (p:P) (ops:List Op)
    (hd:noDropsC ops) (hb:bOrdinaryRun ops) :
    (run K p ops).da≤p.da+sumA ops := by
  induction ops generalizing p with
  | nil => simp [run,sumA]
  | cons o t ih =>
    have hh:dropCContinuation o=false∧noDropsC t:=hd
    have hb':bOrdinaryAllowed o∧bOrdinaryRun t:=hb
    have h1:=da_growth_step K p o hh.1 hb'.1
    have h2:=ih (advance K p o) hh.2 hb'.2
    simp only [run,sumA]
    omega

theorem dc_growth_run (K:Int) (p:P) (ops:List Op)
    (hd:noDropsC ops) :
    (run K p ops).dc≤p.dc+motionSum ops := by
  induction ops generalizing p with
  | nil => simp [run,motionSum]
  | cons o t ih =>
    have hh:dropCContinuation o=false∧noDropsC t:=hd
    have h1:=dc_growth K p o hh.1
    have h2:=ih (advance K p o) hh.2
    simp only [run,motionSum]
    omega

theorem db_exact_run (K:Int) (p:P) (ops:List Op)
    (hj:jointDistanceRun K p ops) :
    (run K p ops).db=p.db+sumB ops := by
  induction ops generalizing p with
  | nil => simp [run,sumB]
  | cons o t ih =>
    have hh:(advance K p o).db=p.db+moveB o∧
      (advance K p o).db≤(advance K p o).da+(advance K p o).dc∧
      jointDistanceRun K (advance K p o) t:=hj
    have h2:=ih (advance K p o) hh.2.2
    simp only [run,sumB]
    omega

/- Before the second joint switch, the old B-distance follows
ordinary stays. If the next cap makes a switch out of B attainable,
the exceptional C allowance must have expired already. -/
theorem second_switch_forces_expiry
    (K A B w h v:Int) (p:P) (ops:List Op)
    (hAB:B≤A) (hBw:w<B) (hw:0<w)
    (hh:0≤h) (hhw:h≤w) (hv:0<v)
    (hda:p.da=A) (hdb:p.db=A+w) (hdc:p.dc=w)
    (hweights:weightsOK ops) (hord:bOrdinaryRun ops)
    (hj:jointDistanceRun K p ops)
    (hswitch:(run K p ops).db+v≤(run K p ops).da ∨
      (run K p ops).db+v≤(run K p ops).dc) :
    allowance h ops=0 := by
  by_cases hd:noDropsC ops
  · have hm:=sum_motion_bounds ops hweights
    have ha:=da_growth_run K p ops hd hord
    have hc:=dc_growth_run K p ops hd
    have hb:=db_exact_run K p ops hj
    have hmotion:w≤motionSum ops := by
      by_cases hcase:w≤motionSum ops
      · exact hcase
      · have hsmall:motionSum ops<w := by omega
        have hstrict:=GilbertQ2Repair.joint_expiry A B w (sumA ops) (sumB ops)
          (motionSum ops) (run K p ops).da (run K p ops).db (run K p ops).dc
          hAB hBw hw hsmall hm.1 hm.2.2 (by omega) (by omega) (by omega)
        omega
    have hform:=allowance_motion_formula ops h 0 hweights hd
    have hstart:max 0 (h-0)=h := by omega
    rw [hstart] at hform
    omega
  · exact allowance_zero_of_drop ops h hweights hd

#print axioms second_switch_forces_expiry
#print axioms allowance_motion_formula
#print axioms db_exact_run
end GilbertQ2JointExpiry
