import Q2JointReplay
namespace GilbertQ2JointThreshold
open GilbertQ2JointReplay
set_option autoImplicit false

def moveC : Op→Int
  | .keepA w | .keepB w => w
  | _ => 0

def dropCContinuation : Op→Bool
  | .dropA _ | .dropB _ => true
  | _ => false

def capValue : Op→Option Int
  | .capA w | .capB w | .capC w => some w
  | _ => none

def weightsOK : List Op→Prop
  | [] => True
  | o::t => weightOK o ∧ weightsOK t

def criticalCaps (L:Int) : List Op→List Int
  | [] => []
  | o::t =>
    if dropCContinuation o then []
    else match capValue o with
    | some v => (v+L)::criticalCaps (L+moveC o) t
    | none => criticalCaps (L+moveC o) t

def threshold (w:Int) : List Int→Int
  | [] => w
  | a::t => min a (threshold w t)

theorem threshold_le_base (w:Int) (xs:List Int) : threshold w xs≤w := by
  induction xs with
  | nil => simp [threshold]
  | cons a t ih => simp only [threshold]; omega

theorem threshold_le_member (w:Int) (xs:List Int) (x:Int) (hx:x∈xs) :
    threshold w xs≤x := by
  induction xs with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with h|h
    · subst x; simp only [threshold]; omega
    · have hh:=ih h
      simp only [threshold]; omega

theorem threshold_attained (w:Int) (xs:List Int) :
    threshold w xs=w ∨ threshold w xs∈xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [threshold]
    by_cases h:a≤threshold w t
    · right
      have hh:min a (threshold w t)=a := by omega
      rw [hh]
      simp
    · have hh:min a (threshold w t)=threshold w t := by omega
      rw [hh]
      rcases ih with h|h
      · exact Or.inl h
      · exact Or.inr (by simp [h])

theorem threshold_lower (w H:Int) (xs:List Int) (hbase:H≤w)
    (hall:∀ x,x∈xs→H≤x) : H≤threshold w xs := by
  induction xs with
  | nil => exact hbase
  | cons a t ih =>
    have ha:=hall a (by simp)
    have ht:=ih (fun x hx=>hall x (by simp [hx]))
    simp only [threshold]
    omega

theorem safe_zero (ops:List Op) (hw:weightsOK ops) : safeRun 0 ops := by
  induction ops with
  | nil => trivial
  | cons o t ih =>
    have hh:weightOK o ∧ weightsOK t := hw
    have ht:=ih hh.2
    have hc:capSafe 0 o := by
      cases o <;> simp [capSafe,weightOK] at * <;> omega
    have hz:nextAllowance 0 o=0 := by
      cases o <;> simp [nextAllowance,weightOK] at * <;> omega
    exact ⟨hc,hh.1,by rwa [hz]⟩

theorem next_formula (h L:Int) (o:Op) (hw:weightOK o)
    (hd:dropCContinuation o=false) :
    nextAllowance (max 0 (h-L)) o=max 0 (h-(L+moveC o)) := by
  cases o <;> simp [nextAllowance,dropCContinuation,moveC,weightOK] at * <;> omega

theorem criticalCaps_safe (ops:List Op) (h L:Int) (hw:weightsOK ops)
    (hc:∀ x,x∈criticalCaps L ops→h≤x) :
    safeRun (max 0 (h-L)) ops := by
  induction ops generalizing h L with
  | nil => trivial
  | cons o t ih =>
    have hw' : weightOK o ∧ weightsOK t := hw
    by_cases hd:dropCContinuation o=true
    · have hc':capSafe (max 0 (h-L)) o := by
        cases o <;> simp [dropCContinuation,capSafe] at *
      have hz:nextAllowance (max 0 (h-L)) o=0 := by
        cases o <;> simp [dropCContinuation,nextAllowance] at *
      exact ⟨hc',hw'.1,by rw [hz]; exact safe_zero t hw'.2⟩
    · have hdf:dropCContinuation o=false := by cases h:dropCContinuation o <;> simp_all
      have htail:∀ x,x∈criticalCaps (L+moveC o) t→h≤x := by
        intro x hx
        apply hc x
        unfold criticalCaps
        simp only [hdf,Bool.false_eq_true,if_false]
        cases hh:capValue o with
        | none => exact hx
        | some v => exact List.mem_cons_of_mem _ hx
      have hs:capSafe (max 0 (h-L)) o := by
        cases o <;> simp [capSafe,capValue,criticalCaps,dropCContinuation,moveC,weightOK] at * <;> omega
      have ht:=ih h (L+moveC o) hw'.2 htail
      rw [←next_formula h L o hw'.1 hdf] at ht
      exact ⟨hs,hw'.1,ht⟩

theorem threshold_exists (ops:List Op) (w H:Int)
    (hH:0≤H) (hwH:H≤w) (hw:weightsOK ops)
    (hc:∀ x,x∈criticalCaps 0 ops→H≤x) :
    ∃ h, H≤h ∧ h≤w ∧ (h=w ∨ h∈criticalCaps 0 ops) ∧ safeRun h ops := by
  let h:=threshold w (criticalCaps 0 ops)
  have hlow:=threshold_lower w H (criticalCaps 0 ops) hwH hc
  have hbase:=threshold_le_base w (criticalCaps 0 ops)
  have hatt:=threshold_attained w (criticalCaps 0 ops)
  have hsafe:=criticalCaps_safe ops h 0 hw
    (fun x hx=>threshold_le_member w (criticalCaps 0 ops) x hx)
  have hnonneg:0≤h := by omega
  have heq:max 0 (h-0)=h := by omega
  rw [heq] at hsafe
  exact ⟨h,hlow,hbase,hatt,hsafe⟩

/- Original inherited H persists in C until its motion has paid it
or C is deleted; the local cap-on-C test therefore contributes a
valid threshold H≤cap+motion. -/
def motionSum : List Op→Int
  | [] => 0
  | o::t => moveC o+motionSum t

def noDropsC : List Op→Prop
  | [] => True
  | o::t => dropCContinuation o=false ∧ noDropsC t

theorem rc_step_lower (K:Int) (p:P) (o:Op) (hd:dropCContinuation o=false) :
    p.rc-moveC o≤(advance K p o).rc := by
  cases o <;> simp [advance,moveC,dropCContinuation] at * <;> omega

theorem inherited_rc_lower (K:Int) (p:P) (ops:List Op) (hd:noDropsC ops) :
    p.rc-motionSum ops≤(run K p ops).rc := by
  induction ops generalizing p with
  | nil => simp [motionSum,run]
  | cons o t ih =>
    have hh:dropCContinuation o=false ∧ noDropsC t := hd
    have hstep:=rc_step_lower K p o hh.1
    have hrest:=ih (advance K p o) hh.2
    simp only [motionSum,run]
    omega

theorem inherited_C_cap_threshold (K:Int) (p:P) (ops:List Op) (v:Int)
    (hd:noDropsC ops) (hc:legal (run K p ops) (.capC v)) :
    p.rc≤v+motionSum ops := by
  have h:=inherited_rc_lower K p ops hd
  unfold legal at hc
  omega

/- On a cap of either other slot, joint-distance bounds supply the
same conservative threshold even without knowing the old residual. -/
theorem other_threshold (A B w Lb Lc Da Db Dc v H : Int)
    (hAB:B≤A) (hBw:w<B) (hw:0<w) (hLb:0≤Lb) (hLc:0≤Lc)
    (hH:H≤w) (hDb:Db=A+w+Lb) (hDc:Dc≤w+Lc)
    (htri:Db≤Da+Dc) (hv:Da≤v ∨ Db≤v) :
    H≤v+Lc := by
  have hfloor:=GilbertQ2Repair.residual_no_propagation A B w Lb Lc Da Db Dc hAB hBw hw hLb hLc hDb hDc htri
  omega


/- Every threshold candidate has a single cap and an ordinary
scheduled-motion prefix as its description. -/
theorem criticalCaps_description (L:Int) (ops:List Op) (x:Int)
    (hx:x∈criticalCaps L ops) :
    ∃ pre post o v, ops=pre++o::post ∧ noDropsC pre ∧
      capValue o=some v ∧ x=v+L+motionSum pre := by
  induction ops generalizing L with
  | nil => simp [criticalCaps] at hx
  | cons o t ih =>
    by_cases hd:dropCContinuation o=true
    · simp [criticalCaps,hd] at hx
    · have hdf:dropCContinuation o=false := by cases h:dropCContinuation o <;> simp_all
      have hsplit: x∈criticalCaps (L+moveC o) t ∨
          ∃ v, capValue o=some v ∧ x=v+L := by
        simp only [criticalCaps,hdf,Bool.false_eq_true,if_false] at hx
        cases hh:capValue o with
        | none =>
          rw [hh] at hx
          exact Or.inl hx
        | some v =>
          rw [hh] at hx
          simp only [List.mem_cons] at hx
          rcases hx with h|h
          · exact Or.inr ⟨v,rfl,h⟩
          · exact Or.inl h
      rcases hsplit with h|h
      · obtain ⟨pre,post,o',v,he,hnd,hcap,heq⟩:=ih (L+moveC o) h
        refine ⟨o::pre,post,o',v,?_,⟨hdf,hnd⟩,hcap,?_⟩
        · simp only [List.cons_append,he]
        · simp only [motionSum]
          omega
      · obtain ⟨v,hcap,he⟩:=h
        exact ⟨[],t,o,v,by simp,True.intro,hcap,by simpa [motionSum] using he⟩

/- The other-slot caps have their floor w-L from the joint traces;
caps on C instead use the inherited original demand H. This is a
single recursive interface matching the arithmetic of Lemma 6. -/
def otherCapFloor (w L:Int) : List Op→Prop
  | [] => True
  | o::t =>
    if dropCContinuation o then True else
      (match o with
      | .capA v | .capB v => w≤v+L
      | _ => True) ∧ otherCapFloor w (L+moveC o) t

theorem criticalCaps_from_original (K:Int) (p:P) (H w L:Int) (ops:List Op)
    (hH:H≤w) (hinc:H≤p.rc+L)
    (hl:legalRun K p ops) (hf:otherCapFloor w L ops) :
    ∀ x,x∈criticalCaps L ops→H≤x := by
  induction ops generalizing p L with
  | nil => intro x hx; simp [criticalCaps] at hx
  | cons o t ih =>
    intro x hx
    by_cases hd:dropCContinuation o=true
    · simp [criticalCaps,hd] at hx
    · have hdf:dropCContinuation o=false := by cases h:dropCContinuation o <;> simp_all
      have hl' : legal p o ∧ legalRun K (advance K p o) t :=hl
      have htailFloor:otherCapFloor w (L+moveC o) t := by
        simp only [otherCapFloor,hdf,Bool.false_eq_true,if_false] at hf
        exact hf.2
      have hstep := rc_step_lower K p o hdf
      have hinc':H≤(advance K p o).rc+(L+moveC o) := by omega
      have htail:=ih (advance K p o) (L+moveC o) hinc' hl'.2 htailFloor
      -- A head threshold is valid by the cap-on-C feasibility test
      -- or the other-slot floor; all tail thresholds follow by IH.
      cases o <;> simp [criticalCaps,dropCContinuation,capValue,moveC,
        otherCapFloor,legal] at * <;> (try (rcases hx with hx|hx)) <;>
        (try (subst x; omega)) <;> (try exact htail x hx) <;> omega

theorem threshold_replay_from_original (K:Int) (p:P) (w:Int) (ops:List Op)
    (hH:0≤p.rc) (hbase:p.rc≤w) (hw:weightsOK ops)
    (hl:legalRun K p ops) (hf:otherCapFloor w 0 ops) :
    ∃ h, p.rc≤h ∧ h≤w ∧ (h=w ∨ h∈criticalCaps 0 ops) ∧ safeRun h ops := by
  have hc:=criticalCaps_from_original K p p.rc w 0 ops hbase (by omega) hl hf
  exact threshold_exists ops w p.rc hH hbase hw hc


/- The actual jointly-carried distance on B gives exact increments;
normalization supplies the upper triangle at every step.  The
other-slot cap floor now follows uniformly from those two facts,
rather than being a separate assumption per cap. -/
def moveB : Op→Int
  | .keepA w | .keepC w => w
  | _ => 0

def jointDistanceRun (K:Int) (p:P) : List Op→Prop
  | [] => True
  | o::t =>
    let q:=advance K p o
    q.db=p.db+moveB o ∧ q.db≤q.da+q.dc ∧ jointDistanceRun K q t

theorem move_nonnegative (o:Op) (hw:weightOK o) :
    0≤moveB o ∧ 0≤moveC o := by
  cases o <;> simp [moveB,moveC,weightOK] at * <;> omega

theorem dc_growth (K:Int) (p:P) (o:Op) (hd:dropCContinuation o=false) :
    (advance K p o).dc≤p.dc+moveC o := by
  cases o <;> simp [advance,moveC,dropCContinuation] at * <;> omega

theorem otherFloor_from_joint
    (K A B w Lb Lc:Int) (p:P) (ops:List Op)
    (hAB:B≤A) (hBw:w<B) (hw:0<w)
    (hLb:0≤Lb) (hLc:0≤Lc)
    (hDb:p.db=A+w+Lb) (hDc:p.dc≤w+Lc)
    (hweights:weightsOK ops) (hj:jointDistanceRun K p ops) :
    otherCapFloor w Lc ops := by
  induction ops generalizing p Lb Lc with
  | nil => trivial
  | cons o t ih =>
    by_cases hd:dropCContinuation o=true
    · simp [otherCapFloor,hd]
    · have hdf:dropCContinuation o=false := by cases h:dropCContinuation o <;> simp_all
      have hh:weightOK o ∧ weightsOK t := hweights
      have hj' : (advance K p o).db=p.db+moveB o ∧
          (advance K p o).db≤(advance K p o).da+(advance K p o).dc ∧
          jointDistanceRun K (advance K p o) t := hj
      have hm:=move_nonnegative o hh.1
      have hdc:=dc_growth K p o hdf
      have hLb':0≤Lb+moveB o := by omega
      have hLc':0≤Lc+moveC o := by omega
      have hDb':(advance K p o).db=A+w+(Lb+moveB o) := by omega
      have hDc':(advance K p o).dc≤w+(Lc+moveC o) := by omega
      have ht:=ih (Lb+moveB o) (Lc+moveC o) (advance K p o)
        hLb' hLc' hDb' hDc' hh.2 hj'.2.2
      have hfloor:=GilbertQ2Repair.residual_no_propagation A B w
        (Lb+moveB o) (Lc+moveC o) (advance K p o).da (advance K p o).db (advance K p o).dc
        hAB hBw hw hLb' hLc' hDb' hDc' hj'.2.1
      unfold otherCapFloor
      simp only [hdf,Bool.false_eq_true,if_false]
      refine ⟨?_,ht⟩
      cases o <;> simp [advance,moveC] at * <;> omega

theorem safe_threshold_from_joint
    (K A B w:Int) (p:P) (ops:List Op)
    (hAB:B≤A) (hBw:w<B) (hw:0<w)
    (hDb:p.db=A+w) (hDc:p.dc≤w)
    (hH:0≤p.rc) (hbase:p.rc≤w)
    (hweights:weightsOK ops) (hl:legalRun K p ops)
    (hj:jointDistanceRun K p ops) :
    ∃ h, p.rc≤h ∧ h≤w ∧ (h=w ∨ h∈criticalCaps 0 ops) ∧ safeRun h ops := by
  have hf:=otherFloor_from_joint K A B w 0 0 p ops hAB hBw hw
    (by omega) (by omega) (by omega) (by omega) hweights hj
  exact threshold_replay_from_original K p w ops hH hbase hweights hl hf

#print axioms safe_threshold_from_joint
#print axioms otherFloor_from_joint
#print axioms threshold_replay_from_original
#print axioms criticalCaps_description
#print axioms criticalCaps_safe
#print axioms threshold_exists
#print axioms inherited_C_cap_threshold
#print axioms other_threshold
end GilbertQ2JointThreshold
