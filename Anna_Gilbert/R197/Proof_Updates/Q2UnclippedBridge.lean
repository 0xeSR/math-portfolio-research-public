import Q2SentinelLegal
namespace GilbertQ2UnclippedBridge
open GilbertQ2JointReplay GilbertQ2Sentinel
set_option autoImplicit false
set_option maxHeartbeats 4000000

def clip (K:Int) (p:P) : P := {p with da:=min K p.da,db:=min K p.db,dc:=min K p.dc}

def unclipStep (K:Int) (p:P) : Op→P
  | .keepA w => ⟨p.da,p.db+w,p.dc+w,p.ra,max 0 (max (p.rb-w) (w-p.db)),max 0 (max (p.rc-w) (w-p.dc))⟩
  | .keepB w => ⟨p.da+w,p.db,p.dc+w,max 0 (max (p.ra-w) (w-p.da)),p.rb,max 0 (max (p.rc-w) (w-p.dc))⟩
  | .keepC w => ⟨p.da+w,p.db+w,p.dc,max 0 (max (p.ra-w) (w-p.da)),max 0 (max (p.rb-w) (w-p.db)),p.rc⟩
  | o=>advance K p o

theorem clipped_step (K:Int) (p:P) (o:Op) (hNN:NN p) (hw:0≤amount o) (hK:amount o≤K) :
    clip K (unclipStep K p o)=advance K (clip K p) o := by
  cases o <;> simp [clip,unclipStep,advance,NN,amount] at * <;> congr 1 <;> omega

theorem unclip_step_nonneg (K:Int) (p:P) (o:Op) (h:NN p) : NN (unclipStep K p o) := by
  cases o <;> simp [unclipStep,advance,NN] at * <;> omega

def unclipRun (K:Int) (p:P) : List Op→P
  | []=>p
  | o::t=>unclipRun K (unclipStep K p o) t

def localOK (K:Int) : List Op→Prop
  | []=>True
  | o::ops=>0≤amount o∧amount o≤K∧ localOK K ops

theorem clipped_exact (K:Int) (p:P) (ops:List Op) (hNN:NN p) (hw:localOK K ops) :
    clip K (unclipRun K p ops)=run K (clip K p) ops := by
  induction ops generalizing p with
  | nil=>rfl
  | cons o t ih=>
    have hh:0≤amount o∧amount o≤K∧localOK K t:=hw
    simp only [unclipRun,run]
    rw [ih (unclipStep K p o) (unclip_step_nonneg K p o hNN) hh.2.2,clipped_step K p o hNN hh.1 hh.2.1]

theorem clipped_legal (K:Int) (p:P) (o:Op) (hw:amount o≤K) : legal (clip K p) o↔legal p o := by
  cases o <;> simp [legal,clip,amount] at * <;> omega

def legalUnclipRun (K:Int) (p:P) : List Op→Prop
  | []=>True
  | o::t=>legal p o∧legalUnclipRun K (unclipStep K p o) t

theorem clipped_legal_run (K:Int) (p:P) (ops:List Op) (hNN:NN p) (hw:localOK K ops) :
    legalRun K (clip K p) ops↔legalUnclipRun K p ops := by
  induction ops generalizing p with
  | nil=>rfl
  | cons o t ih=>
    have hh:0≤amount o∧amount o≤K∧localOK K t:=hw
    simp only [legalRun,legalUnclipRun]
    rw [←clipped_step K p o hNN hh.1 hh.2.1,clipped_legal K p o hh.2.1,ih _ (unclip_step_nonneg K p o hNN) hh.2.2]

#print axioms clipped_exact
#print axioms clipped_legal_run
end GilbertQ2UnclippedBridge
