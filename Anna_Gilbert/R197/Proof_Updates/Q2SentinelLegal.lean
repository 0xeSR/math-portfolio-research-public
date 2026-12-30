import Q2Sentinel
namespace GilbertQ2SentinelLegal
open GilbertQ2JointReplay GilbertQ2Sentinel
set_option autoImplicit false
set_option maxHeartbeats 3000000

def dGe (w:Int) : Option Int→Prop | none=>True | some d=>w≤d

def extLegal (p:Ext) : Op→Prop
  | .capA w=>p.ra≤w
  | .capB w=>p.rb≤w
  | .capC w=>p.rc≤w
  | .lowA w=>dGe w p.da
  | .lowB w=>dGe w p.db
  | .lowC w=>dGe w p.dc
  | _=>True

theorem legal_step_iff (K:Int) (p:Ext) (o:Op) (hw:amount o≤K) :
    extLegal p o↔legal (encode K p) o := by
  cases p with
  | mk da db dc ra rb rc =>
    cases o <;> simp [extLegal,legal,encode,amount] at *
    · cases da <;> simp [dGe,encodeD,hw]
    · cases db <;> simp [dGe,encodeD,hw]
    · cases dc <;> simp [dGe,encodeD,hw]

def legalExtRun (p:Ext) : List Op→Prop
  | []=>True
  | o::t=>extLegal p o∧legalExtRun (extStep p o) t

theorem legal_run_iff (K B:Int) (p:Ext) (ops:List Op) (hB:0≤B) (hb:bound B p)
    (hw:valid ops) (hK:B+total ops<K) :
    legalExtRun p ops↔legalRun K (encode K p) ops := by
  induction ops generalizing p B with
  | nil=>rfl
  | cons o t ih=>
    have hh:0≤amount o∧valid t:=hw
    have ht:=total_nonneg t hh.2
    have hk:B+amount o<K:=by simp only [total] at hK;omega
    have h:=step_exact K B p o hB hb hh.1 hk
    have htail:=ih (B+amount o) (extStep p o) (by omega) h.2 hh.2 (by simp only [total] at hK;omega)
    have hl:=legal_step_iff K p o (by omega)
    simp only [legalExtRun,legalRun]
    rw [←h.1,←htail,←hl]

def dLE : Option Int→Option Int→Prop
  | none,none=>True | none,some _=>False | some _,none=>True | some a,some b=>a≤b

theorem encode_order (K B:Int) (a b:Option Int) (hK:B<K) (ha:okD B a) (hb:okD B b) :
    dLE a b↔encodeD K a≤encodeD K b := by
  cases a <;> cases b <;> simp [dLE,encodeD,okD] at * <;> omega

def extDom (p q:Ext) : Prop := dLE p.da q.da ∧ dLE p.db q.db ∧ dLE p.dc q.dc ∧ q.ra≤p.ra∧q.rb≤p.rb∧q.rc≤p.rc

theorem dominance_iff (K B:Int) (p q:Ext) (hK:B<K) (hp:bound B p) (hq:bound B q) :
    extDom p q↔FullDom (encode K p) (encode K q) := by
  simp only [extDom,FullDom,encode]
  rw [←encode_order K B p.da q.da hK hp.1 hq.1,←encode_order K B p.db q.db hK hp.2.1 hq.2.1,
      ←encode_order K B p.dc q.dc hK hp.2.2.1 hq.2.2.1]

#print axioms legal_run_iff
#print axioms dominance_iff
end GilbertQ2SentinelLegal
