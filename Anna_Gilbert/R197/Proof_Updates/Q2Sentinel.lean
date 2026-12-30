import Q2JointReplay
namespace GilbertQ2Sentinel
open GilbertQ2JointReplay
set_option autoImplicit false
set_option maxHeartbeats 10000000

/- Literal extended upper bounds: none means infinity. Demands are
   finite and a mark from infinity contributes nothing. -/
structure Ext where
  da : Option Int
  db : Option Int
  dc : Option Int
  ra : Int
  rb : Int
  rc : Int

def encodeD (K:Int) : Option Int→Int
  | none=>K
  | some d=>d

def encode (K:Int) (p:Ext) : P := ⟨encodeD K p.da,encodeD K p.db,encodeD K p.dc,p.ra,p.rb,p.rc⟩
def dmin : Option Int→Option Int→Option Int
  | none,b=>b
  | a,none=>a
  | some a,some b=>some (min a b)
def plusD (d:Option Int) (w:Int) : Option Int:=d.map (fun x=>x+w)
def lowerBy (w:Int) (d:Option Int) : Int := match d with
  | none=>0
  | some d=>max 0 (w-d)

def extStep (p:Ext) : Op→Ext
  | .capA w => ⟨dmin p.da (some w),dmin p.db (plusD p.dc w),dmin p.dc (plusD p.db w),p.ra,max p.rb (p.rc-w),max p.rc (p.rb-w)⟩
  | .capB w => ⟨dmin p.da (plusD p.dc w),dmin p.db (some w),dmin p.dc (plusD p.da w),max p.ra (p.rc-w),p.rb,max p.rc (p.ra-w)⟩
  | .capC w => ⟨dmin p.da (plusD p.db w),dmin p.db (plusD p.da w),dmin p.dc (some w),max p.ra (p.rb-w),max p.rb (p.ra-w),p.rc⟩
  | .lowA w => {p with ra:=max p.ra w,rb:=max p.rb (lowerBy w p.dc),rc:=max p.rc (lowerBy w p.db)}
  | .lowB w => {p with ra:=max p.ra (lowerBy w p.dc),rb:=max p.rb w,rc:=max p.rc (lowerBy w p.da)}
  | .lowC w => {p with ra:=max p.ra (lowerBy w p.db),rb:=max p.rb (lowerBy w p.da),rc:=max p.rc w}
  | .keepA w => ⟨p.da,plusD p.db w,plusD p.dc w,p.ra,max 0 (max (p.rb-w) (lowerBy w p.db)),max 0 (max (p.rc-w) (lowerBy w p.dc))⟩
  | .keepB w => ⟨plusD p.da w,p.db,plusD p.dc w,max 0 (max (p.ra-w) (lowerBy w p.da)),p.rb,max 0 (max (p.rc-w) (lowerBy w p.dc))⟩
  | .keepC w => ⟨plusD p.da w,plusD p.db w,p.dc,max 0 (max (p.ra-w) (lowerBy w p.da)),max 0 (max (p.rb-w) (lowerBy w p.db)),p.rc⟩
  | .dropA w => ⟨p.da,none,none,p.ra,lowerBy w p.db,lowerBy w p.dc⟩
  | .dropB w => ⟨none,p.db,none,lowerBy w p.da,p.rb,lowerBy w p.dc⟩
  | .dropC w => ⟨none,none,p.dc,lowerBy w p.da,lowerBy w p.db,p.rc⟩
  | .ident => p

def okD (B:Int) : Option Int→Prop
  | none=>True
  | some d=>0≤d∧d≤B

def bound (B:Int) (p:Ext) : Prop := okD B p.da ∧ okD B p.db ∧ okD B p.dc ∧
  0≤p.ra∧p.ra≤B∧0≤p.rb∧p.rb≤B∧0≤p.rc∧p.rc≤B

def amount : Op→Int
  | .capA w | .capB w | .capC w | .lowA w | .lowB w | .lowC w
  | .keepA w | .keepB w | .keepC w | .dropA w | .dropB w | .dropC w => w
  | .ident => 0

theorem step_exact (K B:Int) (p:Ext) (o:Op) (hB:0≤B) (hb:bound B p)
    (hw:0≤amount o) (hK:B+amount o<K) :
    encode K (extStep p o)=advance K (encode K p) o ∧ bound (B+amount o) (extStep p o) := by
  cases p with
  | mk da db dc ra rb rc =>
    cases da <;> cases db <;> cases dc <;> cases o <;>
      simp [extStep,advance,encode,encodeD,dmin,plusD,lowerBy,bound,okD,amount] at * <;> omega

def extRun (p:Ext) : List Op→Ext
  | []=>p
  | o::t=>extRun (extStep p o) t

def total : List Op→Int
  | []=>0
  | o::t=>amount o+total t

def valid : List Op→Prop
  | []=>True
  | o::t=>0≤amount o∧valid t

theorem total_nonneg (ops:List Op) (h:valid ops) : 0≤total ops := by
  induction ops with
  | nil=>exact Int.le_refl _
  | cons o t ih=>
    have hh:0≤amount o∧valid t:=h
    have ht:=ih hh.2
    simp only [total]; omega

theorem exact_sentinel_run (K B:Int) (p:Ext) (ops:List Op) (hB:0≤B) (hb:bound B p)
    (hw:valid ops) (hK:B+total ops<K) :
    encode K (extRun p ops)=run K (encode K p) ops ∧ bound (B+total ops) (extRun p ops) := by
  induction ops generalizing p B with
  | nil => simpa [extRun,run,total] using hb
  | cons o t ih =>
    have hh:0≤amount o∧valid t:=hw
    have ht:=total_nonneg t hh.2
    have hk:B+amount o<K:=by simp only [total] at hK;omega
    have h:=step_exact K B p o hB hb hh.1 hk
    have htail:=ih (B+amount o) (extStep p o) (by omega) h.2 hh.2 (by simp only [total] at hK;omega)
    simp only [extRun,run,total]
    rw [←h.1]
    rw [←Int.add_assoc]
    exact htail

#print axioms step_exact
#print axioms exact_sentinel_run
end GilbertQ2Sentinel
