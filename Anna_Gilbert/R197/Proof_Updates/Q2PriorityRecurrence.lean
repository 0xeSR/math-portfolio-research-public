import Q2ExtremalReplay
namespace GilbertQ2PriorityRecurrence
open GilbertQ2JointReplay GilbertQ2ActualExpansion GilbertQ2PriorityOrigins
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure R where
  da : Ranked
  db : Ranked
  dc : Ranked
  ra : Ranked
  rb : Ranked
  rc : Ranked

def rankE (p:P) (e:E) : R := ⟨select p newD e.da,select p newD e.db,select p newD e.dc,
  select p newS e.ra,select p newS e.rb,select p newS e.rc⟩
def fresh (w:Int) : Ranked := ⟨w,true⟩
def marking (w:Int) (d:Ranked) : Ranked := fresh (w+d.v)

def rankStep (K:Int) (p:R) : Op→R
  | .capA w => ⟨prefer p.da (fresh w),prefer p.db (plusRank w p.dc),prefer p.dc (plusRank w p.db),p.ra,prefer p.rb (plusRank w p.rc),prefer p.rc (plusRank w p.rb)⟩
  | .capB w => ⟨prefer p.da (plusRank w p.dc),prefer p.db (fresh w),prefer p.dc (plusRank w p.da),prefer p.ra (plusRank w p.rc),p.rb,prefer p.rc (plusRank w p.ra)⟩
  | .capC w => ⟨prefer p.da (plusRank w p.db),prefer p.db (plusRank w p.da),prefer p.dc (fresh w),prefer p.ra (plusRank w p.rb),prefer p.rb (plusRank w p.ra),p.rc⟩
  | .lowA w => {p with ra:=prefer p.ra (fresh (-w)),rb:=prefer p.rb (marking (-w) p.dc),rc:=prefer p.rc (marking (-w) p.db)}
  | .lowB w => {p with ra:=prefer p.ra (marking (-w) p.dc),rb:=prefer p.rb (fresh (-w)),rc:=prefer p.rc (marking (-w) p.da)}
  | .lowC w => {p with ra:=prefer p.ra (marking (-w) p.db),rb:=prefer p.rb (marking (-w) p.da),rc:=prefer p.rc (fresh (-w))}
  | .keepA w => ⟨p.da,prefer (fresh K) (plusRank w p.db),prefer (fresh K) (plusRank w p.dc),p.ra,prefer (fresh 0) (prefer (plusRank w p.rb) (marking (-w) p.db)),prefer (fresh 0) (prefer (plusRank w p.rc) (marking (-w) p.dc))⟩
  | .keepB w => ⟨prefer (fresh K) (plusRank w p.da),p.db,prefer (fresh K) (plusRank w p.dc),prefer (fresh 0) (prefer (plusRank w p.ra) (marking (-w) p.da)),p.rb,prefer (fresh 0) (prefer (plusRank w p.rc) (marking (-w) p.dc))⟩
  | .keepC w => ⟨prefer (fresh K) (plusRank w p.da),prefer (fresh K) (plusRank w p.db),p.dc,prefer (fresh 0) (prefer (plusRank w p.ra) (marking (-w) p.da)),prefer (fresh 0) (prefer (plusRank w p.rb) (marking (-w) p.db)),p.rc⟩
  | .dropA w => ⟨p.da,fresh K,fresh K,p.ra,prefer (fresh 0) (marking (-w) p.db),prefer (fresh 0) (marking (-w) p.dc)⟩
  | .dropB w => ⟨fresh K,p.db,fresh K,prefer (fresh 0) (marking (-w) p.da),p.rb,prefer (fresh 0) (marking (-w) p.dc)⟩
  | .dropC w => ⟨fresh K,fresh K,p.dc,prefer (fresh 0) (marking (-w) p.da),prefer (fresh 0) (marking (-w) p.db),p.rc⟩
  | .ident => p

def PureD : Expr→Prop
  | .initial i => i=0∨i=1∨i=2
  | .const _ => True
  | .add _ e => PureD e
  | .both l r => PureD l ∧ PureD r

def pureE (e:E) : Prop := PureD e.da ∧ PureD e.db ∧ PureD e.dc

theorem pure_init : pureE initial := by simp [pureE,initial,PureD]

theorem pure_step (K:Int) (e:E) (o:Op) (h:pureE e) : pureE (expStep K e o) := by
  rcases h with ⟨ha,hb,hc⟩
  cases o <;> simp [pureE,expStep,PureD,ha,hb,hc]

theorem pure_selectS (p:P) (e:Expr) (h:PureD e) : (select p newS e).fresh=true := by
  induction e with
  | initial i =>
    rcases h with h|h|h <;> subst i <;> simp [select,newS,rank]
  | const w => simp [select,newS,rank]
  | add w e ih => exact ih h
  | both l r il ir =>
    have hl:=il h.1
    have hr:=ir h.2
    unfold select prefer
    split
    · exact hl
    · split
      · exact hr
      · simp [hl]

theorem marking_coherence (p:P) (e:Expr) (w:Int) (h:PureD e) :
    select p newS (.add w e)=marking w (select p newD e) := by
  have hu:=pure_selectS p e h
  have hx:=select_numeric p newS e
  have hy:=select_numeric p newD e
  simp only [select,plusRank,marking,fresh]
  congr 1
  · omega

theorem none04 : ((none : Option (Fin 6)) != some 0 && none != some 1) = true := by decide
theorem none345 : ((none : Option (Fin 6)) != some 3 && none != some 4 && none != some 5) = true := by decide

theorem rank_step (K:Int) (p:P) (e:E) (o:Op) (h:pureE e) : rankE p (expStep K e o)=rankStep K (rankE p e) o := by
  rcases h with ⟨ha,hb,hc⟩
  cases o <;> simp [rankE,expStep,rankStep,select,rank,leafVal,newD,newS,fresh,marking,plusRank,select_numeric,pure_selectS p e.da ha,pure_selectS p e.db hb,pure_selectS p e.dc hc] <;> first | rfl | exact ⟨rfl,rfl,rfl,rfl⟩ | exact ⟨rfl,rfl⟩ | exact ⟨rfl,rfl,rfl⟩

def rankRun (K:Int) (p:R) : List Op→R
  | [] => p
  | o::t => rankRun K (rankStep K p o) t

theorem actual_relative_priority (K:Int) (p:P) (e:E) (ops:List Op) (h:pureE e) :
    rankE p (expRun K e ops)=rankRun K (rankE p e) ops := by
  induction ops generalizing e with
  | nil => rfl
  | cons o t ih =>
    simp only [rankRun,expRun]
    rw [ih _ (pure_step K e o h),rank_step K p e o h]

theorem actual_relative_init (K:Int) (p:P) (ops:List Op) :
    rankE p (expRun K initial ops)=rankRun K (rankE p initial) ops := actual_relative_priority K p initial ops pure_init

#print axioms actual_relative_init
#print axioms rank_step
end GilbertQ2PriorityRecurrence
