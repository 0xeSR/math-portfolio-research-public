import Q2RawProgram
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2GlobalProgram
open Q2Profiles Q2LocalChoices Q2StarProgram Q2LegChoices Q2RawProgram Q2GraphGlue Q2ReachTable GilbertQ2JointReplay GilbertQ2TraceOpBridge

structure Stage where
  drop : Option (Fin 3)
  legs : Legs

def Stage.code (K : Int) (io : Bool) (s : Stage) (b : Flags) : List Q2TraceBuild.Op :=
  match s.drop with
  | none=>rawStar K io s.legs b
  | some i=>rawSlide K i io s.legs b

def Stage.out (s : Stage) (d : Option (Fin 3)→Option (Fin 3)→Int) : Triangle :=
  match s.drop with
  | none=>oldT d
  | some i=>outT i d

def Stage.valid (K : Int) (s : Stage) : Prop := ∀ i w,s.legs i=some w→0<w∧w≤K

def good (K : Int) (p : P) : Prop := FullNorm (bounds p) ∧ capRow K p

def opWeight : Op→Int := GilbertQ2Sentinel.amount

theorem advance_good (K : Int) (p : P) (o : Op) (hp : good K p)
    (hw : 0≤opWeight o∧opWeight o≤K) (hl : legal p o) :
    good K (advance K p o) := by
  cases o <;>
    simp [good,FullNorm,bounds,Band.ok,capRow,advance,legal,opWeight,GilbertQ2Sentinel.amount] at * <;> omega

theorem init_good (K : Int) (hK : 0≤K) : good K (initP K) := by
  simp [good,FullNorm,bounds,Band.ok,capRow,initP]
  omega

theorem run_good (K : Int) (p : P) (ops : List Op) (hp : good K p)
    (hw : ∀ o∈ops,0≤opWeight o∧opWeight o≤K) (hl : legalRun K p ops) :
    good K (run K p ops) := by
  induction ops generalizing p with
  | nil=>exact hp
  | cons o ops ih=>
    exact ih (advance K p o) (advance_good K p o hp (hw o (by simp)) hl.1)
      (fun a ha=>hw a (List.mem_cons_of_mem _ ha)) hl.2

theorem fit_cap (K : Int) (p : P) (t : Triangle) (hp : good K p) (ht : fits p t) : capTriangle K t := by
  unfold good capRow at hp
  unfold fits bounds Bounds.fit Band.fit at ht
  unfold capTriangle
  dsimp at ht
  omega

theorem fit_exists (K : Int) (p : P) (hp : good K p) : ∃ t,fits p t :=
  ⟨_,fullNorm_feasible _ hp.1⟩

theorem stage_exact (K : Int) (io : Bool) (s : Stage) (b : Flags) (p : P) (t : Triangle)
    (hK : 0≤K) (hs : s.valid K) (hp : good K p) (ht : capTriangle K t) :
    (legalRun K p ((s.code K io b).map convert) ∧ fits (run K p ((s.code K io b).map convert)) t) ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ s.out d=t ∧ fits p (oldT d) ∧
        ∀ i,(legBand K io (s.legs i) (b i)).fit (legValues d i) := by
  cases hd:s.drop with
  | none=>simpa [Stage.code,Stage.out,hd] using star_raw_graph_exact K io s.legs b p t hK hs ht
  | some i=>simpa [Stage.code,Stage.out,hd] using slide_raw_graph_exact K i io s.legs b p t hp.1 hp.2 hK hs ht

def ProgramReach (K : Int) (io : Bool) : List Stage→Nat→P→Prop
| [],c,p=>c=0∧p=initP K
| s::ss,c,p=>
  ∃ q c0 b, ProgramReach K io ss c0 q ∧ b∈allFlags ∧ c=c0+flagsCost s.legs b ∧
    legalRun K q ((s.code K io b).map convert) ∧ p=run K q ((s.code K io b).map convert)

def GeomReach (K : Int) (io : Bool) : List Stage→Nat→Triangle→Prop
| [],c,t=>c=0∧t.valid∧capTriangle K t
| s::ss,c,t=>
  capTriangle K t ∧ ∃ d : Option (Fin 3)→Option (Fin 3)→Int,∃ c0 b,
    GeomReach K io ss c0 (oldT d) ∧ PMetric d ∧ s.out d=t ∧ b∈allFlags ∧
      c=c0+flagsCost s.legs b ∧ ∀ i,(legBand K io (s.legs i) (b i)).fit (legValues d i)

theorem program_good (K : Int) (io : Bool) (ss : List Stage) (c : Nat) (p : P)
    (hK : 0≤K) (hW : ∀ s∈ss,∀ b:Flags,∀ o∈(s.code K io b).map convert,0≤opWeight o∧opWeight o≤K)
    (h : ProgramReach K io ss c p) : good K p := by
  induction ss generalizing c p with
  | nil =>
    obtain ⟨_,rfl⟩:=h
    exact init_good K hK
  | cons s ss ih=>
    obtain ⟨q,c0,b,hprev,_,_,hl,rfl⟩:=h
    exact run_good K q _ (ih c0 q (fun x hx=>hW x (List.mem_cons_of_mem _ hx)) hprev)
      (hW s (by simp) b) hl

theorem global_exact (K : Int) (io : Bool) (ss : List Stage) (c : Nat) (t : Triangle)
    (hK : 0≤K) (hs : ∀ s∈ss,s.valid K)
    (hW : ∀ s∈ss,∀ b:Flags,∀ o∈(s.code K io b).map convert,0≤opWeight o∧opWeight o≤K) :
    (∃ p,ProgramReach K io ss c p ∧ fits p t) ↔ GeomReach K io ss c t := by
  induction ss generalizing c t with
  | nil =>
    simp only [ProgramReach,GeomReach]
    unfold fits bounds initP Bounds.fit Band.fit capTriangle
    constructor
    · rintro ⟨p,⟨hc,rfl⟩,hfit⟩
      exact ⟨hc,hfit.1,hfit.2.1.2,hfit.2.2.1.2,hfit.2.2.2.2⟩
    · rintro ⟨hc,ht,ha,hb,hc'⟩
      have hh:=ht
      unfold Triangle.valid GilbertQ2Repair.Tri at hh
      refine ⟨initP K,⟨hc,rfl⟩,?_⟩
      dsimp [initP]
      exact ⟨ht,⟨by omega,ha⟩,⟨by omega,hb⟩,by omega,hc'⟩
  | cons s ss ih =>
    have hs' : ∀ x∈ss,x.valid K:=fun x hx=>hs x (List.mem_cons_of_mem _ hx)
    have hW' : ∀ x∈ss,∀ b:Flags,∀ o∈(x.code K io b).map convert,0≤opWeight o∧opWeight o≤K :=
      fun x hx=>hW x (List.mem_cons_of_mem _ hx)
    constructor
    · rintro ⟨p,hp,hfit⟩
      have hgood:=program_good K io (s::ss) c p hK hW hp
      have hcap:=fit_cap K p t hgood hfit
      obtain ⟨q,c0,b,hprev,hb,hc,hl,rfl⟩:=hp
      have hqgood:=program_good K io ss c0 q hK hW' hprev
      obtain ⟨d,hd,he,hq,hbands⟩:=(stage_exact K io s b q t hK (hs s (by simp)) hqgood hcap).mp ⟨hl,hfit⟩
      have hg:GeomReach K io ss c0 (oldT d):=(ih c0 (oldT d) hs' hW').mp ⟨q,hprev,hq⟩
      exact ⟨hcap,d,c0,b,hg,hd,he,hb,hc,hbands⟩
    · rintro ⟨hcap,d,c0,b,hg,hd,he,hb,hc,hbands⟩
      obtain ⟨q,hprev,hqfit⟩:=(ih c0 (oldT d) hs' hW').mpr hg
      have hqgood:=program_good K io ss c0 q hK hW' hprev
      obtain ⟨hl,hf⟩:=(stage_exact K io s b q t hK (hs s (by simp)) hqgood hcap).mpr ⟨d,hd,he,hqfit,hbands⟩
      exact ⟨_,⟨q,c0,b,hprev,hb,hc,hl,rfl⟩,hf⟩

theorem stages_feasible (K : Int) (io : Bool) (ss : List Stage) (budget : Nat)
    (hK : 0≤K) (hs : ∀ s∈ss,s.valid K)
    (hW : ∀ s∈ss,∀ b:Flags,∀ o∈(s.code K io b).map convert,0≤opWeight o∧opWeight o≤K) :
    (∃ c≤budget,∃ p,ProgramReach K io ss c p) ↔
    ∃ c≤budget,∃ t,GeomReach K io ss c t := by
  constructor
  · rintro ⟨c,hc,p,hp⟩
    have hp':=program_good K io ss c p hK hW hp
    obtain ⟨t,ht⟩:=fit_exists K p hp'
    exact ⟨c,hc,t,(global_exact K io ss c t hK hs hW).mp ⟨p,hp,ht⟩⟩
  · rintro ⟨c,hc,t,ht⟩
    obtain ⟨p,hp,_⟩:=(global_exact K io ss c t hK hs hW).mpr ht
    exact ⟨c,hc,p,hp⟩

#print axioms advance_good
#print axioms stage_exact
#print axioms global_exact
#print axioms stages_feasible
end Q2GlobalProgram
