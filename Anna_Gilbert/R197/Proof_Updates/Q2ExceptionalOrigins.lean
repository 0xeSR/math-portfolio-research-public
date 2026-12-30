import Q2JointReplay
namespace GilbertQ2ExceptionalOrigins
open GilbertQ2JointReplay
set_option autoImplicit false

/- Track every affine S-layer expansion term inherited from the
initial exceptional demand on C. No fresh term or D-to-S mark is
included, because it has another origin. We do not discard terms
merely because they fail to attain the numerical minimum. -/
structure Exc where
  a : List Int
  b : List Int
  c : List Int
def plus (w:Int) (xs:List Int) : List Int := xs.map (fun x=>x+w)

def inherit (e:Exc) : Op→Exc
  | .capA w => ⟨e.a,e.b++plus w e.c,e.c++plus w e.b⟩
  | .capB w => ⟨e.a++plus w e.c,e.b,e.c++plus w e.a⟩
  | .capC w => ⟨e.a++plus w e.b,e.b++plus w e.a,e.c⟩
  | .keepA w => ⟨e.a,plus w e.b,plus w e.c⟩
  | .keepB w => ⟨plus w e.a,e.b,plus w e.c⟩
  | .keepC w => ⟨plus w e.a,plus w e.b,e.c⟩
  | .dropA _ => ⟨e.a,[],[]⟩
  | .dropB _ => ⟨[],e.b,[]⟩
  | .dropC _ => ⟨[],[],e.c⟩
  | _ => e

def AllGE (xs:List Int) (bound:Int) : Prop := ∀ x,x∈xs→bound≤x

def ExSafe (e:Exc) (u:Int) : Prop :=
  AllGE e.a 0 ∧ AllGE e.b 0 ∧ AllGE e.c (-u)

theorem allGE_nil (b:Int) : AllGE [] b := by intro x h; simp at h

theorem allGE_weaken (xs:List Int) (a b:Int) (h:AllGE xs a) (hab:b≤a) : AllGE xs b := by
  intro x hx
  have hh:=h x hx
  omega

theorem allGE_append (xs ys:List Int) (b:Int) (hx:AllGE xs b) (hy:AllGE ys b) :
    AllGE (xs++ys) b := by
  intro z hz
  simp only [List.mem_append] at hz
  rcases hz with h|h
  · exact hx z h
  · exact hy z h

theorem allGE_plus (xs:List Int) (a w b:Int) (h:AllGE xs a) (hbound:b≤a+w) :
    AllGE (plus w xs) b := by
  intro y hy
  unfold plus at hy
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
  have hh:=h x hx
  omega

theorem exceptional_step (e:Exc) (u:Int) (o:Op)
    (hu:0≤u) (h:ExSafe e u) (hs:capSafe u o) (hw:weightOK o) :
    ExSafe (inherit e o) (nextAllowance u o) := by
  rcases h with ⟨ha,hb,hc⟩
  cases o with
  | capA w =>
    simp only [inherit,nextAllowance,ExSafe]
    have hsu:u≤w:=hs
    have hwu:0≤w:=hw
    exact ⟨ha,allGE_append _ _ 0 hb (allGE_plus _ (-u) w 0 hc (by omega)),
      allGE_append _ _ (-u) hc (allGE_plus _ 0 w (-u) hb (by omega))⟩
  | capB w =>
    simp only [inherit,nextAllowance,ExSafe]
    have hsu:u≤w:=hs
    have hwu:0≤w:=hw
    exact ⟨allGE_append _ _ 0 ha (allGE_plus _ (-u) w 0 hc (by omega)),hb,
      allGE_append _ _ (-u) hc (allGE_plus _ 0 w (-u) ha (by omega))⟩
  | capC w =>
    simp only [inherit,nextAllowance,ExSafe]
    have hwu:0≤w:=hw
    exact ⟨allGE_append _ _ 0 ha (allGE_plus _ 0 w 0 hb (by omega)),
      allGE_append _ _ 0 hb (allGE_plus _ 0 w 0 ha (by omega)),hc⟩
  | lowA w => exact ⟨ha,hb,hc⟩
  | lowB w => exact ⟨ha,hb,hc⟩
  | lowC w => exact ⟨ha,hb,hc⟩
  | keepA w =>
    simp only [inherit,nextAllowance,ExSafe]
    have hwu:0≤w:=hw
    exact ⟨ha,allGE_plus _ 0 w 0 hb (by omega),
      allGE_plus _ (-u) w (-(max 0 (u-w))) hc (by omega)⟩
  | keepB w =>
    simp only [inherit,nextAllowance,ExSafe]
    have hwu:0≤w:=hw
    exact ⟨allGE_plus _ 0 w 0 ha (by omega),hb,
      allGE_plus _ (-u) w (-(max 0 (u-w))) hc (by omega)⟩
  | keepC w =>
    simp only [inherit,nextAllowance,ExSafe]
    have hwu:0≤w:=hw
    exact ⟨allGE_plus _ 0 w 0 ha (by omega),allGE_plus _ 0 w 0 hb (by omega),hc⟩
  | dropA w => exact ⟨ha,allGE_nil _,allGE_nil _⟩
  | dropB w => exact ⟨allGE_nil _,hb,allGE_nil _⟩
  | dropC w => exact ⟨allGE_nil _,allGE_nil _,hc⟩
  | ident => exact ⟨ha,hb,hc⟩

def inheritRun (e:Exc) : List Op→Exc
  | [] => e
  | o::t => inheritRun (inherit e o) t

theorem exceptional_replay (e:Exc) (ops:List Op) (u:Int)
    (hu:0≤u) (h:ExSafe e u) (hs:safeRun u ops) :
    ExSafe (inheritRun e ops) (allowance u ops) := by
  induction ops generalizing e u with
  | nil => exact h
  | cons o t ih =>
    have hs':capSafe u o∧weightOK o∧safeRun (nextAllowance u o) t:=hs
    exact ih (inherit e o) (nextAllowance u o)
      (nextAllowance_NN u o hu) (exceptional_step e u o hu h hs'.1 hs'.2.1) hs'.2.2

theorem exceptional_initial (H u:Int) (h:H≤u) : ExSafe ⟨[],[],[-H]⟩ u := by
  refine ⟨allGE_nil _,allGE_nil _,?_⟩
  intro x hx
  simp at hx
  omega

theorem exceptional_nonnegative_after_expiry (H u:Int) (ops:List Op)
    (hu:0≤u) (hH:H≤u) (hs:safeRun u ops) (hexp:allowance u ops=0) :
    AllGE (inheritRun ⟨[],[],[-H]⟩ ops).a 0 ∧
    AllGE (inheritRun ⟨[],[],[-H]⟩ ops).b 0 ∧
    AllGE (inheritRun ⟨[],[],[-H]⟩ ops).c 0 := by
  have h:=exceptional_replay ⟨[],[],[-H]⟩ ops u hu (exceptional_initial H u hH) hs
  rw [hexp] at h
  simpa [ExSafe] using h

theorem exceptional_cannot_attain_negative (H u:Int) (ops:List Op) (m:Int)
    (hu:0≤u) (hH:H≤u) (hs:safeRun u ops) (hexp:allowance u ops=0) (hm:m<0) :
    ∀ x,x∈(inheritRun ⟨[],[],[-H]⟩ ops).a++
      (inheritRun ⟨[],[],[-H]⟩ ops).b++(inheritRun ⟨[],[],[-H]⟩ ops).c → m<x := by
  have h:=exceptional_nonnegative_after_expiry H u ops hu hH hs hexp
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (ha|hb)|hc
  · have hh:=h.1 x ha; omega
  · have hh:=h.2.1 x hb; omega
  · have hh:=h.2.2 x hc; omega

#print axioms exceptional_step
#print axioms exceptional_replay
#print axioms exceptional_nonnegative_after_expiry
#print axioms exceptional_cannot_attain_negative
end GilbertQ2ExceptionalOrigins
