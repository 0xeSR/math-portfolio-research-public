import Q2Principal
namespace GilbertQ2JointReplay
set_option autoImplicit false
set_option maxHeartbeats 2000000

/- Full residual replay on the finite six-coordinate recurrence.
The exceptional slot is C; A and B are ordinary. K is the fixed
large sentinel for infinite upper bounds. -/
structure P where
  da : Int
  db : Int
  dc : Int
  ra : Int
  rb : Int
  rc : Int

def NN (p:P) : Prop := 0≤p.ra ∧ 0≤p.rb ∧ 0≤p.rc

def Compare (p q:P) (u:Int) : Prop :=
  p.da≤q.da ∧ p.db≤q.db ∧ p.dc≤q.dc ∧
  q.ra≤p.ra ∧ q.rb≤p.rb ∧ q.rc≤max p.rc u

def FullDom (p q:P) : Prop :=
  p.da≤q.da ∧ p.db≤q.db ∧ p.dc≤q.dc ∧
  q.ra≤p.ra ∧ q.rb≤p.rb ∧ q.rc≤p.rc

inductive Op where
  | capA (w:Int) | capB (w:Int) | capC (w:Int)
  | lowA (w:Int) | lowB (w:Int) | lowC (w:Int)
  | keepA (w:Int) | keepB (w:Int) | keepC (w:Int)
  | dropA (w:Int) | dropB (w:Int) | dropC (w:Int)
  | ident

/- On slides the suffix names the stationary slot. A drop is the
increase-only lower-bound-only operation; taking w=0 models an
unrestricted selected/absent edge for nonnegative distances. -/
def advance (K:Int) (p:P) : Op→P
  | .capA w => ⟨min p.da w,min p.db (p.dc+w),min p.dc (p.db+w),
                p.ra,max p.rb (p.rc-w),max p.rc (p.rb-w)⟩
  | .capB w => ⟨min p.da (p.dc+w),min p.db w,min p.dc (p.da+w),
                max p.ra (p.rc-w),p.rb,max p.rc (p.ra-w)⟩
  | .capC w => ⟨min p.da (p.db+w),min p.db (p.da+w),min p.dc w,
                max p.ra (p.rb-w),max p.rb (p.ra-w),p.rc⟩
  | .lowA w => {p with ra:=max p.ra w, rb:=max p.rb (w-p.dc), rc:=max p.rc (w-p.db)}
  | .lowB w => {p with ra:=max p.ra (w-p.dc), rb:=max p.rb w, rc:=max p.rc (w-p.da)}
  | .lowC w => {p with ra:=max p.ra (w-p.db), rb:=max p.rb (w-p.da), rc:=max p.rc w}
  | .keepA w => ⟨p.da,min K (p.db+w),min K (p.dc+w),
                  p.ra,max 0 (max (p.rb-w) (w-p.db)),max 0 (max (p.rc-w) (w-p.dc))⟩
  | .keepB w => ⟨min K (p.da+w),p.db,min K (p.dc+w),
                  max 0 (max (p.ra-w) (w-p.da)),p.rb,max 0 (max (p.rc-w) (w-p.dc))⟩
  | .keepC w => ⟨min K (p.da+w),min K (p.db+w),p.dc,
                  max 0 (max (p.ra-w) (w-p.da)),max 0 (max (p.rb-w) (w-p.db)),p.rc⟩
  | .dropA w => ⟨p.da,K,K,p.ra,max 0 (w-p.db),max 0 (w-p.dc)⟩
  | .dropB w => ⟨K,p.db,K,max 0 (w-p.da),p.rb,max 0 (w-p.dc)⟩
  | .dropC w => ⟨K,K,p.dc,max 0 (w-p.da),max 0 (w-p.db),p.rc⟩
  | .ident => p

def legal (p:P) : Op→Prop
  | .capA w => p.ra≤w
  | .capB w => p.rb≤w
  | .capC w => p.rc≤w
  | .lowA w => w≤p.da
  | .lowB w => w≤p.db
  | .lowC w => w≤p.dc
  | _ => True

def weightOK : Op→Prop
  | .capA w | .capB w | .capC w
  | .lowA w | .lowB w | .lowC w
  | .keepA w | .keepB w | .keepC w
  | .dropA w | .dropB w | .dropC w => 0≤w
  | .ident => True

def capSafe (u:Int) : Op→Prop
  | .capA w | .capB w | .capC w => u≤w
  | _ => True

def nextAllowance (u:Int) : Op→Int
  | .keepA w | .keepB w => max 0 (u-w)
  | .dropA _ | .dropB _ => 0
  | _ => u

theorem advance_NN (K:Int) (p:P) (o:Op) (h:NN p) :
    NN (advance K p o) := by
  cases o <;> simp only [advance,NN] at * <;> omega

theorem nextAllowance_NN (u:Int) (o:Op) (h:0≤u) :
    0≤nextAllowance u o := by
  cases o <;> simp only [nextAllowance] <;> omega

theorem compare_step (K:Int) (p q:P) (u:Int) (o:Op)
    (hNN:NN p) (_hu:0≤u) (hc:Compare p q u)
    (hlegal:legal p o) (hsafe:capSafe u o) (hw:weightOK o) :
    legal q o ∧ Compare (advance K p o) (advance K q o) (nextAllowance u o) := by
  cases o <;> simp [advance,NN,Compare,legal,capSafe,nextAllowance,weightOK] at * <;>
    omega

def run (K:Int) (p:P) : List Op→P
  | [] => p
  | o::t => run K (advance K p o) t

def allowance (u:Int) : List Op→Int
  | [] => u
  | o::t => allowance (nextAllowance u o) t

def legalRun (K:Int) (p:P) : List Op→Prop
  | [] => True
  | o::t => legal p o ∧ legalRun K (advance K p o) t

def safeRun (u:Int) : List Op→Prop
  | [] => True
  | o::t => capSafe u o ∧ weightOK o ∧ safeRun (nextAllowance u o) t

theorem replay (K:Int) (ops:List Op) (p q:P) (u:Int)
    (hNN:NN p) (hu:0≤u) (hc:Compare p q u)
    (hlegal:legalRun K p ops) (hsafe:safeRun u ops) :
    legalRun K q ops ∧ Compare (run K p ops) (run K q ops) (allowance u ops) := by
  induction ops generalizing p q u with
  | nil => exact ⟨True.intro,hc⟩
  | cons o t ih =>
    have hs : capSafe u o ∧ weightOK o ∧ safeRun (nextAllowance u o) t := hsafe
    have hl : legal p o ∧ legalRun K (advance K p o) t := hlegal
    have hstep:=compare_step K p q u o hNN hu hc hl.1 hs.1 hs.2.1
    have hNN' := advance_NN K p o hNN
    have hu' := nextAllowance_NN u o hu
    have htail:=ih (advance K p o) (advance K q o) (nextAllowance u o)
      hNN' hu' hstep.2 hl.2 hs.2.2
    exact ⟨⟨hstep.1,htail.1⟩,htail.2⟩

theorem run_NN (K:Int) (ops:List Op) (p:P) (h:NN p) : NN (run K p ops) := by
  induction ops generalizing p with
  | nil => exact h
  | cons o t ih => exact ih (advance K p o) (advance_NN K p o h)

theorem expiry_full_dom (K:Int) (ops:List Op) (p q:P) (u:Int)
    (hNN:NN p) (hu:0≤u) (hc:Compare p q u)
    (hlegal:legalRun K p ops) (hsafe:safeRun u ops)
    (hexp:allowance u ops=0) :
    legalRun K q ops ∧ FullDom (run K p ops) (run K q ops) := by
  have h:=replay K ops p q u hNN hu hc hlegal hsafe
  have hnonneg:=run_NN K ops p hNN
  rw [hexp] at h
  refine ⟨h.1,?_⟩
  have hh := h.2
  unfold FullDom Compare NN at *
  omega

/- Strictness of a finite Bellman expansion. Terms inherited from
the exceptional residual must end strictly above the old negative
minimum; all other terms are weakly improved, and every old
minimizing term is strictly improved by its earlier origin. -/
structure Term where
  old : Int
  new : Int
  exceptional : Bool

theorem strict_candidate (t:Term) (m:Int)
    (h_old:m≤t.old)
    (h_exceptional:t.exceptional=true→m<t.new)
    (h_weak:t.exceptional=false→t.old≤t.new)
    (h_tight:t.exceptional=false→t.old=m→t.old<t.new) :
    m<t.new := by
  by_cases he:t.exceptional=true
  · exact h_exceptional he
  · have hf:t.exceptional=false := by
      cases h:t.exceptional <;> simp_all
    have hw:=h_weak hf
    by_cases ht:t.old=m
    · have hstrict:=h_tight hf ht
      omega
    · omega

theorem all_candidates_strict (ts:List Term) (m:Int)
    (h_old:∀ t,t∈ts→m≤t.old)
    (h_exceptional:∀ t,t∈ts→t.exceptional=true→m<t.new)
    (h_weak:∀ t,t∈ts→t.exceptional=false→t.old≤t.new)
    (h_tight:∀ t,t∈ts→t.exceptional=false→t.old=m→t.old<t.new)
    (newMin:Int) (h_attained:∃ t,t∈ts∧t.new=newMin) :
    m<newMin := by
  obtain ⟨t,ht,rfl⟩:=h_attained
  exact strict_candidate t m (h_old t ht) (h_exceptional t ht)
    (h_weak t ht) (h_tight t ht)

#print axioms compare_step
#print axioms replay
#print axioms expiry_full_dom
#print axioms all_candidates_strict
end GilbertQ2JointReplay
