import Q2MarkedPhases
namespace GilbertQ2ActualMarkSplit
open GilbertQ2PhaseSegmentation
set_option autoImplicit false
set_option maxHeartbeats 2000000

def MarkFree (mark:Nat→Bool) (lo hi:Nat) : Prop := ∀ t,lo≤t→t<hi→mark t=false

/- A finite schedule with at most two marking steps can be split at
   the actual marked indices. The marked steps themselves count zero
   ordinary switches; each may otherwise change the active layer. -/
theorem marked_time_split (s:Nat→Bool) (lo a b hi:Nat)
    (h0:lo≤a) (h1:a+1≤b) (h2:b+1≤hi)
    (sa:s a=false) (sb:s b=false) :
    countFrom s lo (hi-lo)=countFrom s lo (a-lo)+
      countFrom s (a+1) (b-(a+1))+countFrom s (b+1) (hi-(b+1)) := by
  have hsplit:=GilbertQ2MarkedPhases.split_count s lo a b hi h0 (by omega) (by omega)
  have ha:b-a=(b-(a+1))+1:=by omega
  have hb:hi-b=(hi-(b+1))+1:=by omega
  rw [ha,hb] at hsplit
  simp only [countFrom,sa,sb,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at hsplit
  exact hsplit

theorem actual_mark_positions (x y:Nat→Slot) (lo a b hi:Nat)
    (v0:GilbertQ2MarkedPhases.Valid x y lo a)
    (v1:GilbertQ2MarkedPhases.Valid x y (a+1) b)
    (v2:GilbertQ2MarkedPhases.Valid x y (b+1) hi)
    (xa:switches x a=false) (xb:switches x b=false)
    (ya:switches y a=false) (yb:switches y b=false)
    (long:15<countFrom (switches x) lo (hi-lo)) :
    ∃ p0 r0 c0 q0 s0 p1 r1 c1 q1 s1 p2 r2 c2 q2 s2:Nat,
      p0≤2 ∧ r0≤2 ∧ q0≤2 ∧ s0≤2 ∧
      p1≤2 ∧ r1≤2 ∧ q1≤2 ∧ s1≤2 ∧
      p2≤2 ∧ r2≤2 ∧ q2≤2 ∧ s2≤2 ∧
      countFrom (switches x) lo (a-lo)=p0+c0+q0 ∧
      countFrom (switches y) lo (a-lo)=r0+c0+s0 ∧
      countFrom (switches x) (a+1) (b-(a+1))=p1+c1+q1 ∧
      countFrom (switches y) (a+1) (b-(a+1))=r1+c1+s1 ∧
      countFrom (switches x) (b+1) (hi-(b+1))=p2+c2+q2 ∧
      countFrom (switches y) (b+1) (hi-(b+1))=r2+c2+s2 ∧
      ((2≤c2 ∧ q2≤12 ∧ s2≤12) ∨
        (2≤c1 ∧ c2≤1 ∧ q1+p2+c2+q2≤12 ∧ s1+r2+c2+s2≤12) ∨
        (2≤c0 ∧ c1≤1 ∧ c2≤1 ∧ q0+p1+c1+q1+p2+c2+q2≤12 ∧
          s0+r1+c1+s1+r2+c2+s2≤12)) := by
  obtain ⟨p0,r0,c0,q0,s0,hp0,hr0,hq0,hs0,hx0,hy0⟩:=phase_decomposition x y lo a v0.1 v0.2.1 v0.2.2
  obtain ⟨p1,r1,c1,q1,s1,hp1,hr1,hq1,hs1,hx1,hy1⟩:=phase_decomposition x y (a+1) b v1.1 v1.2.1 v1.2.2
  obtain ⟨p2,r2,c2,q2,s2,hp2,hr2,hq2,hs2,hx2,hy2⟩:=phase_decomposition x y (b+1) hi v2.1 v2.2.1 v2.2.2
  have hsplit:=marked_time_split (switches x) lo a b hi v0.1 v1.1 v2.1 xa xb
  have _ysplit:=marked_time_split (switches y) lo a b hi v0.1 v1.1 v2.1 ya yb
  have hlong:15<p0+c0+q0+p1+c1+q1+p2+c2+q2:=by omega
  have hs:=GilbertQ2TraceGlobal.phase_detection p0 c0 q0 p1 c1 q1 p2 c2 q2 hp0 hq0 hp1 hq1 hp2 hq2 hlong
  refine ⟨p0,r0,c0,q0,s0,p1,r1,c1,q1,s1,p2,r2,c2,q2,s2,hp0,hr0,hq0,hs0,hp1,hr1,hq1,hs1,hp2,hr2,hq2,hs2,hx0,hy0,hx1,hy1,hx2,hy2,?_⟩
  omega

#print axioms marked_time_split
#print axioms actual_mark_positions
end GilbertQ2ActualMarkSplit
