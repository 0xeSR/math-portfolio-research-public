import Q2PhaseSegmentation
namespace GilbertQ2MarkedPhases
open GilbertQ2PhaseSegmentation
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Convex (x y:Nat→Slot) (lo hi:Nat) : Prop :=
  ∀ a b c,lo≤a→a≤b→b≤c→c≤hi→x a=y a→x c=y c→x b=y b

def Valid (x y:Nat→Slot) (lo hi:Nat) : Prop :=
  lo≤hi ∧ Convex x y lo hi ∧ DisjointBound x y lo hi

/- A shared physical schedule with two distinguished cut times. At
   a marking operation neither coordinate switches slot. Empty first
   or last phases are admitted; unused cuts can be artificial. -/
theorem split_count (s:Nat→Bool) (lo a b hi:Nat)
    (h0:lo≤a) (h1:a≤b) (h2:b≤hi) :
    countFrom s lo (hi-lo)=countFrom s lo (a-lo)+
      countFrom s a (b-a)+countFrom s b (hi-b) := by
  have q:=count_concat s lo (a-lo) (b-a)
  have r:=count_concat s lo (b-lo) (hi-b)
  have e0:lo+(a-lo)=a:=by omega
  have e1:a-lo+(b-a)=b-lo:=by omega
  have e2:lo+(b-lo)=b:=by omega
  have e3:b-lo+(hi-b)=hi-lo:=by omega
  rw [e0,e1] at q
  rw [e2,e3] at r
  omega

/- The phase geometries are now the actual ones on the common time
   interval. The conclusion selects numerical tails from the actual
   three-phase decomposition, for both histories simultaneously. -/
theorem actual_three_phases (x y:Nat→Slot) (lo a b hi:Nat)
    (v0:Valid x y lo a) (v1:Valid x y a b) (v2:Valid x y b hi)
    (long:15<countFrom (switches x) lo (hi-lo)) :
    ∃ p0 r0 c0 q0 s0 p1 r1 c1 q1 s1 p2 r2 c2 q2 s2:Nat,
      p0≤2 ∧ r0≤2 ∧ q0≤2 ∧ s0≤2 ∧
      p1≤2 ∧ r1≤2 ∧ q1≤2 ∧ s1≤2 ∧
      p2≤2 ∧ r2≤2 ∧ q2≤2 ∧ s2≤2 ∧
      countFrom (switches x) lo (a-lo)=p0+c0+q0 ∧
      countFrom (switches y) lo (a-lo)=r0+c0+s0 ∧
      countFrom (switches x) a (b-a)=p1+c1+q1 ∧
      countFrom (switches y) a (b-a)=r1+c1+s1 ∧
      countFrom (switches x) b (hi-b)=p2+c2+q2 ∧
      countFrom (switches y) b (hi-b)=r2+c2+s2 ∧
      ((2≤c2 ∧ q2≤12 ∧ s2≤12) ∨
        (2≤c1 ∧ c2≤1 ∧ q1+p2+c2+q2≤12 ∧ s1+r2+c2+s2≤12) ∨
        (2≤c0 ∧ c1≤1 ∧ c2≤1 ∧ q0+p1+c1+q1+p2+c2+q2≤12 ∧
          s0+r1+c1+s1+r2+c2+s2≤12)) := by
  obtain ⟨p0,r0,c0,q0,s0,hp0,hr0,hq0,hs0,hx0,hy0⟩:=phase_decomposition x y lo a v0.1 v0.2.1 v0.2.2
  obtain ⟨p1,r1,c1,q1,s1,hp1,hr1,hq1,hs1,hx1,hy1⟩:=phase_decomposition x y a b v1.1 v1.2.1 v1.2.2
  obtain ⟨p2,r2,c2,q2,s2,hp2,hr2,hq2,hs2,hx2,hy2⟩:=phase_decomposition x y b hi v2.1 v2.2.1 v2.2.2
  have hsplit:=split_count (switches x) lo a b hi v0.1 v1.1 v2.1
  have hlong:15<p0+c0+q0+p1+c1+q1+p2+c2+q2:=by omega
  have hs:=GilbertQ2TraceGlobal.phase_detection p0 c0 q0 p1 c1 q1 p2 c2 q2 hp0 hq0 hp1 hq1 hp2 hq2 hlong
  refine ⟨p0,r0,c0,q0,s0,p1,r1,c1,q1,s1,p2,r2,c2,q2,s2,hp0,hr0,hq0,hs0,hp1,hr1,hq1,hs1,hp2,hr2,hq2,hs2,hx0,hy0,hx1,hy1,hx2,hy2,?_⟩
  omega

#print axioms split_count
#print axioms actual_three_phases
end GilbertQ2MarkedPhases
