import PeelingLaws
import SmartRealCompactness
namespace PeelingFiniteLaw
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
open Lean.Grind PeelingTaylor PeelingProfiles PeelingResidual PeelingLaws SmartRealCompactness SmartMatrixLimit SmartSupConvolution SmartCompactSequence
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
theorem scalar_compact_from_complete (sup:SupExists (K:=K))(s:Nat→K)
 (h:∃M:K,0≤M∧Ev (fun n=>AbsLE (s n) M)):
 ∃i:Nat→Nat,∃c:K,(∀n,n≤i n)∧Lim (fun n=>s (i n)) c:=by
 obtain ⟨M,hM,N,hN⟩:=h
 obtain ⟨c,i,hi,hc⟩:=scalar_bw_from_sup sup (fun n=>s (N+n)) ⟨M,hM,fun n=>hN (N+n) (by omega)⟩
 have hStep:∀n,i n<i (n+1):=fun n=>hi n (n+1) (by omega)
 have hI:=increasing_ge i hStep
 exact ⟨fun n=>N+i n,c,fun n=>by change n≤N+i n;have h:=hI n;omega,hc⟩
structure EventProb (K A:Type)[Field K][LE K] where
 Pr:(A→Prop)→K
 upper:∀P,Pr P≤1
 lower:∀P,0≤Pr P
 empty:Pr (fun _=>False)=0
 mono:∀P Q,(∀a,P a→Q a)→Pr P≤Pr Q
 intersect:∀P Q,Pr P+Pr Q-1≤Pr (fun a=>P a∧Q a)
 full:Pr (fun _=>True)=1
theorem event_and_one {A:Type}(J:EventProb K A)(P Q:A→Prop)(hP:J.Pr P=1)(hQ:J.Pr Q=1):
 J.Pr (fun a=>P a∧Q a)=1:=by
 have h1:=J.intersect P Q
 have h2:=J.upper (fun a=>P a∧Q a)
 grind
noncomputable def prefixZero {d:Nat}(j:Nat)(v:Fin d→K):Prop:=∀i:Fin d,i.val<j→v i=0
theorem finite_prefix_one {d:Nat}(J:EventProb K (Fin d→K))(h:∀i:Fin d,J.Pr (fun v=>v i=0)=1)(j:Nat)(hj:j≤d):
 J.Pr (prefixZero (K:=K) j)=1:=by
 induction j with
 | zero=>
   have he:prefixZero (K:=K) (d:=d) 0=(fun _=>True):=by
     funext v;apply propext;constructor
     · intro _;trivial
     · intro _ i hi;omega
   rw[he,J.full]
 |succ j ih=>
   have hA:=ih (by omega)
   let i:Fin d:=⟨j,by omega⟩
   have hB:=event_and_one J (prefixZero (K:=K) j) (fun v=>v i=0) hA (h i)
   have he:prefixZero (K:=K) (j+1)=(fun v=>prefixZero (K:=K) j v∧v i=0):=by
     funext v
     apply propext
     constructor
     · intro hv
       exact ⟨fun k hk=>hv k (by omega),hv i (by dsimp[i];omega)⟩
     · intro hv k hk
       by_cases hki:k.val=j
       · have he:k=i:=Fin.ext hki
         rw[he];exact hv.2
       · exact hv.1 k (by omega)
   rwa[he]
theorem joint_point_mass {d:Nat}(J:EventProb K (Fin d→K))(h:∀i:Fin d,J.Pr (fun v=>v i=0)=1):
 J.Pr (fun v=>v=(fun _=>0))=1:=by
 have hF:=finite_prefix_one J h d (by omega)
 have he:prefixZero (K:=K) d=(fun v:Fin d→K=>v=(fun _=>0)):=by
   funext v
   apply propext
   constructor
   · intro h
     funext i
     exact h i i.isLt
   · intro hv
     rw[hv]
     intro i hi
     rfl
 rwa[he] at hF
theorem all_events_dirac {A:Type}(J:EventProb K A)(z:A)(h:J.Pr (fun v=>v=z)=1)(P:A→Prop):
 J.Pr P=(if P z then 1 else 0):=by
 classical
 by_cases hp:P z
 · rw[if_pos hp]
   have hM:=J.mono (fun v=>v=z) P (fun v hv=>by rw[hv];exact hp)
   have hU:=J.upper P
   grind
 · rw[if_neg hp]
   have hI:=J.intersect P (fun v=>v=z)
   have hE:(fun v=>P v∧v=z)=(fun _=>False):=by
     funext v
     apply propext
     constructor
     · intro hv
       exact hp (hv.2 ▸ hv.1)
     · intro h;exact False.elim h
   rw[hE,J.empty,h] at hI
   have hL:=J.lower P
   grind
theorem finite_dimensional_zero {d:Nat}(J:EventProb K (Fin d→K))(h:∀i:Fin d,J.Pr (fun v=>v i=0)=1):
 ∀P:(Fin d→K)→Prop,J.Pr P=(if P (fun _=>0) then 1 else 0):=by
 intro P
 exact all_events_dirac J (fun _=>0) (joint_point_mass J h) P
#print axioms scalar_compact_from_complete
#print axioms event_and_one
#print axioms finite_prefix_one
#print axioms joint_point_mass
#print axioms all_events_dirac
#print axioms finite_dimensional_zero
end
end PeelingFiniteLaw

