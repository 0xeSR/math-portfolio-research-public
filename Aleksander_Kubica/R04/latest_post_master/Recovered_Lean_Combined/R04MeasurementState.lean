import R04MeasurementRank
import R04PackedCSS
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04MeasurementState
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04PauliOperator R04PackedCSS R04MeasurementRank
variable {K:Type}[Field K]
def eigen {n:Nat}(p:Label n)(c:K)(ψ:Vec n→K):Prop:=∀x,pauliAction p ψ x=c*ψ x
def allEigen {n:Nat}(G:Label n→Prop)(ψ:Vec n→K):Prop:=∀p,G p→∃c:K,c≠0∧eigen p c ψ
def project {n:Nat}(p:Label n)(lam:K)(ψ:Vec n→K)(x:Vec n):K:=ψ x+lam⁻¹*pauliAction p ψ x
theorem sign_square_field (b:Bool):signF (F:=K) b*signF b=1:=by cases b <;> unfold signF <;> grind
theorem sign_ne_zero (b:Bool):signF (F:=K) b≠0:=by
 have h:=sign_square_field (K:=K) b
 grind
theorem pauli_commutes {n:Nat}(p q:Label n)(h:pairing p q=false)(ψ:Vec n→K)(x:Vec n):
 pauliAction p (pauliAction q ψ) x=pauliAction q (pauliAction p ψ) x:=by
 rw[pauliAction_mul,pauliAction_mul,add_comm p q]
 rw[pairing_dot_distribute,dotBit_symm p.1 q.2] at h
 have he:dotBit p.2 q.1=dotBit q.2 p.1:=by
   cases ha:dotBit p.2 q.1 <;> cases hb:dotBit q.2 p.1 <;> simp_all
 rw[he]
theorem pauli_project_expand {n:Nat}(g p:Label n)(lam:K)(ψ:Vec n→K)(x:Vec n):
 pauliAction g (project p lam ψ) x=pauliAction g ψ x+lam⁻¹*pauliAction g (pauliAction p ψ) x:=by
 unfold project pauliAction
 grind
theorem projected_eigen_p {n:Nat}(p:Label n)(lam:K)(hlam:lam≠0)(hSq:lam*lam=signF (dotBit p.2 p.1))(ψ:Vec n→K):
 eigen p lam (project p lam ψ):=by
 intro x
 rw[pauli_project_expand,pauliAction_mul,add_self,pauliAction_zero]
 unfold project
 grind
theorem projected_eigen_commute {n:Nat}(g p:Label n)(h:pairing g p=false)(lam c:K)(ψ:Vec n→K)(hg:eigen g c ψ):
 eigen g c (project p lam ψ):=by
 intro x
 rw[pauli_project_expand,hg x,pauli_commutes g p h]
 have he:pauliAction g ψ=fun y=>c*ψ y:=by funext y;exact hg y
 rw[he]
 unfold project pauliAction
 grind
theorem eigen_add {n:Nat}(g p:Label n)(c lam:K)(hc:c≠0)(hlam:lam≠0)(ψ:Vec n→K)
 (hg:eigen g c ψ)(hp:eigen p lam ψ):
 ∃a:K,a≠0∧eigen (add g p) a ψ:=by
 let s:K:=signF (dotBit g.2 p.1)
 have hs:s≠0:=sign_ne_zero _
 have hss:s*s=1:=sign_square_field _
 refine ⟨c*lam*s,by grind,?_⟩
 intro x
 have hm:=pauliAction_mul (F:=K) g p ψ x
 have hpEq:pauliAction p ψ=fun y=>lam*ψ y:=by funext y;exact hp y
 rw[hpEq] at hm
 have he:pauliAction g (fun y=>lam*ψ y) x=lam*pauliAction g ψ x:=by unfold pauliAction;grind
 rw[he,hg x] at hm
 change lam*(c*ψ x)=s*pauliAction (add g p) ψ x at hm
 grind
theorem projected_allEigen {n:Nat}(G:Label n→Prop)(ψ:Vec n→K)(hEigen:allEigen G ψ)
 (p:Label n)(lam:K)(hlam:lam≠0)(hSq:lam*lam=signF (dotBit p.2 p.1)):
 allEigen (addGenerator (commuteKernel G p) p) (project p lam ψ):=by
 intro x hx
 rcases hx with hx|⟨g,hg,rfl⟩
 · obtain ⟨c,hc,he⟩:=hEigen x hx.1
   exact ⟨c,hc,projected_eigen_commute x p hx.2 lam c ψ he⟩
 · obtain ⟨c,hc,he⟩:=hEigen g hg.1
   exact eigen_add g p c lam hc hlam _ (projected_eigen_commute g p hg.2 lam c ψ he)
     (projected_eigen_p p lam hlam hSq ψ)
theorem projected_member_allEigen {n:Nat}(G:Label n→Prop)(ψ:Vec n→K)(hEigen:allEigen G ψ)
 (p:Label n)(hp:G p)(lam:K):
 allEigen G (project p lam ψ):=by
 obtain ⟨c,hc,he⟩:=hEigen p hp
 intro g hg
 obtain ⟨d,hd,hgEig⟩:=hEigen g hg
 refine ⟨d,hd,?_⟩
 intro x
 have hP:project p lam ψ=fun y=>(1+lam⁻¹*c)*ψ y:=by
   funext y
   unfold project
   rw[he y]
   grind
 rw[hP]
 unfold pauliAction
 have h:=hgEig x
 unfold pauliAction at h
 grind
theorem pure_measurement_stabilizer {n:Nat}(G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(hR:rank G=n)
 (ψ:Vec n→K)(hEig:allEigen G ψ)(p:Label n)(lam:K)(hlam:lam≠0)(hSq:lam*lam=signF (dotBit p.2 p.1)):
 ∃H:Label n→Prop,Subspace H∧Isotropic H∧rank H=n∧allEigen H (project p lam ψ):=by
 classical
 by_cases hp:G p
 · exact ⟨G,hG,hIso,hR,projected_member_allEigen G ψ hEig p hp lam⟩
 · have h:=measurement_rank_closure G hG hIso hR p hp
   exact ⟨_,h.1,h.2.1,h.2.2.1,projected_allEigen G ψ hEig p lam hlam hSq⟩
#print axioms sign_square_field
#print axioms sign_ne_zero
#print axioms pauli_commutes
#print axioms pauli_project_expand
#print axioms projected_eigen_p
#print axioms projected_eigen_commute
#print axioms eigen_add
#print axioms projected_allEigen
#print axioms projected_member_allEigen
#print axioms pure_measurement_stabilizer
end R04MeasurementState
