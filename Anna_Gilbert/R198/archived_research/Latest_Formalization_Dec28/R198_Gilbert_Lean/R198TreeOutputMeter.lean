import R198CompilerSize
import R198ListMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198TreeOutputMeter
open GilbertQ3 GilbertTreeCompiler GilbertTreeToPlan R198CompilerSize R198ListMeter
variable {V : Type}

def meterPlan (adj : V→V→Bool) (w : V→V→Nat) {u v : V} : Tree V u v→Plan×Nat
| .tip a b => (if adj a b then .leaf (w a b) else .leaf 0,4)
| .par l r =>
  let a:=meterPlan adj w l
  let b:=meterPlan adj w r
  (.par a.1 b.1,a.2+b.2+1)
| .ser l r =>
  let a:=meterPlan adj w l
  let b:=meterPlan adj w r
  (.ser a.1 b.1,a.2+b.2+1)

theorem meterPlan_exact (adj : V→V→Bool) (w : V→V→Nat) {u v : V} (t : Tree V u v) :
    (meterPlan adj w t).1=toPlan adj w t := by
  induction t with
  | tip a b=>rfl
  | par l r ih iq | ser l r ih iq=>simp [meterPlan,toPlan,ih,iq]

theorem meterPlan_bound (adj : V→V→Bool) (w : V→V→Nat) {u v : V} (t : Tree V u v) :
    (meterPlan adj w t).2+1=5*treeN t := by
  induction t with
  | tip a b=>rfl
  | par l r ih iq | ser l r ih iq=>simp [meterPlan,treeN];omega

def meterEdges (adj : V→V→Bool) {u v : V} : Tree V u v→GilbertPlanMetric.EList V×Nat
| .tip a b => (if adj a b then [(a,b)] else [],3)
| .par l r =>
  let a:=meterEdges adj l
  let b:=meterEdges adj r
  let z:=meterAppend a.1 b.1
  (z.1,a.2+b.2+z.2+1)
| .ser l r =>
  let a:=meterEdges adj l
  let b:=meterEdges adj r
  let z:=meterAppend a.1 b.1
  (z.1,a.2+b.2+z.2+1)

theorem meterEdges_exact (adj : V→V→Bool) {u v : V} (t : Tree V u v) :
    (meterEdges adj t).1=toEdges adj t := by
  induction t with
  | tip a b=>rfl
  | par l r ih iq | ser l r ih iq=>simp [meterEdges,toEdges,(meterAppend_exact _ _).1,ih,iq]

theorem meterEdges_bound (adj : V→V→Bool) {u v : V} (t : Tree V u v) (D : Nat)
    (h : treeN t≤D) :
    (meterEdges adj t).2≤(2*treeN t-1)*(2*D+3) := by
  induction t with
  | tip a b=>simp [meterEdges,treeN]
  | par l r ih iq | ser l r ih iq=>
    have hl:treeN l≤D:=by change treeN l+treeN r≤D at h;omega
    have hr:treeN r≤D:=by change treeN l+treeN r≤D at h;omega
    have hp:=treeN_positive l
    have hq:=treeN_positive r
    have hL:=ih hl
    have hR:=iq hr
    have hLen : (meterEdges adj l).1.length≤D := by
      rw [meterEdges_exact]
      exact Nat.le_trans (toEdges_size adj l) hl
    have hEq:2*treeN l-1+(2*treeN r-1)+1=2*(treeN l+treeN r)-1:=by omega
    have hMul:(2*treeN l-1)*(2*D+3)+(2*treeN r-1)*(2*D+3)+(2*D+3)=
        (2*(treeN l+treeN r)-1)*(2*D+3):=by
      rw [←hEq,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    simp only [meterEdges,(meterAppend_exact _ _).2,treeN]
    omega

#print axioms meterPlan_exact
#print axioms meterPlan_bound
#print axioms meterEdges_exact
#print axioms meterEdges_bound
end R198TreeOutputMeter

