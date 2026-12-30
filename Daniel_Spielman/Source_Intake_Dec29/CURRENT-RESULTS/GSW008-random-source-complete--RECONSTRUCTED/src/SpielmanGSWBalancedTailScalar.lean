import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace SpielmanGSWBalancedTailScalar
noncomputable section
def M (x η:ℝ):ℝ := (1+x)/2*Real.exp ((1-x)*η)+(1-x)/2*Real.exp ((-1-x)*η)
def F (x η A B:ℝ):ℝ := M x η*Real.exp (-A*B/2)
/-- Precisely the scalar 2x2 PSD monotonicity of published source Lemma S2.5.
This prior analytic lemma is an explicit input to the new actual balanced-walk proof. -/
def SourceMonotone : Prop :=
  ∀ x η η' A B A' B':ℝ, |x|≤1→0≤A→0≤B→η^2≤A*B→
    A≤A'→B≤B'→(η'-η)^2≤(A'-A)*(B'-B)→F x η' A' B'≤F x η A B

lemma M_zero (x:ℝ) : M x 0=1 := by unfold M; simp; ring
lemma M_terminal (x η:ℝ) (hx:|x|=1) : M x η=1 := by
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hx with h|h
  · rw [h]
    unfold M
    rw [show (1+(1:ℝ))/2=1 by norm_num,show (1-(1:ℝ))/2=0 by norm_num,show (1-(1:ℝ))=0 by norm_num]
    simp
  · rw [h]
    unfold M
    rw [show (1+(-1:ℝ))/2=0 by norm_num,show (1-(-1:ℝ))/2=1 by norm_num,show (-1-(-1:ℝ))=0 by norm_num]
    simp
lemma F_zero (x:ℝ) : F x 0 0 0=1 := by simp [F,M_zero]
lemma F_nonneg (x η A B:ℝ) (hx:|x|≤1) : 0≤F x η A B := by
  have hh:=abs_le.mp hx
  unfold F M
  exact mul_nonneg (add_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _))
    (mul_nonneg (by linarith) (Real.exp_nonneg _))) (Real.exp_nonneg _)
lemma F_le_one (h:SourceMonotone) (x η A B:ℝ) (hx:|x|≤1) (hA:0≤A) (hB:0≤B) (hη:η^2≤A*B) :
    F x η A B≤1 := by
  have h1:=h x 0 η 0 0 A B hx le_rfl le_rfl (by norm_num) hA hB (by simpa using hη)
  rwa [F_zero] at h1
lemma step_identity (x η a c p:ℝ) (hcent:p*a+(1-p)*(-c)=0) :
    p*Real.exp (a*η)*M (x+a) η+(1-p)*Real.exp ((-c)*η)*M (x-c) η=M x η := by
  unfold M
  have e1 : Real.exp (a*η)*Real.exp ((1-(x+a))*η)=Real.exp ((1-x)*η) := by rw [←Real.exp_add]; congr 1; ring
  have e2 : Real.exp (a*η)*Real.exp ((-1-(x+a))*η)=Real.exp ((-1-x)*η) := by rw [←Real.exp_add]; congr 1; ring
  have e3 : Real.exp ((-c)*η)*Real.exp ((1-(x-c))*η)=Real.exp ((1-x)*η) := by rw [←Real.exp_add]; congr 1; ring
  have e4 : Real.exp ((-c)*η)*Real.exp ((-1-(x-c))*η)=Real.exp ((-1-x)*η) := by rw [←Real.exp_add]; congr 1; ring
  calc
    _ = p*((1+(x+a))/2)*(Real.exp (a*η)*Real.exp ((1-(x+a))*η))+
        p*((1-(x+a))/2)*(Real.exp (a*η)*Real.exp ((-1-(x+a))*η))+
        (1-p)*((1+(x-c))/2)*(Real.exp ((-c)*η)*Real.exp ((1-(x-c))*η))+
        (1-p)*((1-(x-c))/2)*(Real.exp ((-c)*η)*Real.exp ((-1-(x-c))*η)) := by ring
    _ = (p*((1+(x+a))/2)+(1-p)*((1+(x-c))/2))*Real.exp ((1-x)*η)+
          (p*((1-(x+a))/2)+(1-p)*((1-(x-c))/2))*Real.exp ((-1-x)*η) := by
       rw [e1,e2,e3,e4]; ring
    _ = _ := by linear_combination ((Real.exp ((1-x)*η)-Real.exp ((-1-x)*η))/2)*hcent

#print axioms step_identity
#print axioms F_le_one
end
end SpielmanGSWBalancedTailScalar
