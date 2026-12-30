import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Bool.Basic
namespace MajoranaAffine
variable {A : Type*} [DecidableEq A]

def translate (c x : A→Bool) : A→Bool := fun i=>Bool.xor (c i) (x i)
def edgeMask (a b : A) : A→Bool := fun i=>(decide (i=a)) || (decide (i=b))
def swapAction (a b : A) (x : A→Bool) : A→Bool := fun i=>x (Equiv.swap a b i)
def cutPhase (v : A→Bool) (a b : A) : Bool := Bool.xor (v a) (v b)
def affine (a b : A) (phase : Bool) (x : A→Bool) : A→Bool :=
    translate (fun i=>phase && edgeMask a b i) (swapAction a b x)

omit [DecidableEq A] in
theorem translate_involution (v x : A→Bool) : translate v (translate v x)=x := by
  funext i
  cases hv:v i <;> cases hx:x i <;> simp [translate,hv,hx]

theorem affine_zero_phase (a b : A) (x : A→Bool) : affine a b false x=swapAction a b x := by
  funext i
  cases h:swapAction a b x i <;> simp [affine,translate,h]

theorem affine_conjugacy (a b : A) (hab : a≠b) (v x : A→Bool) (phase : Bool) :
    translate v (affine a b phase (translate v x)) =
        affine a b (Bool.xor phase (cutPhase v a b)) x := by
  funext i
  by_cases ha:i=a
  · subst i
    cases hv:v a <;> cases hvb:v b <;> cases hx:x b <;> cases phase <;>
      simp [translate,affine,swapAction,edgeMask,cutPhase,hv,hvb,hx,hab]
  · by_cases hb:i=b
    · subst i
      cases hv:v a <;> cases hvb:v b <;> cases hx:x a <;> cases phase <;>
        simp [translate,affine,swapAction,edgeMask,cutPhase,hv,hvb,hx,Ne.symm hab]
    · have hh : Equiv.swap a b i=i := Equiv.swap_apply_of_ne_of_ne ha hb
      cases hv:v i <;> cases hx:x i <;> cases phase <;>
        simp [translate,affine,swapAction,edgeMask,cutPhase,hv,hx,ha,hb,hh]

theorem consistent_pure_swap (a b : A) (hab : a≠b) (v x : A→Bool) :
    translate v (affine a b (cutPhase v a b) (translate v x)) = swapAction a b x := by
  rw [affine_conjugacy a b hab]
  cases h : cutPhase v a b <;> simp [affine_zero_phase]

theorem inconsistent_pure_shift (a b : A) (hab : a≠b) (v x : A→Bool) (phase : Bool)
    (h : phase≠cutPhase v a b) :
    translate v (affine a b phase (translate v x))=translate (edgeMask a b) (swapAction a b x) := by
  rw [affine_conjugacy a b hab]
  have hh : Bool.xor phase (cutPhase v a b)=true := by
    cases h1:phase <;> cases h2:cutPhase v a b <;> simp_all
  rw [hh]
  rfl

theorem swap_involution (a b : A) (x : A→Bool) : swapAction a b (swapAction a b x)=x := by
  funext i
  simp [swapAction]

theorem affine_swap_gives_translation (a b : A) (x : A→Bool) :
    affine a b true (swapAction a b x)=translate (edgeMask a b) x := by
  rw [affine]
  simp only [Bool.true_and,swap_involution]

#print axioms translate_involution
#print axioms affine_zero_phase
#print axioms affine_conjugacy
#print axioms consistent_pure_swap
#print axioms inconsistent_pure_shift
#print axioms swap_involution
#print axioms affine_swap_gives_translation
end MajoranaAffine
