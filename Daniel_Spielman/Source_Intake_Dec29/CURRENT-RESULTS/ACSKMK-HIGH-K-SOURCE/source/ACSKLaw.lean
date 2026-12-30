import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

open Classical
namespace ACSK
noncomputable section

/-- Explicit finite weighted list of outcomes. The mass is a real number. -/
abbrev Law (A:Type*) := List (A×ℝ)
def expect {A:Type*}(D:Law A)(f:A→ℝ):ℝ:=(D.map fun z=>z.2*f z.1).sum
def mass {A:Type*}(D:Law A):ℝ:=expect D (fun _=>1)
def prob {A:Type*}(D:Law A)(P:A→Prop):ℝ:=expect D (fun a=>@ite ℝ (P a) (Classical.propDecidable _) 1 0)
def good {A:Type*}(D:Law A):Prop:=(∀z∈D,0≤z.2)∧mass D=1
def pureL {A:Type*}(a:A):Law A:=[(a,1)]
def mapL {A B:Type*}(D:Law A)(f:A→B):Law B:=D.map fun z=>(f z.1,z.2)
def bindL {A B:Type*}(D:Law A)(F:A→Law B):Law B:=
  D.flatMap fun z=>(F z.1).map fun w=>(w.1,z.2*w.2)

lemma expect_pure {A:Type*}(a:A)(f:A→ℝ):expect (pureL a) f=f a:=by simp [expect,pureL]
lemma expect_map {A B:Type*}(D:Law A)(f:A→B)(g:B→ℝ):
    expect (mapL D f) g=expect D (g∘f):=by
  simp [expect,mapL,List.map_map,Function.comp_def]

lemma expect_append {A:Type*}(D E:Law A)(f:A→ℝ):
    expect (D++E) f=expect D f+expect E f:=by simp [expect]
lemma expect_const {A:Type*}(D:Law A)(c:ℝ):expect D (fun _=>c)=mass D*c:=by
  induction D with
  |nil=>simp [expect,mass]
  |cons z D ih=>simp [expect,mass] at ih ⊢;rw [ih];ring

lemma expect_scale {A:Type*}(D:Law A)(f:A→ℝ)(c:ℝ):
    expect D (fun x=>c*f x)=c*expect D f:=by
  induction D with
  |nil=>simp [expect]
  |cons z D ih=>simp [expect] at ih ⊢;rw [ih];ring

lemma expect_add {A:Type*}(D:Law A)(f g:A→ℝ):
    expect D (fun x=>f x+g x)=expect D f+expect D g:=by
  induction D with
  |nil=>simp [expect]
  |cons z D ih=>simp [expect] at ih ⊢;rw [ih];ring

lemma expect_sub {A:Type*}(D:Law A)(f g:A→ℝ):
    expect D (fun x=>f x-g x)=expect D f-expect D g:=by
  induction D with
  |nil=>simp [expect]
  |cons z D ih=>simp [expect] at ih ⊢;rw [ih];ring

lemma expect_scale_weights {A:Type*}(D:Law A)(f:A→ℝ)(c:ℝ):
    expect (D.map fun z=>(z.1,c*z.2)) f=c*expect D f:=by
  induction D with
  |nil=>simp [expect]
  |cons z D ih=>simp [expect,List.map_map] at ih ⊢;rw [ih];ring

lemma expect_bind {A B:Type*}(D:Law A)(F:A→Law B)(f:B→ℝ):
    expect (bindL D F) f=expect D (fun a=>expect (F a) f):=by
  induction D with
  |nil=>simp [bindL,expect]
  |cons z D ih=>
    unfold bindL
    rw [List.flatMap_cons,expect_append,expect_scale_weights]
    change z.2*expect (F z.1) f+expect (bindL D F) f=_
    rw [ih];rfl

lemma expect_mono {A:Type*}(D:Law A)(hD:∀z∈D,0≤z.2)(f g:A→ℝ)(h:∀z∈D,f z.1≤g z.1):
    expect D f≤expect D g:=by
  induction D with
  |nil=>simp [expect]
  |cons z D ih=>
    have hz:=hD z (by simp)
    have hfg:=h z (by simp)
    have ht:=ih (fun z hz=>hD z (by simp [hz])) (fun z hz=>h z (by simp [hz]))
    change z.2*f z.1+expect D f≤z.2*g z.1+expect D g
    exact add_le_add (mul_le_mul_of_nonneg_left hfg hz) ht

lemma good_pure {A:Type*}(a:A):good (pureL a):=by simp [good,pureL,mass,expect]
lemma good_map {A B:Type*}(D:Law A)(hD:good D)(f:A→B):good (mapL D f):=by
  constructor
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    exact hD.1 w hw
  · rw [mass,expect_map];exact hD.2

lemma good_bind {A B:Type*}(D:Law A)(hD:good D)(F:A→Law B)(hF:∀z∈D,good (F z.1)):
    good (bindL D F):=by
  constructor
  · intro z hz
    obtain ⟨a,ha,hza⟩:=List.mem_flatMap.mp hz
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hza
    exact mul_nonneg (hD.1 a ha) ((hF a ha).1 b hb)
  · unfold mass
    rw [expect_bind]
    have h1:expect D (fun a=>expect (F a) (fun _=>1))=expect D (fun _=>1):=by
      apply le_antisymm
      · apply expect_mono D hD.1;intro z hz;exact le_of_eq (hF z hz).2
      · apply expect_mono D hD.1;intro z hz;exact le_of_eq (hF z hz).2.symm
    rw [h1];exact hD.2

lemma prob_nonneg {A:Type*}(D:Law A)(hD:good D)(P:A→Prop):0≤prob D P:=by
  have h0:expect D (fun _=>0)=0:=by rw [expect_const,mul_zero]
  rw [←h0]
  apply expect_mono D hD.1
  intro z hz;split_ifs <;> norm_num

lemma prob_mono {A:Type*}(D:Law A)(hD:good D)(P Q:A→Prop)(h:∀z∈D,P z.1→Q z.1):
    prob D P≤prob D Q:=by
  apply expect_mono D hD.1
  intro z hz
  by_cases hp:P z.1
  · simp [hp,h z hz hp]
  · simp [hp];split_ifs <;> norm_num

lemma prob_compl {A:Type*}(D:Law A)(hD:good D)(P:A→Prop):
    prob D P+prob D (fun a=>¬P a)=1:=by
  unfold prob
  rw [←expect_add]
  have h:(fun a:A=>@ite ℝ (P a) (Classical.propDecidable _) 1 0+@ite ℝ (¬P a) (Classical.propDecidable _) 1 0)=fun _=>1:=by
    funext a;by_cases ha:P a <;> simp [ha]
  exact (congrArg (expect D) h).trans hD.2

lemma prob_markov {A:Type*}(D:Law A)(hD:good D)(f:A→ℝ)(hf:∀z∈D,0≤f z.1)(t:ℝ)(ht:0<t):
    prob D (fun a=>t<f a)≤expect D f/t:=by
  apply (le_div_iff₀ ht).2
  unfold prob
  rw [mul_comm,←expect_scale]
  apply expect_mono D hD.1
  intro z hz
  by_cases h:t<f z.1
  · simpa [h] using h.le
  · simpa [h] using hf z hz

#print axioms good_bind
#print axioms prob_markov
end
end ACSK
