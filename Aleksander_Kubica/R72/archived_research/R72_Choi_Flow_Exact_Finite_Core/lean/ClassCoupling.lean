import LocalBalance
namespace ChoiFlow
open Lean.Grind SyndromeLP
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {E C : Type} [DecidableEq C]

def classMass (L:List E)(cls:E→C)(a:E→F)(c:C):F:=
  sumOver L (fun e=>if cls e=c then a e else 0)

theorem class_mass_ge_entry [DecidableEq E](L:List E)(hL:L.Nodup)(cls:E→C)(a:E→F)
    (hA:∀ e∈L,0≤a e)(e:E)(he:e∈L):
    a e≤classMass L cls a (cls e):=by
  unfold classMass
  rw [←supported_singleton_sum L hL e he a]
  apply sum_mono;intro i hi
  by_cases h:i=e
  · subst i;simp
  · by_cases h2:cls i=cls e
    · simp [h,h2];exact hA i hi
    · simp [h,h2]

noncomputable def coupling (L:List E)(cls:E→C)(a b:E→F)(e f:E):F:=by
  classical
  exact if cls e=cls f then
    if classMass L cls a (cls e)=0 then 0 else
      a e*b f/classMass L cls a (cls e)
  else 0

theorem coupling_nonnegative (L:List E)(cls:E→C)(a b:E→F)
    (hA:∀ e∈L,0≤a e)(hB:∀ e∈L,0≤b e)(e f:E)(he:e∈L)(hf:f∈L):
    0≤coupling L cls a b e f:=by
  classical
  unfold coupling
  split
  · split
    · grind
    · have hm:0≤classMass L cls a (cls e):=by
        apply sum_nonneg;intro i hi;split
        · exact hA i hi
        · grind
      have hinv:0≤(classMass L cls a (cls e))⁻¹:=by
        by_cases hh:0≤(classMass L cls a (cls e))⁻¹
        · exact hh
        · have hp:=Lean.Grind.OrderedRing.mul_nonneg hm (show 0≤ -(classMass L cls a (cls e))⁻¹ by grind);grind
      have h:=Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg (hA e he) (hB f hf)) hinv
      grind
  · grind

/-- Positive equal-class masses admit an actual nonnegative coupling
supported on identical classes, including all zero-mass classes. -/
theorem class_balanced_coupling [DecidableEq E](L:List E)(hL:L.Nodup)(cls:E→C)(a b:E→F)
    (hA:∀ e∈L,0≤a e)(hB:∀ e∈L,0≤b e)
    (hBal:∀ c,classMass L cls a c=classMass L cls b c):
    ∃ x:E→E→F,
      (∀ e∈L,∀ f∈L,0≤x e f)∧
      (∀ e f,cls e≠cls f→x e f=0)∧
      (∀ e∈L,sumOver L (x e)=a e)∧
      (∀ f∈L,sumOver L (fun e=>x e f)=b f):=by
  classical
  refine ⟨coupling L cls a b,fun e he f hf=>coupling_nonnegative L cls a b hA hB e f he hf,?_,?_,?_⟩
  · intro e f h;simp [coupling,h]
  · intro e he
    let d:=classMass L cls a (cls e)
    by_cases hz:d=0
    · have ha:=class_mass_ge_entry L hL cls a hA e he
      have h0:a e=0:=by
        have h:=hA e he
        change a e≤d at ha;grind
      have hsum:sumOver L (coupling L cls a b e)=sumOver L (fun _=>(0:F)):=by
        apply sum_eq_on;intro f _
        unfold coupling
        change classMass L cls a (cls e)=0 at hz
        simp [hz]
      rw [hsum,sum_zero,h0]
    · have hsum:sumOver L (coupling L cls a b e)=
        (a e/d)*sumOver L (fun f=>if cls f=cls e then b f else 0):=by
        rw [←sum_mul_left]
        apply sum_eq_on;intro f _
        unfold coupling
        by_cases h:cls f=cls e
        · have h':cls e=cls f:=h.symm
          change classMass L cls a (cls e)≠0 at hz
          rw [if_pos h',if_neg hz,if_pos h]
          unfold d;grind
        · rw [if_neg (Ne.symm h),if_neg h];grind
      rw [hsum]
      change a e/d*classMass L cls b (cls e)=a e
      rw [←hBal]
      change a e/d*d=a e
      grind
  · intro f hf
    let d:=classMass L cls a (cls f)
    by_cases hz:d=0
    · have hb:=class_mass_ge_entry L hL cls b hB f hf
      rw [←hBal] at hb
      have h0:b f=0:=by have h:=hB f hf;change b f≤d at hb;grind
      have hsum:sumOver L (fun e=>coupling L cls a b e f)=sumOver L (fun _=>(0:F)):=by
        apply sum_eq_on;intro e _
        unfold coupling
        by_cases h:cls e=cls f
        · have he:classMass L cls a (cls e)=0:=by rw [h];exact hz
          rw [if_pos h,if_pos he]
        · simp [h]
      rw [hsum,sum_zero,h0]
    · have hsum:sumOver L (fun e=>coupling L cls a b e f)=
        (b f/d)*sumOver L (fun e=>if cls e=cls f then a e else 0):=by
        rw [←sum_mul_left]
        apply sum_eq_on;intro e _
        unfold coupling
        by_cases h:cls e=cls f
        · have he:classMass L cls a (cls e)≠0:=by rw [h];exact hz
          rw [if_pos h,if_neg he,if_pos h]
          unfold d;rw [h];grind
        · simp [h];grind
      rw [hsum]
      change b f/d*d=b f
      grind

theorem coupling_implies_class_balance (L:List E)(cls:E→C)(a b:E→F)(x:E→E→F)
    (hSupp:∀ e f,cls e≠cls f→x e f=0)
    (hRow:∀ e∈L,sumOver L (x e)=a e)
    (hCol:∀ f∈L,sumOver L (fun e=>x e f)=b f):
    ∀ c,classMass L cls a c=classMass L cls b c:=by
  intro c;unfold classMass
  calc
    _=sumOver L (fun e=>sumOver L (fun f=>if cls e=c then x e f else 0)):=by
      apply sum_eq_on;intro e he
      split
      · exact (hRow e he).symm
      · rw [sum_zero]
    _=sumOver L (fun e=>sumOver L (fun f=>if cls f=c then x e f else 0)):=by
      apply sum_eq_on;intro e _
      apply sum_eq_on;intro f _
      by_cases h:cls e=cls f
      · rw [h]
      · rw [hSupp e f h];split <;> split <;> rfl
    _=sumOver L (fun f=>sumOver L (fun e=>if cls f=c then x e f else 0)):=finite_fubini L L _
    _=_:=by
      apply sum_eq_on;intro f hf
      split
      · exact hCol f hf
      · rw [sum_zero]

/-- Exact equivalence of diagonal local class balances and genuine
nonnegative transport matrices; row/column sums are checked at every
label, no hidden normalization or positivity at zero class masses. -/
theorem class_transport_iff [DecidableEq E](L:List E)(hL:L.Nodup)(cls:E→C)(a b:E→F)
    (hA:∀ e∈L,0≤a e)(hB:∀ e∈L,0≤b e):
    (∀ c,classMass L cls a c=classMass L cls b c)↔
    ∃ x:E→E→F,
      (∀ e∈L,∀ f∈L,0≤x e f)∧
      (∀ e f,cls e≠cls f→x e f=0)∧
      (∀ e∈L,sumOver L (x e)=a e)∧
      (∀ f∈L,sumOver L (fun e=>x e f)=b f):=by
  constructor
  · exact class_balanced_coupling L hL cls a b hA hB
  · rintro ⟨x,_,hs,hr,hc⟩
    exact coupling_implies_class_balance L cls a b x hs hr hc

#print axioms class_transport_iff
#print axioms class_balanced_coupling
end ChoiFlow
