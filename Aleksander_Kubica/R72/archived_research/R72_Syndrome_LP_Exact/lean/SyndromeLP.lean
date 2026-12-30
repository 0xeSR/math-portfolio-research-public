import Std
namespace SyndromeLP
open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {G : Type}

def sumOver (L:List G)(f:G→F):F:=(L.map f).sum

theorem sum_nil (f:G→F):sumOver [] f=0:=rfl
theorem sum_cons (a:G)(L:List G)(f:G→F):sumOver (a::L) f=f a+sumOver L f:=rfl

theorem sum_nonneg (L:List G)(f:G→F)(h:∀ a∈L,0≤f a):0≤sumOver L f:=by
  induction L with
  | nil=>simp [sumOver]
  | cons a L ih=>
    have h1:=h a (by simp)
    have h2:=ih (fun b hb=>h b (by simp [hb]))
    rw [sum_cons];grind

theorem sum_mono (L:List G)(f g:G→F)(h:∀ a∈L,f a≤g a):sumOver L f≤sumOver L g:=by
  induction L with
  | nil=>simp [sumOver]
  | cons a L ih=>
    have h1:=h a (by simp)
    have h2:=ih (fun b hb=>h b (by simp [hb]))
    rw [sum_cons,sum_cons];grind

theorem sum_eq_on (L:List G)(f g:G→F)(h:∀ a∈L,f a=g a):sumOver L f=sumOver L g:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>rw [sum_cons,sum_cons,h a (by simp),ih (fun b hb=>h b (by simp [hb]))]

theorem sum_add (L:List G)(f g:G→F):
    sumOver L (fun a=>f a+g a)=sumOver L f+sumOver L g:=by
  induction L with
  | nil=>simp [sumOver];grind
  | cons a L ih=>rw [sum_cons,sum_cons,sum_cons,ih];grind

theorem sum_sub (L:List G)(f g:G→F):
    sumOver L (fun a=>f a-g a)=sumOver L f-sumOver L g:=by
  induction L with
  | nil=>simp [sumOver];grind
  | cons a L ih=>rw [sum_cons,sum_cons,sum_cons,ih];grind

theorem sum_mul_right (L:List G)(f:G→F)(c:F):
    sumOver L (fun a=>f a*c)=sumOver L f*c:=by
  induction L with
  | nil=>simp [sumOver];grind
  | cons a L ih=>rw [sum_cons,sum_cons,ih];grind

theorem sum_mul_left (L:List G)(f:G→F)(c:F):
    sumOver L (fun a=>c*f a)=c*sumOver L f:=by
  induction L with
  | nil=>simp [sumOver];grind
  | cons a L ih=>rw [sum_cons,sum_cons,ih];grind

theorem sum_zero (L:List G):sumOver L (fun _=>(0:F))=0:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>rw [sum_cons,ih];grind

theorem supported_singleton_sum [DecidableEq G](L:List G)(hL:L.Nodup)(g:G)(hg:g∈L)(f:G→F):
    sumOver L (fun a=>if a=g then f a else 0)=f g:=by
  induction L with
  | nil=>contradiction
  | cons a L ih=>
    obtain ⟨hna,hnL⟩:=List.nodup_cons.mp hL
    rcases List.mem_cons.mp hg with he|he
    · subst a
      have hz:sumOver L (fun a=>if a=g then f a else 0)=0:=by
        have he:sumOver L (fun a=>if a=g then f a else 0)=sumOver L (fun _=>(0:F)):=by
          apply sum_eq_on
          intro b hb
          have hne:b≠g:=fun e=>hna (e ▸ hb)
          simp [hne]
        rw [he,sum_zero]
      rw [sum_cons,hz,if_pos rfl];grind
    · have hne:a≠g:=fun e=>hna (e.symm ▸ he)
      rw [sum_cons,if_neg hne,ih hnL he];grind

theorem finite_max_exists (L:List G)(hne:L≠[])(rate:G→F):
    ∃ g∈L,∀ h∈L,rate h≤rate g:=by
  induction L with
  | nil=>contradiction
  | cons a L ih=>
    by_cases hz:L=[]
    · subst L
      refine ⟨a,by simp,?_⟩
      intro b hb
      have he:b=a:=by simpa using hb
      subst b;grind
    · obtain ⟨g,hg,hmax⟩:=ih hz
      by_cases h:rate a≤rate g
      · refine ⟨g,by simp [hg],?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with e|e
        · subst b;exact h
        · exact hmax b e
      · refine ⟨a,by simp,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with e|e
        · subst b;grind
        · have hb':=hmax b e;grind

def Simplex (L:List G)(d:G→F):Prop :=
  (∀ a∈L,0≤d a)∧sumOver L d=1

def syndromePayoff (L:List G)(rate d:G→F):F:=sumOver L (fun a=>(1-d a)*rate a)

noncomputable def concentrated (g:G)(a:G):F:=by
  classical
  exact if a=g then 1 else 0

theorem concentrated_simplex (L:List G)(hL:L.Nodup)(g:G)(hg:g∈L):
    Simplex L (concentrated (F:=F) g):=by
  classical
  constructor
  · intro a _
    unfold concentrated;split <;> grind
  · unfold concentrated
    exact supported_singleton_sum L hL g hg (fun _=>(1:F))

theorem weighted_rate_le_max (L:List G)(rate d:G→F)(g:G)(hd:Simplex L d)
    (hmax:∀ a∈L,rate a≤rate g):
    sumOver L (fun a=>d a*rate a)≤rate g:=by
  calc
    sumOver L (fun a=>d a*rate a)≤sumOver L (fun a=>d a*rate g):=by
      apply sum_mono
      intro a ha
      have hh:=Lean.Grind.OrderedRing.mul_nonneg (hd.1 a ha) (show 0≤rate g-rate a by have h:=hmax a ha;grind)
      grind
    _=rate g:=by rw [sum_mul_right,hd.2];grind

theorem syndrome_payoff_identity (L:List G)(rate d:G→F):
    syndromePayoff L rate d=sumOver L rate-sumOver L (fun a=>d a*rate a):=by
  unfold syndromePayoff
  rw [← sum_sub]
  apply sum_eq_on
  intro a _;grind

theorem syndrome_optimum_lower (L:List G)(rate d:G→F)(g:G)(hd:Simplex L d)
    (hmax:∀ a∈L,rate a≤rate g):
    sumOver L rate-rate g≤syndromePayoff L rate d:=by
  rw [syndrome_payoff_identity]
  have h:=weighted_rate_le_max L rate d g hd hmax
  grind

theorem syndrome_optimum_attained (L:List G)(hL:L.Nodup)(rate:G→F)(g:G)(hg:g∈L):
    syndromePayoff L rate (concentrated g)=sumOver L rate-rate g:=by
  classical
  rw [syndrome_payoff_identity]
  have he:sumOver L (fun a=>concentrated g a*rate a)=rate g:=by
    unfold concentrated
    rw [← supported_singleton_sum L hL g hg rate]
    apply sum_eq_on;intro a _;split <;> grind
  rw [he]

/-- Exact best per-syndrome stochastic decoder for ANY finite rate
list. It maximizes the retained color probability, so uncorrected
rate is total minus the maximum, with deterministic attainment. -/
theorem exact_syndrome_rate_minimum (L:List G)(hL:L.Nodup)(hne:L≠[])(rate:G→F):
    ∃ g∈L,(∀ a∈L,rate a≤rate g) ∧
      Simplex L (concentrated (F:=F) g) ∧
      syndromePayoff L rate (concentrated g)=sumOver L rate-rate g ∧
      ∀ d,Simplex L d→sumOver L rate-rate g≤syndromePayoff L rate d:=by
  obtain ⟨g,hg,hm⟩:=finite_max_exists L hne rate
  exact ⟨g,hg,hm,concentrated_simplex L hL g hg,syndrome_optimum_attained L hL rate g hg,
    fun d hd=>syndrome_optimum_lower L rate d g hd hm⟩

#print axioms exact_syndrome_rate_minimum
end SyndromeLP
