import SyndromeLP
namespace SyndromeLP
open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {G : Type}

noncomputable def deficit (x:F):F:=by
  classical
  exact if x<1 then 1-x else 0

theorem deficit_nonneg (x:F):0≤deficit x:=by
  unfold deficit;split <;> grind

theorem deficit_le_one (x:F)(hx:0≤x):deficit x≤1:=by
  unfold deficit;split <;> grind

theorem deficit_required (x d:F)(hd:0≤d)(h:x+d≥1):deficit x≤d:=by
  unfold deficit;split <;> grind

theorem deficit_covers (x:F):1≤x+deficit x:=by
  unfold deficit;split <;> grind

def CoverColor (L:List G)(D d:G→F):Prop :=
  Simplex L d∧∀ g∈L,1≤D g+d g

/-- Exact eliminability of the decoder probability variables in the
dual syndrome-cover constraint: all deficits must fit one simplex. -/
theorem decoder_deficit_iff (L:List G)(hL:L.Nodup)(hne:L≠[])(D:G→F):
    (∃ d,CoverColor L D d)↔sumOver L (fun g=>deficit (D g))≤1:=by
  constructor
  · rintro ⟨d,hd,hcov⟩
    calc
      sumOver L (fun g=>deficit (D g))≤sumOver L d:=by
        apply sum_mono
        intro g hg;exact deficit_required _ _ (hd.1 g hg) (hcov g hg)
      _=1:=hd.2
  · intro h
    classical
    obtain ⟨g,hg⟩:∃ g:G,g∈L:=by
      cases L with
      | nil=>contradiction
      | cons x xs=>exact ⟨x,by simp⟩
    let total:=sumOver L (fun a=>deficit (D a))
    let d:G→F:=fun a=>deficit (D a)+(1-total)*concentrated g a
    have hc:=concentrated_simplex (F:=F) L hL g hg
    have ht:0≤1-total:=by grind
    have hdplus (a:G)(ha:a∈L):0≤(1-total)*concentrated g a:=
      Lean.Grind.OrderedRing.mul_nonneg ht (hc.1 a ha)
    refine ⟨d,⟨?_,?_⟩,?_⟩
    · intro a ha
      have hnon:=deficit_nonneg (D a)
      have hp:=hdplus a ha
      unfold d;grind
    · unfold d
      rw [sum_add,sum_mul_left,hc.2]
      change total+(1-total)*1=1
      grind
    · intro a ha
      have h1:=deficit_covers (D a)
      have h2:=hdplus a ha
      unfold d;grind

theorem pairwise_double_deficit (L:List G)(hL:L.Nodup)(D:G→F)
    (hn:∀ g∈L,0≤D g)
    (hpair:∀ g∈L,∀ h∈L,g≠h→1≤D g+D h):
    sumOver L (fun g=>deficit (2*D g))≤1:=by
  classical
  by_cases h:∃ g∈L,2*D g<1
  · obtain ⟨g,hg,hglt⟩:=h
    have hother (a:G)(ha:a∈L)(he:a≠g):deficit (2*D a)=0:=by
      have h1:=hpair a ha g hg he
      have h2:¬2*D a<1:=by grind
      simp [deficit,h2]
    have e:sumOver L (fun a=>deficit (2*D a))=
      sumOver L (fun a=>if a=g then deficit (2*D a) else 0):=by
      apply sum_eq_on
      intro a ha
      by_cases he:a=g
      · simp [he]
      · simp [he,hother a ha he]
    rw [e,supported_singleton_sum L hL g hg]
    exact deficit_le_one _ (by have h:=hn g hg;grind)
  · have hz:sumOver L (fun a=>deficit (2*D a))=sumOver L (fun _=>(0:F)):=by
      apply sum_eq_on
      intro a ha
      have hlt:¬2*D a<1:=fun hlt=>h ⟨a,ha,hlt⟩
      simp [deficit,hlt]
    rw [hz,sum_zero];grind

theorem doubled_cover_feasible (L:List G)(hL:L.Nodup)(hne:L≠[])(D:G→F)
    (hn:∀ g∈L,0≤D g)
    (hpair:∀ g∈L,∀ h∈L,g≠h→1≤D g+D h):
    ∃ d,CoverColor L (fun g=>2*D g) d:=
  (decoder_deficit_iff L hL hne _).mpr (pairwise_double_deficit L hL D hn hpair)

#print axioms decoder_deficit_iff
#print axioms doubled_cover_feasible
end SyndromeLP
