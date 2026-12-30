module

public import Vu.StubbornStructuredTwins
public import Vu.StubbornUnconditionalPrefix
public import Vu.StubbornXieLimits
public import Vu.StubbornCap90

@[expose] public section

/-! Final finite-model assembly of Vu 11.6. The complete near-atomic
analytic estimate is an actual verified theorem dependency. The only
remaining interfaces are the three precisely mirrored Xie source estimates
(replayed separately in the source's Lean version). -/
namespace Vu.StubbornVu116Assembly
open Finset Filter Classical
open scoped BigOperators Topology
open Vu.Resilience Vu.Stubborn Vu.StubbornXieModel Vu.StubbornXieLimits
open Vu.StubbornSourceGeometry Vu.StubbornStructuredTwins Vu.StubbornUnconditionalPrefix
open Vu.StubbornRoundingSlabs
noncomputable section

/-- The following three set definitions are exactly the row-indexed Boolean
source definitions; they are not surrogate exceptional events. -/
def almostConstantUnitVectors (N : ℕ) (η ρ : ℝ) : Set (Fin N→ℝ) :=
  {x | (∑ i,(x i)^2)=1 ∧ ∃ a : ℝ, (1-η)*(N:ℝ)≤
    ((univ.filter (fun i => |x i-a|≤ρ/Real.sqrt N)).card:ℝ)}

def structuredNullEvent (N : ℕ) (V : Set (Fin N→ℝ)) : Set (Fin N→Fin N→Bool) :=
  {M | ∃ x∈V, ∀ r, ∑ k,x k*realSigns (M r) k=0}

def squarePairEvent (N : ℕ) : Set (Fin N→Fin N→Bool) :=
  {M | pairCollision (fun i j => realSigns (M j) i)}

theorem structuredNull_iff (N : ℕ) (η ρ : ℝ) (M : SignArray N) :
    M∈structuredNull N η ρ ↔ M∈structuredNullEvent N (almostConstantUnitVectors N η ρ) := by
  constructor
  · intro h
    obtain ⟨x,a,hunit,ha,hker⟩ := (mem_filter.mp h).2
    refine ⟨x,⟨hunit,a,ha⟩,?_⟩
    intro r
    simpa [X,sgn,realSigns,mul_comm] using hker r
  · rintro ⟨x,⟨hunit,a,ha⟩,hker⟩
    refine mem_filter.mpr ⟨mem_univ _,x,a,hunit,ha,?_⟩
    intro r
    simpa [X,sgn,realSigns,mul_comm] using hker r

lemma actualTwinUnion_char {N : ℕ} (M : SignArray N) :
    M∈actualTwinUnion N ↔ ∃ i j : Fin N, i≠j ∧ ∃ b : Bool, ∀ r,M r i=twist b (M r j) := by
  constructor
  · intro h
    obtain ⟨t,ht,hMt⟩ := mem_biUnion.mp h
    have ht2 := (mem_powersetCard.mp (mem_product.mp ht).1).2
    obtain ⟨i,j,hij,hpair⟩ := card_eq_two.mp ht2
    rw [hpair] at hMt
    exact ⟨i,j,hij,t.2,(mem_twinEvent_pair M i j hij t.2).mp hMt⟩
  · rintro ⟨i,j,hij,b,hijM⟩
    exact mem_biUnion.mpr ⟨({i,j},b),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [hij]⟩,mem_univ _⟩,
      (mem_twinEvent_pair M i j hij b).mpr hijM⟩

/-- Actual signed columns (not possible diagonal-completion twins) are
exactly Xie's one-sided pair event. -/
theorem actualTwinUnion_iff_squarePair {N : ℕ} (M : SignArray N) :
    M∈actualTwinUnion N ↔ M∈squarePairEvent N := by
  rw [actualTwinUnion_char]
  change _ ↔ pairCollision (fun i j => realSigns (M j) i)
  constructor
  · rintro ⟨i,j,hij,b,hijM⟩
    let v := fun i j => realSigns (M j) i
    have he : v i=v j ∨ v i= -v j := by
      cases hb : b
      · left
        funext k
        change signReal (M k i)=signReal (M k j)
        rw [hijM k,signReal_twist,hb]
        rfl
      · right
        funext k
        change signReal (M k i)= -signReal (M k j)
        rw [hijM k,signReal_twist,hb]
        rfl
    rcases lt_or_gt_of_ne hij with hi|hi
    · exact ⟨i,j,hi,he⟩
    · refine ⟨j,i,hi,?_⟩
      rcases he with he|he
      · exact Or.inl he.symm
      · exact Or.inr (by change v j= -v i; rw [he,neg_neg])
  · rintro ⟨i,j,hij,he⟩
    rcases he with he|he
    · refine ⟨i,j,hij.ne,false,?_⟩
      intro k
      apply signReal_inj
      rw [signReal_twist]
      exact congrFun he k
    · refine ⟨i,j,hij.ne,true,?_⟩
      intro k
      apply signReal_inj
      rw [signReal_twist]
      exact congrFun he k

theorem structured_residual_card_eq (N : ℕ) (η ρ : ℝ) :
    (structuredNull N η ρ\actualTwinUnion N).card =
      Nat.card {M : Fin N→Fin N→Bool // M∈structuredNullEvent N (almostConstantUnitVectors N η ρ)\squarePairEvent N} := by
  have he : ∀ M : SignArray N, M∈structuredNull N η ρ\actualTwinUnion N ↔
      M∈structuredNullEvent N (almostConstantUnitVectors N η ρ)\squarePairEvent N := by
    intro M
    rw [Finset.mem_sdiff,structuredNull_iff,actualTwinUnion_iff_squarePair]
    exact (Set.mem_sdiff (s:=structuredNullEvent N (almostConstantUnitVectors N η ρ))
      (t:=squarePairEvent N) (M : Fin N→Fin N→Bool)).symm
  let E : {M // M∈structuredNull N η ρ\actualTwinUnion N} ≃
      {M : Fin N→Fin N→Bool // M∈structuredNullEvent N (almostConstantUnitVectors N η ρ)\squarePairEvent N} :=
    { toFun := fun M => ⟨M.1,(he M.1).mp M.2⟩
      invFun := fun M => ⟨M.1,(he M.1).mpr M.2⟩
      left_inv := fun M => Subtype.ext rfl
      right_inv := fun M => Subtype.ext rfl }
  rw [←Fintype.card_coe,←Nat.card_eq_fintype_card]
  exact Nat.card_congr E

/-- Exact shifted convergence of the compressible residual from the
one-sided Xie structured-minus-pair estimate. -/
theorem comp_limit_input (ν δ L η ρ a D : ℝ) (hδ : 0≤δ) (hρ : 0<ρ)
    (hη : δ+ν^2/ρ^2≤η) (ha : 0≤a) (ha1 : a<1/2)
    (input : ∀ᶠ N : ℕ in atTop,
      (Nat.card {M : Fin N→Fin N→Bool // M∈structuredNullEvent N (almostConstantUnitVectors N η ρ)\squarePairEvent N}:ℝ)/
        ((2:ℝ)^N)^N≤D*a^N+2*(N:ℝ)^4/4^N) :
    Tendsto (fun n => ((compFailure (geometry n 90 ν δ L)).card:ℝ)/prefixSize n) atTop (𝓝 0) := by
  have hpow := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤2*a by positivity) (show 2*a<1 by linarith)).comp
    (tendsto_add_atTop_nat 1)).const_mul D
  have hpoly := ((tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1)).const_mul 2
  have hz : Tendsto (fun n : ℕ => D*(2*a)^(n+1)+2*((n:ℝ)+1)^4/colSize n) atTop (𝓝 0) := by
    simpa [Function.comp_def,colSize,mul_div_assoc] using hpow.add hpoly
  apply squeeze_zero' _ _ hz
  · exact Eventually.of_forall fun n => by unfold prefixSize; positivity
  · have hshift := (tendsto_add_atTop_nat 1).eventually input
    filter_upwards [hshift] with n hx
    have hcard : (compFailure (geometry n 90 ν δ L)).card≤
        (structuredNull (n+1) η ρ\actualTwinUnion (n+1)).card := by
      apply card_le_card_of_injOn Matrix.transpose
      · intro M hM
        exact compFailure_transpose_mem ν δ L η ρ hδ hρ hη M hM
      · exact fun M _ Z _ hh => by simpa using congrArg Matrix.transpose hh
    have hcardR : ((compFailure (geometry n 90 ν δ L)).card:ℝ)≤
        ((structuredNull (n+1) η ρ\actualTwinUnion (n+1)).card:ℝ) := by
      exact_mod_cast hcard
    change (Nat.card {M : Fin (n+1)→Fin (n+1)→Bool // M∈structuredNullEvent (n+1) (almostConstantUnitVectors (n+1) η ρ)\squarePairEvent (n+1)}:ℝ)/
      ((2:ℝ)^(n+1))^(n+1)≤D*a^(n+1)+2*((n+1:ℕ):ℝ)^4/4^(n+1) at hx
    rw [←structured_residual_card_eq] at hx
    have heq : ((2:ℝ)^(n+1))^(n+1)=prefixSize n*colSize n := by
      unfold prefixSize colSize
      rw [←pow_mul,←pow_add]
      congr 1
    rw [heq] at hx
    push_cast at hx
    have hpos : 0<prefixSize n := by unfold prefixSize; positivity
    have hcol : 0<colSize n := by unfold colSize; positivity
    calc
      _ ≤ ((structuredNull (n+1) η ρ\actualTwinUnion (n+1)).card:ℝ)/prefixSize n :=
        div_le_div_of_nonneg_right hcardR hpos.le
      _ = (((structuredNull (n+1) η ρ\actualTwinUnion (n+1)).card:ℝ)/(prefixSize n*colSize n))*colSize n := by
        field_simp [hpos.ne',hcol.ne'] <;> ring
      _ ≤ (D*a^(n+1)+2*((n:ℝ)+1)^4/4^(n+1))*colSize n := mul_le_mul_of_nonneg_right hx hcol.le
      _ = _ := by
        have h4 : (4:ℝ)^(n+1)=(2:ℝ)^(n+1)*(2:ℝ)^(n+1) := by rw [←mul_pow]; norm_num
        rw [h4]
        unfold colSize
        rw [mul_pow]
        field_simp <;> ring

/-- Select small incompressibility parameters, compatible with the exact
structured source's η and ρ, independently of dimension. -/
theorem choose_parameters (η ρ : ℝ) (hη : 0<η) (hη1 : η<1) (hρ : 0<ρ) (hρ1 : ρ<1) :
    ∃ ν δ : ℝ, 0<ν ∧ ν≤1 ∧ 0<δ ∧ δ≤1 ∧ δ+ν^2/ρ^2≤η := by
  refine ⟨η*ρ/4,η/4,by positivity,?_,by positivity,by linarith,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hη1.le hρ.le]
  · have he : (η*ρ/4)^2/ρ^2=η^2/16 := by field_simp [hρ.ne'] <;> ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hη1.le hη.le]

/-- End theorem: the three quantitative statements in the Xie source,
with no remaining HSW or near-atomic estimate assumptions. -/
theorem stubborn_whp_of_xie_interfaces
    (span : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (Nat.card {v : Fin n→Fin (n+1)→Bool // ¬SignSpanGood v}:ℝ)≤(C/(n:ℝ)^99)*((2:ℝ)^(n+1))^n)
    (rect : ∃ c>(0:ℝ), ∃ C>(0:ℝ), ∀ n r : ℕ, 1≤r → r<n →
      (Nat.card {v : Fin r→Fin n→Bool // v∈rectBool n r}:ℝ)/((2:ℝ)^n)^r≤
        C*Real.exp (-c*(n:ℝ))/2^n+2*(n:ℝ)^4/4^n)
    (structured : ∃ η>(0:ℝ), η<1 ∧ ∃ ρ>(0:ℝ), ρ<1 ∧ ∃ a≥(1/4:ℝ), a<1/2 ∧
      ∃ D>(0:ℝ), ∀ᶠ N : ℕ in atTop,
      (Nat.card {M : Fin N→Fin N→Bool // M∈structuredNullEvent N (almostConstantUnitVectors N η ρ)\squarePairEvent N}:ℝ)/
        ((2:ℝ)^N)^N≤D*a^N+2*(N:ℝ)^4/4^N) :
    Tendsto failureProbability atTop (𝓝 0) := by
  obtain ⟨η,hη,hη1,ρ,hρ,hρ1,a,ha,ha1,D,hD,hstruct⟩ := structured
  obtain ⟨ν,δ,hν,hν1,hδ,hδ1,hcomp⟩ := choose_parameters η ρ hη hη1 hρ hρ1
  let L := sourceL ν δ
  have hL : 0<L := (sourceL_properties ν δ hν hδ).1
  obtain ⟨C,hC,hspan⟩ := span_limit_input span
  apply stubborn_whp_of_concrete_source_estimates90 (fun n => geometry n 90 ν δ L)
    (comp_limit_input ν δ L η ρ a D hδ.le hρ hcomp (by linarith) ha1 hstruct)
    (rect_limit_input rect) (geometry_atom_unconditional ν δ hν hν1 hδ hδ1) hC
    (K:=L+1) (by positivity) hspan
  exact Eventually.of_forall fun n => geometry_cap_le n 90 ν δ L hL.le

#print axioms actualTwinUnion_iff_squarePair
#print axioms structured_residual_card_eq
#print axioms comp_limit_input
#print axioms stubborn_whp_of_xie_interfaces
end
end Vu.StubbornVu116Assembly
