module

public import Vu.StubbornInputs
public import Vu.StubbornPrefixAssembly

@[expose] public section

/-! The concrete source geometry for Vu 11.6: a genuinely selected unit
kernel normal, Euclidean sparse-distance incompressibility, exact sign
section cardinality and transpose transport from prefix probability. -/
namespace Vu.StubbornSourceGeometry
open Finset Filter Classical
open scoped BigOperators Topology
open Vu.Stubborn Vu.StubbornRoundingSlabs Vu.StubbornRoundedNet
open Vu.StubbornPrefixNet Vu.StubbornPrefixAssembly
noncomputable section

/-- The dot product with a fixed coordinate vector, as a linear functional. -/
def dotLinear {N : ℕ} (x : Fin N→ℝ) : (Fin N→ℝ)→ₗ[ℝ] ℝ :=
  ∑ i, x i • LinearMap.proj i

theorem dotLinear_apply {N : ℕ} (x y : Fin N→ℝ) :
    dotLinear x y = ∑ i, x i*y i := by
  simp [dotLinear,LinearMap.sum_apply,smul_eq_mul]

def killsMap {n : ℕ} (a : Prefix n) : Vector n→ₗ[ℝ] (Fin n→ℝ) :=
  LinearMap.pi (fun j => dotLinear (pcols a j))

/-- A unit kernel vector exists for every n-column prefix in dimension n+1,
not just the full-rank prefixes. -/
theorem unit_normal_exists {n : ℕ} (a : Prefix n) :
    ∃ x : Vector n, (∑ i,(x i)^2)=1 ∧ ∀ j, dotLinear x (pcols a j)=0 := by
  have hni : ¬Function.Injective (killsMap a) := by
    intro hi
    have hbad := LinearMap.finrank_le_finrank_of_injective hi
    simp [Module.finrank_pi_fintype] at hbad
  have hker : LinearMap.ker (killsMap a)≠⊥ :=
    fun hh => hni (LinearMap.ker_eq_bot.mp hh)
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hex : ∃ i, v i≠0 := by
    apply not_forall.mp
    intro hz
    apply hne
    funext i
    exact hz i
  obtain ⟨i,hi⟩ := hex
  have hpos : 0<∑ i,(v i)^2 := by
    apply Finset.sum_pos' (fun j _ => sq_nonneg (v j))
    exact ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  let r := Real.sqrt (∑ i,(v i)^2)
  have hr : 0<r := Real.sqrt_pos.mpr hpos
  have hr2 : r^2=∑ i,(v i)^2 := Real.sq_sqrt hpos.le
  let x := fun i => v i/r
  refine ⟨x,?_,?_⟩
  · dsimp only [x]
    simp_rw [div_pow]
    rw [←sum_div,←hr2,div_self (by positivity)]
  · intro j
    have hj : dotLinear (pcols a j) v=0 := by
      simpa [killsMap] using congr_fun (LinearMap.mem_ker.mp hv) j
    rw [dotLinear_apply] at hj ⊢
    calc
      _ = (∑ i,pcols a j i*v i)/r := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        dsimp [x]
        ring
      _ = 0 := by rw [hj,zero_div]

def unitNormal {n : ℕ} (a : Prefix n) : Vector n :=
  Classical.choose (unit_normal_exists a)

theorem unitNormal_unit {n : ℕ} (a : Prefix n) : ∑ i,(unitNormal a i)^2=1 :=
  (Classical.choose_spec (unit_normal_exists a)).1

theorem unitNormal_kills {n : ℕ} (a : Prefix n) (j : Fin n) :
    dotLinear (unitNormal a) (pcols a j)=0 :=
  (Classical.choose_spec (unit_normal_exists a)).2 j

/-- Concrete Euclidean-distance predicate, using support cap floor(δN). -/
def sparseCap (n : ℕ) (δ : ℝ) : ℕ := ⌊δ*((n:ℝ)+1)⌋₊

def geometry (n D : ℕ) (ν δ L : ℝ) : SourceGeometry n where
  normal := fun a => dotLinear (unitNormal a)
  kills := unitNormal_kills
  incomp := fun a => ∀ y : Vector n, (univ.filter (fun i => y i≠0)).card≤sparseCap n δ →
    ν^2<∑ i,(unitNormal a i-y i)^2
  cap := ⌈L*((n:ℝ)+1)^D⌉₊

/-- The complement of the exact incompressibility predicate supplies a
concrete sparse approximation, with the same δ,ν as the structured bridge. -/
theorem geometry_compressible {n D : ℕ} (ν δ L : ℝ) (hδ : 0≤δ)
    (a : Prefix n) (h : ¬(geometry n D ν δ L).incomp a) :
    ∃ y : Vector n, ((univ.filter (fun i => y i≠0)).card:ℝ)≤δ*((n:ℝ)+1) ∧
      (∑ i,(unitNormal a i-y i)^2)≤ν^2 := by
  change ¬∀ y : Vector n,(univ.filter (fun i => y i≠0)).card≤sparseCap n δ →
    ν^2<∑ i,(unitNormal a i-y i)^2 at h
  push_neg at h
  obtain ⟨y,hy,he⟩ := h
  refine ⟨y,?_,he⟩
  have hy' : ((univ.filter (fun i => y i≠0)).card:ℝ)≤(sparseCap n δ:ℝ) := by exact_mod_cast hy
  exact hy'.trans (Nat.floor_le (by positivity : 0≤δ*((n:ℝ)+1)))

theorem sparseCap_cover (n : ℕ) (δ : ℝ) : δ*((n:ℝ)+1)≤(sparseCap n δ+1:ℕ) := by
  have h := Nat.lt_floor_add_one (δ*((n:ℝ)+1))
  push_cast
  exact h.le

/-- Transpose sends original column prefixes to the finite independent-row
model used by the analytic probability theorem. -/
def transposePrefix (n : ℕ) : Prefix n ≃ SignRows n (n+1) where
  toFun a := fun j i => a i j
  invFun A := fun i j => A j i
  left_inv _ := rfl
  right_inv _ := rfl

/-- The selected functional's hit count is exactly its centered cube atom. -/
theorem geometry_hits_mass {n D : ℕ} (ν δ L : ℝ) (a : Prefix n) :
    cubeMass (fun b => X (unitNormal a) b=0) =
      ((hits (geometry n D ν δ L) a).card:ℝ)/colSize n := by
  have he : (univ.filter (fun b => X (unitNormal a) b=0)) = hits (geometry n D ν δ L) a := by
    ext b
    simp [hits,geometry,dotLinear_apply,realCol,X,sgn,signReal,mul_comm]
  rw [cubeMass_eq_subsetMass,he,subsetMass,colSize,Fintype.card_fin]

theorem atom_failure_to_bad {n D : ℕ} (ν δ L : ℝ) (a : Prefix n)
    (ha : a∈atomFailure (geometry n D ν δ L)) :
    badKernelNormal (n:=n+1) ν L (targetScale (n+1) D) (sparseCap n δ)
      (transposePrefix n a) := by
  obtain ⟨hincomp,hcard⟩ := (mem_filter.mp ha).2
  refine ⟨unitNormal a,unitNormal_unit a,hincomp,?_,?_⟩
  · intro j
    calc
      _ = dotLinear (unitNormal a) (pcols a j) := by
        rw [X,dotLinear_apply]
        apply sum_congr rfl
        intro i _
        change sgn (a i j)*unitNormal a i=unitNormal a i*signReal (a i j)
        exact mul_comm _ _
      _ = 0 := unitNormal_kills a j
  · rw [geometry_hits_mass (D:=D) ν δ L a,targetScale,colSize]
    have hcap : L*((n:ℝ)+1)^D≤((geometry n D ν δ L).cap:ℝ) := Nat.le_ceil _
    have hcardR : ((geometry n D ν δ L).cap:ℝ)<((hits (geometry n D ν δ L) a).card:ℝ) := by
      exact_mod_cast hcard
    have hgt := hcap.trans_lt hcardR
    rw [div_pow,one_pow]
    apply (lt_div_iff₀ (by positivity)).2
    convert hgt using 1
    push_cast
    field_simp

lemma rowMass_eq_card {k N : ℕ} (P : SignRows k N→Prop) :
    rowMass P = ((univ.filter P).card:ℝ)/(2:ℝ)^(k*N) := by
  unfold rowMass rowAvg
  rw [←sum_filter]
  simp

/-- The exact required atomFailure count, transported to the original
prefix space with no probabilistic convention change. -/
theorem atom_failure_of_prefix_bound {n D : ℕ} (ν δ L : ℝ)
    (hmass : rowMass (badKernelNormal (n:=n+1) ν L (targetScale (n+1) D) (sparseCap n δ))≤
      (1/4:ℝ)^(n+1)) :
    ((atomFailure (geometry n D ν δ L)).card:ℝ)/prefixSize n≤(1/4:ℝ)^(n+1) := by
  have hcard : (atomFailure (geometry n D ν δ L)).card ≤
      (univ.filter (badKernelNormal (n:=n+1) ν L (targetScale (n+1) D) (sparseCap n δ))).card := by
    apply card_le_card_of_injOn (transposePrefix n)
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,atom_failure_to_bad ν δ L a ha⟩
    · exact (transposePrefix n).injective.injOn
  have hcardR : ((atomFailure (geometry n D ν δ L)).card:ℝ)≤
      ((univ.filter (badKernelNormal (n:=n+1) ν L (targetScale (n+1) D) (sparseCap n δ))).card:ℝ) := by
    exact_mod_cast hcard
  have hden : 0<prefixSize n := by unfold prefixSize; positivity
  refine (div_le_div_of_nonneg_right hcardR hden.le).trans ?_
  rw [rowMass_eq_card] at hmass
  simpa only [prefixSize,Nat.add_sub_cancel,Nat.mul_comm] using hmass

/-- The normal cap grows by at most (L+1)N^D, including integer rounding. -/
theorem geometry_cap_le (n D : ℕ) (ν δ L : ℝ) (hL : 0≤L) :
    ((geometry n D ν δ L).cap:ℝ)≤(L+1)*((n:ℝ)+1)^D := by
  change (⌈L*((n:ℝ)+1)^D⌉₊:ℝ)≤_
  have hceil := Nat.ceil_lt_add_one (show 0≤L*((n:ℝ)+1)^D by positivity)
  have hpow : (1:ℝ)≤((n:ℝ)+1)^D := one_le_pow₀ (by linarith [show 0≤(n:ℝ) by positivity])
  nlinarith only [hceil,hpow]

/-- The exact atom input needed by the original singular-mask assembly. -/
theorem geometry_atom_tendsto (D : ℕ) (ν δ L : ℝ)
    (hmass : ∀ᶠ n in atTop, rowMass (badKernelNormal (n:=n+1) ν L (targetScale (n+1) D)
      (sparseCap n δ))≤(1/4:ℝ)^(n+1)) :
    Tendsto (fun n => ((atomFailure (geometry n D ν δ L)).card:ℝ)*colSize n/prefixSize n)
      atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  apply squeeze_zero' _ _ hz
  · exact .of_forall (fun n => by unfold prefixSize colSize; positivity)
  · filter_upwards [hmass] with n hn
    have h := atom_failure_of_prefix_bound ν δ L hn
    calc
      _ = (((atomFailure (geometry n D ν δ L)).card:ℝ)/prefixSize n)*colSize n := by ring
      _ ≤ (1/4:ℝ)^(n+1)*colSize n := mul_le_mul_of_nonneg_right h (by unfold colSize; positivity)
      _ = _ := by unfold colSize; rw [←mul_pow]; norm_num

#print axioms unit_normal_exists
#print axioms geometry_compressible
#print axioms geometry_hits_mass
#print axioms atom_failure_of_prefix_bound
#print axioms geometry_cap_le
#print axioms geometry_atom_tendsto
end
end Vu.StubbornSourceGeometry
