module

public import Vu.StubbornSourceGeometry
public import Vu.StubbornStructuredBridge

@[expose] public section

/-! Exact signed-column twin union subtraction (not the diagonal-stable
possible-twin event). All overlapping-pair cardinalities and the
Bonferroni lower bound are finite combinatorial conclusions. -/
namespace Vu.StubbornStructuredTwins
open Finset Classical Filter
open scoped BigOperators Topology
open Vu.Resilience Vu.Stubborn Vu.StubbornSourceGeometry
open Vu.StubbornRoundingSlabs
noncomputable section

def twinEvent {N : ℕ} (S : Finset (Fin N)) (b : Bool) : Finset (SignArray N) :=
  univ.filter (fun M => ∀ i∈S,∀ j∈S,i≠j → ∀ r, M r i=twist b (M r j))

lemma mem_twinEvent_pair {N : ℕ} (M : SignArray N) (i j : Fin N) (hij : i≠j) (b : Bool) :
    M∈twinEvent {i,j} b ↔ ∀r,M r i=twist b (M r j) := by
  simp only [twinEvent,mem_filter,mem_univ,true_and]
  constructor
  · intro h r
    exact h i (by simp) j (by simp) hij r
  · intro h u hu v hv huv r
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · contradiction
    · exact h r
    · simpa using (congrArg (twist b) (h r)).symm
    · contradiction

/-- Exactly two to N(N-1) sign matrices for one prescribed signed twin. -/
theorem twinEvent_card {N : ℕ} (S : Finset (Fin N)) (hS : S.card=2) (b : Bool) :
    (twinEvent S b).card=2^(N*(N-1)) := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hS
  let Q := {c : Fin N // c≠i}
  let decode := fun (x : Fin N→Q→Bool) (r c : Fin N) =>
    if hc : c=i then twist b (x r ⟨j,hij.symm⟩) else x r ⟨c,hc⟩
  let e : {M // M∈twinEvent {i,j} b} ≃ (Fin N→Q→Bool) :=
    { toFun := fun M r c => M.1 r c.1
      invFun := fun x => ⟨decode x,(mem_twinEvent_pair _ i j hij b).mpr (fun r => by simp [decode,hij.symm])⟩
      left_inv := by
        intro M
        apply Subtype.ext
        funext r c
        by_cases hc : c=i
        · subst c
          simpa [decode] using ((mem_twinEvent_pair _ i j hij b).mp M.2 r).symm
        · simp [decode,hc]
      right_inv := by intro x; funext r c; simp [decode,c.2] }
  have hQ : Fintype.card Q=N-1 := by simp [Q,Fintype.card_subtype_compl]
  have h := Fintype.card_congr e
  simpa [hQ,←Nat.pow_mul,Nat.mul_comm] using h

lemma exists_other {N : ℕ} (S : Finset (Fin N)) (hS : S.card=2) (u : Fin N) :
    ∃ i∈S,i≠u := by
  by_contra! h
  have hsub : S⊆{u} := fun i hi => by simpa using h i hi
  have hc := card_le_card hsub
  simp [hS] at hc

/-- Distinct 2-sets have a private coordinate on each side. This lets us
remove exactly two free columns even when the constraints meet at a vertex. -/
lemma private_coords {N : ℕ} (S T : Finset (Fin N)) (hS : S.card=2) (hT : T.card=2) (hne : S≠T) :
    ∃ u∈S, u∉T ∧ ∃ v∈T,v∉S := by
  have hST : ¬S⊆T := fun h => hne (eq_of_subset_of_card_le h (by rw [hS,hT]))
  have hTS : ¬T⊆S := fun h => hne (eq_of_subset_of_card_le h (by rw [hS,hT])).symm
  obtain ⟨u,huS,huT⟩ := not_subset.mp hST
  obtain ⟨v,hvT,hvS⟩ := not_subset.mp hTS
  exact ⟨u,huS,huT,v,hvT,hvS⟩

/-- Any two distinct signed-pair events intersect in at most 2^(N(N-2))
matrices; contradictory signs on one pair have empty intersection. -/
theorem twinEvent_inter_le {N : ℕ} (S T : Finset (Fin N)) (hS : S.card=2) (hT : T.card=2)
    (b c : Bool) (hne : (S,b)≠(T,c)) :
    (twinEvent S b ∩ twinEvent T c).card≤2^(N*(N-2)) := by
  by_cases hST : S=T
  · subst T
    have hbc : b≠c := fun hh => hne (by rw [hh])
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hS
    have hempty : twinEvent {i,j} b ∩ twinEvent {i,j} c=∅ := by
      apply eq_empty_of_forall_notMem
      intro M hM
      obtain ⟨hb,hc⟩ := mem_inter.mp hM
      have h1 := (mem_twinEvent_pair M i j hij b).mp hb i
      have h2 := (mem_twinEvent_pair M i j hij c).mp hc i
      cases b <;> cases c <;> cases hm : M i j <;> simp_all [twist]
    rw [hempty,card_empty]
    exact Nat.zero_le _
  · obtain ⟨u,huS,huT,v,hvT,hvS⟩ := private_coords S T hS hT hST
    have huv : u≠v := fun h => huT (h.symm ▸ hvT)
    obtain ⟨i,hiS,hiu⟩ := exists_other S hS u
    obtain ⟨j,hjT,hjv⟩ := exists_other T hT v
    have hiv : i≠v := fun h => hvS (h ▸ hiS)
    have hju : j≠u := fun h => huT (h ▸ hjT)
    let Q := {a : Fin N // a∉({u,v}:Finset (Fin N))}
    let f := fun (M : SignArray N) (r : Fin N) (a : Q) => M r a.1
    have hinj : Set.InjOn f ↑(twinEvent S b ∩ twinEvent T c) := by
      intro M hM Z hZ hEq
      have hMr := mem_inter.mp hM
      have hZr := mem_inter.mp hZ
      have hM1 := (mem_filter.mp hMr.1).2 u huS i hiS hiu.symm
      have hM2 := (mem_filter.mp hMr.2).2 v hvT j hjT hjv.symm
      have hZ1 := (mem_filter.mp hZr.1).2 u huS i hiS hiu.symm
      have hZ2 := (mem_filter.mp hZr.2).2 v hvT j hjT hjv.symm
      have hrest : ∀ r a,a≠u → a≠v → M r a=Z r a := by
        intro r a hau hav
        exact congr_fun (congr_fun hEq r) (⟨a,by simp [hau,hav]⟩:Q)
      funext r a
      by_cases hau : a=u
      · subst a
        rw [hM1 r,hZ1 r,hrest r i hiu hiv]
      by_cases hav : a=v
      · subst a
        rw [hM2 r,hZ2 r,hrest r j hju hjv]
      exact hrest r a hau hav
    have hcount := card_le_card_of_injOn f (fun A _ => mem_univ (f A)) hinj
    have hQ : Fintype.card Q=N-2 := by
      change Fintype.card {a : Fin N // ¬a∈({u,v}:Finset (Fin N))}=N-2
      rw [Fintype.card_subtype_compl,Fintype.card_fin]
      have hpair : Fintype.card {a : Fin N // a∈({u,v}:Finset (Fin N))}=2 := by
        rw [Fintype.card_coe]
        simp [huv]
      rw [hpair]
    simpa [hQ,←Nat.pow_mul,Nat.mul_comm] using hcount

/-- Coarse second-order Bonferroni with a uniform pairwise overlap bound.
The square coefficient, rather than choose 2, suffices for the exponential
remainder and simplifies the exact finite arithmetic. -/
theorem union_lower {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (E : α→Finset β) (B : ℕ)
    (hI : ∀ i∈P,∀ j∈P,i≠j → (E i ∩ E j).card≤B) :
    (∑ i∈P,(E i).card)≤(P.biUnion E).card+P.card^2*B := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hprev := ih (fun i hi j hj hne => hI i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)
    have hinc : (E a∩S.biUnion E) ⊆ S.biUnion (fun j => E a∩E j) := by
      intro x hx
      obtain ⟨hxa,hxS⟩ := mem_inter.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hxS
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hxa,hxj⟩⟩
    have hInt : (E a∩S.biUnion E).card≤S.card*B := by
      calc
        _ ≤ (S.biUnion (fun j => E a∩E j)).card := card_le_card hinc
        _ ≤ ∑ j∈S,(E a∩E j).card := card_biUnion_le
        _ ≤ ∑ _∈S,B := sum_le_sum (fun j hj => hI a (mem_insert_self _ _) j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj ha).symm)
        _ = _ := by simp
    have heq := card_inter_add_card_union (E a) (S.biUnion E)
    rw [sum_insert ha,biUnion_insert,card_insert_of_notMem ha]
    have hpoly : (S.card+1)^2*B = S.card^2*B+(S.card*B+S.card*B+B) := by ring
    rw [hpoly]
    omega

def twinIndex (N : ℕ) : Finset (Finset (Fin N) × Bool) :=
  (powersetCard 2 (univ : Finset (Fin N))).product univ

def actualTwinUnion (N : ℕ) : Finset (SignArray N) :=
  (twinIndex N).biUnion (fun t => twinEvent t.1 t.2)

theorem twinIndex_card (N : ℕ) : (twinIndex N).card=2*N.choose 2 := by
  simp [twinIndex,card_powersetCard,Nat.mul_comm]

theorem actualTwinUnion_lower (N : ℕ) :
    (2*N.choose 2)*2^(N*(N-1))≤(actualTwinUnion N).card+(2*N.choose 2)^2*2^(N*(N-2)) := by
  have hs : ∀ t∈twinIndex N,t.1.card=2 := by
    intro t ht
    exact (mem_powersetCard.mp (mem_product.mp ht).1).2
  have h := union_lower (twinIndex N) (fun t => twinEvent t.1 t.2) (2^(N*(N-2)))
    (fun i hi j hj hne => twinEvent_inter_le i.1 j.1 (hs i hi) (hs j hj) i.2 j.2 hne)
  have he : (∑ t∈twinIndex N,(twinEvent t.1 t.2).card)=(2*N.choose 2)*2^(N*(N-1)) := by
    calc
      _ = ∑ _∈twinIndex N,2^(N*(N-1)) := sum_congr rfl (fun t ht => twinEvent_card t.1 (hs t ht) t.2)
      _ = _ := by simp [twinIndex_card]
  rwa [he,twinIndex_card] at h

/-- The exact almost-constant right-kernel event, with a free center. -/
def structuredNull (N : ℕ) (η ρ : ℝ) : Finset (SignArray N) :=
  univ.filter (fun M => ∃ x : Fin N→ℝ, ∃ a : ℝ,
    (∑ i,(x i)^2)=1 ∧ (1-η)*(N:ℝ)≤((univ.filter (fun i => |x i-a|≤ρ/Real.sqrt N)).card:ℝ) ∧
      ∀ r, X x (M r)=0)

/-- Every actual column-twin matrix is in the structured right-null event:
a two-supported unit kernel vector, with common center zero. -/
theorem actualTwinUnion_structured {N : ℕ} (η ρ : ℝ) (hη : 2≤η*N) (hρ : 0≤ρ) :
    actualTwinUnion N ⊆ structuredNull N η ρ := by
  intro M hM
  obtain ⟨t,ht,hMt⟩ := mem_biUnion.mp hM
  have ht2 := (mem_powersetCard.mp (mem_product.mp ht).1).2
  obtain ⟨i,j,hij,hpair⟩ := card_eq_two.mp ht2
  rw [hpair] at hMt
  have hpairM := (mem_twinEvent_pair M i j hij t.2).mp hMt
  let σ : ℝ := if t.2 then -1 else 1
  have hσ : σ^2=1 := by dsimp [σ]; split <;> norm_num
  let a := Real.sqrt (1/2:ℝ)
  have ha2 : a^2=1/2 := Real.sq_sqrt (by norm_num)
  let x := fun k : Fin N => if k=i then a else if k=j then -σ*a else 0
  have hsum (f : Fin N→ℝ) : ∑ k,f k*x k = f i*a+f j*(-σ*a) := by
    calc
      _ = (∑ k,if k=i then f k*a else 0)+(∑ k,if k=j then f k*(-σ*a) else 0) := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro k _
        by_cases hi : k=i
        · subst k; simp [x,hij]
        by_cases hj : k=j
        · subst k; simp [x,hij.symm]
        · simp [x,hi,hj]
      _ = _ := by simp
  have hunit : ∑ k,(x k)^2=1 := by
    simp_rw [pow_two]
    rw [hsum x]
    calc
      _ = a^2+σ^2*a^2 := by simp [x,hij,hij.symm]; ring
      _ = 1 := by rw [hσ,ha2]; norm_num
  have hker : ∀ r, X x (M r)=0 := by
    intro r
    rw [X,hsum]
    have hsign : sgn (M r i)=σ*sgn (M r j) := by
      rw [hpairM r]
      dsimp [σ]
      cases t.2 <;> cases M r j <;> norm_num [sgn,twist]
    rw [hsign]
    ring
  let Q := (univ : Finset (Fin N))\{i,j}
  have hQ : Q.card=N-2 := by simp [Q,card_sdiff,subset_univ,hij]
  have hsub : Q⊆univ.filter (fun k => |x k-0|≤ρ/Real.sqrt N) := by
    intro k hk
    have hnot : k≠i ∧ k≠j := by simpa [Q] using hk
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp [x,hnot.1,hnot.2]
    positivity
  have hN2 : 2≤N := by
    have hc := card_le_univ ({i,j}:Finset (Fin N))
    simpa [hij] using hc
  have hcard : (N:ℝ)-2≤((univ.filter (fun k => |x k-0|≤ρ/Real.sqrt N)).card:ℝ) := by
    have hc : (Q.card:ℝ)≤((univ.filter (fun k => |x k-0|≤ρ/Real.sqrt N)).card:ℝ) := by
      exact_mod_cast card_le_card hsub
    rwa [hQ,Nat.cast_sub hN2] at hc
  apply mem_filter.mpr
  refine ⟨mem_univ _,x,0,hunit,?_,hker⟩
  nlinarith only [hη,hcard]

/-- Actual column twins of the transpose are diagonal-stable row obstructions. -/
theorem actualTwinUnion_rowPoss_transpose {N : ℕ} (M : SignArray N) (hM : M∈actualTwinUnion N) :
    M.transpose∈rowPoss N := by
  obtain ⟨t,ht,hMt⟩ := mem_biUnion.mp hM
  have ht2 := (mem_powersetCard.mp (mem_product.mp ht).1).2
  obtain ⟨i,j,hij,hpair⟩ := card_eq_two.mp ht2
  rw [hpair] at hMt
  have hpairM := (mem_twinEvent_pair M i j hij t.2).mp hMt
  exact mem_filter.mpr ⟨mem_univ _,i,j,hij,t.2,fun r _ _ => hpairM r⟩

/-- A selected compressible left kernel of the full matrix produces an
almost-constant right kernel in its transpose. Non-pair-stability excludes
all actual column-twin matrices of the latter. -/
theorem compFailure_transpose_mem {n D : ℕ} (ν δ L η ρ : ℝ)
    (hδ : 0≤δ) (hρ : 0<ρ) (hη : δ+ν^2/ρ^2≤η)
    (M : SignArray (n+1)) (hM : M∈compFailure (geometry n D ν δ L)) :
    M.transpose∈structuredNull (n+1) η ρ \ actualTwinUnion (n+1) := by
  obtain ⟨hres,hfull,hncomp⟩ := mem_filter.mp hM
  obtain ⟨hdet,hnstable⟩ := mem_sdiff.mp hres
  let x := unitNormal (pref M)
  obtain ⟨v,hvs,hve⟩ := geometry_compressible ν δ L hδ (pref M) hncomp
  have hbig := Vu.StubbornStructuredBridge.compressible_count (show 0<n+1 by omega)
    x v hρ (by simpa using hvs) hve
  let B := univ.filter (fun i => ρ/Real.sqrt (n+1:ℕ)≤|x i|)
  let S := univ.filter (fun i => |x i-0|≤ρ/Real.sqrt (n+1:ℕ))
  have hsub : univ\B⊆S := by
    intro i hi
    have hsmall : |x i|<ρ/Real.sqrt (n+1:ℕ) := by
      simpa [B,not_le] using (mem_sdiff.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa using hsmall.le⟩
  have hs : (1-η)*((n+1:ℕ):ℝ)≤(S.card:ℝ) := by
    have hcard := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hcard
    have hBC : B.card≤n+1 := by simpa using card_le_univ B
    have hcR : ((n+1:ℕ):ℝ)-(B.card:ℝ)≤(S.card:ℝ) := by
      rw [←Nat.cast_sub hBC]
      exact_mod_cast hcard
    change (B.card:ℝ)≤(δ+ν^2/ρ^2)*((n+1:ℕ):ℝ) at hbig
    nlinarith only [hcR,hbig,mul_le_mul_of_nonneg_right hη (by positivity : 0≤((n+1:ℕ):ℝ))]
  have hk : ∀ r, X x (M.transpose r)=0 := by
    intro r
    refine Fin.lastCases ?_ (fun j => ?_) r
    · have hlast := last_hit (geometry n D ν δ L) M hfull hdet
      have hnormal := (mem_filter.mp hlast).2
      calc
        _ = dotLinear x (realCol (fun i => M i (Fin.last n))) := by
          rw [X,dotLinear_apply]
          apply sum_congr rfl
          intro i _
          change sgn (M i (Fin.last n))*x i=x i*signReal (M i (Fin.last n))
          exact mul_comm _ _
        _ = 0 := hnormal
    · have hnormal := unitNormal_kills (pref M) j
      calc
        _ = dotLinear x (pcols (pref M) j) := by
          rw [X,dotLinear_apply]
          apply sum_congr rfl
          intro i _
          change sgn (M i j.castSucc)*x i=x i*signReal (M i j.castSucc)
          exact mul_comm _ _
        _ = 0 := hnormal
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,x,0,unitNormal_unit (pref M),hs,hk⟩,?_⟩
  intro ht
  have hh := actualTwinUnion_rowPoss_transpose _ ht
  exact hnstable ((mem_pairStable M).mpr (Or.inl (by simpa using hh)))

/-- Finite subtraction from the external structured-null count. The leading
term 2*choose(N,2)*2^(N(N-1)) is canceled exactly, leaving only its error
and the explicit second-order twin-overlap correction. -/
theorem compFailure_of_structured_count {n D : ℕ} (ν δ L η ρ E : ℝ)
    (hδ : 0≤δ) (hρ : 0<ρ) (hη : δ+ν^2/ρ^2≤η) (hηN : 2≤η*((n:ℝ)+1))
    (hX : ((structuredNull (n+1) η ρ).card:ℝ)≤
      (2*(Nat.choose (n+1) 2):ℕ)*(2:ℝ)^((n+1)*n)+E) :
    ((compFailure (geometry n D ν δ L)).card:ℝ)≤
      E+((2*(Nat.choose (n+1) 2):ℕ):ℝ)^2*(2:ℝ)^((n+1)*(n+1-2)) := by
  let S := structuredNull (n+1) η ρ
  let T := actualTwinUnion (n+1)
  have hsub : T⊆S := actualTwinUnion_structured η ρ (by simpa using hηN) hρ.le
  have hinj : (compFailure (geometry n D ν δ L)).card≤(S\T).card := by
    apply card_le_card_of_injOn Matrix.transpose
    · intro M hM
      exact compFailure_transpose_mem ν δ L η ρ hδ hρ hη M hM
    · exact fun M _ Z _ h => by simpa using congrArg Matrix.transpose h
  have hcard : (S\T).card+T.card=S.card := card_sdiff_add_card_eq_card hsub
  have hcardR : ((S\T).card:ℝ)+(T.card:ℝ)=(S.card:ℝ) := by exact_mod_cast hcard
  have hcompR : ((compFailure (geometry n D ν δ L)).card:ℝ)≤((S\T).card:ℝ) := by exact_mod_cast hinj
  have htw := actualTwinUnion_lower (n+1)
  have htwR : ((2*(Nat.choose (n+1) 2):ℕ):ℝ)*(2:ℝ)^((n+1)*n) ≤
      (T.card:ℝ)+((2*(Nat.choose (n+1) 2):ℕ):ℝ)^2*(2:ℝ)^((n+1)*(n+1-2)) := by
    exact_mod_cast htw
  change (S.card:ℝ)≤_ at hX
  linarith only [hX,hcardR,hcompR,htwR]

#print axioms actualTwinUnion_structured
#print axioms actualTwinUnion_rowPoss_transpose
#print axioms compFailure_transpose_mem
#print axioms compFailure_of_structured_count

#print axioms twinEvent_card
#print axioms twinEvent_inter_le
#print axioms union_lower
#print axioms actualTwinUnion_lower
end
end Vu.StubbornStructuredTwins
