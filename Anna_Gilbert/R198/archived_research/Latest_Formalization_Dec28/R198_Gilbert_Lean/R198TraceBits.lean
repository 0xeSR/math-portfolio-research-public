import GilbertDPWork
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198TraceBits
open GilbertQ3 GilbertCachedDP GilbertDPBacktrack GilbertDPSize GilbertDPWork GilbertTraceGraph
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def bits (n : Nat) : Nat := n.log2+1

theorem bits_of_power (n D : Nat) (h : n≤2^D) : bits n≤D+1 := by
  unfold bits
  by_cases hn : n=0
  · subst n; simp
  · have hp : 0<2^D := Nat.pow_pos (by decide)
    have hh : n<2^(D+1) := by rw [Nat.pow_succ]; omega
    have hl := (Nat.log2_lt hn).mpr hh
    omega

theorem actual_interval_bits (B : Nat) (p : Plan) (h : AllWeightsLe (2^B) p)
    (io : Bool) (C c : Nat) (hc : c≤C) :
    ∀ i ∈ GilbertQ3.read (rows (cache io C p)) c,
      bits i.lo≤B+GilbertIntervalConnection.leaves p+1 ∧
      bits i.hi≤B+GilbertIntervalConnection.leaves p+1 := by
  intro i hi
  have h' := numerical_bit_bound B p h io C c hc i hi
  exact ⟨bits_of_power _ _ h'.1,bits_of_power _ _ h'.2⟩

theorem all_series_candidates_bounded (io : Bool) (p q : Plan) (C c t D : Nat)
    (hc : c≤C) (hp : weightSum p≤D) (hq : weightSum q≤D) (ht : t≤D)
    (s : ChoiceTriple) (hs : s ∈ seriesCacheCandidates (rows (cache io C p)) (rows (cache io C q)) c t) :
    s.1≤c ∧ s.2.1≤D ∧ s.2.2≤D := by
  unfold seriesCacheCandidates at hs
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨i,hi,hm'⟩ := List.mem_flatMap.mp hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm'
  have ha' : a≤c := by have := List.mem_range.mp ha; omega
  have hi' := bounded_cached io p C a (by omega) i hi
  have hj' := bounded_cached io q C (c-a) (by omega) j hj
  exact ⟨ha',splitPoint_bound D i j t (Nat.le_trans hi'.1 hp) (Nat.le_trans hj'.1 hq) ht⟩

theorem parallel_candidates_bounded (c t D : Nat) (ht : t≤D) (s : ChoiceTriple)
    (hs : s∈parallelCandidates c t) : s.1≤c ∧ s.2.1≤D ∧ s.2.2≤D := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  have h := List.mem_range.mp ha
  exact ⟨by omega,ht,ht⟩

def TraceSafe (D C : Nat) : Trace → Prop
| .leaf x => x≤D
| .par a l r => a≤C ∧ TraceSafe D C l ∧ TraceSafe D C r
| .ser a u v l r => a≤C ∧ u≤D ∧ v≤D ∧ TraceSafe D C l ∧ TraceSafe D C r

theorem recover_trace_safe (_field : K) (io : Bool) (p : Plan) (C c x D : Nat)
    (hc : c≤C) (hx : x≤D) (hp : weightSum p≤D) (tr : Trace)
    (h : recoverCached io (cache io C p) c x=some tr) : TraceSafe D C tr := by
  induction p generalizing c x tr with
  | leaf w =>
    change (if natMemB (leafBin io w c) x then some (Trace.leaf x) else none)=some tr at h
    split at h
    · have he := Option.some.inj h
      subst tr; exact hx
    · contradiction
  | par p q ih iq =>
    let l := cache io C p
    let r := cache io C q
    change (do
      let s←select (parallelCandidates c x) (cacheChoice (rows l) (rows r) c x false)
      let tl←recoverCached io l s.1 s.2.1
      let tr←recoverCached io r (c-s.1) s.2.2
      pure (Trace.par s.1 tl tr))=some tr at h
    cases hs : select (parallelCandidates c x) (cacheChoice (rows l) (rows r) c x false) with
    | none => simp [hs] at h
    | some s =>
      cases hl:recoverCached io l s.1 s.2.1 with
      | none => simp [hs,hl] at h
      | some tl =>
        cases hr:recoverCached io r (c-s.1) s.2.2 with
        | none => simp [hs,hl,hr] at h
        | some tR =>
          simp [hs,hl,hr] at h
          subst tr
          have hm : s∈parallelCandidates c x := List.mem_of_find?_eq_some hs
          have hb := parallel_candidates_bounded c x D hx s hm
          change weightSum p+weightSum q≤D at hp
          exact ⟨by omega,ih s.1 s.2.1 (by omega) hb.2.1 (by omega) tl hl,
            iq (c-s.1) s.2.2 (by omega) hb.2.2 (by omega) tR hr⟩
  | ser p q ih iq =>
    let l := cache io C p
    let r := cache io C q
    change (do
      let s←select (seriesCacheCandidates (rows l) (rows r) c x) (cacheChoice (rows l) (rows r) c x true)
      let tl←recoverCached io l s.1 s.2.1
      let tr←recoverCached io r (c-s.1) s.2.2
      pure (Trace.ser s.1 s.2.1 s.2.2 tl tr))=some tr at h
    cases hs : select (seriesCacheCandidates (rows l) (rows r) c x) (cacheChoice (rows l) (rows r) c x true) with
    | none => simp [hs] at h
    | some s =>
      cases hl:recoverCached io l s.1 s.2.1 with
      | none => simp [hs,hl] at h
      | some tl =>
        cases hr:recoverCached io r (c-s.1) s.2.2 with
        | none => simp [hs,hl,hr] at h
        | some tR =>
          simp [hs,hl,hr] at h
          subst tr
          have hm : s∈seriesCacheCandidates (rows l) (rows r) c x := List.mem_of_find?_eq_some hs
          change weightSum p+weightSum q≤D at hp
          have hb := all_series_candidates_bounded io p q C c x D hc (by omega) (by omega) hx s hm
          exact ⟨by omega,hb.2.1,hb.2.2,ih s.1 s.2.1 (by omega) hb.2.1 (by omega) tl hl,
            iq (c-s.1) s.2.2 (by omega) hb.2.2 (by omega) tR hr⟩

theorem initial_trace_safe (_field : K) (io : Bool) (p : Plan) (C c : Nat) (hc : c≤C)
    (i : Bin) (hi : i∈GilbertQ3.read (rows (cache io C p)) c)
    (tr : Trace) (h : recoverCached io (cache io C p) c i.lo=some tr) :
    TraceSafe (weightSum p) C tr :=
  recover_trace_safe (0:K) io p C c i.lo (weightSum p) hc
    (bounded_cached io p C c hc i hi).1 (Nat.le_refl _) tr h

def traceData : Trace → List Nat
| .leaf x => [x]
| .par a l r => a::traceData l ++traceData r
| .ser a u v l r => a::u::v::traceData l ++traceData r

theorem trace_data_bound (D C : Nat) (tr : Trace) (h : TraceSafe D C tr) :
    ∀ n∈traceData tr, n≤max D C := by
  induction tr with
  | leaf x =>
    intro n hn
    simp [traceData] at hn
    subst n; exact Nat.le_trans h (Nat.le_max_left _ _)
  | par a l r ih iq =>
    obtain ⟨ha,hl,hr⟩ := h
    intro n hn
    simp [traceData] at hn
    rcases hn with h|h|h
    · subst n; exact Nat.le_trans ha (Nat.le_max_right _ _)
    · exact ih hl n h
    · exact iq hr n h
  | ser a u v l r ih iq =>
    obtain ⟨ha,hu,hv,hl,hr⟩ := h
    intro n hn
    simp [traceData] at hn
    rcases hn with h|h|h|h|h
    · subst n; exact Nat.le_trans ha (Nat.le_max_right _ _)
    · subst n; exact Nat.le_trans hu (Nat.le_max_left _ _)
    · subst n; exact Nat.le_trans hv (Nat.le_max_left _ _)
    · exact ih hl n h
    · exact iq hr n h

theorem weightSum_power (B : Nat) (p : Plan) (h : AllWeightsLe (2^B) p) :
    weightSum p≤2^(B+GilbertIntervalConnection.leaves p) := by
  have hW:=weightSum_le (2^B) p h
  have hN:=Nat.mul_le_mul_right (2^B) (nat_le_pow_two (GilbertIntervalConnection.leaves p))
  rw [←Nat.pow_add] at hN
  rw [Nat.add_comm]
  exact Nat.le_trans hW hN

theorem recovered_data_bits (_field : K) (B : Nat) (io : Bool) (p : Plan) (C c : Nat)
    (hW : AllWeightsLe (2^B) p) (hc : c≤C) (i : Bin)
    (hi : i∈GilbertQ3.read (rows (cache io C p)) c) (tr : Trace)
    (h : recoverCached io (cache io C p) c i.lo=some tr) :
    ∀ n∈traceData tr, bits n≤B+GilbertIntervalConnection.leaves p+C+1 := by
  intro n hn
  have ht := initial_trace_safe (0:K) io p C c hc i hi tr h
  have hN := trace_data_bound (weightSum p) C tr ht n hn
  have hP := weightSum_power B p hW
  have hC := nat_le_pow_two C
  have h1 : weightSum p≤2^(B+GilbertIntervalConnection.leaves p+C) :=
    Nat.le_trans hP (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : C≤2^(B+GilbertIntervalConnection.leaves p+C) :=
    Nat.le_trans hC (Nat.pow_le_pow_right (by decide) (by omega))
  exact bits_of_power _ _ (Nat.le_trans hN (Nat.max_le.mpr ⟨h1,h2⟩))

#print axioms bits_of_power
#print axioms actual_interval_bits
#print axioms all_series_candidates_bounded
#print axioms parallel_candidates_bounded
#print axioms recover_trace_safe
#print axioms initial_trace_safe
#print axioms trace_data_bound
#print axioms weightSum_power
#print axioms recovered_data_bits
end R198TraceBits

