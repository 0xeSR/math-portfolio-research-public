import R198ScanMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198RecoveryMeter
open Lean.Grind GilbertQ3 GilbertCachedDP GilbertDPBacktrack GilbertDPWork R198ListMeter R198ScanMeter
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def candidateList (ser : Bool) (L R : List (List Bin)) (c t : Nat) : List ChoiceTriple :=
  if ser then seriesCacheCandidates L R c t else parallelCandidates c t

def meterCandidates (ser : Bool) (L R : List (List Bin)) (c t : Nat) : List ChoiceTriple×Nat :=
  if ser then meterSeries L R c t else meterParallel c t

theorem meterCandidates_exact (ser : Bool) (L R : List (List Bin)) (c t : Nat) :
    (meterCandidates ser L R c t).1=candidateList ser L R c t := by
  cases ser
  · exact (meterParallel_exact c t).1
  · exact meterSeries_exact L R c t

def meterNodeSelect (ser : Bool) (L R : List (List Bin)) (c t : Nat) : Option ChoiceTriple×Nat :=
  let a:=meterCandidates ser L R c t
  let b:=meterSelect (meterChoice L R c t ser) a.1
  (b.1,a.2+b.2+1)

theorem meterNodeSelect_exact (ser : Bool) (L R : List (List Bin)) (c t : Nat) :
    (meterNodeSelect ser L R c t).1=select (candidateList ser L R c t) (cacheChoice L R c t ser) := by
  simp [meterNodeSelect,meterSelect_exact,meterCandidates_exact,meterChoice_exact]

theorem candidate_budget (ser : Bool) (L R : List (List Bin)) (c t : Nat) (s : ChoiceTriple)
    (h : s∈candidateList ser L R c t) : s.1≤c := by
  cases ser
  · change s∈parallelCandidates c t at h
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
    have he:=List.mem_range.mp ha
    omega
  · exact candidate_budget_bound L R c t s h

theorem selected_budget (ser : Bool) (L R : List (List Bin)) (c t : Nat) (s : ChoiceTriple)
    (h : (meterNodeSelect ser L R c t).1=some s) : s.1≤c := by
  rw [meterNodeSelect_exact] at h
  exact candidate_budget ser L R c t s (List.mem_of_find?_eq_some h)

def recoveryNodeUpper (N C : Nat) : Nat :=
  seriesUpper (N*(C+1)) C+4*(C+1)+2+
    (rawBound N C+(C+1))*(choiceUpper (N*(C+1)) C+2)+2

theorem metered_node_bound (_field : K) (io ser : Bool) (p q : Plan) (N C c t : Nat)
    (hc : c≤C) (hp : GilbertIntervalConnection.leaves p≤N) (hq : GilbertIntervalConnection.leaves q≤N) :
    (meterNodeSelect ser (rows (cache io C p)) (rows (cache io C q)) c t).2≤recoveryNodeUpper N C := by
  let L:=rows (cache io C p)
  let R:=rows (cache io C q)
  let Q:=N*(C+1)
  let a:=meterCandidates ser L R c t
  have hL : ∀ a,a≤C→(GilbertQ3.read L a).length≤Q := by
    intro a ha
    rw [show L=table io p C from cache_rows io C p]
    exact Nat.le_trans (row_length_bound (0:K) io p C a ha) (Nat.mul_le_mul_right _ hp)
  have hR : ∀ a,a≤C→(GilbertQ3.read R a).length≤Q := by
    intro a ha
    rw [show R=table io q C from cache_rows io C q]
    exact Nat.le_trans (row_length_bound (0:K) io q C a ha) (Nat.mul_le_mul_right _ hq)
  have hA : a.2≤seriesUpper Q C+4*(C+1)+2 := by
    cases ser
    · change (meterParallel c t).2≤_
      rw [(meterParallel_exact c t).2]
      omega
    · change (meterSeries L R c t).2≤_
      have hh:=meterSeries_bound L R c t Q C hc hL hR
      omega
  have hLen : a.1.length≤rawBound N C+(C+1) := by
    rw [meterCandidates_exact]
    cases ser
    · simp [candidateList,parallelCandidates]
      omega
    · change (seriesCacheCandidates L R c t).length≤_
      have hh:=series_candidate_bound (0:K) io p q N C c t hc hp hq
      change (seriesCacheCandidates L R c t).length≤rawBound N C at hh
      omega
  have hScan := meterSelect_bound (meterChoice L R c t ser) a.1 (choiceUpper Q C) (by
    intro s hs
    have hm : s∈candidateList ser L R c t := by
      rw [←meterCandidates_exact]
      exact hs
    exact meterChoice_bound L R c t Q C ser s hc (candidate_budget ser L R c t s hm) hL hR)
  have hScan' : (meterSelect (meterChoice L R c t ser) a.1).2≤
      (rawBound N C+(C+1))*(choiceUpper Q C+2)+1 :=
    Nat.le_trans hScan (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLen) 1)
  change a.2+(meterSelect (meterChoice L R c t ser) a.1).2+1≤recoveryNodeUpper N C
  unfold recoveryNodeUpper
  change _≤seriesUpper Q C+4*(C+1)+2+(rawBound N C+(C+1))*(choiceUpper Q C+2)+2
  omega

def meteredRecover (io : Bool) {p : Plan} : Cache p → Nat → Nat → Option Trace×Nat
| .leaf w _,c,x => (if natMemB (leafBin io w c) x then some (.leaf x) else none,5)
| .par l r _,c,x =>
  let a:=meterNodeSelect false (rows l) (rows r) c x
  match a.1 with
  | none => (none,a.2+1)
  | some s =>
    let t:=meteredRecover io l s.1 s.2.1
    let u:=meteredRecover io r (c-s.1) s.2.2
    ((do let tl←t.1; let tr←u.1; pure (Trace.par s.1 tl tr)),a.2+t.2+u.2+1)
| .ser l r _,c,x =>
  let a:=meterNodeSelect true (rows l) (rows r) c x
  match a.1 with
  | none => (none,a.2+1)
  | some s =>
    let t:=meteredRecover io l s.1 s.2.1
    let u:=meteredRecover io r (c-s.1) s.2.2
    ((do let tl←t.1; let tr←u.1; pure (Trace.ser s.1 s.2.1 s.2.2 tl tr)),a.2+t.2+u.2+1)

theorem meteredRecover_exact (io : Bool) {p : Plan} (T : Cache p) (c x : Nat) :
    (meteredRecover io T c x).1=recoverCached io T c x := by
  induction T generalizing c x with
  | leaf w R=>rfl
  | par l r R ih iq=>
    simp [meteredRecover,recoverCached,meterNodeSelect_exact,candidateList]
    cases hs:select (parallelCandidates c x) (cacheChoice (rows l) (rows r) c x false) with
    | none=>simp
    | some s=>simp [ih,iq]
  | ser l r R ih iq=>
    simp [meteredRecover,recoverCached,meterNodeSelect_exact,candidateList]
    cases hs:select (seriesCacheCandidates (rows l) (rows r) c x) (cacheChoice (rows l) (rows r) c x true) with
    | none=>simp
    | some s=>simp [ih,iq]

theorem recovery_positive (p : Plan) : 0<GilbertIntervalConnection.leaves p := by
  induction p <;> simp_all [GilbertIntervalConnection.leaves] <;> omega

theorem meteredRecover_bound (_field : K) (io : Bool) (p : Plan) (N C c x : Nat)
    (hp : GilbertIntervalConnection.leaves p≤N) (hc : c≤C) :
    (meteredRecover io (cache io C p) c x).2≤
      (2*GilbertIntervalConnection.leaves p-1)*(recoveryNodeUpper N C+6) := by
  induction p generalizing c x with
  | leaf w =>
    simp only [cache,meteredRecover,GilbertIntervalConnection.leaves]
    omega
  | par p q ih iq =>
    have hp' : GilbertIntervalConnection.leaves p≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at hp; omega
    have hq' : GilbertIntervalConnection.leaves q≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at hp; omega
    have hP := recovery_positive p
    have hQ := recovery_positive q
    let U:=recoveryNodeUpper N C+6
    have hC : (2*GilbertIntervalConnection.leaves p-1)+(2*GilbertIntervalConnection.leaves q-1)+1=
      2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1 := by omega
    have hMul : (2*GilbertIntervalConnection.leaves p-1)*U+(2*GilbertIntervalConnection.leaves q-1)*U+U=
        (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U := by
      rw [←hC,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    let l:=cache io C p
    let r:=cache io C q
    let A:=meterNodeSelect false (rows l) (rows r) c x
    have hA : A.2≤recoveryNodeUpper N C := metered_node_bound (0:K) io false p q N C c x hc hp' hq'
    change (match A.1 with
      | none => (none,A.2+1)
      | some s =>
        let t:=meteredRecover io l s.1 s.2.1
        let u:=meteredRecover io r (c-s.1) s.2.2
        ((do let tl←t.1; let tr←u.1; pure (Trace.par s.1 tl tr)),A.2+t.2+u.2+1)).2≤
        (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U
    cases hs : A.1 with
    | none =>
      change A.2+1≤_
      have hUL : A.2+1≤U := by dsimp [U];omega
      omega
    | some s =>
      change A.2+(meteredRecover io l s.1 s.2.1).2+(meteredRecover io r (c-s.1) s.2.2).2+1≤_
      have ha : s.1≤c := selected_budget false (rows l) (rows r) c x s hs
      have hL : (meteredRecover io l s.1 s.2.1).2≤(2*GilbertIntervalConnection.leaves p-1)*U :=
        ih s.1 s.2.1 hp' (by omega)
      have hR : (meteredRecover io r (c-s.1) s.2.2).2≤(2*GilbertIntervalConnection.leaves q-1)*U :=
        iq (c-s.1) s.2.2 hq' (by omega)
      have hUL : A.2+1≤U := by dsimp [U];omega
      omega
  | ser p q ih iq =>
    have hp' : GilbertIntervalConnection.leaves p≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at hp; omega
    have hq' : GilbertIntervalConnection.leaves q≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at hp; omega
    have hP := recovery_positive p
    have hQ := recovery_positive q
    let U:=recoveryNodeUpper N C+6
    have hC : (2*GilbertIntervalConnection.leaves p-1)+(2*GilbertIntervalConnection.leaves q-1)+1=
      2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1 := by omega
    have hMul : (2*GilbertIntervalConnection.leaves p-1)*U+(2*GilbertIntervalConnection.leaves q-1)*U+U=
        (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U := by
      rw [←hC,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    let l:=cache io C p
    let r:=cache io C q
    let A:=meterNodeSelect true (rows l) (rows r) c x
    have hA : A.2≤recoveryNodeUpper N C := metered_node_bound (0:K) io true p q N C c x hc hp' hq'
    change (match A.1 with
      | none => (none,A.2+1)
      | some s =>
        let t:=meteredRecover io l s.1 s.2.1
        let u:=meteredRecover io r (c-s.1) s.2.2
        ((do let tl←t.1; let tr←u.1; pure (Trace.ser s.1 s.2.1 s.2.2 tl tr)),A.2+t.2+u.2+1)).2≤
        (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U
    cases hs : A.1 with
    | none =>
      change A.2+1≤_
      have hUL : A.2+1≤U := by dsimp [U];omega
      omega
    | some s =>
      change A.2+(meteredRecover io l s.1 s.2.1).2+(meteredRecover io r (c-s.1) s.2.2).2+1≤_
      have ha : s.1≤c := selected_budget true (rows l) (rows r) c x s hs
      have hL : (meteredRecover io l s.1 s.2.1).2≤(2*GilbertIntervalConnection.leaves p-1)*U :=
        ih s.1 s.2.1 hp' (by omega)
      have hR : (meteredRecover io r (c-s.1) s.2.2).2≤(2*GilbertIntervalConnection.leaves q-1)*U :=
        iq (c-s.1) s.2.2 hq' (by omega)
      have hUL : A.2+1≤U := by dsimp [U];omega
      omega

#print axioms meterCandidates_exact
#print axioms meterNodeSelect_exact
#print axioms candidate_budget
#print axioms selected_budget
#print axioms metered_node_bound
#print axioms meteredRecover_exact
#print axioms recovery_positive
#print axioms meteredRecover_bound
end R198RecoveryMeter

