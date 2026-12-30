import R198TraceBits
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198Storage
open Lean.Grind GilbertQ3 GilbertCachedDP GilbertDPBacktrack GilbertDPWork R198TraceBits
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def intervalRecords : List (List Bin)→Nat
| []=>0
| r::rs=>r.length+intervalRecords rs

theorem actual_record_sum (L : List (List Bin)) :
    ((List.range L.length).map fun c=>(GilbertQ3.read L c).length).sum=intervalRecords L := by
  induction L with
  | nil=>rfl
  | cons r rs ih=>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
    change r.length+((List.range rs.length).map fun c=>(GilbertQ3.read rs c).length).sum=
      r.length+intervalRecords rs
    rw [ih]

theorem retained_record_bound (_field : K) (io : Bool) (C : Nat) (p : Plan) :
    intervalRecords (rows (cache io C p))≤GilbertIntervalConnection.leaves p*(C+1) := by
  rw [←actual_record_sum,cache_rows,GilbertOptimalRepair.table_length]
  exact GilbertIntervalConnection.literal_record_bound io p C (0:K)

def cacheCells {p : Plan} : Cache p→Nat
| .leaf _ R=>1+R.length+intervalRecords R
| .par l r R=>cacheCells l+cacheCells r+1+R.length+intervalRecords R
| .ser l r R=>cacheCells l+cacheCells r+1+R.length+intervalRecords R

def cellUpper (N C : Nat) : Nat := 1+(C+1)+N*(C+1)

theorem cache_cell_bound (_field : K) (io : Bool) (C N : Nat) (p : Plan)
    (hp : GilbertIntervalConnection.leaves p≤N) :
    cacheCells (cache io C p)≤(2*GilbertIntervalConnection.leaves p-1)*cellUpper N C := by
  have pos : ∀p : Plan,0<GilbertIntervalConnection.leaves p := by
    intro q; induction q <;> simp_all [GilbertIntervalConnection.leaves] <;> omega
  have own : ∀ q : Plan,GilbertIntervalConnection.leaves q≤N →
      1+(rows (cache io C q)).length+intervalRecords (rows (cache io C q))≤cellUpper N C := by
    intro q hq
    have hR:=retained_record_bound (0:K) io C q
    have hLen : (rows (cache io C q)).length=C+1 := by rw [cache_rows,GilbertOptimalRepair.table_length]
    have hN := Nat.mul_le_mul_right (C+1) hq
    unfold cellUpper
    omega
  induction p with
  | leaf w =>
    change 1+(rows (cache io C (.leaf w))).length+intervalRecords (rows (cache io C (.leaf w)))≤_
    simpa [GilbertIntervalConnection.leaves] using own (.leaf w) hp
  | par p q ih iq =>
    have hp' : GilbertIntervalConnection.leaves p≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at hp; omega
    have hq' : GilbertIntervalConnection.leaves q≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at hp; omega
    have hL := ih hp'
    have hQ := iq hq'
    have hPPos:=pos p
    have hQPos:=pos q
    have hEq:(2*GilbertIntervalConnection.leaves p-1)+(2*GilbertIntervalConnection.leaves q-1)+1=
      2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1 := by omega
    have hMul:(2*GilbertIntervalConnection.leaves p-1)*cellUpper N C+
      (2*GilbertIntervalConnection.leaves q-1)*cellUpper N C+cellUpper N C=
      (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*cellUpper N C := by
      rw [←hEq,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    let L:=rows (cache io C (.par p q))
    have hOwn' : 1+L.length+intervalRecords L≤cellUpper N C  := own (.par p q) hp
    change cacheCells (cache io C p)+cacheCells (cache io C q)+1+L.length+intervalRecords L≤
      (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*cellUpper N C
    calc
      _ = cacheCells (cache io C p)+cacheCells (cache io C q)+(1+L.length+intervalRecords L) := by omega
      _ ≤ (2*GilbertIntervalConnection.leaves p-1)*cellUpper N C+
            (2*GilbertIntervalConnection.leaves q-1)*cellUpper N C+cellUpper N C :=
          Nat.add_le_add (Nat.add_le_add hL hQ) hOwn'
      _ = _ := hMul
  | ser p q ih iq =>
    have hp' : GilbertIntervalConnection.leaves p≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at hp; omega
    have hq' : GilbertIntervalConnection.leaves q≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at hp; omega
    have hL := ih hp'
    have hQ := iq hq'
    have hPPos:=pos p
    have hQPos:=pos q
    have hEq:(2*GilbertIntervalConnection.leaves p-1)+(2*GilbertIntervalConnection.leaves q-1)+1=
      2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1 := by omega
    have hMul:(2*GilbertIntervalConnection.leaves p-1)*cellUpper N C+
      (2*GilbertIntervalConnection.leaves q-1)*cellUpper N C+cellUpper N C=
      (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*cellUpper N C := by
      rw [←hEq,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    let L:=rows (cache io C (.ser p q))
    have hOwn' : 1+L.length+intervalRecords L≤cellUpper N C := own (.ser p q) hp
    change cacheCells (cache io C p)+cacheCells (cache io C q)+1+L.length+intervalRecords L≤
      (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*cellUpper N C
    calc
      _ = cacheCells (cache io C p)+cacheCells (cache io C q)+(1+L.length+intervalRecords L) := by omega
      _ ≤ (2*GilbertIntervalConnection.leaves p-1)*cellUpper N C+
            (2*GilbertIntervalConnection.leaves q-1)*cellUpper N C+cellUpper N C :=
          Nat.add_le_add (Nat.add_le_add hL hQ) hOwn'
      _ = _ := hMul

theorem trace_field_count (tr : Trace) : (traceData tr).length≤3*traceNodes tr := by
  induction tr with
  | leaf x => simp [traceData,traceNodes]
  | par a l r ih iq =>
    simp only [traceData,traceNodes,List.length_cons,List.length_append]
    omega
  | ser a u v l r ih iq =>
    simp only [traceData,traceNodes,List.length_cons,List.length_append]
    omega

def totalBits (L : List Nat) : Nat := (L.map bits).sum

theorem trace_storage_bits (_field : K) (B : Nat) (io : Bool) (p : Plan) (C c : Nat)
    (hW : GilbertDPSize.AllWeightsLe (2^B) p) (hc : c≤C) (i : Bin)
    (hi : i∈GilbertQ3.read (rows (cache io C p)) c) (tr : Trace)
    (h : recoverCached io (cache io C p) c i.lo=some tr) :
    totalBits (traceData tr)≤
      (3*(2*GilbertIntervalConnection.leaves p-1))*(B+GilbertIntervalConnection.leaves p+C+1) := by
  have hTrace:=recoverCached_sound (0:K) io p C c i.lo hc tr h
  have hSize:=trace_size io p c i.lo tr hTrace
  have hFields:=trace_field_count tr
  rw [hSize] at hFields
  have hs:=sum_le_length_mul ((traceData tr).map bits) (B+GilbertIntervalConnection.leaves p+C+1) (by
    intro n hn
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hn
    exact recovered_data_bits (0:K) B io p C c hW hc i hi tr h x hx)
  rw [List.length_map] at hs
  exact Nat.le_trans hs (Nat.mul_le_mul_right _ hFields)

#print axioms actual_record_sum
#print axioms retained_record_bound
#print axioms cache_cell_bound
#print axioms trace_field_count
#print axioms trace_storage_bits
end R198Storage

