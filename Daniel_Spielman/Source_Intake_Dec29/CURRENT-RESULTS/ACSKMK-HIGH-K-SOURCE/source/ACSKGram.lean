import ACSKCoordinate
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def gramDiag (cols : List (T→ℝ)) (i : T) := (cols.map (fun c=>(c i)^2)).sum

def sourceColumn (G : Graph T) (p : T) (i:T) :=
  let d:=total (allGroups G p)
  (if i=p then d else -G.weight p i)/Real.sqrt d

theorem sourceColumn_sq (G : Graph T) (p i : T) : (sourceColumn G p i)^2=diagCol G p i := by
  have h := total_nonneg (allGroups G p) (fun g hg=>(actual_positive G p g hg).le)
  simp [sourceColumn,diagCol,div_pow,Real.sq_sqrt h]

def fullQ (cols : List (T→ℝ)) (x : T→ℝ) :=
  (cols.map (fun c => (∑ i,c i*x i)^2)).sum
theorem basis_Q (cols : List (T→ℝ)) (a : T) :
    fullQ cols (fun i=>if i=a then 1 else 0) = gramDiag cols a := by
  simp [fullQ,gramDiag,Finset.mul_sum,Finset.sum_ite_eq',mul_ite]

structure FullFactor (T : Type*) where
  graph : Graph T
  columns : List (T→ℝ)

def projection (a j:T) (s : FullFactor T) : TwoDiag T :=
 ⟨s.graph,gramDiag s.columns a,gramDiag s.columns j⟩

def fullStep (k:ℕ) (p:T) (s : FullFactor T) : Law (FullFactor T) :=
 let gs := allGroups s.graph p
 mapL (starRecord k gs) (fun z => ⟨updated s.graph p (recordFills k (total gs) z),
    sourceColumn s.graph p :: s.columns⟩)

theorem fullStep_projection (k : ℕ) (a j p : T) (s : FullFactor T) :
    mapL (fullStep k p s) (projection a j) = stepDiag k a j p (projection a j s) := by
  simp only [fullStep,stepDiag,mapL_mapL,projection]
  apply congrArg (mapL _)
  funext z
  simp [projection,Function.comp_def,gramDiag,sourceColumn_sq,add_comm]

def fullFinish (k : ℕ) (choose : FullFactor T→T) : ℕ→FullFactor T→Law (FullFactor T)
| 0,s=>pureL s
| n+1,s=>bindL (fullStep k (choose s) s) (fullFinish k choose n)

/-- All future complete matrix columns, with arbitrary adaptive selector
depending even on their entire history, obey the same deleted-coordinate
and positive-accumulation invariants. -/
theorem fullFinish_witness (k : ℕ) (a j : T) (choose : FullFactor T→T)
    (n : ℕ) (s : FullFactor T) (ha : inactive s.graph a) {t : FullFactor T × ℝ}
    (ht : t∈fullFinish k choose n s) :
    gramDiag t.1.columns a=gramDiag s.columns a ∧ gramDiag s.columns j≤gramDiag t.1.columns j := by
  induction n generalizing s t with
  | zero => simp [fullFinish,pureL] at ht;subst t;exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨b,hb,hh⟩:=List.mem_flatMap.mp ht
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hh
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hb
    have hn:=inactive_preserved k s.graph (choose s) a ha hd
    have hh:=ih _ hn hc
    constructor
    · simpa [gramDiag,sourceColumn_sq,inactive_col_zero _ _ _ ha] using hh.1
    · apply le_trans _ hh.2
      simp [gramDiag,sourceColumn_sq,diagCol_nonneg]

#print axioms basis_Q
#print axioms sourceColumn_sq
#print axioms fullStep_projection
#print axioms fullFinish_witness
end
end ACSKGraph
