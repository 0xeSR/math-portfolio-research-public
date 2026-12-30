import R198ListMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198ScanMeter
open GilbertQ3 GilbertCachedDP GilbertDPBacktrack GilbertDPWork R198ListMeter
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def meterAny {α : Type} (f : α→Bool) : List α→Bool×Nat
| []=>(false,1)
| a::L =>
  if f a then (true,2)
  else let q:=meterAny f L; (q.1,q.2+2)

theorem meterAny_exact {α : Type} (f : α→Bool) (L : List α) :
    (meterAny f L).1=L.any f := by
  induction L with
  | nil=>rfl
  | cons a L ih =>
    by_cases h:f a=true <;> simp [meterAny,h,ih]

theorem meterAny_bound {α : Type} (f : α→Bool) (L : List α) :
    (meterAny f L).2≤2*L.length+1 := by
  induction L with
  | nil=>simp [meterAny]
  | cons a L ih =>
    by_cases h:f a=true <;> simp [meterAny,h] <;> omega

def meterChoice (L R : List (List Bin)) (c t : Nat) (ser : Bool) (s : ChoiceTriple) : Bool×Nat :=
  let l:=meteredRead L s.1
  let r:=meteredRead R (c-s.1)
  let a:=meterAny (fun i=>natMemB i s.2.1) l.1
  let b:=meterAny (fun i=>natMemB i s.2.2) r.1
  (decide (s.1≤c)&&a.1&&b.1&&(if ser then natTriB s.2.1 s.2.2 t else decide (s.2.1=t)&&decide (s.2.2=t)),
    l.2+r.2+a.2+b.2+8)

theorem meterChoice_exact (L R : List (List Bin)) (c t : Nat) (ser : Bool) (s : ChoiceTriple) :
    (meterChoice L R c t ser s).1=cacheChoice L R c t ser s := by
  simp [meterChoice,meterAny_exact,meteredRead_exact,cacheChoice,natContainsB]

def choiceUpper (Q C : Nat) : Nat := 2*(C+1)+4*Q+10

theorem meterChoice_bound (L R : List (List Bin)) (c t Q C : Nat) (ser : Bool) (s : ChoiceTriple)
    (hc : c≤C) (hs : s.1≤c)
    (hL : ∀ a,a≤C→(GilbertQ3.read L a).length≤Q)
    (hR : ∀ a,a≤C→(GilbertQ3.read R a).length≤Q) :
    (meterChoice L R c t ser s).2≤choiceUpper Q C := by
  let l:=meteredRead L s.1
  let r:=meteredRead R (c-s.1)
  have hl : l.2≤C+1 := Nat.le_trans (meteredRead_bound _ _) (by omega)
  have hr : r.2≤C+1 := Nat.le_trans (meteredRead_bound _ _) (by omega)
  have hL' : l.1.length≤Q := by rw [meteredRead_exact]; exact hL _ (by omega)
  have hR' : r.1.length≤Q := by rw [meteredRead_exact]; exact hR _ (by omega)
  have ha := meterAny_bound (fun i=>natMemB i s.2.1) l.1
  have hb := meterAny_bound (fun i=>natMemB i s.2.2) r.1
  change l.2+r.2+(meterAny (fun i=>natMemB i s.2.1) l.1).2+
    (meterAny (fun i=>natMemB i s.2.2) r.1).2+8≤choiceUpper Q C
  unfold choiceUpper
  omega

def meterSelect (f : ChoiceTriple→Bool×Nat) : List ChoiceTriple→Option ChoiceTriple×Nat
| []=>(none,1)
| s::L=>
  let a:=f s
  if a.1 then (some s,a.2+2)
  else let r:=meterSelect f L; (r.1,a.2+r.2+2)

theorem meterSelect_exact (f : ChoiceTriple→Bool×Nat) (L : List ChoiceTriple) :
    (meterSelect f L).1=select L (fun s=>(f s).1) := by
  induction L with
  | nil=>rfl
  | cons s L ih=>
    by_cases h:(f s).1=true <;> simp [meterSelect,select,h] at * <;> simp [ih]

theorem meterSelect_bound (f : ChoiceTriple→Bool×Nat) (L : List ChoiceTriple) (U : Nat)
    (h : ∀ s∈L,(f s).2≤U) : (meterSelect f L).2≤L.length*(U+2)+1 := by
  induction L with
  | nil=>simp [meterSelect]
  | cons s L ih=>
    have hs:=h s (by simp)
    have hR:=ih (fun a ha=>h a (by simp [ha]))
    by_cases he:(f s).1=true
    · simp [meterSelect,he,List.length_cons,Nat.add_mul]
      omega
    · simp [meterSelect,he,List.length_cons,Nat.add_mul]
      omega

def meterFlatMap {α β : Type} (f : α→List β×Nat) : List α→List β×Nat
| []=>([],1)
| a::L=>
  let p:=f a
  let q:=meterFlatMap f L
  let r:=meterAppend p.1 q.1
  (r.1,p.2+q.2+r.2+1)

theorem meterFlatMap_exact {α β : Type} (f : α→List β×Nat) (L : List α) :
    (meterFlatMap f L).1=L.flatMap (fun a=>(f a).1) := by
  induction L with
  | nil=>rfl
  | cons a L ih=>
    simp only [meterFlatMap,(meterAppend_exact _ _).1,ih,List.flatMap_cons]

theorem meterFlatMap_bound {α β : Type} (f : α→List β×Nat) (L : List α) (U B : Nat)
    (h : ∀ a∈L,(f a).2≤U ∧ (f a).1.length≤B) :
    (meterFlatMap f L).2≤L.length*(U+2*B+2)+1 := by
  induction L with
  | nil=>simp [meterFlatMap]
  | cons a L ih=>
    have ha:=h a (by simp)
    have hR:=ih (fun b hb=>h b (by simp [hb]))
    simp only [meterFlatMap,(meterAppend_exact _ _).2,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def meterSeriesRow (L R : List (List Bin)) (c t a : Nat) : List ChoiceTriple×Nat :=
  let l:=meteredRead L a
  let r:=meteredRead R (c-a)
  let pairs:=meterFlatMap (fun i=>meterMap (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2)) r.1) l.1
  (pairs.1,l.2+r.2+pairs.2+2)

theorem meterSeriesRow_exact (L R : List (List Bin)) (c t a : Nat) :
    (meterSeriesRow L R c t a).1=
      (GilbertQ3.read L a).flatMap (fun i=>(GilbertQ3.read R (c-a)).map
        (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2))) := by
  simp [meterSeriesRow,meterFlatMap_exact,(meterMap_exact _ _).1,meteredRead_exact]

def seriesRowUpper (Q C : Nat) : Nat := 2*(C+1)+Q*(4*Q+3)+3

theorem meterSeriesRow_bound (L R : List (List Bin)) (c t a Q C : Nat)
    (hc : c≤C) (ha : a≤c)
    (hL : ∀ a,a≤C→(GilbertQ3.read L a).length≤Q)
    (hR : ∀ a,a≤C→(GilbertQ3.read R a).length≤Q) :
    (meterSeriesRow L R c t a).2≤seriesRowUpper Q C ∧
    (meterSeriesRow L R c t a).1.length≤Q*Q := by
  let l:=meteredRead L a
  let r:=meteredRead R (c-a)
  let f:=fun (i : Bin)=>meterMap (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2)) r.1
  have hl : l.1.length≤Q := by rw [meteredRead_exact]; exact hL _ (by omega)
  have hr : r.1.length≤Q := by rw [meteredRead_exact]; exact hR _ (by omega)
  have hlc : l.2≤C+1 := Nat.le_trans (meteredRead_bound _ _) (by omega)
  have hrc : r.2≤C+1 := Nat.le_trans (meteredRead_bound _ _) (by omega)
  have hf : ∀ i∈l.1,(f i).2≤2*Q+1 ∧ (f i).1.length≤Q := by
    intro i hi
    dsimp [f]
    rw [(meterMap_exact _ _).1,(meterMap_exact _ _).2,List.length_map]
    omega
  have hPairs:=meterFlatMap_bound f l.1 (2*Q+1) Q hf
  have hP : (meterFlatMap f l.1).2≤Q*(4*Q+3)+1 := by
    have hh:=Nat.mul_le_mul_right (4*Q+3) hl
    have he : 2*Q+1+2*Q+2=4*Q+3 := by omega
    rw [he] at hPairs
    omega
  have hLen : (meterFlatMap f l.1).1.length≤Q*Q := by
    rw [meterFlatMap_exact]
    exact Nat.le_trans (flatMap_length_bound l.1 (fun i=>(f i).1) Q (fun i hi=>(hf i hi).2))
      (Nat.mul_le_mul_right Q hl)
  change l.2+r.2+(meterFlatMap f l.1).2+2≤seriesRowUpper Q C ∧
    (meterFlatMap f l.1).1.length≤Q*Q
  refine ⟨?_,hLen⟩
  unfold seriesRowUpper
  omega

def meterSeries (L R : List (List Bin)) (c t : Nat) : List ChoiceTriple×Nat :=
  let a:=meterFlatMap (meterSeriesRow L R c t) (List.range (c+1))
  (a.1,a.2+2*(c+1)+1)

theorem meterSeries_exact (L R : List (List Bin)) (c t : Nat) :
    (meterSeries L R c t).1=seriesCacheCandidates L R c t := by
  simp [meterSeries,meterFlatMap_exact,meterSeriesRow_exact,seriesCacheCandidates]

def seriesUpper (Q C : Nat) : Nat :=
  (C+1)*(seriesRowUpper Q C+2*(Q*Q)+2)+1+2*(C+1)+1

theorem meterSeries_bound (L R : List (List Bin)) (c t Q C : Nat)
    (hc : c≤C)
    (hL : ∀ a,a≤C→(GilbertQ3.read L a).length≤Q)
    (hR : ∀ a,a≤C→(GilbertQ3.read R a).length≤Q) :
    (meterSeries L R c t).2≤seriesUpper Q C := by
  have hh:=meterFlatMap_bound (meterSeriesRow L R c t) (List.range (c+1))
    (seriesRowUpper Q C) (Q*Q) (by
      intro a ha
      have hA:=List.mem_range.mp ha
      exact meterSeriesRow_bound L R c t a Q C hc (by omega) hL hR)
  rw [List.length_range] at hh
  have hmul:=Nat.mul_le_mul_right (seriesRowUpper Q C+2*(Q*Q)+2) (show c+1≤C+1 by omega)
  change (meterFlatMap (meterSeriesRow L R c t) (List.range (c+1))).2+2*(c+1)+1≤seriesUpper Q C
  unfold seriesUpper
  omega

def meterParallel (c t : Nat) : List ChoiceTriple×Nat :=
  let a:=meterMap (fun s=>(s,t,t)) (List.range (c+1))
  (a.1,a.2+2*(c+1)+1)

theorem meterParallel_exact (c t : Nat) :
    (meterParallel c t).1=parallelCandidates c t ∧ (meterParallel c t).2=4*(c+1)+2 := by
  simp only [meterParallel,(meterMap_exact _ _).1,(meterMap_exact _ _).2,List.length_range,parallelCandidates]
  constructor
  · trivial
  · omega

#print axioms meterAny_exact
#print axioms meterAny_bound
#print axioms meterChoice_exact
#print axioms meterChoice_bound
#print axioms meterSelect_exact
#print axioms meterSelect_bound
#print axioms meterFlatMap_exact
#print axioms meterFlatMap_bound
#print axioms meterSeriesRow_exact
#print axioms meterSeriesRow_bound
#print axioms meterSeries_exact
#print axioms meterSeries_bound
#print axioms meterParallel_exact
end R198ScanMeter

