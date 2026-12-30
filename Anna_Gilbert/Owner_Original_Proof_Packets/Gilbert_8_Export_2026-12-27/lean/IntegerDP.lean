import IntegerBands
import TaggedNet
/-! Strict bottom-up tables. A child table is built once per subtree. -/
namespace Gilbert.IntegerDP
open Gilbert.IntegerBands Gilbert.TaggedNet Gilbert.IntervalExistence
open Gilbert.IntervalProgram Gilbert.MergeIntervals Gilbert.EndpointSize

variable {V : Type*} [DecidableEq V]
abbrev Table := List Row
def read (t : Table) (c : ℕ) : Row := t[c]?.getD []

def raw (op : Bin → Bin → Bin) (p q : Table) (c : ℕ) : Row :=
  (List.range (c+1)).flatMap fun i =>
    (read p i).flatMap fun a => (read q (c-i)).map fun b => op a b

def make (op : Bin → Bin → Bin) (M : ℕ) (p q : Table) :=
  (List.range M).map fun c => tidy (raw op p q c)

def leafBin (io : Bool) (w : ℕ) (c : ℕ) : Bin :=
  if w = 0 then ⟨0,0,true,le_rfl⟩
  else if c = 0 then ⟨w,w,false,by omega⟩
  else if io then ⟨w,0,true,by omega⟩ else ⟨0,0,true,le_rfl⟩

def tab (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ) : TaggedNet.Tree V → Table
  | .tip a b =>
    let v := if s(a,b) ∈ D then w s(a,b) else 0
    (List.range M).map fun c => [leafBin io v c]
  | .par p q => make both M (tab D w io M p) (tab D w io M q)
  | .ser p q => make joinBin M (tab D w io M p) (tab D w io M q)

lemma lookup {M c : ℕ} (hc : c < M) (f : ℕ → Row) :
    read ((List.range M).map f) c = f c := by
  simp [read,hc]

lemma raw_iff (op : Bin → Bin → Bin) (p q : Table) (c : ℕ) (x : ℝ) :
    Contains (raw op p q c) x ↔ ∃ i ≤ c, ∃ a ∈ read p i, ∃ b ∈ read q (c-i), Mem (band (op a b)) x := by
  unfold Contains raw
  simp only [List.mem_flatMap,List.mem_map,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,⟨i,h,a,r,b,s,rfl⟩,z⟩
    exact ⟨i,h,a,r,b,s,z⟩
  · rintro ⟨i,h,a,r,b,s,z⟩
    exact ⟨_,⟨i,h,a,r,b,s,rfl⟩,z⟩

def Implements (M : ℕ) (p : Table) (f : ℕ → Family) :=
  ∀ c < M, SortedOut (read p c) ∧ ∀ x, Contains (read p c) x ↔ Hits (f c) x

variable {M : ℕ} {p q : Table} {f g : ℕ → Family}

lemma parallel (a : Implements M p f) (b : Implements M q g) :
    Implements M (make both M p q) (combine meet f g) := by
  intro c h
  unfold make
  rw [lookup h]
  refine ⟨(tidy_ok _).1,?_⟩
  intro x
  rw [(tidy_ok _).2,raw_iff,combine_iff]
  constructor
  · rintro ⟨i,l,I,r,J,s,t⟩
    rw [both_spec,meet_iff] at t
    obtain ⟨U,u,k⟩ := (a i (by omega)).2 x |>.mp ⟨I,r,t.1⟩
    obtain ⟨W,v,d⟩ := (b (c-i) (by omega)).2 x |>.mp ⟨J,s,t.2⟩
    exact ⟨i,l,U,u,W,v,(meet_iff x).mpr ⟨k,d⟩⟩
  · rintro ⟨i,l,I,r,J,s,t⟩
    rw [meet_iff] at t
    obtain ⟨U,u,k⟩ := (a i (by omega)).2 x |>.mpr ⟨I,r,t.1⟩
    obtain ⟨W,v,d⟩ := (b (c-i) (by omega)).2 x |>.mpr ⟨J,s,t.2⟩
    exact ⟨i,l,U,u,W,v,by rw [both_spec,meet_iff]; exact ⟨k,d⟩⟩

lemma series (a : Implements M p f) (b : Implements M q g)
    (vf : ∀ i, MergeIntervals.Valid (f i)) (vg : ∀ i, MergeIntervals.Valid (g i)) :
    Implements M (make joinBin M p q) (combine IntervalExistence.star f g) := by
  intro c h
  unfold make
  rw [lookup h]
  refine ⟨(tidy_ok _).1,?_⟩
  intro x
  rw [(tidy_ok _).2,raw_iff,combine_iff]
  constructor
  · rintro ⟨i,l,I,r,J,s,t⟩
    rw [join_spec,star_iff _ _ ((a i (by omega)).1.1 I r) ((b (c-i) (by omega)).1.1 J s)] at t
    obtain ⟨u,v,j,k,m⟩ := t
    obtain ⟨U,hu,w⟩ := (a i (by omega)).2 u |>.mp ⟨I,r,j⟩
    obtain ⟨W,hv,d⟩ := (b (c-i) (by omega)).2 v |>.mp ⟨J,s,k⟩
    exact ⟨i,l,U,hu,W,hv,(star_iff U W (good_of_mem w) (good_of_mem d) x).mpr ⟨u,v,w,d,m⟩⟩
  · rintro ⟨i,l,I,r,J,s,t⟩
    obtain ⟨u,v,j,k,m⟩ := (star_iff I J (vf _ I r) (vg _ J s) x).mp t
    obtain ⟨U,hu,w⟩ := (a i (by omega)).2 u |>.mpr ⟨I,r,j⟩
    obtain ⟨W,hv,d⟩ := (b (c-i) (by omega)).2 v |>.mpr ⟨J,s,k⟩
    exact ⟨i,l,U,hu,W,hv,by rw [join_spec]; exact
      (star_iff _ _ (good_of_mem w) (good_of_mem d) x).mpr ⟨u,v,w,d,m⟩⟩

noncomputable def view (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) : TaggedNet.Tree V → Plan
  | .tip a b => if s(a,b) ∈ D then .edge (w s(a,b)) (by positivity) else .blank
  | .par p q => .par (view D w p) (view D w q)
  | .ser p q => .ser (view D w p) (view D w q)

lemma single (i : Bin) (h : Good (band i)) :
    SortedOut [i] ∧ ∀ x, Contains [i] x ↔ Hits {band i} x := by
  classical
  simp [SortedOut,Contains,Hits,h]

theorem implements (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (hw : ∀ e ∈ D, 1 ≤ w e)
    (io : Bool) (M : ℕ) (t : TaggedNet.Tree V) :
    Implements M (tab D w io M t) (eval io (view D w t)) := by
  classical
  induction t with
  | tip a b =>
    intro c hc
    simp only [tab,lookup hc,view]
    by_cases e : s(a,b) ∈ D
    · have ne : w s(a,b) ≠ 0 := Nat.ne_of_gt (hw _ e)
      simp only [if_pos e,leafBin,if_neg ne,eval]
      cases io <;> cases c <;>
        simp [SortedOut,Contains,Hits,Good,band,Mem]
    · simp [e,eval,leafBin,SortedOut,Contains,Hits,Good,band,Mem]
  | par p q a b =>
    intro c h
    simp only [tab,view,eval]
    exact parallel a b c h
  | ser p q a b =>
    intro c h
    simp only [tab,view,eval]
    exact series a b (fun i => (ready io _ i).1) (fun i => (ready io _ i).1) c h

end Gilbert.IntegerDP
#print axioms Gilbert.IntegerDP.implements
