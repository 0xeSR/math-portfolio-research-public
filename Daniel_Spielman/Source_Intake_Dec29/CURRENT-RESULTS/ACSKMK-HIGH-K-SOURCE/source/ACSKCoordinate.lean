import ACSKVGroups
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

abbrev allGroups (G : Graph T) (p : T) := grouped G p (neigh G p)

/-- Square of the ith coordinate of the exact normalized Laplacian
pivot column. Zero-total stars conventionally output the zero column. -/
def diagCol (G : Graph T) (p i : T) : ℝ :=
  let d := total (allGroups G p)
  (if i=p then d else -(G.weight p i))^2 / d

lemma diagCol_nonneg (G : Graph T) (p i : T) : 0≤diagCol G p i :=
  div_nonneg (sq_nonneg _) (total_nonneg _ (fun g hg => (actual_positive _ _ _ hg).le))

lemma diagCol_pivot (G : Graph T) (p : T) : diagCol G p p = total (allGroups G p) := by
  change (if p=p then total (allGroups G p) else -G.weight p p)^2 / total (allGroups G p) = _
  rw [if_pos rfl]
  by_cases h : total (allGroups G p)=0
  · simp [h]
  · field_simp

/-- A state with a deleted vertex has identically zero row and column. -/
def inactive (G : Graph T) (a : T) := ∀ y, G.weight a y=0 ∧ G.weight y a=0

theorem updated_inactive (G : Graph T) (p : T) (es : List (Fill T)) : inactive (updated G p es) p := by
  intro y; simp [updated]

theorem inactive_preserved (k : ℕ) (G : Graph T) (p a : T) (h : inactive G a)
    {z : List (ACSK.Group T × List T) × ℝ} (hz : z∈starRecord k (allGroups G p)) :
    inactive (updated G p (recordFills k (total (allGroups G p)) z.1)) a := by
  have hm : ∀b∈allGroups G p,b.vertex≠a := by
    rintro b hb he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    change y=a at he
    subst y
    have := (neigh_mem _ _ _).mp hy;linarith [(h p).2]
  intro y
  have hf := (recordFills_missing_pair k (total (allGroups G p)) a y (starRecord_support k _ z hz) hm).2
  have hf' := (fillW_comm (recordFills k (total (allGroups G p)) z.1) y a).trans hf
  simp [updated,(h y).1,(h y).2,hf,hf']

theorem inactive_col_zero (G : Graph T) (p a : T) (h : inactive G a) : diagCol G p a=0 := by
  by_cases he : a=p
  · subst p
    rw [diagCol_pivot]
    have hh : neigh G a=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy;have := (neigh_mem _ _ _).mp hy;linarith [(h y).1]
    simp [allGroups,grouped,hh,total]
  · simp [diagCol,he,(h p).2]

/-- Actual SM2.1/SM2.3 continuation, storing the two coordinate
energies needed for the spectral certificate rather than the other rows. -/
structure TwoDiag (T : Type*) where
  graph : Graph T
  anchor : ℝ
  tested : ℝ

def stepDiag (k : ℕ) (a j p : T) (s : TwoDiag T) : Law (TwoDiag T) :=
  let gs := allGroups s.graph p
  mapL (starRecord k gs) (fun z => ⟨updated s.graph p (recordFills k (total gs) z),
    s.anchor+diagCol s.graph p a,s.tested+diagCol s.graph p j⟩)

def finishDiag (k : ℕ) (a j : T) (choose : TwoDiag T→T) : ℕ→TwoDiag T→Law (TwoDiag T)
| 0,s=>pureL s
| n+1,s=> bindL (stepDiag k a j (choose s) s) (finishDiag k a j choose n)

theorem finish_good (k : ℕ) (a j : T) (choose : TwoDiag T→T) (n : ℕ) (s : TwoDiag T) :
    good (finishDiag k a j choose n s) := by
  induction n generalizing s with
  | zero => exact good_pure _
  | succ n ih =>
    have hstep : good (stepDiag k a j (choose s) s) := by
      unfold stepDiag
      apply good_map
      exact starRecord_good k _ (actual_positive s.graph (choose s))
    exact good_bind _ hstep _ (fun z _=>ih z.1)

/-- No stochastic or spectral premise on the continuation: from every
possible source transcript, all future columns leave a deleted coordinate
unchanged and all other coordinate energies are nondecreasing. -/
theorem finish_two_diags (k : ℕ) (a j : T) (choose : TwoDiag T→T) (n : ℕ) (s : TwoDiag T)
    (ha : inactive s.graph a)
    {t : TwoDiag T × ℝ} (ht : t∈finishDiag k a j choose n s) :
    t.1.anchor=s.anchor ∧ s.tested≤t.1.tested := by
  induction n generalizing s t with
  | zero => simp [finishDiag,pureL] at ht;subst t; exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hh
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    have hn := inactive_preserved k s.graph (choose s) a ha hd
    have hh := ih _ hn hc
    simp only [Prod.fst] at hh ⊢
    constructor
    · simpa [inactive_col_zero _ _ _ ha] using hh.1
    · exact (le_add_of_nonneg_right (diagCol_nonneg _ _ _)).trans hh.2

#print axioms finish_good
#print axioms finish_two_diags
end
end ACSKGraph
