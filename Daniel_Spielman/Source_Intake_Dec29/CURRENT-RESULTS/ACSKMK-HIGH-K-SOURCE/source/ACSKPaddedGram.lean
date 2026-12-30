import ACSKFullEndpoint
import ACSKLeafColumns
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T:Type*} [Fintype T] [DecidableEq T]

def embedCol {P:ℕ} (c:T→ℝ) : T⊕Fin P→ℝ := Sum.elim c (fun _=>0)
def extendTest {P:ℕ} (h:T) (x:T→ℝ) : T⊕Fin P→ℝ := Sum.elim x (fun _=>x h)

theorem lapQ_extended {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (x:T→ℝ) :
  lapQ (leafGraph (P:=P) G h k ∅) (extendTest h x)=lapQ G x := by
  have hp (a:T) (i:Fin P) : (leafGraph G h k ∅).weight (.inl a) (.inr i) * (x a-x h)=0 := by
    by_cases ha:a=h <;> simp [leafGraph,ha]
  have hq (i:Fin P) (a:T) : (leafGraph G h k ∅).weight (.inr i) (.inl a) * (x h-x a)=0 := by
    by_cases ha:a=h <;> simp [leafGraph,ha]
  simp [lapQ,Fintype.sum_sum_type,extendTest,hp,hq]
  rfl

theorem leafCol_dot {P:ℕ} (h:T) (i:Fin P) (x:T→ℝ) :
    (∑ y,leafCol h i y * extendTest h x y)=0 := by
  simp [Fintype.sum_sum_type,leafCol,extendTest,ite_mul]

theorem embedCol_dot {P:ℕ} (h:T) (c x:T→ℝ) :
    (∑ y,embedCol (P:=P) c y * extendTest h x y) = ∑ y,c y*x y := by
  simp [Fintype.sum_sum_type,embedCol,extendTest]

def finalCols {P:ℕ} (h:T) (cs:List (T→ℝ)) :
    List ((T⊕Fin P)→ℝ) := cs.map embedCol ++ ((univ:Finset (Fin P)).toList.map (leafCol h)).reverse

theorem fullQ_extended {P:ℕ} (h:T) (cs:List (T→ℝ)) (x:T→ℝ) :
 fullQ (finalCols (P:=P) h cs) (extendTest h x) = fullQ cs x := by
  simp only [fullQ,finalCols,List.map_append,List.map_reverse,List.map_map,Function.comp_def,List.sum_append,List.sum_reverse,leafCol_dot,embedCol_dot,zero_pow (by decide : 2 ≠ 0)]
  simp

theorem padded_failure {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (cs:List (T→ℝ)) (K:ℝ)
    (hf:¬relativeGuarantee G cs K) : ¬relativeGuarantee (leafGraph (P:=P) G h k ∅) (finalCols h cs) K := by
  rintro ⟨lo,hi,hlo,hk,hh⟩
  apply hf;refine ⟨lo,hi,hlo,hk,?_⟩
  intro x;simpa [lapQ_extended,fullQ_extended] using hh (extendTest h x)

theorem fullFinish_good (k:ℕ) (choose:FullFactor T→T) (n:ℕ) (s:FullFactor T) : good (fullFinish k choose n s) := by
  induction n generalizing s with
  | zero => exact good_pure s
  | succ n ih =>
    apply good_bind
    · unfold fullStep;apply good_map;exact starRecord_good _ _ (actual_positive s.graph (choose s))
    · intro z _;exact ih z.1

def coreLaw {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) (choose:TwoDiag (V N 0)→V N 0) :=
  bindL (joint (P:=0) hN M) (fullAfter hN M D (2*N-2) choose)

theorem coreLaw_good {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) (choose:TwoDiag (V N 0)→V N 0) (hk:0<k) :
    good (coreLaw hN M D choose) := by
  apply good_bind
  · apply good_bind
    · exact starRecord_good _ _ (fun g hg=>(u_pos_copies hN M hk g hg).1)
    · intro z _;apply good_map;exact starRecord_good _ _ (actual_positive _ _)
  · intro z _;apply good_bind
    · unfold fullStep;apply good_map;exact starRecord_good _ _ (actual_positive _ _)
    · intro s _;exact fullFinish_good _ _ _ _

def paddedLaw {N q k P:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) (choose:TwoDiag (V N 0)→V N 0) :=
  mapL (coreLaw hN M D choose) (fun s=>finalCols (P:=P) (V.h (⟨0,by omega⟩:Fin N)) s.columns)

theorem paddedLaw_lower {N q k P:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (D:ℕ)
    (choose:TwoDiag (V N 0)→V N 0) (hk:3≤k) (hq:q≤k) (hNM:(N:ℝ)*M≤weak k)
    (K:ℝ) (hK:K<(q:ℝ)/13) :
  prefixBound k q ≤ prob (paddedLaw (P:=P) hN M D choose)
    (fun cs=>¬relativeGuarantee (leafGraph (origG hN M D) (V.h ⟨0,by omega⟩) k ∅) cs K) := by
  rw [paddedLaw,prob_map]
  exact (fullGram_failure hN M hM D (2*N-2) choose hk hq hNM K hK).trans
    (prob_mono _ (coreLaw_good hN M D choose (by omega)) _ _ (fun z _ hf=>padded_failure _ _ _ _ _ hf))

#print axioms lapQ_extended
#print axioms paddedLaw_lower
end
end ACSKGraph
