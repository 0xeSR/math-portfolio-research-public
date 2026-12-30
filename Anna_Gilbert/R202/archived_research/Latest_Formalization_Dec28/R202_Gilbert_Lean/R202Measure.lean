import R202Ambient
open Lean.Grind GilbertQ7Core R202Ambient
open GilbertQ7Core.Vx
set_option linter.unusedSectionVars false
namespace R202Measure
abbrev Unmarked (N:Nat):=(Fin (N+1)⊕Fin (N+1))⊕Fin (N+1)
abbrev Sample (N:Nat):=Idx N⊕Unmarked N

def unmark {N:Nat}(i:Unmarked N):Vertex N :=
  match i with
  | .inl (.inl j) => ⟨l j.val,by simp [keep]⟩
  | .inl (.inr j) => ⟨r j.val,by simp [keep]⟩
  | .inr j => ⟨c j.val,by simp [keep];omega⟩

def sampleVertex {N:Nat}:Sample N→Vertex N
 | .inl i => mark i
 | .inr j => unmark j

/-- Every actual ambient ladder vertex is either a marked sample or an
unmarked sample, not an abstract measure-support assumption. -/
theorem sampleVertex_surj {N:Nat}(v:Vertex N):∃i:Sample N,sampleVertex i=v := by
  rcases v with ⟨v,hv⟩
  cases v with
  | A j => exact ⟨.inl (.inl (.inl j)),rfl⟩
  | B j => exact ⟨.inl (.inl (.inr j)),rfl⟩
  | l i =>
    by_cases h:i=N+1
    · subst i;exact ⟨.inl (.inr false),rfl⟩
    · have hi:i<N+1 := by simp [keep] at hv;omega
      exact ⟨.inr (.inl (.inl ⟨i,hi⟩)),rfl⟩
  | r i =>
    by_cases h:i=N+1
    · subst i;exact ⟨.inl (.inr true),rfl⟩
    · have hi:i<N+1 := by simp [keep] at hv;omega
      exact ⟨.inr (.inl (.inr ⟨i,hi⟩)),rfl⟩
  | c i =>
    have hi:i<N+1 := by simp [keep] at hv;omega
    exact ⟨.inr (.inr ⟨i,hi⟩),rfl⟩

theorem unmark_inj {N:Nat}(i j:Unmarked N)(h:unmark i=unmark j):i=j := by
  have he:=congrArg Subtype.val h
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp [unmark] at he ⊢ <;>
    first | contradiction | exact Fin.ext he

theorem marked_unmarked_disjoint {N:Nat}(i:Idx N)(j:Unmarked N):mark i≠unmark j := by
  intro h
  have he:=congrArg Subtype.val h
  rcases i with (i|i)|(_|_) <;> rcases j with (j|j)|j <;> simp [mark,pt,unmark] at he <;> omega

theorem sampleVertex_inj {N:Nat}(i j:Sample N)(h:sampleVertex i=sampleVertex j):i=j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => have he:=mark_inj i j h;rw [he]
    | inr j => exact False.elim (marked_unmarked_disjoint i j h)
  | inr i =>
    cases j with
    | inl j => exact False.elim (marked_unmarked_disjoint j i h.symm)
    | inr j => have he:=unmark_inj i j h;rw [he]

section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

def nMark (N:Nat):K:=2*(N:K)+2
def nUnmark (N:Nat):K:=3*(N:K)+3

theorem nMark_pos (N:Nat):0<(nMark (K:=K) N) := by
  have hn:(0:K)≤(N:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le N))
  unfold nMark;grind
theorem nUnmark_pos (N:Nat):0<(nUnmark (K:=K) N) := by
  have hn:(0:K)≤(N:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le N))
  unfold nUnmark;grind

def sumUnmark {N:Nat}(f:Unmarked N→K):K :=
  sumFin (fun i=>f (.inl (.inl i)))+sumFin (fun i=>f (.inl (.inr i)))+
  sumFin (fun i=>f (.inr i))

theorem sumUnmark_mono {N:Nat}(f g:Unmarked N→K)(h:∀i,f i≤g i):
    sumUnmark f≤sumUnmark g := by
  unfold sumUnmark
  have h1:=sumFin_mono _ _ (fun i:Fin (N+1)=>h (.inl (.inl i)))
  have h2:=sumFin_mono _ _ (fun i:Fin (N+1)=>h (.inl (.inr i)))
  have h3:=sumFin_mono _ _ (fun i:Fin (N+1)=>h (.inr i))
  grind

theorem sumUnmark_const {N:Nat}(c:K):sumUnmark (fun _:Unmarked N=>c)=nUnmark N*c := by
  unfold sumUnmark nUnmark
  simp only [sumFin_const]
  grind

theorem sumUnmark_add {N:Nat}(f g:Unmarked N→K):
    sumUnmark (fun i=>f i+g i)=sumUnmark f+sumUnmark g := by
  unfold sumUnmark
  rw [sumFin_add,sumFin_add,sumFin_add]
  grind

theorem sumUnmark_scale {N:Nat}(a:K)(f:Unmarked N→K):
    sumUnmark (fun i=>a*f i)=a*sumUnmark f := by
  unfold sumUnmark
  rw [sumFin_scale,sumFin_scale,sumFin_scale]
  grind

def meanM {N:Nat}(f:Vertex N→K):K :=
  (nMark N)⁻¹*sumIdx (fun i=>f (mark i))
def meanU {N:Nat}(f:Vertex N→K):K :=
  (nUnmark N)⁻¹*sumUnmark (fun i=>f (unmark i))
def mixMean {N:Nat}(eps:K)(f:Vertex N→K):K :=
  (1-eps)*meanM f+eps*meanU f

theorem meanM_mono {N:Nat}(f g:Vertex N→K)(h:∀v,f v≤g v):meanM f≤meanM g := by
  unfold meanM
  exact mul_le_left (sumIdx_mono _ _ (fun i=>h (mark i))) (inv_nonneg _ (nMark_pos N))

theorem meanU_mono {N:Nat}(f g:Vertex N→K)(h:∀v,f v≤g v):meanU f≤meanU g := by
  unfold meanU
  exact mul_le_left (sumUnmark_mono _ _ (fun i=>h (unmark i))) (inv_nonneg _ (nUnmark_pos N))

theorem meanM_const {N:Nat}(c:K):meanM (fun _:Vertex N=>c)=c := by
  unfold meanM
  rw [sumIdx_const]
  have hn:(nMark (K:=K) N)≠0:=by have := nMark_pos (K:=K) N;grind
  have h:=Field.mul_inv_cancel hn
  unfold nMark at *
  grind

theorem meanU_const {N:Nat}(c:K):meanU (fun _:Vertex N=>c)=c := by
  unfold meanU
  rw [sumUnmark_const]
  have hn:(nUnmark (K:=K) N)≠0:=by have := nUnmark_pos (K:=K) N;grind
  have h:=Field.mul_inv_cancel hn
  grind

theorem meanM_scale {N:Nat}(a:K)(f:Vertex N→K):
    meanM (fun i=>a*f i)=a*meanM f := by
  unfold meanM
  rw [sumIdx_scale]
  grind

theorem meanU_scale {N:Nat}(a:K)(f:Vertex N→K):
    meanU (fun i=>a*f i)=a*meanU f := by
  unfold meanU
  rw [sumUnmark_scale]
  grind

theorem meanM_add {N:Nat}(f g:Vertex N→K):
    meanM (fun i=>f i+g i)=meanM f+meanM g := by
  unfold meanM sumIdx
  rw [sumFin_add,sumFin_add]
  grind

theorem meanU_add {N:Nat}(f g:Vertex N→K):
    meanU (fun i=>f i+g i)=meanU f+meanU g := by
  unfold meanU
  rw [sumUnmark_add]
  grind

theorem mixMean_mono {N:Nat}(eps:K)(he:0≤eps ∧ eps≤1)(f g:Vertex N→K)
    (h:∀v,f v≤g v):mixMean eps f≤mixMean eps g := by
  unfold mixMean
  have h1:=mul_le_left (meanM_mono f g h) (by grind : 0≤1-eps)
  have h2:=mul_le_left (meanU_mono f g h) he.1
  grind

theorem mixMean_const {N:Nat}(eps c:K):mixMean eps (fun _:Vertex N=>c)=c := by
  unfold mixMean
  rw [meanM_const,meanU_const]
  grind

theorem mixMean_add {N:Nat}(eps:K)(f g:Vertex N→K):
    mixMean eps (fun i=>f i+g i)=mixMean eps f+mixMean eps g := by
  unfold mixMean
  rw [meanM_add,meanU_add]
  grind

theorem mixMean_scale {N:Nat}(eps a:K)(f:Vertex N→K):
    mixMean eps (fun i=>a*f i)=a*mixMean eps f := by
  unfold mixMean
  rw [meanM_scale,meanU_scale]
  grind

def sampleWeight {N:Nat}(eps:K):Sample N→K
 | .inl _ => (1-eps)/nMark N
 | .inr _ => eps/nUnmark N

theorem sampleWeight_positive {N:Nat}(eps:K)(he:0<eps ∧ eps<1)(i:Sample N):
    0<sampleWeight eps i := by
  cases i <;> unfold sampleWeight
  · have hp:0<1-eps:=by grind
    have hm:nMark (K:=K) N≠0:=by have := nMark_pos (K:=K) N;grind
    have h:=Field.div_mul_cancel (x:=1-eps) hm
    by_cases hh:0<(1-eps)/nMark N
    · exact hh
    · have hle:(1-eps)/nMark N≤0:=by grind
      have hm2:=mul_le_right hle (by have := nMark_pos (K:=K) N;grind : (0:K)≤nMark N)
      grind
  · have hm:nUnmark (K:=K) N≠0:=by have := nUnmark_pos (K:=K) N;grind
    have h:=Field.div_mul_cancel (x:=eps) hm
    by_cases hh:0<eps/nUnmark N
    · exact hh
    · have hle:eps/nUnmark N≤0:=by grind
      have hm2:=mul_le_right hle (by have := nUnmark_pos (K:=K) N;grind : (0:K)≤nUnmark N)
      grind

/-- The mixture is a normalized full-support distribution on the actual
ambient vertex set: every vertex has a unique positive-weight sample. -/
theorem actual_full_support {N:Nat}(eps:K)(he:0<eps ∧ eps<1):
    mixMean eps (fun _:Vertex N=>(1:K))=1 ∧
    ∀v:Vertex N,∃i:Sample N,sampleVertex i=v ∧ 0<sampleWeight eps i ∧
      ∀j:Sample N,sampleVertex j=v→j=i := by
  refine ⟨mixMean_const eps 1,?_⟩
  intro v
  obtain ⟨i,hi⟩:=sampleVertex_surj v
  exact ⟨i,hi,sampleWeight_positive eps he i,fun j hj=>sampleVertex_inj j i (hj.trans hi.symm)⟩

end Field
#print axioms sampleVertex_surj
#print axioms sampleVertex_inj
#print axioms actual_full_support
end R202Measure
