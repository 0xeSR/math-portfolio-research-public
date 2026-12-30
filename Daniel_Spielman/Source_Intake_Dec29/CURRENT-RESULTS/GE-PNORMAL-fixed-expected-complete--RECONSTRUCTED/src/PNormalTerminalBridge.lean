import PNormalScale
import PNormalCarrier
import Mathlib.Data.Fin.Embedding
open Finset
open scoped NNReal
noncomputable section
namespace PNormalUpper
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def terminalPivot : List (I×J) → (I→J→ℝ) → ℝ≥0
  | [],_=>0
  | [ij],A=>‖A ij.1 ij.2‖₊
  | ij::ij'::ps,A=>terminalPivot (ij'::ps) (schur A ij.1 ij.2)

/-- Exact expected terminal pivot, using the same probability recursion as the full paths. -/
def terminalEval (p:ℝ) : List J → (I→J→ℝ) → Finset I → ℝ≥0
  | [],_,_=>0
  | [j],A,R=>∑ i∈R,weight p A R j i*‖A i j‖₊
  | j::j'::js,A,R=>∑ i∈R,weight p A R j i*
      terminalEval p (j'::js) (schur A i j) (R.erase i)

theorem pathEval_congr_length (p:ℝ) (F G:List (I×J)→ℝ≥0)
    (js:List J) (A:I→J→ℝ) (R:Finset I) (C:Finset J)
    (h:∀ ps,ps.length=js.length→F ps=G ps) :
    pathEval p F js A R C=pathEval p G js A R C := by
  induction js generalizing F G A R C with
  | nil => exact h [] rfl
  | cons j js ih =>
    unfold pathEval
    apply sum_congr rfl; intro i hi
    congr 1
    apply ih
    intro ps hp
    apply h
    simp [hp]

theorem terminalEval_paths (p:ℝ) (js:List J) (A:I→J→ℝ) (R:Finset I) (C:Finset J) :
    terminalEval p js A R=pathEval p (fun ps=>terminalPivot ps A) js A R C := by
  induction js generalizing A R C with
  | nil => rfl
  | cons j js ih =>
    cases js with
    | nil => simp [terminalEval,pathEval,terminalPivot]
    | cons j' js =>
      unfold terminalEval pathEval
      apply sum_congr rfl; intro i hi
      congr 1
      rw [ih]
      apply pathEval_congr_length
      intro ps hp
      cases ps with
      | nil => simp at hp
      | cons ij ps => rfl

theorem terminal_is_diagonal (ps:List (I×J)) (A:I→J→ℝ) (R:Finset I) (C:Finset J)
    (h:Legal ps A R C) (hne:ps≠[]) :
    ∃ ij∈ps,terminalPivot ps A=‖uFactor ps A R C ij.2 ij.2‖₊ := by
  induction ps generalizing A R C with
  | nil => contradiction
  | cons ij ps ih =>
    obtain ⟨hi,hj,hn,ht⟩:=h
    cases ps with
    | nil => refine ⟨ij,by simp,?_⟩; simp [terminalPivot,uFactor,hj]
    | cons ij' ps =>
      obtain ⟨a,ha,he⟩:=ih _ _ _ ht (by simp)
      refine ⟨a,by simp [ha],?_⟩
      obtain ⟨hr,hc⟩:=legal_pair_mem _ _ _ _ ht a ha
      simpa [terminalPivot,uFactor,ne_of_mem_erase hc] using he

lemma entry_le_maxRowSum {n:ℕ}(A:Fin n→Fin n→ℝ)(i j:Fin n):
    ‖A i j‖₊≤maxRowSum A :=
  (single_le_sum (f:=fun k:Fin n=>‖A i k‖₊) (fun _ _=>zero_le _) (mem_univ j)).trans
    (le_sup (f:=fun r=>∑ k:Fin n,‖A r k‖₊) (mem_univ i))

theorem terminal_le_product {n:ℕ}(hn:0<n)(A:Fin n→Fin n→ℝ)(ps:List (Fin n×Fin n))
    (h:Legal ps A univ univ) :
    terminalPivot ps A≤maxRowSum (lFactor ps A univ univ)*maxRowSum (uFactor ps A univ univ) := by
  have hlen:ps.length=n:=by simpa using legal_length ps A univ univ h
  have hne:ps≠[]:=by intro he; simp [he] at hlen; omega
  obtain ⟨ij,hij,he⟩:=terminal_is_diagonal ps A univ univ h hne
  have hL:1≤maxRowSum (lFactor ps A univ univ):=by
    have hd:=(factor_diag ps A univ univ h ij hij).1
    have hl:=entry_le_maxRowSum (lFactor ps A univ univ) ij.1 ij.2
    simpa [hd] using hl
  calc
    _≤maxRowSum (uFactor ps A univ univ):=he ▸ entry_le_maxRowSum _ _ _
    _=(1:ℝ≥0)*maxRowSum (uFactor ps A univ univ):=(one_mul _).symm
    _≤_:=mul_le_mul_right' hL _

theorem terminal_le_actual {n:ℕ}(hn:0<n)(p:ℝ)(hp:0<p)(A:Fin n→Fin n→ℝ):
    terminalEval p (List.finRange n) A univ≤expectedActual p n A := by
  rw [terminalEval_paths p _ _ _ univ]
  unfold expectedActual
  apply pathEval_mono_legal p hp
  · exact List.nodup_finRange n
  · ext x; simp
  · simp
  · exact fun ps hs=>terminal_le_product hn A ps hs

/-- Restriction of a rectangular active matrix to the ordered surviving embeddings. -/
def restrict {k:ℕ}(A:I→J→ℝ)(f:Fin k↪I)(g:Fin k↪J):Fin k→Fin k→ℝ :=
  fun i j=>A (f i) (g j)

lemma mapped_erase {k:ℕ}(f:Fin (k+1)↪I)(i:Fin (k+1)):
    (univ.map f).erase (f i)=(univ:Finset (Fin k)).map (i.succAboveEmb.trans f) := by
  rw [←Finset.map_erase,←Finset.map_map]
  rw [Fin.univ_succAbove k i,Finset.erase_cons]

lemma restrict_weight {k:ℕ}(p:ℝ)(A:I→J→ℝ)(f:Fin k↪I)(g:Fin k↪J)(i j:Fin k):
    weight p A (univ.map f) (g j) (f i)=weight p (restrict A f g) univ j i := by
  unfold weight column restrict
  rw [Finset.sum_map]

lemma restrict_schur {k:ℕ}(A:I→J→ℝ)(f:Fin (k+1)↪I)(g:Fin (k+1)↪J)
    (i:Fin (k+1))(r c:Fin k):
    restrict (schur A (f i) (g 0)) (i.succAboveEmb.trans f) ((0:Fin (k+1)).succAboveEmb.trans g) r c=
      schur (restrict A f g) i 0 (i.succAbove r) c.succ := by rfl

lemma freshIndex_eq_succAbove {k:ℕ}(r:Fin (k+1)):
    PNormal.freshIndex r=(1:Fin (k+2)).succAbove r := by
  apply Fin.ext
  unfold PNormal.freshIndex
  by_cases hr:r.val=0
  · have h:r=0:=by ext; simpa using hr
    subst r
    simp [Fin.one_succAbove_zero]
  · simp [hr,Fin.succAbove]
    split_ifs <;> simp_all <;> omega

lemma state_weight_carrier (p:ℝ)(hp:0<p)(k:ℕ)(z v y:ℝ):
    (↑(weight p (PNormal.state (k+1) z v y) univ 0 0):ℝ)=PNormal.actualP p v := by
  unfold weight column PNormal.actualP PNormal.weight
  push_cast
  simp only [power,NNReal.coe_rpow,coe_nnnorm,Real.norm_eq_abs]
  have hh:=PNormal.actual_column_weight k p z v y hp
  unfold PNormal.weight at hh
  rw [PNormal.carrier_pivot,hh]

lemma state_weight_fresh (p:ℝ)(hp:0<p)(k:ℕ)(z v y:ℝ):
    (↑(weight p (PNormal.state (k+1) z v y) univ 0 1):ℝ)=1-PNormal.actualP p v := by
  unfold weight column PNormal.actualP PNormal.weight
  push_cast
  simp only [power,NNReal.coe_rpow,coe_nnnorm,Real.norm_eq_abs]
  have hh:=PNormal.actual_column_weight k p z v y hp
  unfold PNormal.weight at hh
  rw [PNormal.fresh_pivot,hh]
  have hpos : 0 < |v| ^ p + 1 := by positivity
  norm_num
  field_simp
  ring

lemma state_weight_other (p:ℝ)(hp:0<p)(k:ℕ)(z v y:ℝ)(i:Fin k):
    weight p (PNormal.state (k+1) z v y) univ 0 i.succ.succ=0 := by
  simp [weight,PNormal.other_pivot_zero,power_zero hp]

/-- Exact terminal expectation for arbitrary embedded actual carrier blocks. -/
theorem terminal_carrier_exact (p:ℝ)(hp:0<p)(z:ℝ)(hz:z≠0)
    (k:ℕ)(v y:ℝ)(hv:v≠0)(hy:y≠0)(A:I→J→ℝ)
    (f:Fin (k+1)↪I)(g:Fin (k+1)↪J)(he:restrict A f g=PNormal.state k z v y):
    (↑(terminalEval p ((List.finRange (k+1)).map g) A (univ.map f)):ℝ)=PNormal.finalMean p z k v y := by
  induction k generalizing v y A with
  | zero =>
    rw [List.finRange_succ]
    simp only [List.map_cons,List.finRange_zero,List.map_nil,terminalEval,Finset.sum_map]
    rw [Fin.sum_univ_one]
    rw [restrict_weight p A f g 0 0,he]
    have hA : A (f 0) (g 0)=y:=by
      have h:=congrFun (congrFun he 0) 0
      simpa [restrict,PNormal.state] using h
    have hw : weight p (PNormal.state 0 z v y) univ 0 0=1 := by
      unfold weight column
      rw [Fin.sum_univ_one]
      exact div_self (power_ne_zero (by simp [PNormal.state,hy]))
    rw [hw,hA]
    simp [PNormal.finalMean,Real.norm_eq_abs]
  | succ k ih =>
    rw [List.finRange_succ,List.finRange_succ]
    simp only [List.map_cons,List.map_map,Function.comp_apply,terminalEval,Finset.sum_map]
    have htail : ((List.finRange (k+1)).map ((0:Fin (k+2)).succAboveEmb.trans g)) =
        g (Fin.succ 0) :: List.map (⇑g ∘ Fin.succ ∘ Fin.succ) (List.finRange k) := by
      rw [List.finRange_succ]
      simp only [List.map_cons,List.map_map]
      rfl
    rw [←htail]
    change (↑(∑ i:Fin (k+2), weight p A (univ.map f) (g 0) (f i) *
      terminalEval p ((List.finRange (k+1)).map ((0:Fin (k+2)).succAboveEmb.trans g))
      (schur A (f i) (g 0)) ((univ.map f).erase (f i))):ℝ)=_
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have hzero (i:Fin k) : weight p A (univ.map f) (g 0) (f i.succ.succ)=0 := by
      rw [restrict_weight p A f g i.succ.succ 0,he]
      exact state_weight_other p hp k z v y i
    simp only [hzero,zero_mul,Finset.sum_const_zero,add_zero,Fin.succ_zero_eq_one]
    rw [restrict_weight p A f g 0 0,restrict_weight p A f g 1 0,he]
    rw [mapped_erase f 0,mapped_erase f 1]
    have hcar : restrict (schur A (f 0) (g 0)) ((0:Fin (k+2)).succAboveEmb.trans f)
        ((0:Fin (k+2)).succAboveEmb.trans g)=PNormal.state k z z (-y/v) := by
      rw [←PNormal.carrier_schur_exact k z v y]
      funext r c
      rw [restrict_schur,he]
      rfl
    have hfresh : restrict (schur A (f 1) (g 0)) ((1:Fin (k+2)).succAboveEmb.trans f)
        ((0:Fin (k+2)).succAboveEmb.trans g)=PNormal.state k z (-v*z) y := by
      rw [←PNormal.fresh_schur_exact k z v y]
      funext r c
      rw [restrict_schur,he]
      simp [PNormal.schurFresh,freshIndex_eq_succAbove,schur,mult]
    push_cast
    rw [state_weight_carrier p hp,state_weight_fresh p hp]
    have h1:=ih z (-y/v) hz (div_ne_zero (neg_ne_zero.mpr hy) hv) _ _ _ hcar
    have h2:=ih (-v*z) y (mul_ne_zero (neg_ne_zero.mpr hv) hz) hy _ _ _ hfresh
    simp only [Function.Embedding.coe_trans,Fin.coe_succAboveEmb] at h1 h2
    rw [h1,h2]
    rfl

#print axioms terminal_le_actual
#print axioms terminal_carrier_exact
end PNormalUpper
