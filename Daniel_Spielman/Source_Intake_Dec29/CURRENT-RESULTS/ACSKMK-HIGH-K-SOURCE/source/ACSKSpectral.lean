import ACSKFactorNew
import ACSKGram
import ACRayleigh
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]
set_option maxHeartbeats 1500000
def lapQ (G:Graph T) (x:T→ℝ) := ∑ i,x i*(∑ y,G.weight i y*(x i-x y))
def basisAt (a:T) (i:T) : ℝ := if i=a then 1 else 0

lemma lapQ_basis (G:Graph T) (a:T) (hn:∀y,0≤G.weight a y) (h0:G.weight a a=0) :
    lapQ G (basisAt a)=diagCol G a a := by
  rw [diagCol_pivot,sum_positive_row _ _ hn]
  simp only [lapQ,basisAt,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
  apply Finset.sum_congr rfl
  intro y _
  by_cases he:y=a <;> simp [he,h0]

theorem input_j_positive {N q k P : ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (D:ℕ) (hk:0<k) :
    0<origDiag (P:=P) hN M D (bridgeV hN) := by
  have hn (a b:V N P) : 0≤(origG hN M D).weight a b := orig_nonneg hN M hM hk (rewirePair D a b) (rewirePair D b a)
  rw [origDiag,diagCol_pivot,sum_positive_row _ _ (hn _)]
  apply Finset.sum_pos' (fun x _=>hn _ x)
  refine ⟨.v,mem_univ _,?_⟩
  rw [rew_bridge_row]
  change 0<weak k
  unfold weak
  have : 0<(k:ℝ) := by exact_mod_cast hk
  positivity

def relativeGuarantee (G:Graph T) (cols:List (T→ℝ)) (K:ℝ) := ∃ lo hi : ℝ, 0<lo ∧ hi/lo≤K ∧
  ∀ x,lo*lapQ G x ≤ fullQ cols x ∧ fullQ cols x ≤ hi*lapQ G x

/-- The two energy coordinates imply failure of every generalized condition
bound below q/13 for the actual source Gram factor, with no spectral assumptions. -/
theorem witness_refutes {N q k P:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (D:ℕ) (hk:0<k)
    (s:FullFactor (V N P)) (hw:Witness hN M D (projection .u (bridgeV hN) s))
    (K:ℝ) (hK:K<(q:ℝ)/13) : ¬relativeGuarantee (origG hN M D) s.columns K := by
  rintro ⟨lo,hi,hlo,hbound,hall⟩
  have hb (i:V N P) : lapQ (origG hN M D) (basisAt i)=origDiag hN M D i := by
    apply lapQ_basis _ _ (fun x=>orig_nonneg hN M hM hk (rewirePair D i x) (rewirePair D x i))
    simp [origG,rewGraph,rew_diag,orig_diag]
  have hq (i:V N P) : fullQ s.columns (basisAt i)=gramDiag s.columns i := basis_Q _ _
  obtain ⟨hl,_⟩:=hall (basisAt .u)
  obtain ⟨_,hh⟩:=hall (basisAt (bridgeV hN))
  rw [hb,hq] at hl hh
  change gramDiag s.columns V.u=origDiag hN M D V.u ∧ _ at hw
  rw [hw.1] at hl
  have h1:lo≤1 := (mul_le_mul_iff_left₀ (input_u_positive (P:=P) hN M hM D hk)).mp (by simpa using hl)
  have h2:(q:ℝ)/13≤hi := (mul_le_mul_iff_left₀ (input_j_positive (P:=P) hN M hM D hk)).mp (hw.2.trans hh)
  have h3:=ACRayleigh.condition_from_large_quotient lo hi ((q:ℝ)/13) _ hlo h1 h2 le_rfl (by positivity)
  linarith
#print axioms witness_refutes
end
end ACSKGraph
