import scripts.DefectActualVariableRemoteBlocks
/-! Quantitative remainder for actual simultaneously removed remote
edges: the derivative uses the genuine variable one-edge deletions; the
squared remainder has a factor ε² times the actual cross-profile energy. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableBlockJet Vu.DefectActualVariableRemoteBlocks
namespace Vu.DefectActualRemoteJetEnergy
variable {n:ℕ}
local notation "J₀" => Vu.DefectActualPairedEntryCap.J
theorem split_old (K:M (I n)) (m h:ℂ) (ε:ℝ) (he:∀i j,‖K i j-K₀ m h i j‖≤ε)
    (i j:I n):‖cutBase K i j-K₀ m h i j‖≤ε ∧ ‖(K-cutBase K) i j‖≤ε:=by
  by_cases hs:i.1=j.1
  · have eq:cutBase K i j=K i j:=by rcases i with ⟨a,x⟩;rcases j with ⟨b,y⟩;dsimp at hs;subst b;simp [cutBase,Vu.DefectActualVariableRemoteBlocks.diag,Vu.DefectActualVariableRemoteBlocks.row]
    rw [Matrix.sub_apply,eq];exact ⟨he i j,by simpa only [sub_self,norm_zero] using (norm_nonneg _).trans (he i j)⟩
  · have ht:K₀ m h i j=0:=by
      have h₁:i≠j:=fun h=>hs (congrArg Prod.fst h)
      have h₂:Vu.DefectActualPairedEntryCap.swap i≠j:=fun h=>hs (show (Vu.DefectActualPairedEntryCap.swap i).1=j.1 from congrArg (fun t:I n=>t.1) h)
      simp [K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,h₁,h₂]
    have eq:cutBase K i j=0:=by simp [cutBase,Vu.DefectActualVariableRemoteBlocks.diag,hs]
    rw [Matrix.sub_apply,eq,ht];constructor
    · simp only [sub_self,norm_zero];exact (norm_nonneg _).trans (he i j)
    · simpa only [ht,sub_zero] using he i j

theorem cap_of_stability (D K:M (I n)) (m h:ℂ) (ε:ℝ) (hh:‖h‖≤1) (ht:h*(1+m*h)=m)
    (hε:0≤ε) (hsmall:8*(Fintype.card (I n):ℝ)*ε≤1) (hD:D=K+K*J₀*D)
    (he:∀i j,‖K i j-K₀ m h i j‖≤ε) (i j:I n):‖D i j‖≤2:=by
  have hw:=many_stability D K m h ε hh ht hε (by nlinarith) hD he i j
  have hh' : ‖(h • (1:M (I n))) i j‖≤1:=by by_cases eq:i=j <;> simp [Matrix.one_apply,eq,hh]
  have hz:=norm_add_le (D i j-(h • (1:M (I n))) i j) ((h • (1:M (I n))) i j)
  rw [sub_add_cancel] at hz;linarith

theorem mass_bounds (D:M (I n)) (hb:∀i j,‖D i j‖≤2) :
    mass (L D J₀)≤(Fintype.card (I n):ℝ)^2*3 ∧ mass (R D J₀)≤(Fintype.card (I n):ℝ)^2*3:=
  ⟨bounded_mass _ _ (fun i j=>by
      unfold L;rw [Matrix.add_apply,mul_J]
      have hh : ‖(1:M (I n)) i j‖≤1:=by by_cases eq:i=j <;> simp [Matrix.one_apply,eq]
      exact (norm_add_le _ _).trans (by linarith [hb i (Vu.DefectActualPairedEntryCap.swap j)])),
    bounded_mass _ _ (fun i j=>by
      unfold R;rw [Matrix.add_apply,J_mul]
      have hh : ‖(1:M (I n)) i j‖≤1:=by by_cases eq:i=j <;> simp [Matrix.one_apply,eq]
      exact (norm_add_le _ _).trans (by linarith [hb (Vu.DefectActualPairedEntryCap.swap i) j]))⟩

variable {V:Type*} [Fintype V] [DecidableEq V]
theorem actual (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V)
    (m h:ℂ) (ε:ℝ) (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε)
    (hsmall:8*(Fintype.card (I n):ℝ)*ε≤1)
    (he:∀i j,‖green H z (f i) (f j)-K₀ m h i j‖≤ε) (i j:I n) :
    let K:=box f (green H z)
    let D:=box f (green (H-edges f) z)
    let D₀:=diag (oneCut H z f)
    let E:=K-cutBase K
    ‖(D-D₀-L D₀ J₀*E*R D₀ J₀) i j‖^2≤729*(Fintype.card (I n):ℝ)^22*ε^2*(∑a,∑b,‖E a b‖^2):=by
  dsimp only
  let K:=box f (green H z)
  let D:=box f (green (H-edges f) z)
  let D₀:=diag (oneCut H z f)
  let E:=K-cutBase K
  let c:ℝ:=Fintype.card (I n)
  have hc:0≤c:=Nat.cast_nonneg _
  have hD:=actual_equation H hH z hz f
  have h₀:=block_equation H hH z hz f
  have he':∀a b,‖K a b-K₀ m h a b‖≤ε:=by simpa [K,box_entry] using he
  have hsplit:=split_old K m h ε he'
  have h1:=cap_of_stability D K m h ε hh ht hε hsmall hD he'
  have h2:=cap_of_stability D₀ (cutBase K) m h ε hh ht hε hsmall h₀ (fun a b=>(hsplit a b).1)
  have hL:= (mass_bounds D₀ h2).1
  have hR:= (mass_bounds D h1).2
  have hJ : mass (J₀:M (I n))≤c^2:=by
    have hx:=bounded_mass (J₀:M (I n)) 1 (fun a b=>by unfold Vu.DefectActualPairedEntryCap.J;split <;> simp)
    simpa only [mul_one,c] using hx
  have hconst: mass (L D₀ J₀)^2*mass (J₀:M (I n))*mass (R D J₀)≤27*c^8:=by
    have hl:=pow_le_pow_left₀ (mass_nonneg _) hL 2
    have u:=mul_le_mul hl hJ (mass_nonneg _) (sq_nonneg _)
    have v:=mul_le_mul u hR (mass_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact v.trans_eq (by dsimp only [c];ring)
  have hnorm:0 ≤ mass (L D₀ J₀)^2*mass (J₀:M (I n))*mass (R D J₀):=mul_nonneg (mul_nonneg (sq_nonneg _) (mass_nonneg _)) (mass_nonneg _)
  have hs:=pow_le_pow_left₀ hnorm hconst 2
  have hcst: (mass (L D₀ J₀)^2*mass (J₀:M (I n))*mass (R D J₀))^2*c^6≤729*c^22:=
    (mul_le_mul_of_nonneg_right hs (by positivity : 0≤c^6)).trans_eq (by ring)
  have hw:=residual_entry_bound D K D₀ (cutBase K) J₀ hD h₀ ε (fun a b=>(hsplit a b).2) i j
  exact hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcst (sq_nonneg _))
    (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))))
#print axioms actual
end Vu.DefectActualRemoteJetEnergy
