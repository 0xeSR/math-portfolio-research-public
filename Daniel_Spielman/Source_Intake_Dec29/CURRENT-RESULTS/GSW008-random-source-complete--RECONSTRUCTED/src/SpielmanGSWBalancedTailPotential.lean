import SpielmanGSWBalancedTailGeometry
import SpielmanGSWBalancedTailScalar
open Finset Submodule
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral SpielmanGSWBalancedTailScalar
noncomputable section
variable {E :Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n:ℕ}
def phasePhi (b:Fin n→E) (v:E) (K:ℝ) (V:Finset (Fin n))
    (z:Vec n) (p:Fin n) (hp:p∈alive z) (x:ℝ):ℝ :=
  Real.exp (K*energy (diffSpan b V) v/2) *
    F x ⟪stepDisc b z p hp,v⟫_ℝ (‖stepDisc b z p hp‖^2)
      (energy (diffSpan b V) v-energy (diffSpan b ((alive z).erase p)) v)
def tailPhi (b:Fin n→E) (v:E) (K:ℝ) (V:Finset (Fin n)) (z:Vec n) (old:Option (Fin n)) : ℝ :=
  if h:(alive z).Nonempty then
    let p:=picked (alive z) h old
    phasePhi b v K (phaseSet (alive z) V old) z p (picked_mem _ _ _) (z p)
  else 1

lemma phase_le (hM:SourceMonotone) (b:Fin n→E) (v:E) (K:ℝ) (hK:0≤K)
    (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (V:Finset (Fin n)) (z:Vec n) (hz:bounded z)
    (hc:integerCount z) (p:Fin n) (hp:p∈alive z) (hV:alive z⊆V) (x:ℝ) (hx:|x|≤1) :
    phasePhi b v K V z p hp x≤Real.exp (K*energy (diffSpan b V) v/2) := by
  obtain ⟨hd,hdO,hdK⟩:=stepDisc_geom b z hz hc p hp K hb
  have hWV:=diffSpan_mono b ((erase_subset p (alive z)).trans hV)
  have hB:=sub_nonneg.mpr (energy_mono hWV v)
  have hη:=inner_energy_le hWV _ v (diffSpan_mono b hV hd) hdO
  unfold phasePhi
  exact (mul_le_mul_of_nonneg_left (F_le_one hM x _ _ _ hx (sq_nonneg _) hB hη) (Real.exp_nonneg _)).trans_eq (mul_one _)

lemma tailPhi_le (hM:SourceMonotone) (b:Fin n→E) (v:E) (K:ℝ) (hK:0≤K)
    (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (V:Finset (Fin n)) (z:Vec n) (hz:bounded z)
    (hc:integerCount z) (old:Option (Fin n)) (hV:alive z⊆V) :
    tailPhi b v K V z old≤Real.exp (K*energy (diffSpan b (phaseSet (alive z) V old)) v/2) := by
  unfold tailPhi
  split
  next h=>exact phase_le hM b v K hK hb _ z hz hc _ _ (alive_subset_phase _ _ _ hV) _ (hz _)
  next h=>exact Real.one_le_exp_iff.mpr ((div_nonneg (mul_nonneg hK (energy_nonneg _ _)) (by norm_num)))

lemma child_tailPhi (hM:SourceMonotone) (b:Fin n→E) (v:E) (K:ℝ) (hK:0≤K)
    (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (V:Finset (Fin n)) (z z':Vec n) (hz:bounded z) (hz':bounded z')
    (hc:integerCount z) (hc':integerCount z') (p:Fin n) (hp:p∈alive z)
    (hsub:alive z'⊆alive z) (hV:alive z⊆V) :
    tailPhi b v K V z' (some p)≤ phasePhi b v K V z p hp (z' p) := by
  let W:=diffSpan b ((alive z).erase p)
  let W':=diffSpan b ((alive z').erase p)
  let Z:=energy (diffSpan b V) v
  let d:=stepDisc b z p hp
  obtain ⟨hd,hdO,hdK⟩:=stepDisc_geom b z hz hc p hp K hb
  have hWV:=diffSpan_mono b ((erase_subset p (alive z)).trans hV)
  have hB:=sub_nonneg.mpr (energy_mono hWV v)
  by_cases hpa:p∈alive z'
  · rw [tailPhi,dif_pos ⟨p,hpa⟩]
    simp only [picked,hpa,if_pos,phaseSet]
    let d':=stepDisc b z' p hpa
    have hW:W'≤W:=diffSpan_mono b (erase_subset_erase _ hsub)
    obtain ⟨hA,hη⟩:=innovation b z z' hz hz' hc hc' p hp hpa hsub K hb v
    change ‖d'‖^2=‖d‖^2+‖d'-d‖^2 at hA
    change (⟪d',v⟫_ℝ-⟪d,v⟫_ℝ)^2≤‖d'-d‖^2*(energy W v-energy W' v) at hη
    have hA' : ‖d‖^2≤‖d'‖^2 := by rw [hA]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hB' : Z-energy W v≤Z-energy W' v := sub_le_sub_left (energy_mono hW v) _
    have hη0:=inner_energy_le hWV _ v (diffSpan_mono b hV hd) hdO
    have hη' : (⟪d',v⟫_ℝ-⟪d,v⟫_ℝ)^2≤(‖d'‖^2-‖d‖^2)*((Z-energy W' v)-(Z-energy W v)) := by
      convert hη using 1
      rw [hA]
      ring
    have hh:=hM (z' p) ⟪d,v⟫_ℝ ⟪d',v⟫_ℝ (‖d‖^2) (Z-energy W v) (‖d'‖^2) (Z-energy W' v)
        (hz' p) (sq_nonneg _) hB hη0 hA' hB' hη'
    unfold phasePhi
    exact mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
  · have hf:|z' p|=1:=le_antisymm (hz' p) (not_mem_alive.mp hpa)
    have hsub':alive z'⊆(alive z).erase p := by
      intro i hi
      exact mem_erase.mpr ⟨fun h=>hpa (h ▸ hi),hsub hi⟩
    have hE:energy (diffSpan b (alive z')) v≤energy W v:=energy_mono (diffSpan_mono b hsub') _
    have hph:=tailPhi_le hM b v K hK hb V z' hz' hc' (some p) (hsub.trans hV)
    simp only [phaseSet,hpa,if_false] at hph
    apply hph.trans
    unfold phasePhi F
    rw [M_terminal _ _ hf,one_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change K*energy (diffSpan b (alive z')) v/2 ≤ K*Z/2 + -‖d‖^2*(Z-energy W v)/2
    have hK' : ‖d‖^2≤K:=hdK
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hE),mul_nonneg (sub_nonneg.mpr hK') hB]
#print axioms child_tailPhi
end
end SpielmanGSWBalanced
