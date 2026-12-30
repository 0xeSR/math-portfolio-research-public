import SpielmanC24SpectrumRecovered
import SpielmanGaussianTranslationGeneral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
open Matrix MeasureTheory ProbabilityTheory Set Finset Submodule
open scoped InnerProductSpace NNReal ENNReal RealInnerProductSpace
namespace C24Recovered
open SmoothedGaussian
noncomputable section
abbrev Row (n:ℕ):=EuclideanSpace ℝ (Fin n)

def rowSpan {m n:ℕ} (h:Fin m→Row n):Submodule ℝ (Row n):=Submodule.span ℝ (Set.range h)
def rowGram {m n:ℕ} (h:Fin m→Row n):Matrix (Fin m) (Fin m) ℝ:=fun i j=>⟪h j,h i⟫_ℝ
def rowSum {m n:ℕ} (h:Fin m→Row n) (r:Fin m→ℝ):Row n:=∑ i,r i • h i

theorem gram_apply {m n:ℕ} (h:Fin m→Row n) (r:Fin m→ℝ) (i:Fin m):
    (rowGram h).mulVec r i=⟪rowSum h r,h i⟫_ℝ:=by
  simp [Matrix.mulVec,dotProduct,rowGram,rowSum,sum_inner,real_inner_smul_left,mul_comm]

theorem row_gram_det_iff {m n:ℕ} (h:Fin m→Row n) : (rowGram h).det≠0 ↔ LinearIndependent ℝ h := by
  refine ⟨fun hn=>?_,fun hh=>?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro r hr
    have hz : (rowGram h).mulVec r=0 := by ext i;rw [gram_apply];change ⟪∑ j,r j • h j,h i⟫_ℝ=0;rw [hr];simp
    have hzero:=Matrix.eq_zero_of_mulVec_eq_zero hn hz
    intro i;exact congrFun hzero i
  · intro hzero
    obtain ⟨r,hr,hz⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hzero
    have hzeroInner : ∀i,⟪rowSum h r,h i⟫_ℝ=0:=by intro i;rw [←gram_apply,hz];rfl
    have hnorm:⟪rowSum h r,rowSum h r⟫_ℝ=0:=by
      nth_rw 2 [rowSum]; rw [inner_sum]; simp_rw [real_inner_smul_right]; simp [hzeroInner]
    have hRow : rowSum h r=0:=by rwa [real_inner_self_eq_norm_sq,pow_eq_zero_iff (by decide : 2≠0),norm_eq_zero] at hnorm
    have hcoeff := Fintype.linearIndependent_iff.mp hh r hRow
    exact hr (funext hcoeff)

theorem independent_measurable {m n:ℕ} : MeasurableSet {h:Fin m→Row n|LinearIndependent ℝ h}:=by
  have hg:Continuous (fun h:Fin m→Row n=>(rowGram h).det):=by
    apply Continuous.matrix_det;apply continuous_pi;intro i;apply continuous_pi;intro j;simp [rowGram];fun_prop
  have he:{h:Fin m→Row n|LinearIndependent ℝ h}=(fun h:Fin m→Row n=>(rowGram h).det)⁻¹'({0}:Set ℝ)ᶜ:=by ext h;simp [row_gram_det_iff]
  rw [he];exact (measurableSet_singleton (0:ℝ)).compl.preimage hg.measurable

theorem proper_subspace_null (v:ℝ≥0) (hv:v≠0) {n:ℕ} (U:Submodule ℝ (Row n)) (hU:U≠⊤) : isotropic v (U:Set (Row n))=0:=by
  have hne:Uᗮ≠⊥:=fun h=>hU (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨u,hu,hu0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
  let w:=‖u‖⁻¹ • u
  have hwU:w∈Uᗮ:=Uᗮ.smul_mem _ hu
  have hpos:=norm_pos_iff.mpr hu0
  have hw:‖w‖=1:=by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  have hs:(U:Set (Row n)) ⊆ normalCoord w ⁻¹' ({0}:Set ℝ):=by
    intro g hg;have h:=Submodule.inner_right_of_mem_orthogonal hg hwU
    simpa [normalCoord] using h
  apply le_antisymm _ (zero_le _)
  · calc
      _≤ isotropic v (normalCoord w ⁻¹' ({0}:Set ℝ)):=measure_mono hs
      _=gaussianReal 0 v {0}:=by rw [←Measure.map_apply (normal_measurable w) (measurableSet_singleton _),normal_coord_gaussian v w hw]
      _=0:=(gaussianReal_absolutelyContinuous 0 hv) (by simp)

def rowLaw (m n:ℕ) (v:ℝ≥0):Measure (Fin m→Row n):=Measure.pi (fun _=>isotropic v)

theorem iid_rows_independent (m n:ℕ) (hm:m≤n) (v:ℝ≥0) (hv:v≠0) :
    ∀ᵐ h ∂rowLaw m n v, LinearIndependent ℝ h := by
  induction m with
  | zero => exact ae_of_all _ (fun h=>linearIndependent_empty_type)
  | succ m ih =>
    let μ:Measure (Row n):=isotropic v
    let ν:Measure (Fin m→Row n):=rowLaw m n v
    haveI:IsProbabilityMeasure μ:=by dsimp [μ];infer_instance
    haveI:IsProbabilityMeasure ν:=by dsimp [ν,rowLaw];infer_instance
    have hI:=ih (by omega : m≤n)
    let c:(Row n×(Fin m→Row n))→Fin (m+1)→Row n:=fun p=>Fin.cons p.1 p.2
    have hc:Measurable c:=by apply measurable_pi_lambda;intro i;refine Fin.cases ?_ (fun j=>?_) i;exact measurable_fst;exact (measurable_pi_apply j).comp measurable_snd
    have hmeas:MeasurableSet {p:Row n×(Fin m→Row n)|LinearIndependent ℝ (c p)}:=independent_measurable.preimage hc
    have htail:∀ᵐ h ∂ν,∀ᵐ x ∂μ,LinearIndependent ℝ (Fin.cons x h):=by
      filter_upwards [hI] with h hh
      have hU:rowSpan h≠⊤:=by
        intro he;have hdim:=finrank_span_eq_card hh
        change Module.finrank ℝ (rowSpan h)=_ at hdim
        rw [he,finrank_top,finrank_euclideanSpace_fin,Fintype.card_fin] at hdim;omega
      have hnull:μ (rowSpan h:Set (Row n))=0:=proper_subspace_null v hv _ hU
      have hnot:∀ᵐ x ∂μ,x∉rowSpan h:=by rw [ae_iff];simpa using hnull
      filter_upwards [hnot] with x hx
      exact hh.fin_cons hx
    have hprod:∀ᵐ p ∂μ.prod ν, LinearIndependent ℝ (c p):=(Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 htail)
    let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1)=>Row n) 0
    have hpres:MeasurePreserving e (rowLaw (m+1) n v) (μ.prod ν):=measurePreserving_piFinSuccAbove (fun _:Fin (m+1)=>μ) 0
    have he:=hpres.quasiMeasurePreserving.ae hprod
    filter_upwards [he] with h hh
    exact linearIndependent_fin_succ.mpr (linearIndependent_fin_cons.mp hh)

variable {ι κ:Type*} [Fintype ι] [Fintype κ]
def curryRows (x:(ι×κ)→ℝ):(ι→κ→ℝ):=fun i j=>x (i,j)
theorem curry_measurable : Measurable (curryRows (ι:=ι) (κ:=κ)):=by
  apply measurable_pi_lambda;intro i;apply measurable_pi_lambda;intro j;exact measurable_pi_apply (i,j)
theorem curry_gaussian (v:ℝ≥0) :
    (Measure.pi (fun _:ι×κ=>gaussianReal 0 v)).map curryRows=Measure.pi (fun _:ι=>Measure.pi (fun _:κ=>gaussianReal 0 v)):=by
  have h : ((Measure.pi (fun _:ι=>Measure.pi (fun _:κ=>gaussianReal 0 v))).map
      (fun x : ι→κ→ℝ=>fun p:ι×κ=>x p.1 p.2)) = Measure.pi (fun _:ι×κ=>gaussianReal 0 v):=by
    symm;apply Measure.pi_eq;intro s hs
    have hm:Measurable (fun x:ι→κ→ℝ=>fun p:ι×κ=>x p.1 p.2):=by apply measurable_pi_lambda;intro p;exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    rw [show (fun x:ι→κ→ℝ=>fun p:ι×κ=>x p.1 p.2) ⁻¹' univ.pi s=univ.pi (fun i=>univ.pi (fun j=>s (i,j))) by ext x;simp [Set.mem_pi,Prod.forall]]
    rw [Measure.pi_pi];simp_rw [Measure.pi_pi];rw [Fintype.prod_prod_type]
  rw [←h,Measure.map_map curry_measurable (by apply measurable_pi_lambda;intro p;exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))]
  change Measure.map id _ = _;exact Measure.map_id

def rowsFromFlat (g:E (ι×κ)):ι→E κ:=fun i=>WithLp.toLp 2 (fun j=>g (i,j))
theorem rows_measurable : Measurable (rowsFromFlat (ι:=ι) (κ:=κ)):=by
  apply measurable_pi_lambda;intro i
  apply (MeasurableEquiv.toLp 2 (κ→ℝ)).measurable.comp
  apply measurable_pi_lambda;intro j
  exact (measurable_pi_apply (i,j)).comp (MeasurableEquiv.toLp 2 ((ι×κ)→ℝ)).symm.measurable

theorem rows_law (v:ℝ≥0) : (isotropic (ι:=ι×κ) v).map rowsFromFlat=Measure.pi (fun _:ι=>isotropic (ι:=κ) v):=by
  unfold isotropic
  let f:(ι→κ→ℝ)→ι→E κ:=fun x i=>WithLp.toLp 2 (x i)
  have hf:Measurable f:=by apply measurable_pi_lambda;intro i;exact (MeasurableEquiv.toLp 2 (κ→ℝ)).measurable.comp (measurable_pi_apply i)
  have ht:Measurable (WithLp.toLp 2 : ((ι×κ)→ℝ)→E (ι×κ)):=(MeasurableEquiv.toLp 2 ((ι×κ)→ℝ)).measurable
  rw [Measure.map_map rows_measurable ht]
  have he:rowsFromFlat ∘ WithLp.toLp 2=f ∘ curryRows:=rfl
  rw [he,←Measure.map_map hf curry_measurable,curry_gaussian v]
  let μ:ι→Measure (κ→ℝ):=fun _=>Measure.pi (fun _:κ=>gaussianReal 0 v)
  haveI (i:ι):IsProbabilityMeasure (μ i):=by unfold μ;infer_instance
  haveI (i:ι):IsProbabilityMeasure ((μ i).map (WithLp.toLp 2 : (κ→ℝ)→E κ)):=Measure.isProbabilityMeasure_map ((MeasurableEquiv.toLp 2 (κ→ℝ)).measurable.aemeasurable)
  exact Measure.pi_map_pi (μ:=μ) (f:=fun _ : ι=>(WithLp.toLp 2 : (κ→ℝ)→E κ)) (fun _=>(MeasurableEquiv.toLp 2 (κ→ℝ)).measurable.aemeasurable)

theorem actual_rows_independent {m n:ℕ} (hm:m≤n) (v:ℝ≥0) (hv:v≠0) (a:FlatRect m n) :
    ∀ᵐ g:FlatRect m n ∂isotropic v, LinearIndependent ℝ (rowsFromFlat (g+a)):=by
  let S:Set (FlatRect m n):={g|¬LinearIndependent ℝ (rowsFromFlat g)}
  have hS:MeasurableSet S := (independent_measurable.compl).preimage rows_measurable
  have hI:=iid_rows_independent m n hm v hv
  change ∀ᵐ h ∂Measure.pi (fun _:Fin m=>isotropic (ι:=Fin n) v), LinearIndependent ℝ h at hI
  rw [←rows_law v] at hI
  have hcent : ∀ᵐ g:FlatRect m n ∂isotropic v,LinearIndependent ℝ (rowsFromFlat g):=by
    rw [ae_iff] at hI ⊢
    have hbad : MeasurableSet {h:Fin m→Row n | ¬LinearIndependent ℝ h} := independent_measurable.compl
    rw [Measure.map_apply rows_measurable hbad] at hI
    exact hI
  rw [ae_iff]
  change isotropic v {g:FlatRect m n|g+a∈S}=0
  have hmS:MeasurableSet {g:FlatRect m n|g+a∈S}:=hS.preimage (measurable_id.add measurable_const)
  rw [←lintegral_indicator_one hmS]
  change (∫⁻ g:FlatRect m n,S.indicator (fun _=>1) (g+a) ∂isotropic v)=0
  rw [FeasibilitySmoothed.translated_expectation v hv a _ (measurable_const.indicator hS)]
  calc
    _ = ∫⁻ _g:FlatRect m n,(0:ℝ≥0∞) ∂isotropic v := by
      apply lintegral_congr_ae
      filter_upwards [hcent] with g hg
      have hnot:g∉S:=by simpa [S] using hg
      simp [hnot]
    _ = 0 := lintegral_zero

def matrixRows {m n:ℕ} (B:Matrix (Fin m) (Fin n) ℝ):Fin m→Row n:=fun i=>WithLp.toLp 2 (B i)
theorem rowGram_eq {m n:ℕ} (B:Matrix (Fin m) (Fin n) ℝ): rowGram (matrixRows B)=gram B:=by
  ext i j; simp [rowGram,matrixRows,gram,PiLp.inner_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro k _
  first | rfl | change B j k * B i k=B i k * B j k; ring

theorem positive_singular_of_independent {m n:ℕ} (B:Matrix (Fin m) (Fin n) ℝ) (h:LinearIndependent ℝ (matrixRows B)) : ∀ i,0<singular B i:=by
  intro i
  have hdet: (gram B).det≠0:=by rw [←rowGram_eq]; exact (row_gram_det_iff _).mpr h
  have hnn := (gram_psd B).eigenvalues_nonneg i
  have hnz : (gram_psd B).isHermitian.eigenvalues i≠0:=by
    intro he; apply hdet;rw [(gram_psd B).isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (mem_univ _) he
  exact Real.sqrt_pos.2 (lt_of_le_of_ne hnn hnz.symm)

theorem actual_full_rank {m n:ℕ} (hm:m≤n) (v:ℝ≥0) (hv:v≠0) (A:Matrix (Fin m) (Fin n) ℝ):
    ∀ᵐ g:FlatRect m n ∂isotropic v, ∀ i, 0<singular (perturbRect A g) i := by
  let a:FlatRect m n:=WithLp.toLp 2 (fun q=>A q.1 q.2)
  have h:=actual_rows_independent hm v hv a
  filter_upwards [h] with g hg
  have he : rowsFromFlat (g+a)=matrixRows (perturbRect A g):=by ext i j; simp [rowsFromFlat,matrixRows,perturbRect,a,PiLp.add_apply,add_comm]
  rw [he] at hg; exact positive_singular_of_independent _ hg

#print axioms actual_rows_independent
#print axioms actual_full_rank
end
end C24Recovered
