import SpielmanGaussianTubeFubini
import SpielmanBiconicFeasibility
import SpielmanBiconicGaussianNorm
namespace C13Repair
open MeasureTheory Set Finset SmoothedGaussian BiconicSmoothed
open scoped RealInnerProductSpace ENNReal NNReal BigOperators
noncomputable section
variable {m n:ℕ}
set_option maxHeartbeats 1200000

def Deep (D:Set (V n)) (r:ℝ) (A:Mat m n) (x:V m):Prop:=
  ∀ y∈D,r*‖y‖≤payoff A x y

def Hit (K:Set (V m)) (D:Set (V n)) (r:ℝ):Set (Mat m n):=
  {A|∃ x∈K,‖x‖=1 ∧ Deep D r A x}

def Labeled (K:Set (V m)) (D:Set (V n)) (i:Fin m) (b:Bool):Set (Mat m n):=
  Hit {x∈K|threshold m≤sgn b*x i} D 0

def UnitShallow (K:Set (V m)) (D:Set (V n)) (r:ℝ):Set (Mat m n):=
  Hit K D 0 \ Hit K D r

lemma Hit_closed (K:Set (V m)) (hK:IsClosed K) (D:Set (V n)) (r:ℝ):
    IsClosed (Hit K D r):=by
  let W:={x:V m // ‖x‖=1}
  have hc : IsCompact {x:V m|‖x‖=1}:=by simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:V m) 1
  letI : CompactSpace W:=isCompact_iff_compactSpace.mp hc
  let T:Set (Mat m n×W):={p|p.2.val∈K ∧ Deep D r p.1 p.2.val}
  have hT : IsClosed T:=by
    have h1 : IsClosed {p:Mat m n×W|p.2.val∈K}:=hK.preimage (continuous_subtype_val.comp continuous_snd)
    have h2 (y:V n):IsClosed {p:Mat m n×W|r*‖y‖≤payoff p.1 p.2.val y}:=
      isClosed_le continuous_const ((payoff_cont y).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    have he : T={p:Mat m n×W|p.2.val∈K}∩⋂ y:D,{p|r*‖y.val‖≤payoff p.1 p.2.val y.val}:=by ext p; simp [T,Deep]
    rw [he]
    exact h1.inter (isClosed_iInter fun y=>h2 y.val)
  have he : Hit K D r=Prod.fst '' T:=by
    ext A
    constructor
    · rintro ⟨x,hx,hxn,hxy⟩
      exact ⟨(A,⟨x,hxn⟩),⟨hx,hxy⟩,rfl⟩
    · rintro ⟨⟨A,x⟩,hh,rfl⟩
      exact ⟨x.val,hh.1,x.prop,hh.2⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hT

lemma Labeled_closed (K:Set (V m)) (hK:IsClosed K) (D:Set (V n)) (i:Fin m) (b:Bool):
    IsClosed (Labeled K D i b):=by
  unfold Labeled
  exact Hit_closed _ (hK.inter (isClosed_le continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ i)))) _ _

def rankDir (i:Fin m) (b:Bool) (u:V n):Mat m n:=
  coeff (sgn b • EuclideanSpace.single i 1) u

lemma rankDir_norm (i:Fin m) (b:Bool) (u:V n) (hu:‖u‖=1):‖rankDir i b u‖=1:=by
  unfold rankDir
  apply coeff_norm _ _ _ hu
  rw [norm_smul,Real.norm_eq_abs,sgn_abs,one_mul]
  simp

lemma rankDir_payoff (i:Fin m) (b:Bool) (u:V n) (x:V m) (y:V n):
    payoff (rankDir i b u) x y=(sgn b*x i)*⟪u,y⟫:=by
  rw [payoff_eq_inner]
  have he : applyMat (rankDir i b u) x=(sgn b*x i)•u:=by
    ext j
    change (∑ k:Fin m,u j*(sgn b*EuclideanSpace.single i (1:ℝ) k)*x k)=(sgn b*x i)*u j
    simp [EuclideanSpace.single_apply,mul_ite]
    ring
  rw [he,real_inner_smul_left]

lemma payoff_line_shift (A:Mat m n) (i:Fin m) (b:Bool) (u:V n) (x:V m) (y:V n) (s t:ℝ):
    payoff (A+t•rankDir i b u) x y=payoff (A+s•rankDir i b u) x y+
      (t-s)*(sgn b*x i)*⟪u,y⟫:=by
  unfold payoff at *
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [show ⟪rankDir i b u, coeff x y⟫ = (sgn b*x i)*⟪u,y⟫ from rankDir_payoff i b u x y]
  ring

lemma label_diam (K:Set (V m)) (D:Set (V n)) (r δ:ℝ) (hδ:0<δ)
    (u:V n) (hdeep:∀y∈D,δ*‖y‖≤⟪u,y⟫)
    (i:Fin m) (b:Bool) (A:Mat m n) (s t:ℝ) (hst:s≤t)
    (hs:A+s•rankDir i b u∈Labeled K D i b \ Hit K D r)
    (ht:A+t•rankDir i b u∈Labeled K D i b \ Hit K D r) :
    t-s≤r/(δ*threshold m):=by
  by_contra! hh
  obtain ⟨x,hx,hxn,hxD⟩:=hs.1
  have hxsgn : threshold m≤sgn b*x i:=hx.2
  have hxsgn0 : 0≤sgn b*x i:=(threshold_pos m).le.trans hxsgn
  have hsgn : 0≤t-s:=sub_nonneg.mpr hst
  have hprod:= (div_lt_iff₀ (mul_pos hδ (threshold_pos m))).mp hh
  apply ht.2
  refine ⟨x,hx.1,hxn,fun y hy=>?_⟩
  have h0 := hxD y hy
  rw [zero_mul] at h0
  have h1 := mul_le_mul_of_nonneg_left (hdeep y hy) (mul_nonneg hsgn hxsgn0)
  have h2 := mul_le_mul_of_nonneg_left hxsgn hsgn
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hδ.le (norm_nonneg y))
  have h4 := mul_le_mul_of_nonneg_right hprod.le (norm_nonneg y)
  rw [payoff_line_shift]
  nlinarith only [h0,h1,h3,h4]

theorem unit_depth_gaussian (K:Set (V m)) (hK:IsClosed K) (D:Set (V n))
    (r δ:ℝ) (hr:0≤r) (hδ:0<δ)
    (u:V n) (hu:‖u‖=1) (hdeep:∀y∈D,δ*‖y‖≤⟪u,y⟫)
    (a:Mat m n) (v:ℝ≥0) (hv:v≠0):
    isotropic v {g:Mat m n|a+g∈UnitShallow K D r} ≤
    ENNReal.ofReal (4*(m:ℝ)*r/(δ*threshold m*(Real.sqrt (2*Real.pi*v)))) := by
  let L:=r/(δ*threshold m)
  have hL:0≤L:=div_nonneg hr (mul_nonneg hδ.le (threshold_pos m).le)
  let T (p:Fin m×Bool):Set (Mat m n):=Labeled K D p.1 p.2 \ Hit K D r
  have hT (p:Fin m×Bool):MeasurableSet (T p):=
    (Labeled_closed K hK D p.1 p.2).measurableSet.diff (Hit_closed K hK D r).measurableSet
  have hcover : {g:Mat m n|a+g∈UnitShallow K D r} ⊆ ⋃ p:Fin m×Bool,{g:Mat m n|a+g∈T p} := by
    rintro g ⟨⟨x,hx,hxn,hD⟩,hd⟩
    obtain ⟨i,b,hxsgn⟩:=large_signed_coordinate x hxn
    exact mem_iUnion.mpr ⟨(i,b),⟨⟨x,⟨hx,hxsgn⟩,hxn,hD⟩,hd⟩⟩
  have hh (p:Fin m×Bool):isotropic v {g:Mat m n|a+g∈T p} ≤
      ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*L):=
    gaussian_line_diameter v hv (rankDir p.1 p.2 u) a (rankDir_norm _ _ _ hu) (T p) (hT p) L hL
      (label_diam K D r δ hδ u hdeep p.1 p.2)
  calc
    _≤ ∑' p:Fin m×Bool,isotropic v {g:Mat m n|a+g∈T p}:=(measure_mono hcover).trans (measure_iUnion_le _)
    _≤∑' _p:Fin m×Bool,ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*L):=ENNReal.tsum_le_tsum hh
    _=_:=by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
        ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      push_cast
      congr 1
      unfold L
      ring

#print axioms Hit_closed
#print axioms label_diam
#print axioms unit_depth_gaussian
end
end C13Repair
