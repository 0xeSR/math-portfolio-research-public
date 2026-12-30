import QRRebuildMatrixChart
import QRRebuildActual
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
open scoped RealInnerProductSpace
open InnerProductSpace
namespace QRRebuild
noncomputable section
variable {n:ℕ}

lemma basis_zero_eq : basisFirst (0:Fin (n+1))=EuclideanSpace.basisFun (Fin (n+1)) ℝ 0 := by
  ext i
  simp [basisFirst,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,eq_comm]

/-- Actual orthogonal/upper-triangular QR for every finite real square input.
Gram-Schmidt's orthogonal completion also handles singular columns. -/
def qrBasis (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1))) : OrthonormalBasis (Fin (n+1)) ℝ (E (Fin (n+1))) :=
  gramSchmidtOrthonormalBasis (by simp) (fun j=>A (EuclideanSpace.basisFun (Fin (n+1)) ℝ j))
def qrQ (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1))) : E (Fin (n+1))≃ₗᵢ[ℝ] E (Fin (n+1)) := (qrBasis A).repr.symm
def qrR (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1))) : E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)) :=
  (qrQ A).symm.toLinearEquiv.toLinearMap.comp A

lemma qr_exact (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)))(x:E (Fin (n+1))) :
    qrQ A (qrR A x)=A x := by simp [qrQ,qrR]

theorem qr_upper (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1))) (i j:Fin (n+1))(h:i<j):
    qrR A (basisFirst i) j=0 :=by
  have hbase:basisFirst i=EuclideanSpace.basisFun (Fin (n+1)) ℝ i:=by ext k; simp [basisFirst,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,eq_comm]
  rw [hbase]
  exact gramSchmidtOrthonormalBasis_inv_triangular' _ _ h

lemma qr_first (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1))) :
  qrR A (basisFirst 0)=(qrR A (basisFirst 0) 0) • basisFirst 0 := by
  ext j
  by_cases h:j=0
  · subst j; simp [basisFirst]
  · have hh:(0:Fin (n+1))<j:=Fin.pos_iff_ne_zero.mpr h
    rw [qr_upper A 0 j hh]; simp [basisFirst,h]

def qrOrbit (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1))) : ℕ→E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1))
| 0=>A
| k+1=>(qrR (qrOrbit A k)).comp (qrQ (qrOrbit A k)).toLinearEquiv.toLinearMap

lemma qr_pow_scale (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)))(k:ℕ):
    ∃c:ℝ, vpowers A (basisFirst 0) k=c • accum (fun j=>qrQ (qrOrbit A j)) k (basisFirst 0) :=by
  induction k with
  | zero=>exact ⟨1,by simp [vpowers,accum]⟩
  | succ k ih=>
    obtain ⟨c,hc⟩:=ih
    let T:=qrOrbit A
    let Q:=fun j=>qrQ (T j)
    let R:=fun j=>qrR (T j)
    let e:E (Fin (n+1)):=basisFirst 0
    let r:=R k e 0
    refine ⟨c*r,?_⟩
    rw [vpowers,hc,map_smul,intertwine A T R Q (by rfl) (fun j x=>(qr_exact _ _).symm) (fun _ _=>rfl) k e]
    change c • accum Q k (T k e)= (c*r) • accum Q (k+1) e
    rw [←qr_exact (T k) e,qr_first]
    change c • accum Q k (Q k (r • e))=_
    rw [map_smul,map_smul,smul_smul];rfl

def powerProbe (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)))(k:ℕ):ℝ :=
  let y:=vpowers A (basisFirst 0) k
  ‖A y-(⟪y,A y⟫/‖y‖^2) • y‖ / ‖y‖

def qrProbe (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)))(k:ℕ):ℝ :=
   ‖qrOrbit A k (basisFirst 0)-(qrOrbit A k (basisFirst 0) 0) • basisFirst 0‖

lemma inner_basis0 (x:E (Fin (n+1))) : ⟪basisFirst 0,x⟫=x 0 := by
  rw [basis_zero_eq]
  exact ((EuclideanSpace.basisFun (Fin (n+1)) ℝ).repr_apply_apply x 0).symm

theorem probe_eq_nonzero (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)))(k:ℕ)
    (hy:vpowers A (basisFirst 0) k≠0):
    powerProbe A k=qrProbe A k :=by
  obtain ⟨c,hc⟩:=qr_pow_scale A k
  have hnz:c≠0:=by intro h; rw [hc,h,zero_smul] at hy; exact hy rfl
  let T:=qrOrbit A
  let Q:=fun j=>qrQ (T j)
  let R:=fun j=>qrR (T j)
  let U:=accum Q k
  let e:E (Fin (n+1)):=basisFirst 0
  have he:‖e‖=1:=basisFirst_norm 0
  have hA:A (U e)=U (T k e):=intertwine A T R Q rfl (fun j x=>(qr_exact _ _).symm) (fun _ _=>rfl) k e
  unfold powerProbe qrProbe; dsimp only
  rw [hc]
  change ‖A (c • U e) - (⟪c • U e,A (c • U e)⟫/‖c • U e‖^2)•(c • U e)‖/‖c • U e‖ = ‖T k e-(T k e 0)•e‖
  rw [map_smul,hA]
  have hi: ⟪c • U e,c • U (T k e)⟫/‖c • U e‖^2=T k e 0:=by
    rw [real_inner_smul_left,real_inner_smul_right,U.inner_map_map,inner_basis0,norm_smul,U.norm_map,he,mul_one,Real.norm_eq_abs,sq_abs]
    field_simp [hnz] <;> ring
  rw [hi,smul_comm (T k e 0) c,←smul_sub,←map_smul,←map_sub,norm_smul,norm_smul,U.norm_map,U.norm_map,he,mul_one]
  exact mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hnz)

theorem powerProbe_zero (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)))(k:ℕ)(h:vpowers A (basisFirst 0) k=0):
    powerProbe A k=0:=by simp [powerProbe,h]

lemma nonzero_power_next (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)))(k:ℕ)
    (hy:vpowers A (basisFirst 0) k≠0)(h:0<qrProbe A k):
    vpowers A (basisFirst 0) (k+1)≠0 :=by
  obtain ⟨c,hc⟩:=qr_pow_scale A k
  let U:=accum (fun j=>qrQ (qrOrbit A j)) k
  let e:E (Fin (n+1)):=basisFirst 0
  have hnz:c≠0:=by intro h; rw [hc,h,zero_smul] at hy; exact hy rfl
  have hT:qrOrbit A k e≠0:=by intro ht; simp [qrProbe,e,ht] at h
  have hA:A (U e)=U (qrOrbit A k e):=
    intertwine A (qrOrbit A) (fun j=>qrR (qrOrbit A j)) (fun j=>qrQ (qrOrbit A j)) rfl
      (fun j x=>(qr_exact _ _).symm) (fun _ _=>rfl) k e
  rw [vpowers,hc,map_smul]
  change c • A (U e)≠0
  rw [hA]; exact smul_ne_zero hnz (fun H=>hT (U.injective (by simpa using H)))

/-- Prefix-survival events for the actual QR iteration and an explicit measurable
power formula coincide even for singular inputs, with no choice of factors on
a null set and no measurability premise for the factor selection. -/
theorem qr_survives_eq_power (A:E (Fin (n+1))→ₗ[ℝ] E (Fin (n+1)))(N:ℕ)(t:ℝ)(ht:0<t):
    (∀k≤N,t≤qrProbe A k) ↔ (∀k≤N,t≤powerProbe A k) :=by
  constructor
  · intro h
    have nz (k:ℕ)(hk:k≤N):vpowers A (basisFirst 0) k≠0:=by
      induction k with
      | zero=> exact fun hz=>by have hn:=basisFirst_norm (0:Fin (n+1));simp [vpowers] at hz;rw [hz,norm_zero] at hn;norm_num at hn
      | succ k ih=>exact nonzero_power_next A k (ih (by omega)) (ht.trans_le (h k (by omega)))
    intro k hk; rw [probe_eq_nonzero A k (nz k hk)]; exact h k hk
  · intro h k hk
    have nz:vpowers A (basisFirst 0) k≠0:=by
      intro H; have :=h k hk; rw [powerProbe_zero A k H] at this;linarith
    rw [←probe_eq_nonzero A k nz];exact h k hk

#print axioms qr_upper
#print axioms qr_survives_eq_power
end
end QRRebuild
