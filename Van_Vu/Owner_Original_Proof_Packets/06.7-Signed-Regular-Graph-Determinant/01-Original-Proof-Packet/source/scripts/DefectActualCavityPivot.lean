import scripts.DefectActualRestoreRootWard
/-! Actual inverse-diagonal Schur equation at one vertex, obtained by sandwiching
the zero-padded physical minor with the *original* spectral matrix. No off-shell
inverse or Schur complement nonvanishing premise is postulated. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
namespace Vu.DefectActualCavityPivot
variable {V:Type*} [Fintype V] [DecidableEq V]
abbrev M:=Matrix V V ℂ
def unitAt (u:V):M (V:=V):=fun i j=>if i=u then if j=u then 1 else 0 else 0
def minor (H:M (V:=V)) (z:ℂ) (u:V):M (V:=V):=fun i j=>
    if hi:i≠u then if hj:j≠u then green (deletedMatrix H u) z ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
theorem rank_entry (Q:M (V:=V)) (u i j:V):(Q*unitAt u*Q) i j=Q i u*Q u j:=by
  simp [Matrix.mul_apply,unitAt,Finset.mul_sum,Finset.sum_ite_eq',ite_mul,mul_ite]
theorem physical (H:M (V:=V)) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (u:V):
    let Q:=green H z
    minor H z u=Q-(Q u u)⁻¹ • (Q*unitAt u*Q):=by
  intro Q
  have hq:Q u u≠0:=green_diagonal_ne_zero H hH z hz u
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,rank_entry]
  by_cases hi:i=u
  · subst i;simp only [minor,dif_neg (not_not_intro rfl)]
    field_simp [hq]
  · by_cases hj:j=u
    · subst j;simp only [minor,dif_pos hi,dif_neg (not_not_intro rfl)]
      field_simp [hq]
    · simp only [minor,dif_pos hi,dif_pos hj,green_deleted_vertex H hH z hz]
      dsimp only [Q];ring
theorem exact_sandwich (H:M (V:=V)) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (u:V):
    let S:=spectralMatrix H z
    S*(minor H z u)*S=S-(green H z u u)⁻¹ • unitAt u:=by
  intro S
  let Q:=green H z
  have hSQ:S*Q=1:=spectralMatrix_mul_green H hH z hz
  have hQS:Q*S=1:=green_mul_spectralMatrix H hH z hz
  have L:S*(Q*unitAt u*Q)*S=unitAt u:=by
    calc
      _=(S*Q)*unitAt u*(Q*S):=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hSQ,hQS,Matrix.one_mul,Matrix.mul_one]
  rw [physical H hH z hz]
  change S*(Q-(Q u u)⁻¹ • (Q*unitAt u*Q))*S=_
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hSQ,Matrix.one_mul,L]
theorem pivot (H:M (V:=V)) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (u:V):
    let S:=spectralMatrix H z
    (green H z u u)⁻¹=S u u-(S*(minor H z u)*S) u u:=by
  intro S
  have h:=congrArg (fun A:M (V:=V)=>A u u) (exact_sandwich H hH z hz u)
  change (S*minor H z u*S) u u=(S-(green H z u u)⁻¹ • unitAt u) u u at h
  simpa only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,unitAt,if_true,mul_one,sub_sub_cancel] using
     congrArg (fun a:ℂ=>S u u-a) h.symm
#print axioms physical
#print axioms exact_sandwich
#print axioms pivot
end Vu.DefectActualCavityPivot
