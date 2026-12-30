import QRFullChart
import QRRebuildGaussian
open MeasureTheory ProbabilityTheory Set SmoothedGaussian
open scoped ENNReal NNReal RealInnerProductSpace
namespace QRRebuild
noncomputable section

theorem unshifted_QR_infinite_Gaussian_mean (n:ℕ) (v:ℝ≥0) (hv:v≠0) (a:Data (Fin (n+2))):
    (∫⁻ g:Data (Fin (n+2)),∑' N:ℕ,(canonicalSurvives (n:=n+1) N).indicator
      (fun _ :Data (Fin (n+2))=>(1:ℝ≥0∞)) (g+a) ∂isotropic v)=⊤ :=by
  let ι:=Fin (n+2)
  let i:ι:=0
  let j:ι:=1
  have hij:i≠j:=by exact Fin.zero_ne_one
  obtain ⟨astar,R0,hR0,f,hf,hf1,hchart⟩:=complete_chart i j hij (refLambda n) (ref_inj n)
    (by simp [i,refLambda]) (by simp [j,refLambda]) (ref_other n)
  apply arbitrary_center_harmonic v hv (idUnit (ι:=ι)) idUnit_norm R0 hR0 f hf hf1 (1/1000) (by norm_num) (by norm_num)
    astar a (canonicalSurvives (n:=n+1)) canonicalSurvives_measurable
  intro N g hg
  let z := SmoothedGaussian.residual (idUnit (ι:=ι)) g
  let t := normalCoord (idUnit (ι:=ι)) g
  let d := diagScale ι
  have hg1 : ‖z‖≤R0 := hg.1
  have hg2 : |t-f z|≤1/(1000*(N+1:ℝ)) := by
    have hh := hg.2
    convert hh using 1 <;> field_simp <;> ring
  have he : ‖basisFirst (0:ι)‖=1 := basisFirst_norm 0
  obtain ⟨V,lam0,hdiag0,hV,hVi,hoi,hoj,hi,hj,hother,hbal⟩ := hchart z hg1
  let lam := fun l=>lam0 l+d*t
  let m := max |lam i| |lam j|
  have hd : 0<d := diagScale_pos
  have hd1 : d≤1 := diagScale_le
  have hbal' : d*f z=-(lam0 i+lam0 j)/2 := hbal
  have hb := shift_balanced lam0 i j hi hj (fun l hl1 hl2=>by
      have hh:=hother l hl1 hl2; rw [abs_of_nonneg (by linarith : 0≤lam0 l)];exact hh.2)
      d t (f z) hd hd1 hbal' N hg2
  change (3/4:ℝ)≤lam i ∧ lam j≤ -3/4 ∧ 0<m ∧ (∀ l, |lam l|≤m) ∧
      m*(1-1/(8*(N+1:ℝ)))≤|lam i| ∧ m*(1-1/(8*(N+1:ℝ)))≤|lam j| at hb
  obtain ⟨hli,hlj,hm,hmax,hbi,hbj⟩ := hb
  have hdtf : |d*(t-f z)|≤1/1000 := by
    have h0 : |t-f z|≤1/1000 := hg2.trans (by apply one_div_le_one_div_of_le (by norm_num);nlinarith [Nat.cast_nonneg (α:=ℝ) N])
    rw [abs_mul,abs_of_pos hd]; nlinarith [mul_le_mul_of_nonneg_left h0 hd.le]
  have hdf : |d*f z|≤1/16 := by
    rw [hbal',abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hs := abs_add_le (lam0 i-1) (lam0 j+1)
    rw [show lam0 i-1+(lam0 j+1)=lam0 i+lam0 j by ring] at hs
    linarith
  have hdt : |d*t|≤1/8 := by
    have hh:=abs_add_le (d*f z) (d*(t-f z));rw [show d*f z+d*(t-f z)=d*t by ring] at hh;linarith
  have hnz (l:ι): lam l≠0 := by
    by_cases h:l=i
    · subst l; linarith
    by_cases h':l=j
    · subst l; linarith
    have hh:=hother l h h'; dsimp [lam]; linarith [(abs_le.mp hdt).1]
  have hmatrix : g+astar=astar+z+t • idUnit := by
    dsimp [z,t]; unfold SmoothedGaussian.residual; abel
  have hdiag : ∀ x l,(V.symm (op (g+astar) x)) l=lam l*(V.symm x) l := by
    intro x l
    rw [hmatrix,op_add,op_smul,op_idUnit,map_add,map_smul,map_smul,smul_smul]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hdiag0]
    dsimp [lam,d];ring
  have hinj : Function.Injective (op (g+astar)) := by
    intro x y h;apply V.symm.injective;ext l
    have hh:=congrArg (fun q:E ι => (V.symm q) l) h
    change (V.symm (op (g+astar) x)) l = (V.symm (op (g+astar) y)) l at hh
    rw [hdiag,hdiag] at hh
    exact mul_left_cancel₀ (hnz l) hh
  intro k hk
  let A:=op (g+astar)
  let T:=qrOrbit A
  let Q:=fun k=>qrQ (T k)
  let R:=fun k=>qrR (T k)
  let e:E ι:=basisFirst 0
  let r:=fun k=>R k e 0
  have hT:T 0=A:=rfl
  have hQR:∀k x,T k x=Q k (R k x):=fun k x=>(qr_exact _ _).symm
  have hRQ:∀k x,T (k+1) x=R k (Q k x):=fun _ _=>rfl
  have hr:∀k,R k e=r k • e:=fun k=>qr_first _
  have hinjT (k:ℕ):Function.Injective (T k):=by
    induction k with
    | zero=>exact hinj
    | succ k ih=>
      intro x y h
      apply (Q k).injective
      apply ih
      rw [hQR,hQR,←hRQ,←hRQ,h]
  have hrn (k:ℕ):r k≠0:=by
    intro H
    have h1:R k e=R k 0:=by rw [hr,H,zero_smul,map_zero]
    have he0:e=0:=(hinjT k) (by rw [hQR,hQR,h1])
    change ‖e‖=1 at he
    rw [he0,norm_zero] at he; norm_num at he
  exact actual_qr_residual A T R Q hT hQR hRQ e he r hr hrn V lam hdiag hV hVi i j hli hlj hoi hoj m hm hmax N k hk hbi hbj (T k e 0)

#print axioms unshifted_QR_infinite_Gaussian_mean
#check @unshifted_QR_infinite_Gaussian_mean
end
end QRRebuild
