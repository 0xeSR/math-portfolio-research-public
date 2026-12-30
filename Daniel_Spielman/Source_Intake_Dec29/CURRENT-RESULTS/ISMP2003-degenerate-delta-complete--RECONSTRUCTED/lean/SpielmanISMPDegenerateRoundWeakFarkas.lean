import SpielmanISMPDegenerateRoundGeom
import Mathlib.Analysis.LocallyConvex.Separation
namespace ISMPDegenerateRound
open Set Finset Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {J E:Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma functional_as_sum (f:StrongDual ℝ (Y J))(v:Y J):
    f v=∑j,v j*f (Pi.single j 1):=by
  have he:v=∑j,v j • (Pi.single j (1:ℝ) : Y J):=by
    ext i
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Finset.sum_ite_eq']
  calc
    f v=f (∑j,v j • (Pi.single j (1:ℝ) : Y J)):=congrArg f he
    _=∑j,v j*f (Pi.single j 1):=by simp [map_sum,map_smul,smul_eq_mul]

/-- Weak Farkas certificate by separating the affine residual image from
the open positive orthant. Sufficient for relaxed tangent duality. -/
theorem weak_affine_farkas (L:E→ₗ[ℝ]Y J)(b:Y J)
    (h:¬∃x:E,∀j,L x j≤b j):
    ∃w:Y J,(∀j,0≤w j) ∧ (∃j,0<w j) ∧
      (∀x:E,∑j,w j*L x j=0) ∧ (∑j,w j*b j≤0):=by
  classical
  let P:Set (Y J):={v|∀j,0<v j}
  let R:Set (Y J):=Set.range (fun x:E=>b-L x)
  have hP:Convex ℝ P:=by
    intro x hx y hy a c ha hc hac
    intro j
    change 0<a*x j+c*y j
    have h1:=hx j
    have h2:=hy j
    by_cases h0:a=0
    · rw [h0,zero_mul,zero_add]
      exact mul_pos (by linarith) h2
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h0)) h1) (mul_nonneg hc h2.le)
  have hPo:IsOpen P:=by
    have he:P=Set.univ.pi (fun _ : J=>Set.Ioi (0:ℝ)):=by
      ext v;simp [P,Set.mem_pi]
    rw [he]
    exact isOpen_set_pi Set.finite_univ (fun _ _=>isOpen_Ioi)
  have hR:Convex ℝ R:=by
    intro u hu v hv a c ha hc hac
    obtain ⟨x,rfl⟩:=hu
    obtain ⟨y,rfl⟩:=hv
    refine ⟨a•x+c•y,?_⟩
    ext j
    simp [map_add,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [congrArg (fun t:ℝ=>t*b j) hac]
  have hdis:Disjoint P R:=by
    apply Set.disjoint_left.mpr
    intro v hv hvr
    obtain ⟨x,rfl⟩:=hvr
    apply h
    refine ⟨x,?_⟩
    intro j
    have hh:=hv j
    change 0<b j-L x j at hh
    linarith
  obtain ⟨f,u,hfP,hfR⟩:=geometric_hahn_banach_open hP hPo hR hdis
  let w:Y J:=fun j=>-f (Pi.single j (1:ℝ))
  have hrep(v:Y J):f v=-(∑j,w j*v j):=by
    rw [functional_as_sum f v,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [w];ring
  have hnn(j:J):0≤w j:=by
    by_contra! hj
    let e:Y J:=Pi.single j 1
    have he:0<f e:=by
      dsimp [w] at hj
      change 0 < f (Pi.single j 1)
      linarith
    let t:ℝ:=(|u|+|f (1:Y J)|+1)/(f e)
    have ht:0<t:=div_pos (by positivity) he
    have hp : (1+t•e:Y J)∈P :=by
      intro k
      change 0<1+t*e k
      have hek:0≤e k:=by simp [e,Pi.single_apply];split <;>norm_num
      nlinarith [mul_nonneg ht.le hek]
    have hh:=hfP _ hp
    simp only [map_add,map_smul,smul_eq_mul] at hh
    have htE:t*f e=|u|+|f (1:Y J)|+1:=by dsimp [t];field_simp
    rw [htE] at hh
    linarith [le_abs_self u,neg_abs_le (f (1:Y J))]
  have hzero(x:E):f (L x)=0:=by
    by_contra hn
    let t:ℝ:=(f b-u+1)/(f (L x))
    have hh:=hfR (b-L (t•x)) ⟨t•x,rfl⟩
    simp only [map_sub,map_smul,smul_eq_mul] at hh
    have he:t*f (L x)=f b-u+1:=by dsimp [t];field_simp
    rw [he] at hh
    linarith
  have hu:0≤u:=by
    by_contra! hu
    let t:ℝ:=(-u)/(2*(|f (1:Y J)|+1))
    have ht:0<t:=div_pos (neg_pos.mpr hu) (by positivity)
    have hp:(t•(1:Y J))∈P:=by intro j;simpa [Pi.smul_apply,smul_eq_mul] using ht
    have hh:=hfP _ hp
    simp only [map_smul,smul_eq_mul] at hh
    have he:t*(2*(|f (1:Y J)|+1))=-u:=by dsimp [t];field_simp
    have hle:=mul_le_mul_of_nonneg_left (neg_abs_le (f (1:Y J))) ht.le
    nlinarith
  have hfb:u≤f b:=by
    have hmem:b∈R:=⟨0,by simp⟩
    exact hfR b hmem
  have hpos:∃j,0<w j:=by
    by_contra! h
    have h0(j:J):w j=0:=le_antisymm (h j) (hnn j)
    have hfb0:f b=0:=by rw [hrep];simp [h0]
    have h1:f (1:Y J)=0:=by rw [hrep];simp [h0]
    have hp:(1:Y J)∈P:=by intro j;simp
    have hh:=hfP _ hp
    linarith
  refine ⟨w,hnn,hpos,?_,?_⟩
  · intro x
    have hh:=hzero x
    rw [hrep] at hh
    linarith
  · rw [hrep] at hfb
    linarith

#print axioms weak_affine_farkas
end
end ISMPDegenerateRound
