import scripts.DefectActualBicyclicFlux
import LocalLaw.GraphBallCounting
/-! The true j root locations and jd remote tails are uniform independent
vertices even after the choices of dependent neighbor bijections. No
independence conditional on imposing a locality event is asserted. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualAnchorSeparation
variable {N d j : ℕ}
abbrev Base (N d j : ℕ):=(Fin j→Fin N)×(Fin j→Fin d→Fin N)
abbrev Rem (g : RegularGraph N d) (b : Base N d j):=
  ((i:Fin j)→(Fin d ≃ g.val.neighborSet (b.1 i)))×((i:Fin j)→(k:Fin d)→ g.val.neighborSet (b.2 i k))
def eqv (g : RegularGraph N d) (j : ℕ) :
    Coordinates g j ≃ Σ b : Base N d j,Rem g b where
  toFun x:=⟨⟨x.1,fun i k=>(x.2.2 i k).1⟩,x.2.1,fun i k=>(x.2.2 i k).2⟩
  invFun x:=⟨x.1.1,x.2.1,fun i k=>⟨x.1.2 i k,x.2.2 i k⟩⟩
  left_inv _:=rfl
  right_inv _:=rfl

abbrev I (d j : ℕ):= Fin j ⊕ (Fin j×Fin d)
def vertexEquiv : Base N d j ≃ (I d j→Fin N) where
  toFun b:=Sum.elim b.1 (fun ik=>b.2 ik.1 ik.2)
  invFun r:=⟨fun i=>r (.inl i),fun i k=>r (.inr (i,k))⟩
  left_inv _:=rfl
  right_inv _:=by funext x;cases x <;> rfl
def anchor (g : RegularGraph N d) (x : Coordinates g j) : I d j→Fin N :=
  vertexEquiv (eqv g j x).1

theorem rem_card (g : RegularGraph N d) (b : Base N d j) :
    Fintype.card (Rem g b)=d.factorial^j*d^(d*j) := by
  have hc (v : Fin N) : Fintype.card (Fin d ≃ g.val.neighborSet v)=d.factorial := by
    have E : Fin d ≃ g.val.neighborSet v:=Fintype.equivOfCardEq
      (by rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,g.property.degree_eq])
    rw [Fintype.card_equiv E,Fintype.card_fin]
  simp only [Rem,Fintype.card_prod,Fintype.card_pi,hc,
    SimpleGraph.card_neighborSet_eq_degree,g.property.degree_eq,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]

theorem actual_anchors_iid (g : RegularGraph N d) (j : ℕ) (hd : 0<d)
    (F : (I d j→Fin N)→ℝ) : (𝔼 x : Coordinates g j,F (anchor g x))=𝔼 a,F a := by
  let f:=fun b : Base N d j=>F (vertexEquiv b)
  have hf : (𝔼 x : Coordinates g j,F (anchor g x))=
    (𝔼 x : Σ b : Base N d j,Rem g b,f x.1):=Fintype.expect_equiv (eqv g j) _ _ (fun _=>rfl)
  rw [hf,←Fintype.expect_equiv vertexEquiv f F (fun _=>rfl)]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_sigma,Fintype.card_sigma,
    rem_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul, Nat.cast_pow]
  rw [←Finset.mul_sum]
  have h0 : (d.factorial:ℝ)^j*(d:ℝ)^(d*j)≠0 :=by positivity
  rw [mul_comm ((d.factorial:ℝ)^j*(d:ℝ)^(d*j))]
  rw [mul_div_mul_right _ _ h0]
  push_cast; rfl

theorem prod_expect {A B : Type*} [Fintype A] [Fintype B] (F : A×B→ℝ) :
    (𝔼 x,F x)=𝔼 a,𝔼 b,F (a,b) := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product (Finset.univ : Finset A) (Finset.univ : Finset B) F

theorem pair_expect {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] [DecidableEq A]
    (i k : A) (hik : k≠i) (F : B→B→ℝ) :
    (𝔼 e : A→B,F (e i) (e k))=𝔼 a : B,𝔼 b : B,F a b := by
  let s : {l : A // l≠i}:=⟨k,hik⟩
  let E:=Equiv.funSplitAt i B
  let D:=Equiv.funSplitAt s B
  have hD (a : B) : (𝔼 b : {l : A // l≠i}→B,F a (b s))=𝔼 b : B,F a b := by
    rw [Fintype.expect_equiv D (fun b=>F a (b s)) (fun u=>F a u.1) (fun _=>rfl),prod_expect]
    simp only [Fintype.expect_const]
  rw [Fintype.expect_equiv E (fun e=>F (e i) (e k)) (fun u=>F u.1 (u.2 s)) (fun _=>rfl),prod_expect]
  simp only [hD]

theorem actual_pair_near (g : RegularGraph N d) (R : ℕ) (hN : 0<N) (hd : 0<d)
    (i k : I d j) (hk : k≠i) :
    (𝔼 t : Coordinates g j,if anchor g t k∈LocalLaw.graphBallVertices g.val (anchor g t i) R
      then (1:ℝ) else 0)≤((d+1:ℕ):ℝ)^R/(N:ℝ) := by
  letI : Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  let F:=fun a b : Fin N=>if b∈LocalLaw.graphBallVertices g.val a R then (1:ℝ) else 0
  change (𝔼 t : Coordinates g j,F (anchor g t i) (anchor g t k))≤_
  rw [actual_anchors_iid g j hd (fun x=>F (x i) (x k)),pair_expect i k hk F]
  have hrow (a : Fin N) : (𝔼 b : Fin N,F a b)≤((d+1:ℕ):ℝ)^R/(N:ℝ) := by
    dsimp only [F]
    rw [Fintype.expect_eq_sum_div_card,←Finset.sum_filter]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh:=LocalLaw.graphBall_card_bound g.val a d (fun v=>(g.property v).le) R
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hh
    exact_mod_cast hh
  exact (Finset.expect_le_expect (fun a _=>hrow a)).trans_eq (Fintype.expect_const _)
#print axioms actual_anchors_iid
#print axioms actual_pair_near
end Vu.DefectActualAnchorSeparation
