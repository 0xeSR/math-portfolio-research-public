import scripts.DefectActualTransformedCovariance
import scripts.DefectActualStarSurgery
import Mathlib.Logic.Equiv.Fin.Basic
/-! Exact factorization of the leading two-root common-event comparison,
on the actual coordinate law *before* restriction. There is no assumed
independence of two marked roots conditional on acceptance. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross
  Vu.DefectActualTransformedCovariance Vu.DefectUniformGraphEndpoint Vu.DefectActualConditionalSwitchDrift
namespace Vu.DefectActualTwoStarMean
variable {N d : ℕ} (g : RegularGraph N d)
abbrev RootMark:=(Σ v : Fin N,(Fin d≃ g.val.neighborSet v)×(Fin d→OrientedEdge g))
def groupEquiv (j : ℕ) : Coordinates g j ≃ (Fin j→RootMark g) where
  toFun t:=fun i=>⟨t.1 i,t.2.1 i,t.2.2 i⟩
  invFun x:=⟨fun i=>(x i).1,fun i=>(x i).2.1,fun i=>(x i).2.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem prod_expect {A B : Type*} [Fintype A] [Fintype B] (F : A×B→ℂ) :
    (𝔼 x,F x)=𝔼 a,𝔼 b,F (a,b) := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product (Finset.univ : Finset A) (Finset.univ : Finset B) F

theorem split_expect {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    [DecidableEq A] (i k : A) (hik : k≠i) (F : B→B→ℂ) :
    (𝔼 e : A→B,F (e i) (e k))=𝔼 a : B,𝔼 b : B,F a b := by
  let s : {l : A // l≠i}:=⟨k,hik⟩
  let E:=Equiv.funSplitAt i B
  let D:=Equiv.funSplitAt s B
  have hD (a : B) : (𝔼 b : {l : A // l≠i}→B,F a (b s))=𝔼 b : B,F a b := by
    rw [Fintype.expect_equiv D (fun b=>F a (b s)) (fun u=>F a u.1) (fun _=>rfl),prod_expect]
    simp only [Fintype.expect_const]
  rw [Fintype.expect_equiv E (fun e=>F (e i) (e k))
    (fun u=>F u.1 (u.2 s)) (fun _=>rfl),prod_expect]
  simp only [hD]

theorem root_remote_mean (hN : 0<N) (hd : 0<d)
    (i k : Fin d) (hik : k≠i) (F : OrientedEdge g→OrientedEdge g→ℂ) :
    (𝔼 a : RootMark g,F (a.2.2 i) (a.2.2 k))=𝔼 p : OrientedEdge g,𝔼 q : OrientedEdge g,F p q := by
  have he : 0<Fintype.card (OrientedEdge g) := by rw [orientedEdge_card];positivity
  letI : Nonempty (OrientedEdge g):=Fintype.card_pos_iff.mp he
  letI : Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  let avg:=𝔼 p : OrientedEdge g,𝔼 q : OrientedEdge g,F p q
  have he' : (𝔼 a : Fin d→OrientedEdge g,F (a i) (a k))=avg:=split_expect i k hik F
  have hsum : (∑ a : Fin d→OrientedEdge g,F (a i) (a k))=
      (Fintype.card (Fin d→OrientedEdge g):ℂ)*avg := by
    rw [Fintype.expect_eq_sum_div_card] at he'
    exact (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)).mp he' |>.trans (mul_comm _ _)
  rw [Fintype.expect_eq_sum_div_card]
  dsimp only [RootMark]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.card_sigma,Fintype.card_prod,
    hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hdeg (v : Fin N) : Fintype.card (Fin d ≃ g.val.neighborSet v)=d.factorial := by
    have E : Fin d ≃ g.val.neighborSet v:=Fintype.equivOfCardEq
      (by rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,g.property.degree_eq])
    rw [Fintype.card_equiv E,Fintype.card_fin]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  change _ = avg
  push_cast
  apply (div_eq_iff (by
    norm_cast
    exact mul_ne_zero hN.ne' (mul_ne_zero (Nat.factorial_ne_zero _) Fintype.card_ne_zero))).mpr
  ring

theorem two_root_mean (F H : RootMark g→ℂ) :
    (𝔼 t : Coordinates g 2,F (groupEquiv g 2 t 0)*H (groupEquiv g 2 t 1))=
      (𝔼 a : RootMark g,F a)*(𝔼 b : RootMark g,H b) := by
  let E:=(groupEquiv g 2).trans (finTwoArrowEquiv _)
  calc
    _=(𝔼 u : RootMark g × RootMark g,F u.1*H u.2):=Fintype.expect_equiv E _ _ (fun _=>rfl)
    _=_:=by rw [prod_expect];exact (Fintype.expect_mul_expect _ _).symm

theorem linear_mean (η t : ℝ) (hη : 0<η) (hN : 0<N) (hd : 0<d) (b c : Bool)
    (i k : Fin d) (hik : k≠i) :
    (𝔼 a : RootMark g,transformed g η t b c (a.2.2 i) (a.2.2 k))=
       (1+(t:ℂ)*Complex.I)^2*R0 (N:=N) (d:=d) η := by
  rw [root_remote_mean g hN hd i k hik]
  have he : 0<Fintype.card (OrientedEdge g) := by rw [orientedEdge_card];positivity
  letI : Nonempty (OrientedEdge g):=Fintype.card_pos_iff.mp he
  simp only [transformed,Finset.expect_sum_comm,←Finset.mul_expect,C,
    fixed_cross_mean g hd η hη,Fintype.expect_const]
  cases b <;> cases c <;> simp [U,Fintype.sum_bool] <;> ring

theorem actual_disjoint_linear_mean (η t : ℝ) (hη : 0<η) (hN : 0<N) (hd : 0<d)
    (b c b' c' : Bool) (i k i' k' : Fin d) (hik : k≠i) (hik' : k'≠i') :
    (𝔼 x : Coordinates g 2,
      transformed g η t b c (x.2.2 0 i) (x.2.2 0 k)*
      star (transformed g η t b' c' (x.2.2 1 i') (x.2.2 1 k')))=
     ((1+(t:ℂ)*Complex.I)^2*R0 (N:=N) (d:=d) η)*
     star ((1+(t:ℂ)*Complex.I)^2*R0 (N:=N) (d:=d) η) := by
  let F:=fun a : RootMark g=>transformed g η t b c (a.2.2 i) (a.2.2 k)
  let H:=fun a : RootMark g=>transformed g η t b' c' (a.2.2 i') (a.2.2 k')
  rw [show (𝔼 x : Coordinates g 2,transformed g η t b c (x.2.2 0 i) (x.2.2 0 k)*
      star (transformed g η t b' c' (x.2.2 1 i') (x.2.2 1 k')))=
      (𝔼 a,F a)*(𝔼 b,star (H b)) from two_root_mean g F (fun a=>star (H a))]
  have hh : (𝔼 a,star (H a))=star (𝔼 a,H a) := by
    simp only [Fintype.expect_eq_sum_div_card,star_div₀,star_sum,star_natCast]
  rw [hh]
  dsimp only [F,H]
  rw [linear_mean g η t hη hN hd _ _ i k hik,linear_mean g η t hη hN hd _ _ i' k' hik']
#print axioms root_remote_mean
#print axioms two_root_mean
#print axioms linear_mean
#print axioms actual_disjoint_linear_mean
end Vu.DefectActualTwoStarMean
