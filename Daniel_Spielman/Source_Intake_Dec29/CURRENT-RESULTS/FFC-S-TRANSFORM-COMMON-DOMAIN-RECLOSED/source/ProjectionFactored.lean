import ProjectionODE
open Finset Polynomial
namespace FFCProj
noncomputable section
/-- Evaluation of the true polynomial differential equation for the projection pair. -/
theorem eval_ode {d k h:ℕ}(hk:k≤d)(hh:h≤d)(s:ℝ):
   let f:=revProj d k h
   s*(1-s)*f.derivative.derivative.eval s +
    (-(d:ℝ)-(1-(k:ℝ)-h)*s)*f.derivative.eval s -
    (k:ℝ)*h*f.eval s = 0 := by
  dsimp only
  have he := congrArg (fun p : ℝ[X] => p.eval s) (proj_ode hk hh)
  simp [polar,derivative_mul,derivative_sub,sub_mul,mul_sub] at he
  linarith only [he]

def fac {m:ℕ} (S : Finset (Fin m)) (g:Fin m→ℝ) : ℝ[X] := ∏ i ∈ S,(1-C (g i)*X)

theorem factored_derivatives {m:ℕ}(g:Fin m→ℝ)(s:ℝ)(S:Finset (Fin m))
    (hn:∀ i∈S,1-s*g i ≠0) :
  let f := fac S g
  let u := fun i=>g i/(1-s*g i)
  f.derivative.eval s = -f.eval s*(∑ i∈S,u i) ∧
  f.derivative.derivative.eval s = f.eval s*((∑ i∈S,u i)^2 - ∑ i∈S,(u i)^2) := by
  classical
  dsimp only
  induction S using Finset.induction_on with
  | empty => simp [fac]
  | @insert i S hi ih =>
    obtain ⟨hd,hdd⟩ := ih (fun j hj => hn j (mem_insert_of_mem hj))
    let q := fac S g
    let u := g i/(1-s*g i)
    have hg : g i = (1-s*g i)*u := by simpa only [u,mul_comm] using (div_mul_cancel₀ (g i) (hn i (mem_insert_self _ _))).symm
    have hf : fac (insert i S) g = (1-C (g i)*X)*q := by simp [fac,q,hi]
    rw [hf]
    simp only [derivative_mul,derivative_sub,derivative_one,derivative_C,derivative_X,
      zero_mul,zero_add,mul_one,zero_sub,derivative_add,derivative_neg,neg_zero,
      eval_add,eval_sub,eval_one,eval_mul,eval_C,eval_X,eval_neg,eval_zero,
      sum_insert hi]
    dsimp [q] at *
    rw [hd,hdd]
    let v := ∑ j∈S,g j/(1-s*g j)
    let v2 := ∑ j∈S,(g j/(1-s*g j))^2
    let e := (fac S g).eval s
    change -g i*e+(1-g i*s)*(-e*v) = -((1-g i*s)*e)*(u+v) ∧
      -g i*(-e*v)+(-g i*(-e*v)+(1-g i*s)*(e*(v^2-v2))) =
        (1-g i*s)*e*((u+v)^2-(u^2+v2))
    constructor
    · linear_combination e * (-hg)
    · linear_combination 2*e*v*hg

theorem projection_bound_actual {d k h:ℕ} (hd : 0<d) (hk : k≤d) (hh : h≤d)
    (g:Fin d→ℝ) (h0:∀i,0≤g i) (h1:∀i,g i≤1)
    (hf : revProj d k h=fac univ g)
    {s w:ℝ} (hs:0<s) (hw:0<w) (hbar:∀ i,0<1-s*g i)
    (hlev:(∑i,s*g i/(1-s*g i))/(d:ℝ)=w):
    1/s≤(((d:ℝ)*w+k)*((d:ℝ)*w+h))/(d^2*w*(1+w)) := by
  let f:=revProj d k h
  let D := (∑i,s*g i/(1-s*g i)^2)/(d:ℝ)
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hF : f.eval s≠0 := by
    dsimp [f];rw [hf];simp only [fac,eval_prod,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    exact prod_ne_zero_iff.mpr (fun i _ => by simpa [mul_comm] using (hbar i).ne')
  obtain ⟨d1,d2⟩ := factored_derivatives g s univ (fun i _=>(hbar i).ne')
  rw [←hf] at d1 d2
  have hr : s*(∑i,g i/(1-s*g i))=(d:ℝ)*w := by
    rw [mul_sum];simpa [mul_div_assoc,mul_comm] using (div_eq_iff hd0.ne').mp hlev
  have hdres : s^2*(∑i,(g i/(1-s*g i))^2) = (d:ℝ)*D-d*w := by
    have hD : (d:ℝ)*D=∑i,s*g i/(1-s*g i)^2 := by dsimp [D];field_simp
    rw [hD,←hr,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro i _
    field_simp [(hbar i).ne'] <;> ring
  have hlog : -s*f.derivative.eval s=(d:ℝ)*w*f.eval s := by
    change _ = _ at d1
    dsimp [f];rw [d1];linear_combination (revProj d k h).eval s*hr
  have hlog' : s^2*f.derivative.derivative.eval s=f.eval s*((d:ℝ)^2*w^2+d*w-d*D) := by
    dsimp [f];rw [d2]
    have hsq := congrArg (fun x:ℝ=>x^2) hr
    linear_combination (revProj d k h).eval s*(hsq-hdres)
  exact projection_bound hd g h0 h1 hs hw hbar hlev
    (ode_transform hd0 hs hF hlog hlog' (eval_ode hk hh s))

#print axioms eval_ode
#print axioms factored_derivatives
#print axioms projection_bound_actual
end
end FFCProj
