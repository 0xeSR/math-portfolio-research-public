import SmartExpCalculus
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace SmartExpMinimal
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
/-- Interval-specific derivative comparison; the original whole-line argument
    needs the derivative bound only inside the interval. -/
theorem derivative_upper_interval [CompleteOrder K] (f:K→K)(d:K→K)(D C:K)
    (hd:∀x,HasD f x (d x))(hCD:D<C)(a b:K)(hab:a≤b)
    (hb:∀x,a≤x→x≤b→d x≤D):
    f b-f a≤C*(b-a):=by
  let P:K→Prop:=fun t=>a≤t∧t≤b∧∀r,a≤r→r≤t→f r-f a≤C*(r-a)
  have ha:P a:=by
    refine ⟨by grind,hab,?_⟩
    intro r hra hr
    have he:r=a:=by grind
    rw[he];grind
  obtain ⟨s,hu,hl⟩:=CompleteOrder.supremum P ⟨a,ha⟩ ⟨b,fun t ht=>ht.2.1⟩
  have hs1:a≤s:=hu a ha
  have hs2:s≤b:=hl b (fun t ht=>ht.2.1)
  have lower:∀r,r<s→∃t,P t∧r<t:=by
    intro r hr
    by_cases h:∃t,P t∧r<t
    · exact h
    · have hbound:∀t,P t→t≤r:=by
        intro t ht
        by_cases he:t≤r
        · exact he
        · exact False.elim (h ⟨t,ht,by grind⟩)
      have hh:=hl r hbound
      grind
  have goodBelow:∀r,a≤r→r<s→f r-f a≤C*(r-a):=by
    intro r hr hrs
    obtain ⟨t,ht,hrt⟩:=lower r hrs
    exact ht.2.2 r hr (by grind)
  have goodS:f s-f a≤C*(s-a):=by
    by_cases he:s=a
    · rw[he];grind
    · by_cases h:f s-f a≤C*(s-a)
      · exact h
      · let gap:=f s-f a-C*(s-a)
        have hg:0<gap:=by unfold gap;grind
        obtain ⟨δ,hδ,hcont⟩:=d_continuous f s (d s) (hd s) (gap/2) (positive_div _ 2 hg (by grind))
        let B:=C*C+2
        have hB:0<B:=by unfold B;have:=sq_nonneg C;grind
        have hCB:C<B:=by unfold B;have:=sq_nonneg (C-1/2);grind
        have hBC:-C<B:=by unfold B;have:=sq_nonneg (C+1/2);grind
        let e:=gap/(2*B)
        have he:=positive_div gap _ hg (OrderedRing.mul_pos (by grind:0<(2:K)) hB)
        obtain ⟨r,hr,hr1,hr2⟩:=minpos δ e hδ he
        obtain ⟨t,ht,htr⟩:=lower (s-r) (by grind)
        have hts:t≤s:=hu t ht
        have h1:=ht.2.2 t ht.1 (by grind)
        have hcont' := hcont (t-s) (by grind) (by grind)
        have heq:s+(t-s)=t:=by grind
        rw[heq] at hcont'
        have h1':f s-f t<gap/2:=by grind
        have hB1:=OrderedRing.mul_lt_mul_of_pos_left (by grind:s-t<e) hB
        have hB2:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:-C≤B) (by grind:0≤s-t)
        have hBe:B*e=gap/2:=by unfold e;grind
        have hCT:C*(t-s)<gap/2:=by grind
        unfold gap at *
        grind
  have hs:P s:=⟨hs1,hs2,fun r hra hrs=>by
    by_cases he:r=s
    · rw[he];exact goodS
    · exact goodBelow r hra (by grind)⟩
  have he:s=b:=by
    by_cases he:s=b
    · exact he
    · have hsb:s<b:=by grind
      let eps:K:=(C-D)/2
      have heps:0<eps:=positive_div _ 2 (by grind) (by grind)
      obtain ⟨δ,hδ,hlocal⟩:=hd s eps heps
      obtain ⟨r,hr,hr1,hr2⟩:=minpos δ (b-s) hδ (by grind)
      have hnext:P (s+r):=by
        refine ⟨by grind,by grind,?_⟩
        intro t hta htt
        by_cases hts:t≤s
        · exact hs.2.2 t hta hts
        · have ht0:0<t-s:=by grind
          have hloc:=hlocal (t-s) (by grind) (by grind) (by grind)
          have hEq:s+(t-s)=t:=by grind
          rw[hEq] at hloc
          have hpos:=OrderedRing.mul_nonneg (by grind:0≤eps) (by grind:0≤t-s)
          have hR:=sq_le_sign (f t-f s-d s*(t-s)) (eps*(t-s)) hpos (by grind)
          have hD:=hb s hs1 hs2
          have hmul:=OrderedRing.mul_le_mul_of_nonneg_right (by unfold eps;grind:d s+eps≤C) (by grind:0≤t-s)
          grind
      have hh:=hu (s+r) hnext
      grind
  rw[←he]
  exact goodS
theorem derivative_le_interval [CompleteOrder K](f:K→K)(d:K→K)(D:K)
    (hd:∀x,HasD f x (d x))(a b:K)(hab:a≤b)
    (hb:∀x,a≤x→x≤b→d x≤D):
    f b-f a≤D*(b-a):=by
  by_cases hh:f b-f a≤D*(b-a)
  · exact hh
  · let gap:=f b-f a-D*(b-a)
    have hg:0<gap:=by unfold gap;grind
    let e:=gap/(b-a+1)
    have he:=positive_div gap _ hg (by grind:b-a+1>0)
    have h1:=derivative_upper_interval f d D (D+e) hd (by grind) a b hab hb
    have h2:e*(b-a+1)=gap:=by unfold e;grind
    unfold gap at *
    grind

theorem d_neg {f : K→K} {x d : K} (hd : HasD f x d) :
    HasD (fun t=>-f t) x (-d) := by
  have h:=d_shift_scale f x d (-1) hd
  have he : (fun t=>(-1:K)*f t)=(fun t=>-f t) := by funext t;grind
  rw [he,show (-1:K)*d= -d by grind] at h
  exact h

theorem d_sub {f g : K→K} {x a b : K} (hf : HasD f x a) (hg : HasD g x b) :
    HasD (fun t=>f t-g t) x (a-b) := by
  have h:=d_add f (fun t=>-g t) x a (-b) hf (d_neg hg)
  have he : (fun t=>f t+(-g t))=(fun t=>f t-g t) := by funext t;grind
  rw [he,show a+(-b)=a-b by grind] at h
  exact h

/-- A zero derivative forces constancy in the exact generic derivative
    semantics over an order-complete field. -/
theorem zero_derivative_constant [CompleteOrder K] (f : K→K)
    (hd : ∀ x,HasD f x 0) (x y : K) : f x=f y := by
  have hneg : ∀ t,HasD (fun s=>-f s) t 0 := by
    intro t
    have hh:=d_neg (hd t)
    rw [show -(0:K)=0 by grind] at hh
    exact hh
  have H : ∀ a b : K,a≤b→f a=f b := by
    intro a b hab
    have h1:=derivative_le f (fun _=>0) 0 hd (by intro t;grind) a b hab
    have h2:=derivative_le (fun t=>-f t) (fun _=>0) 0 hneg (by intro t;grind) a b hab
    grind
  by_cases he : x≤y
  · exact H x y he
  · exact (H y x (by grind)).symm

/-- Minimal remaining scalar interface: normalized solution to E'=E. -/
structure NormalizedExp (exp : K→K) : Prop where
  atZero : exp 0=1
  derivative : ∀ x,HasD exp x (exp x)

theorem exp_neg_arg (exp : K→K) (H : NormalizedExp exp) (x : K) :
    HasD (fun t=>exp (-t)) x (-exp (-x)) := by
  have hl:=d_linear (-1:K) 0 x
  have he : (fun t : K=>(-1:K)*t+0)=(fun t=>-t) := by funext t;grind
  rw [he] at hl
  have h:=d_comp exp (fun t=>-t) x (exp (-x)) (-1) (H.derivative _) hl
  rw [show exp (-x)*(-1)= -exp (-x) by grind] at h
  exact h

theorem exp_shift_arg (exp : K→K) (H : NormalizedExp exp) (a x : K) :
    HasD (fun t=>exp (a+t)) x (exp (a+x)) := by
  have hl:=d_linear (1:K) a x
  have he : (fun t : K=>1*t+a)=(fun t=>a+t) := by funext t;grind
  rw [he] at hl
  have h:=d_comp exp (fun t=>a+t) x (exp (a+x)) 1 (H.derivative _) hl
  rw [show exp (a+x)*1=exp (a+x) by grind] at h
  exact h

theorem exp_reciprocal_from_ode [CompleteOrder K] (exp : K→K)
    (H : NormalizedExp exp) (x : K) : exp (-x)*exp x=1 := by
  let f := fun t=>exp (-t)*exp t
  have hf : ∀ t,HasD f t 0 := by
    intro t
    have h:=d_mul (fun t=>exp (-t)) exp t (-exp (-t)) (exp t)
      (exp_neg_arg exp H t) (H.derivative t)
    rw [show (-exp (-t))*exp t+exp t*exp (-t)=0 by grind] at h
    exact h
  have he:=zero_derivative_constant f hf x 0
  unfold f at he
  rw [show -(0:K)=0 by grind,H.atZero] at he
  grind

theorem exp_add_from_ode [CompleteOrder K] (exp : K→K)
    (H : NormalizedExp exp) (a b : K) : exp (a+b)=exp a*exp b := by
  let f := fun t=>exp (a+t)*exp (-t)
  have hf : ∀ t,HasD f t 0 := by
    intro t
    have h:=d_mul (fun t=>exp (a+t)) (fun t=>exp (-t)) t
      (exp (a+t)) (-exp (-t)) (exp_shift_arg exp H a t) (exp_neg_arg exp H t)
    rw [show exp (a+t)*exp (-t)+(-exp (-t))*exp (a+t)=0 by grind] at h
    exact h
  have he:=zero_derivative_constant f hf b 0
  unfold f at he
  rw [show a+0=a by grind,show -(0:K)=0 by grind,H.atZero] at he
  have heq : exp (a+b)*exp (-b)=exp a := by grind
  have hmul:=congrArg (fun z : K=>z*exp b) heq
  have hrec:=exp_reciprocal_from_ode exp H b
  grind

theorem exp_nonzero_from_ode [CompleteOrder K] (exp : K→K)
    (H : NormalizedExp exp) (x : K) : exp x≠0 := by
  intro hz
  have h:=exp_reciprocal_from_ode exp H x
  rw [hz] at h
  grind

theorem exp_positive_from_ode [CompleteOrder K] (exp : K→K)
    (H : NormalizedExp exp) (x : K) : 0<exp x := by
  have he:=exp_add_from_ode exp H (x/2) (x/2)
  rw [show x/2+x/2=x by grind] at he
  have hn:=exp_nonzero_from_ode exp H (x/2)
  by_cases hp : 0<exp (x/2)
  · have hh:=OrderedRing.mul_pos hp hp
    grind
  · have hneg : 0< -exp (x/2) := by grind
    have hh:=OrderedRing.mul_pos hneg hneg
    grind

theorem d_power_succ (x : K) (j : Nat) :
    HasD (fun t : K=>t^(j+1)) x (natK (K:=K) (j+1)*x^j) := by
  induction j with
  | zero =>
    have hl:=d_linear (1:K) 0 x
    have he : (fun t : K=>t^(0+1))=(fun t=>1*t+0) := by
      funext t
      rw [Semiring.pow_succ,Semiring.pow_zero]
      grind
    rw [←he] at hl
    have heq : natK (K:=K) (0+1)*x^0=1 := by simp [natK,Semiring.pow_zero];grind
    rw [heq]
    exact hl
  | succ j ih =>
    have hl:=d_linear (1:K) 0 x
    have he : (fun t : K=>1*t+0)=(fun t=>t) := by funext t;grind
    rw [he] at hl
    have hm:=d_mul (fun t : K=>t^(j+1)) (fun t=>t) x
      (natK (K:=K) (j+1)*x^j) 1 ih hl
    have hfun : (fun t : K=>t^(j+1)*t)=(fun t=>t^((j+1)+1)) := by
      funext t
      exact (Semiring.pow_succ t (j+1)).symm
    rw [hfun] at hm
    have hEq : (natK (K:=K) (j+1)*x^j)*x+1*x^(j+1)=
        natK (K:=K) ((j+1)+1)*x^(j+1) := by
      have hp := Semiring.pow_succ x j
      simp only [natK]
      grind
    rw [hEq] at hm
    exact hm

theorem d_factorial_power (x : K) (j : Nat) :
    HasD (fun t : K=>(factK (K:=K) (j+1))⁻¹*t^(j+1)) x
      ((factK (K:=K) j)⁻¹*x^j) := by
  have h:=d_shift_scale (fun t : K=>t^(j+1)) x
    (natK (K:=K) (j+1)*x^j) (factK (K:=K) (j+1))⁻¹ (d_power_succ x j)
  have hf:=factK_pos (K:=K) j
  have hn:=natK_succ_pos (K:=K) j
  have he : (factK (K:=K) (j+1))⁻¹*(natK (K:=K) (j+1)*x^j)=
      (factK (K:=K) j)⁻¹*x^j := by
    simp only [factK]
    grind
  rw [he] at h
  exact h

/-- One positive Taylor term bound follows solely from the normalized ODE,
    via interval derivative comparison and elementary factorial powers. -/
theorem exp_power_lower_from_ode [CompleteOrder K] (exp : K→K)
    (H : NormalizedExp exp) (j : Nat) :
    ∀ x : K,0≤x→x^j≤factK (K:=K) j*exp x := by
  induction j with
  | zero =>
    intro x hx
    have hd : ∀t,HasD (fun s=>-exp s) t (-exp t) := fun t=>d_neg (H.derivative t)
    have hb : ∀t,-exp t≤0 := by intro t;have h:=exp_positive_from_ode exp H t;grind
    have he:=derivative_le (fun t=>-exp t) (fun t=>-exp t) 0 hd hb 0 x hx
    rw [H.atZero] at he
    rw [Semiring.pow_zero]
    simp [factK]
    grind
  | succ j ih =>
    intro x hx
    let poly := fun t : K=>(factK (K:=K) (j+1))⁻¹*t^(j+1)
    let f := fun t=>poly t-exp t
    let d := fun t : K=>(factK (K:=K) j)⁻¹*t^j-exp t
    have hd : ∀t,HasD f t (d t) := fun t=>d_sub (d_factorial_power t j) (H.derivative t)
    have hf:=factK_pos (K:=K) j
    have hb : ∀t,0≤t→t≤x→d t≤0 := by
      intro t ht _
      have hIH:=ih t ht
      have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hIH
        (by have h:=positive_inv _ hf;grind:0≤(factK (K:=K) j)⁻¹)
      have he : (factK (K:=K) j)⁻¹*(factK (K:=K) j*exp t)=exp t := by grind
      rw [he] at hmul
      unfold d
      grind
    have hder:=derivative_le_interval f d 0 hd 0 x hx hb
    have hp0 : poly 0=0 := by
      unfold poly
      rw [Semiring.pow_succ]
      grind
    have hf0 : f 0= -1 := by unfold f;rw [hp0,H.atZero];grind
    rw [hf0] at hder
    have hpoly : poly x≤exp x := by unfold f at hder;grind
    have hfnext:=factK_pos (K:=K) (j+1)
    have hm:=OrderedRing.mul_le_mul_of_nonneg_left hpoly (by grind:0≤factK (K:=K) (j+1))
    unfold poly at hm
    have he : factK (K:=K) (j+1)*((factK (K:=K) (j+1))⁻¹*x^(j+1))=x^(j+1) := by grind
    rw [he] at hm
    exact hm

/-- All standard scalar exponential properties used by the preceding
    construction are now theorems, not separate assumptions. -/
theorem basicExp_from_normalized [CompleteOrder K] (exp : K→K)
    (H : NormalizedExp exp) : BasicExpData exp :=
  ⟨exp_positive_from_ode exp H,H.derivative,exp_reciprocal_from_ode exp H,
    fun j x hx=>exp_power_lower_from_ode exp H j x (by grind)⟩

theorem full_smooth_example_from_normalized [CompleteOrder K]
    (exp : K→K) (H : NormalizedExp exp) (n : Nat) :
    let u:=diagMap (phiJets exp 0) (n:=n)
    TightConstant u∧(∀v,¬TighterOne u v)∧
    (∀x,HasFDDiag u x (slope exp x))∧
    (∀(i:Fin (n+1)) (x:Vec (K:=K) (n+1)),jet exp i [] x=u x i)∧
    (∀(i:Fin (n+1)) (l:List (Fin (n+1))) (x:Vec (K:=K) (n+1)),HasFDScalar (jet exp i l) x (fun j=>jet exp i (j::l) x))∧
    (0<n→¬AffineMap u)∧
    (∀k,0<k→k≤n+1→∃x:Vec (K:=K) (n+1),∃r:K,OpenStratum exp k x r) :=
  full_smooth_example_from_basic exp (basicExp_from_normalized exp H) n

#print axioms derivative_le_interval
#print axioms exp_reciprocal_from_ode
#print axioms exp_add_from_ode
#print axioms exp_positive_from_ode
#print axioms exp_power_lower_from_ode
#print axioms basicExp_from_normalized
#print axioms full_smooth_example_from_normalized

end
end SmartExpMinimal
