import SmartSmooth
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace SmartExpCalculus
open Lean.Grind SmartTight SmartSmooth
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

noncomputable def ab (x : K) : K := by
  classical
  exact if x<0 then -x else x

theorem ab_nonneg (x : K) : 0≤ab x := by
  classical
  unfold ab
  split <;> grind

theorem ab_sq (x : K) : ab x*ab x=x*x := by
  classical
  unfold ab
  split <;> grind

theorem ab_eq_nonneg (x : K) (h : 0≤x) : ab x=x := by
  classical
  simp [ab,show ¬x<0 by grind]

theorem ab_pos (x : K) (h : x≠0) : 0<ab x := by
  classical
  unfold ab
  split <;> grind

theorem ab_le_iff (x b : K) (hb : 0≤b) : ab x≤b ↔ -b≤x ∧ x≤b := by
  classical
  unfold ab
  split <;> grind

theorem ab_self_bounds (x : K) : -ab x≤x ∧ x≤ab x :=
  (ab_le_iff x (ab x) (ab_nonneg x)).mp (by grind)

theorem ab_neg (x : K) : ab (-x)=ab x := by
  classical
  unfold ab
  split <;> split <;> grind

theorem ab_add (x y : K) : ab (x+y)≤ab x+ab y := by
  have hx:=ab_self_bounds x
  have hy:=ab_self_bounds y
  have hb : 0≤ab x+ab y := by have:=ab_nonneg x;have:=ab_nonneg y;grind
  apply (ab_le_iff (x+y) _ hb).mpr
  grind

theorem ab_sub (x y : K) : ab (x-y)≤ab x+ab y := by
  have he : x-y=x+(-y) := by grind
  rw [he]
  have h:=ab_add x (-y)
  rw [ab_neg] at h
  exact h

theorem ab_mul (x y : K) : ab (x*y)=ab x*ab y := by
  have hx:=ab_sq x
  have hy:=ab_sq y
  have hxy:=ab_sq (x*y)
  have hp : 0≤ab x*ab y := OrderedRing.mul_nonneg (ab_nonneg x) (ab_nonneg y)
  have he : ab (x*y)*ab (x*y)=(ab x*ab y)*(ab x*ab y) := by
    calc
      _ = (x*y)*(x*y) := hxy
      _ = (x*x)*(y*y) := by grind
      _ = (ab x*ab x)*(ab y*ab y) := by rw [hx,hy]
      _ = _ := by grind
  have h1:=sq_le_sign (ab (x*y)) (ab x*ab y) hp (by grind)
  have h2:=sq_le_sign (ab x*ab y) (ab (x*y)) (ab_nonneg _) (by grind)
  grind

theorem ab_small (h δ : K) (_hδ : 0<δ) (hl : -δ<h) (hu : h<δ) : ab h<δ := by
  classical
  unfold ab
  split <;> grind

theorem ab_from_small (h δ : K) (_hδ : 0<δ) (hh : ab h<δ) :
    -δ<h ∧ h<δ := by
  have h:=ab_self_bounds h
  grind

def HasDAb (f : K→K) (x d : K) : Prop :=
  ∀ ε : K,0<ε→∃δ : K,0<δ∧∀h : K,-δ<h→h<δ→h≠0→
    ab (f (x+h)-f x-d*h)≤ε*ab h

theorem hasD_to_ab (f : K→K) (x d : K) (hd : HasD f x d) : HasDAb f x d := by
  intro ε he
  obtain ⟨δ,hδ,hD⟩:=hd ε he
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  have hh:=hD h hl hu hn
  have hp : 0≤ε*ab h := OrderedRing.mul_nonneg (by grind) (ab_nonneg h)
  have heq : (ε*ab h)*(ε*ab h)=ε*ε*(h*h) := by
    rw [show (ε*ab h)*(ε*ab h)=ε*ε*(ab h*ab h) by grind,ab_sq]
  have hb : ab (f (x+h)-f x-d*h)*ab (f (x+h)-f x-d*h)≤
      (ε*ab h)*(ε*ab h) := by rw [ab_sq,heq]; exact hh
  exact sq_le_sign _ _ hp hb

theorem hasD_of_ab (f : K→K) (x d : K) (hd : HasDAb f x d) : HasD f x d := by
  intro ε he
  obtain ⟨δ,hδ,hD⟩:=hd ε he
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  have hh:=hD h hl hu hn
  have hp : 0≤ε*ab h := OrderedRing.mul_nonneg (by grind) (ab_nonneg h)
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left hh (ab_nonneg (f (x+h)-f x-d*h))
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right hh hp
  have heq : (ε*ab h)*(ε*ab h)=ε*ε*(h*h) := by
    rw [show (ε*ab h)*(ε*ab h)=ε*ε*(ab h*ab h) by grind,ab_sq]
  have hb : ab (f (x+h)-f x-d*h)*ab (f (x+h)-f x-d*h)≤
      (ε*ab h)*(ε*ab h) := by grind
  rw [ab_sq,heq] at hb
  exact hb

theorem ab_diff_from_error (f : K→K) (x d h η : K) (_hη : 0≤η)
    (he : ab (f (x+h)-f x-d*h)≤η*ab h) :
    ab (f (x+h)-f x)≤(ab d+η)*ab h := by
  have h1:=ab_add (f (x+h)-f x-d*h) (d*h)
  rw [ab_mul] at h1
  have heq : f (x+h)-f x-d*h+d*h=f (x+h)-f x := by grind
  rw [heq] at h1
  grind

/-- Product differentiation proved directly from the squared-error
    derivative semantics used by SmartSmooth. -/
theorem d_mul (f g : K→K) (x a b : K) (hf : HasD f x a) (hg : HasD g x b) :
    HasD (fun t=>f t*g t) x (a*g x+b*f x) := by
  apply hasD_of_ab
  intro ε he
  let C := ab (f x)+ab (g x)+1
  have hC : 0<C := by have:=ab_nonneg (f x);have:=ab_nonneg (g x);unfold C;grind
  obtain ⟨η,hη,hηε,hη1⟩:=minpos (ε/(2*C)) 1
    (positive_div _ _ he (OrderedRing.mul_pos (by grind) hC)) (by grind)
  have hCη : C*η≤ε/2 := by
    have h:=OrderedRing.mul_lt_mul_of_pos_left hηε hC
    have heq : C*(ε/(2*C))=ε/2 := by grind
    rw [heq] at h
    grind
  obtain ⟨δf,hδf,hF⟩:=hasD_to_ab f x a hf η hη
  obtain ⟨δg,hδg,hG⟩:=hasD_to_ab g x b hg η hη
  let A := ab a+1
  let B := ab b+1
  let D := A*B+1
  have hA : 0<A := by have:=ab_nonneg a;unfold A;grind
  have hB : 0<B := by have:=ab_nonneg b;unfold B;grind
  have hAB : 0<A*B := OrderedRing.mul_pos hA hB
  have hD : 0<D := by unfold D;grind
  obtain ⟨δ0,hδ0,hδf0,hδg0⟩:=minpos δf δg hδf hδg
  obtain ⟨δ,hδ,hδ01,hδε⟩:=minpos δ0 (ε/(2*D)) hδ0
    (positive_div _ _ he (OrderedRing.mul_pos (by grind) hD))
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  have hF' := hF h (by grind) (by grind) hn
  have hG' := hG h (by grind) (by grind) hn
  have habh := ab_nonneg h
  have hsmall := ab_small h δ hδ hl hu
  have hDh : D*ab h≤ε/2 := by
    have hh:ab h<ε/(2*D) := by grind
    have hm:=OrderedRing.mul_lt_mul_of_pos_left hh hD
    have heq:D*(ε/(2*D))=ε/2 := by grind
    rw [heq] at hm
    grind
  let df:=f (x+h)-f x
  let dg:=g (x+h)-g x
  let ef:=df-a*h
  let eg:=dg-b*h
  have hdf := ab_diff_from_error f x a h η (by grind) hF'
  have hdg := ab_diff_from_error g x b h η (by grind) hG'
  change ab ef≤η*ab h at hF'
  change ab eg≤η*ab h at hG'
  change ab df≤(ab a+η)*ab h at hdf
  change ab dg≤(ab b+η)*ab h at hdg
  have hdfA : ab df≤A*ab h := by
    have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by unfold A;grind:ab a+η≤A) habh
    grind
  have hdgB : ab dg≤B*ab h := by
    have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by unfold B;grind:ab b+η≤B) habh
    grind
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left hG' (ab_nonneg (f x))
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hF' (ab_nonneg (g x))
  have h3:=OrderedRing.mul_le_mul_of_nonneg_right hdfA (ab_nonneg dg)
  have h4:=OrderedRing.mul_le_mul_of_nonneg_left hdgB
    (OrderedRing.mul_nonneg (by grind:0≤A) habh)
  have hηmul:=OrderedRing.mul_le_mul_of_nonneg_right hCη habh
  have hDmul:=OrderedRing.mul_le_mul_of_nonneg_right hDh habh
  have hCextra : 0≤η*ab h := OrderedRing.mul_nonneg (by grind) habh
  have hDextra : 0≤ab h*ab h := sq_nonneg _
  have heq : f (x+h)*g (x+h)-f x*g x-(a*g x+b*f x)*h =
      (f x*eg+g x*ef)+df*dg := by
    unfold df dg ef eg
    grind
  change ab (f (x+h)*g (x+h)-f x*g x-(a*g x+b*f x)*h)≤ε*ab h
  rw [heq]
  have ht1:=ab_add (f x*eg+g x*ef) (df*dg)
  have ht2:=ab_add (f x*eg) (g x*ef)
  rw [ab_mul] at ht1
  rw [ab_mul,ab_mul] at ht2
  have htotal : ab ((f x*eg+g x*ef)+df*dg) ≤
      ab (f x)*(η*ab h)+ab (g x)*(η*ab h)+(A*ab h)*(B*ab h) := by grind
  unfold C at hηmul
  unfold D at hDmul
  grind

/-- Chain rule for the exact owner squared-error derivative definition. -/
theorem d_comp (f g : K→K) (x a b : K)
    (hf : HasD f (g x) a) (hg : HasD g x b) :
    HasD (fun t=>f (g t)) x (a*b) := by
  apply hasD_of_ab
  intro ε he
  let D := ab b+1
  let C := ab a+D+1
  have hD : 0<D := by unfold D;have:=ab_nonneg b;grind
  have hC : 0<C := by unfold C;have:=ab_nonneg a;grind
  obtain ⟨η,hη,hηε,hη1⟩:=minpos (ε/C) 1 (positive_div _ _ he hC) (by grind)
  have hCη : C*η≤ε := by
    have h:=OrderedRing.mul_lt_mul_of_pos_left hηε hC
    have heq : C*(ε/C)=ε := by grind
    rw [heq] at h
    grind
  obtain ⟨δf,hδf,hF⟩:=hasD_to_ab f (g x) a hf η hη
  obtain ⟨δg,hδg,hG⟩:=hasD_to_ab g x b hg η hη
  obtain ⟨δ,hδ,hδg0,hδf0⟩:=minpos δg (δf/D) hδg (positive_div _ _ hδf hD)
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  let k := g (x+h)-g x
  have hG' := hG h (by grind) (by grind) hn
  change ab (k-b*h)≤η*ab h at hG'
  have hk := ab_diff_from_error g x b h η (by grind) hG'
  change ab k≤(ab b+η)*ab h at hk
  have hkh : ab k≤D*ab h := by
    have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by unfold D;grind:ab b+η≤D) (ab_nonneg h)
    grind
  have hsmall := ab_small h δ hδ hl hu
  have hkf : ab k<δf := by
    have hh : ab h<δf/D := by grind
    have hm:=OrderedRing.mul_lt_mul_of_pos_left hh hD
    have hEq : D*(δf/D)=δf := by grind
    rw [hEq] at hm
    grind
  have hF' : ab (f (g x+k)-f (g x)-a*k)≤η*ab k := by
    by_cases hk0 : k=0
    · rw [hk0]
      have h0 : ab (0:K)=0 := ab_eq_nonneg _ (by grind)
      have heq : g x+0=g x := by grind
      rw [heq]
      have hE : f (g x)-f (g x)-a*0=0 := by grind
      rw [hE,h0]
      grind
    · obtain ⟨hlo,hup⟩:=ab_from_small k δf hδf hkf
      exact hF k hlo hup hk0
  have hEq : g x+k=g (x+h) := by unfold k;grind
  rw [hEq] at hF'
  have heq : f (g (x+h))-f (g x)-(a*b)*h =
      (f (g (x+h))-f (g x)-a*k)+a*(k-b*h) := by grind
  change ab (f (g (x+h))-f (g x)-(a*b)*h)≤ε*ab h
  rw [heq]
  have hab := ab_add (f (g (x+h))-f (g x)-a*k) (a*(k-b*h))
  rw [ab_mul] at hab
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left hG' (ab_nonneg a)
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hkh (by grind:0≤η)
  have h3:=OrderedRing.mul_le_mul_of_nonneg_right hCη (ab_nonneg h)
  have h4:=OrderedRing.mul_nonneg (by grind:0≤η) (ab_nonneg h)
  unfold C at h3
  grind

/-- Reciprocal differentiation at every positive point, derived from
    the exact residual identity rather than an assumed analytic rule. -/
theorem d_inv_positive (x : K) (hx : 0<x) :
    HasD (fun t : K=>t⁻¹) x (-(x⁻¹*x⁻¹)) := by
  apply hasD_of_ab
  intro ε he
  let C := 2*x⁻¹*x⁻¹*x⁻¹
  have hi:=positive_inv x hx
  have hC : 0<C := by
    unfold C
    exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hi) hi) hi
  obtain ⟨δ,hδ,hδx,hδε⟩:=minpos (x/2) (ε/C)
    (positive_div _ _ hx (by grind)) (positive_div _ _ he hC)
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  have hxp : 0<x+h := by grind
  have hInv := positive_inv (x+h) hxp
  have hxh : x/2≤x+h := by grind
  have hm:=OrderedRing.mul_le_mul_of_nonneg_right hxh (by grind:0≤(x+h)⁻¹)
  have heq : (x+h)*(x+h)⁻¹=1 := by grind
  rw [heq] at hm
  have hm' := OrderedRing.mul_le_mul_of_nonneg_right hm (by grind:0≤x⁻¹)
  have hEq : (x/2*(x+h)⁻¹)*x⁻¹=(x+h)⁻¹/2 := by grind
  rw [hEq] at hm'
  have hBound : (x+h)⁻¹≤2*x⁻¹ := by grind
  have herror : (x+h)⁻¹-x⁻¹-(-(x⁻¹*x⁻¹))*h =
      (h*h)*(x⁻¹*x⁻¹)*(x+h)⁻¹ := by grind
  have hhh:=sq_nonneg h
  have hii:=sq_nonneg x⁻¹
  have hp:=OrderedRing.mul_nonneg hhh hii
  have hpos:=OrderedRing.mul_nonneg hp (by grind:0≤(x+h)⁻¹)
  have hprod:=OrderedRing.mul_le_mul_of_nonneg_left hBound hp
  have habh:=ab_nonneg h
  have habSmall:=ab_small h δ hδ hl hu
  have habε : ab h<ε/C := by grind
  have hmul:=OrderedRing.mul_lt_mul_of_pos_left habε hC
  have hCe : C*(ε/C)=ε := by grind
  rw [hCe] at hmul
  have hmFinal:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:C*ab h≤ε) habh
  change ab ((x+h)⁻¹-x⁻¹-(-(x⁻¹*x⁻¹))*h)≤ε*ab h
  rw [herror,ab_eq_nonneg _ hpos]
  have hs:=ab_sq h
  have hE : (h*h)*(x⁻¹*x⁻¹)*(2*x⁻¹)=C*ab h*ab h := by
    unfold C
    rw [show (2*x⁻¹*x⁻¹*x⁻¹)*ab h*ab h=(2*x⁻¹*x⁻¹*x⁻¹)*(ab h*ab h) by grind,hs]
    grind
  rw [hE] at hprod
  grind

theorem d_neg_inv_positive (x : K) (hx : 0<x) :
    HasD (fun t : K=>-t⁻¹) x (x⁻¹*x⁻¹) := by
  have h:=d_shift_scale (fun t : K=>t⁻¹) x (-(x⁻¹*x⁻¹)) (-1) (d_inv_positive x hx)
  have he : (fun t : K=>(-1:K)*t⁻¹)=(fun t=>-t⁻¹) := by funext t;grind
  rw [he,show (-1:K)*(-(x⁻¹*x⁻¹))=x⁻¹*x⁻¹ by grind] at h
  exact h

def factK : Nat→K
  | 0=>1
  | j+1=>factK j*natK (K:=K) (j+1)

theorem natK_nonneg (j : Nat) : 0≤natK (K:=K) j := by
  induction j with
  | zero => simp [natK] <;> grind
  | succ j ih => simp [natK]; grind

theorem natK_succ_pos (j : Nat) : 0<natK (K:=K) (j+1) := by
  have h:=natK_nonneg (K:=K) j
  simp [natK]
  grind

theorem factK_pos (j : Nat) : 0<factK (K:=K) j := by
  induction j with
  | zero => simp [factK]; grind
  | succ j ih =>
    exact OrderedRing.mul_pos ih (natK_succ_pos j)

theorem pow_positive (x : K) (hx : 0<x) (j : Nat) : 0<x^j := by
  induction j with
  | zero => rw [Semiring.pow_zero]; grind
  | succ j ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih hx

/-- Only standard scalar exponential facts are external: positivity,
    derivative, reciprocal law, and one positive Taylor term bound.
    Raw flat-jet recurrence and all decay estimates are derived below. -/
structure BasicExpData (exp : K→K) : Prop where
  positive : ∀x,0<exp x
  derivative : ∀x,HasD exp x (exp x)
  reciprocal : ∀x,exp (-x)*exp x=1
  powerLower : ∀ j (x : K),0<x→x^j≤factK (K:=K) j*exp x

theorem raw_succ (exp : K→K) (j : Nat) (t : K) :
    raw exp (j+1) t=raw exp j t*t⁻¹ := by
  unfold raw
  rw [Semiring.pow_succ]
  grind

theorem raw_zero (exp : K→K) (t : K) : raw exp 0 t=exp (-t⁻¹) := by
  unfold raw
  rw [Semiring.pow_zero]
  grind

theorem raw_positive_from_basic (exp:K→K) (H:BasicExpData exp)
    (j:Nat) (t:K) (ht:0<t) : 0<raw exp j t := by
  unfold raw
  exact OrderedRing.mul_pos (H.positive _) (pow_positive _ (positive_inv t ht) j)

theorem raw_derivative_from_basic (exp:K→K) (H:BasicExpData exp)
    (j:Nat) (t:K) (ht:0<t) :
    HasD (raw exp j) t (raw exp (j+2) t-natK (K:=K) j*raw exp (j+1) t) := by
  induction j with
  | zero =>
    have h:=d_comp exp (fun x : K=>-x⁻¹) t (exp (-t⁻¹)) (t⁻¹*t⁻¹)
      (H.derivative _) (d_neg_inv_positive t ht)
    have he : raw exp 0=(fun x : K=>exp (-x⁻¹)) := by funext x; exact raw_zero exp x
    rw [←he] at h
    have h1:=raw_succ exp 0 t
    have h2:=raw_succ exp 1 t
    have h0:=raw_zero exp t
    have hEq : exp (-t⁻¹)*(t⁻¹*t⁻¹)=raw exp (0+2) t-natK (K:=K) 0*raw exp (0+1) t := by
      simp [natK]
      grind
    rw [hEq] at h
    exact h
  | succ j ih =>
    have h:=d_mul (raw exp j) (fun x : K=>x⁻¹) t
      (raw exp (j+2) t-natK (K:=K) j*raw exp (j+1) t)
      (-(t⁻¹*t⁻¹)) ih (d_inv_positive t ht)
    have he : raw exp (j+1)=(fun x : K=>raw exp j x*x⁻¹) := by
      funext x
      exact raw_succ exp j x
    rw [←he] at h
    have h1:=raw_succ exp j t
    have h2:=raw_succ exp (j+1) t
    have h3:=raw_succ exp (j+2) t
    have hEq : (raw exp (j+2) t-natK (K:=K) j*raw exp (j+1) t)*t⁻¹+
        (-(t⁻¹*t⁻¹))*raw exp j t =
        raw exp ((j+1)+2) t-natK (K:=K) (j+1)*raw exp ((j+1)+1) t := by
      simp [natK]
      grind
    rw [hEq] at h
    exact h

theorem raw_global_bound (exp : K→K) (H : BasicExpData exp)
    (j : Nat) (t : K) (ht : 0<t) :
    raw exp j t≤factK (K:=K) j := by
  let z:=t⁻¹
  have hz : 0<z := positive_inv t ht
  have hp := H.powerLower j z hz
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hp (by
    have h:=H.positive (-z); grind:0≤exp (-z))
  have hrec:=H.reciprocal z
  have he : exp (-z)*(factK (K:=K) j*exp z)=factK (K:=K) j := by grind
  rw [he] at hmul
  exact hmul

theorem raw_quadratic_decay (exp : K→K) (H : BasicExpData exp)
    (j : Nat) (t : K) (ht : 0<t) :
    raw exp j t≤factK (K:=K) (j+2)*t*t := by
  have h0:=raw_global_bound exp H (j+2) t ht
  have h1:=raw_succ exp j t
  have h2:=raw_succ exp (j+1) t
  have hmul:=OrderedRing.mul_le_mul_of_nonneg_right h0
    (OrderedRing.mul_nonneg (by grind:0≤t) (by grind:0≤t))
  have he : raw exp (j+2) t*(t*t)=raw exp j t := by grind
  rw [he] at hmul
  grind

theorem raw_first_bound_from_basic (exp : K→K) (H : BasicExpData exp)
    (t : K) (ht : 0<t) : raw exp 2 t≤2 := by
  have h:=raw_global_bound exp H 2 t ht
  have he : factK (K:=K) 2=2 := by simp [factK,natK]; grind
  rw [he] at h
  exact h

/-- Discharges ALL of the previous ExpData raw-jet assumptions. -/
theorem expData_from_basic (exp : K→K) (H : BasicExpData exp) : ExpData exp := by
  refine ⟨H.positive,raw_positive_from_basic exp H,raw_derivative_from_basic exp H,?_,
    raw_first_bound_from_basic exp H⟩
  intro j
  exact ⟨factK (K:=K) (j+2),factK_pos _,fun t ht=>raw_quadratic_decay exp H j t ht⟩

/-- The actual smooth tight map and ALL open multiplicity strata, now
    from only the elementary scalar exponential interface. -/
theorem full_smooth_example_from_basic [CompleteOrder K]
    (exp : K→K) (H : BasicExpData exp) (n : Nat) :
    let u:=diagMap (phiJets exp 0) (n:=n)
    TightConstant u∧(∀v,¬TighterOne u v)∧
    (∀x,HasFDDiag u x (slope exp x))∧
    (∀(i:Fin (n+1)) (x:Vec (K:=K) (n+1)),jet exp i [] x=u x i)∧
    (∀(i:Fin (n+1)) (l:List (Fin (n+1))) (x:Vec (K:=K) (n+1)),HasFDScalar (jet exp i l) x (fun j=>jet exp i (j::l) x))∧
    (0<n→¬AffineMap u)∧
    (∀k,0<k→k≤n+1→∃x:Vec (K:=K) (n+1),∃r:K,OpenStratum exp k x r) :=
  full_smooth_example exp (expData_from_basic exp H) n

#print axioms hasD_to_ab
#print axioms hasD_of_ab
#print axioms d_mul
#print axioms d_comp
#print axioms d_inv_positive
#print axioms d_neg_inv_positive
#print axioms raw_derivative_from_basic
#print axioms raw_quadratic_decay
#print axioms expData_from_basic
#print axioms full_smooth_example_from_basic
end
end SmartExpCalculus
