import SmartTight
namespace SmartSmooth
open Lean.Grind
open SmartTight
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def HasD (f : K → K) (x d : K) : Prop :=
  ∀ ε:K, 0<ε → ∃ δ:K,0<δ ∧ ∀ h:K,-δ<h→h<δ→h≠0→
    (f (x+h)-f x-d*h)*(f (x+h)-f x-d*h) ≤ ε*ε*(h*h)
def ScalarJets (f : Nat → K → K) : Prop :=
  ∀ j x, HasD (f j) x (f (j+1) x)
theorem d_order (f : K→K) (x a b : K) (ha:HasD f x a) (hb:HasD f x b) : a≤b := by
  by_cases h:a≤b
  · exact h
  · let e:K := (a-b)/4
    have hep:0<e:=positive_div _ 4 (by grind) (by grind)
    obtain ⟨δ,hδ,hA⟩:=ha e hep
    obtain ⟨η,hη,hB⟩:=hb e hep
    obtain ⟨h,hh,hδ',hη'⟩:=minpos δ η hδ hη
    have h1:=hA h (by grind) hδ' (by grind)
    have h2:=hB h (by grind) hη' (by grind)
    have hprod:=OrderedRing.mul_nonneg (by grind:0≤e) (by grind:0≤h)
    have he1:=sq_le_sign (-(f (x+h)-f x-a*h)) (e*h) hprod (by grind)
    have he2:=sq_le_sign (f (x+h)-f x-b*h) (e*h) hprod (by grind)
    have hh':0<(a-b-2*e)*h:=OrderedRing.mul_pos (by unfold e;grind) hh
    grind
theorem d_unique (f : K→K) (x a b : K) (ha:HasD f x a) (hb:HasD f x b) : a=b := by
  have h1:=d_order f x a b ha hb
  have h2:=d_order f x b a hb ha
  grind
theorem d_linear (a b x:K) : HasD (fun t=>a*t+b) x a := by
  intro ε he
  refine ⟨1,by grind,?_⟩
  intro h _ _ _
  have hε:=sq_nonneg ε
  have hh:=sq_nonneg h
  have hprod:=OrderedRing.mul_nonneg hε hh
  grind
theorem d_shift_scale (f:K→K) (x a c:K) (h:HasD f x a) :
    HasD (fun t=>c*f t) x (c*a) := by
  intro ε hε
  let C:K:= c*c+1
  have hC:0<C:=by have:=sq_nonneg c;unfold C;grind
  have hc: c*c≤C*C:=by
    have h1:0≤c*c:=sq_nonneg c
    have h2:=sq_nonneg (c*c)
    unfold C
    grind
  let e:=ε/C
  have he:=positive_div ε C hε hC
  obtain ⟨δ,hδ,hd⟩:=h e he
  refine ⟨δ,hδ,?_⟩
  intro t ht ht' ht0
  have h1:=hd t ht ht' ht0
  have hcc:=sq_nonneg c
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 hcc
  have h3:0≤e*e*(t*t):=OrderedRing.mul_nonneg (sq_nonneg e) (sq_nonneg t)
  have h4:=OrderedRing.mul_le_mul_of_nonneg_right hc h3
  have h5:C*e=ε:=by unfold e;grind
  calc
    _ = c*c*((f (x+t)-f x-a*t)*(f (x+t)-f x-a*t)) := by grind
    _ ≤ c*c*(e*e*(t*t)) := h2
    _ ≤ C*C*(e*e*(t*t)) := h4
    _ = (C*e)*(C*e)*(t*t) := by grind
    _ = ε*ε*(t*t) := by rw [h5]
theorem d_add (f g:K→K)(x a b:K)(hf:HasD f x a)(hg:HasD g x b) :
    HasD (fun t=>f t+g t) x (a+b) := by
  intro ε he
  obtain ⟨δ,hδ,hf'⟩:=hf (ε/2) (positive_div _ 2 he (by grind))
  obtain ⟨η,hη,hg'⟩:=hg (ε/2) (positive_div _ 2 he (by grind))
  obtain ⟨r,hr,hr1,hr2⟩:=minpos δ η hδ hη
  refine ⟨r,hr,?_⟩
  intro h hh hh' hne
  have h1:=hf' h (by grind) (by grind) hne
  have h2:=hg' h (by grind) (by grind) hne
  have h3:=sq_nonneg ((f (x+h)-f x-a*h)-(g (x+h)-g x-b*h))
  grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem d_translate (f:K→K)(x a s:K)(h:HasD f (x-s) a) :
    HasD (fun t=>f (t-s)) x a := by
  intro ε he
  obtain ⟨δ,hδ,hd⟩:=h ε he
  refine ⟨δ,hδ,fun t ht ht' ht0=>?_⟩
  have hh:=hd t ht ht' ht0
  have heq:x+t-s=x-s+t:=by grind
  change (f (x+t-s)-f (x-s)-a*t)*(f (x+t-s)-f (x-s)-a*t) ≤ _
  rw [heq];exact hh
theorem d_local_eq (f g:K→K)(x a r:K)(hr:0<r)(hfg:∀h,-r<h→h<r→f (x+h)=g (x+h))
    (h:HasD f x a):HasD g x a:=by
  intro ε he
  obtain ⟨δ,hδ,hd⟩:=h ε he
  obtain ⟨q,hq,hq1,hq2⟩:=minpos δ r hδ hr
  refine ⟨q,hq,?_⟩
  intro t ht ht' ht0
  have h1:=hd t (by grind) (by grind) ht0
  have h2:=hfg t (by grind) (by grind)
  have h3:=hfg 0 (by grind) (by grind)
  have heq:x+0=x:=by grind
  rw [heq] at h3
  rw [←h2,←h3]
  exact h1
def natK : Nat→K
| 0 => 0
| n+1 => natK n + 1
noncomputable def raw (exp:K→K)(j:Nat)(t:K):K:=exp (-t⁻¹)*(t⁻¹)^j
open Classical in
noncomputable def flat (exp:K→K)(j:Nat)(t:K):K:=if 0<t then raw exp j t else 0
structure ExpData (exp:K→K) : Prop where
  pos : ∀t,0<exp t
  raw_pos : ∀j t,0<t→0<raw exp j t
  raw_derivative : ∀ j t,0<t→HasD (raw exp j) t (raw exp (j+2) t-natK j*raw exp (j+1) t)
  decay : ∀ j,∃ C:K,0<C∧∀t,0<t→raw exp j t≤C*t*t
  first_bound : ∀ t,0<t→raw exp 2 t≤2
theorem flat_derivative (exp:K→K)(H:ExpData exp)(j:Nat)(t:K):
    HasD (flat exp j) t (flat exp (j+2) t-natK j*flat exp (j+1) t) := by
  classical
  by_cases ht:0<t
  · have hh:= H.raw_derivative j t ht
    have hval:flat exp (j+2) t-natK j*flat exp (j+1) t=raw exp (j+2) t-natK j*raw exp (j+1) t:=by simp [flat,ht]
    rw[hval]
    apply d_local_eq (raw exp j) (flat exp j) t _ t ht _ hh
    intro h h1 _
    simp [flat,show 0<t+h by grind]
  · by_cases hz:t=0
    · subst t
      have hval:flat exp (j+2) 0-natK j*flat exp (j+1) 0=0:=by simp [flat];grind
      rw[hval]
      intro ε hε
      obtain ⟨C,hC,hdec⟩:=H.decay j
      let δ:=ε/C
      have hδ:=positive_div ε C hε hC
      refine ⟨δ,hδ,?_⟩
      intro h hh hh' hn
      have hb:flat exp j 0=0:=by simp [flat,ht]
      have he:0+h=h:=by grind
      rw[hb,he]
      by_cases hp:0<h
      · have hp1:=H.raw_pos j h hp
        have hd:=hdec h hp
        have hmul:=OrderedRing.mul_lt_mul_of_pos_left hh' hC
        have hδeq:C*δ=ε:=by unfold δ;grind
        have hlim:raw exp j h≤ε*h:=by
          have hg:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:C*h≤ε) (by grind:0≤h)
          grind
        have h1:0≤ε*h-raw exp j h:=by grind
        have h2:0≤ε*h+raw exp j h:=by
          have :=OrderedRing.mul_pos hε hp
          grind
        have h3:=OrderedRing.mul_nonneg h1 h2
        simp [flat,hp]
        grind
      · simp [flat,hp]
        have hsq:=OrderedRing.mul_nonneg (sq_nonneg ε) (sq_nonneg h)
        grind
    · have ht':t<0:=by grind
      have hh:flat exp (j+2) t-natK j*flat exp (j+1) t=0:=by simp [flat,ht];grind
      rw[hh]
      apply d_local_eq (fun _=>0) (flat exp j) t 0 (-t) (by grind)
      · intro h _ h'
        simp [flat,show ¬0<t+h by grind]
      · have hlin:=d_linear (0:K) 0 t
        have heq:(fun z:K=>0*z+0)=(fun _=>0):=by funext z;grind
        rw[heq] at hlin
        exact hlin
inductive Expr (K:Type)
| basis (j:Nat)
| plus (a b:Expr K)
| scale (c:K)(a:Expr K)
noncomputable def eval (exp:K→K):Expr K→K→K
| .basis j => flat exp j
| .plus a b => fun t=>eval exp a t+eval exp b t
| .scale c a => fun t=>c*eval exp a t
def diff : Expr K→Expr K
| .basis j => .plus (.basis (j+2)) (.scale (-natK j) (.basis (j+1)))
| .plus a b => .plus (diff a) (diff b)
| .scale c a => .scale c (diff a)
theorem eval_derivative (exp:K→K)(H:ExpData exp)(e:Expr K)(t:K):
    HasD (eval exp e) t (eval exp (diff e) t):=by
  induction e with
  | basis j =>
    have hh:=flat_derivative exp H j t
    have he:eval exp (diff (.basis j)) t=flat exp (j+2) t-natK j*flat exp (j+1) t:=by simp [eval,diff];grind
    rw[he];exact hh
  | plus a b ha hb =>
    exact d_add _ _ _ _ _ ha hb
  | scale c a ha =>
    exact d_shift_scale _ _ _ _ ha
def flatExpr : Nat→Expr K
| 0=>.basis 0
| j+1=>diff (flatExpr j)
noncomputable def flatJets (exp:K→K)(j:Nat)(t:K):K:=eval exp (flatExpr j) t
theorem flat_all_orders (exp:K→K)(H:ExpData exp):ScalarJets (flatJets exp):=by
  intro j t
  exact eval_derivative exp H (flatExpr j) t
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem flat_first (exp:K→K)(t:K):flatJets exp 1 t=flat exp 2 t:=by
  simp [flatJets,flatExpr,diff,eval,natK];grind
noncomputable def linearJets (j:Nat)(t:K):K:=match j with | 0=>t | 1=>1 | _+2=>0
theorem linear_all_orders : ScalarJets (linearJets (K:=K)):=by
  intro j t
  cases j with
  | zero =>
    have h:=d_linear (1:K) 0 t
    have e:(fun z:K=>1*z+0)=(fun z=>z):=by funext z;grind
    rw[e] at h
    exact h
  | succ j =>
    cases j with
    | zero =>
      have h:=d_linear (0:K) 1 t
      have e:(fun z:K=>0*z+1)=(fun _=>1):=by funext z;grind
      rw[e] at h
      exact h
    | succ j =>
      have h:=d_linear (0:K) 0 t
      have e:(fun z:K=>0*z+0)=(fun _=>0):=by funext z;grind
      rw[e] at h
      exact h
noncomputable def phiJets (exp:K→K)(j:Nat)(t:K):K:=linearJets j t+(-1/4)*flatJets exp j (t-1/2)
theorem phi_all_orders (exp:K→K)(H:ExpData exp):ScalarJets (phiJets exp):=by
  intro j t
  have ha:=linear_all_orders (K:=K) j t
  have hb:=d_translate (flatJets exp j) t _ (1/2) (flat_all_orders exp H j (t-1/2))
  have hc:=d_shift_scale _ t _ (-1/4) hb
  exact d_add _ _ t _ _ ha hc
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem phi_first (exp:K→K)(t:K):phiJets exp 1 t=1-flat exp 2 (t-1/2)/4:=by
  simp [phiJets,linearJets,flat_first];grind
theorem phi_plateau (exp:K→K)(H:ExpData exp)(t:K):
    0<phiJets exp 1 t ∧ phiJets exp 1 t≤1 ∧ (phiJets exp 1 t=1↔t≤1/2):=by
  classical
  rw[phi_first]
  by_cases ht:0<t-1/2
  · have h1:=H.raw_pos 2 (t-1/2) ht
    have h2:=H.first_bound (t-1/2) ht
    simp [flat,ht]
    grind
  · simp [flat,ht]
    grind
theorem d_continuous (f:K→K)(x d:K)(hd:HasD f x d):
    ∀ε:K,0<ε→∃r:K,0<r∧∀h:K,-r<h→h<r→f (x+h)-f x<ε ∧ -ε<f (x+h)-f x:=by
  intro ε hε
  obtain ⟨δ,hδ,hlocal⟩:=hd 1 (by grind)
  let B:K:=d*d+2
  have hdB:0<B:=by unfold B;have:=sq_nonneg d;grind
  let e:=ε/B
  have he:=positive_div ε B hε hdB
  obtain ⟨r,hr,hr1,hr2⟩:=minpos δ e hδ he
  refine ⟨r,hr,?_⟩
  intro h h1 h2
  by_cases hz:h=0
  · rw[hz];grind
  · have hsq:=hlocal h (by grind) (by grind) hz
    have hh':h*h<e*e:=by
      by_cases hs:0≤h
      · exact sq_lt_of_between h e hs (by grind)
      · have hh:=sq_lt_of_between (-h) e (by grind) (by grind)
        grind
    have herr:(f (x+h)-f x-d*h)*(f (x+h)-f x-d*h)<e*e:=by grind
    have hbound:=abs_lt_from_square _ _ he herr
    have hD1: d≤d*d+1:=by have hh:=sq_nonneg (d-1/2);grind
    have hD2: -d≤d*d+1:=by have hh:=sq_nonneg (d+1/2);grind
    have hD: d*h< (d*d+1)*e ∧ -(d*h)<(d*d+1)*e:=by
      have hpos:0<d*d+1:=by have:=sq_nonneg d;grind
      by_cases hposh:0≤h
      · have hA:=OrderedRing.mul_le_mul_of_nonneg_right hD1 hposh
        have hB:=OrderedRing.mul_le_mul_of_nonneg_right hD2 hposh
        have hC:=OrderedRing.mul_lt_mul_of_pos_left (by grind:h<e) hpos
        grind
      · have hn:0≤-h:=by grind
        have hA:=OrderedRing.mul_le_mul_of_nonneg_right hD1 hn
        have hB:=OrderedRing.mul_le_mul_of_nonneg_right hD2 hn
        have hC:=OrderedRing.mul_lt_mul_of_pos_left (by grind:-h<e) hpos
        grind
    have hBe:B*e=ε:=by unfold e;grind
    have hBe':(d*d+1)*e+e=ε:=by unfold B at hBe;grind
    grind
theorem derivative_upper [CompleteOrder K] (f:K→K)(d:K→K)(D C:K)
    (hd:∀x,HasD f x (d x))(hb:∀x,d x≤D)(hCD:D<C)(a b:K)(hab:a≤b):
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
          have hD:=hb s
          have hmul:=OrderedRing.mul_le_mul_of_nonneg_right (by unfold eps;grind:d s+eps≤C) (by grind:0≤t-s)
          grind
      have hh:=hu (s+r) hnext
      grind
  rw[←he]
  exact goodS
theorem derivative_le [CompleteOrder K](f:K→K)(d:K→K)(D:K)
    (hd:∀x,HasD f x (d x))(hb:∀x,d x≤D)(a b:K)(hab:a≤b):
    f b-f a≤D*(b-a):=by
  by_cases hh:f b-f a≤D*(b-a)
  · exact hh
  · let gap:=f b-f a-D*(b-a)
    have hg:0<gap:=by unfold gap;grind
    let e:=gap/(b-a+1)
    have he:=positive_div gap _ hg (by grind:b-a+1>0)
    have h1:=derivative_upper f d D (D+e) hd hb (by grind) a b hab
    have h2:e*(b-a+1)=gap:=by unfold e;grind
    unfold gap at *
    grind
theorem phi_contract [CompleteOrder K](exp:K→K)(H:ExpData exp)(s t:K):
    (phiJets exp 0 s-phiJets exp 0 t)*(phiJets exp 0 s-phiJets exp 0 t)≤(s-t)*(s-t):=by
  let f:=phiJets exp 0
  let d:=phiJets exp 1
  have hd:∀x,HasD f x (d x):=phi_all_orders exp H 0
  have hup:∀x,d x≤1:=fun x=>(phi_plateau exp H x).2.1
  have hneg:∀x,HasD (fun y=> -f y) x (-d x):=by
    intro x
    have h:=d_shift_scale f x (d x) (-1) (hd x)
    have he:(fun y=> (-1:K)*f y)=(fun y=> -f y):=by funext y;grind
    rw[he] at h
    have he':(-1:K)*d x= -d x:=by grind
    rw[he'] at h
    exact h
  have hnegup:∀x,-d x≤0:=fun x=>by have:=(phi_plateau exp H x).1;change 0<d x at this;grind
  have hsorted:∀a b,a≤b→(f a-f b)*(f a-f b)≤(a-b)*(a-b):=by
    intro a b hab
    have h1:=derivative_le f d 1 hd hup a b hab
    have h2:=derivative_le (fun y=> -f y) (fun x=> -d x) 0 hneg hnegup a b hab
    have h3:0≤f b-f a:=by grind
    have h4:0≤(b-a)-(f b-f a):=by grind
    have h5:0≤(b-a)+(f b-f a):=by grind
    have h6:=OrderedRing.mul_nonneg h4 h5
    grind
  by_cases h:s≤t
  · exact hsorted s t h
  · have hh:=hsorted t s (by grind)
    change (f s-f t)*(f s-f t)≤_
    grind
theorem finite_radius {n:Nat}(P:Fin n→K→Prop)
    (h:∀i,∃r:K,0<r∧P i r)(mono:∀i r s,0<s→s≤r→P i r→P i s):
    ∃r:K,0<r∧∀i,P i r:=by
  induction n with
  | zero => exact ⟨1,by grind,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,hA⟩:=h 0
    let inc:Fin n→Fin (n+1):=fun i=>⟨i.val+1,by omega⟩
    obtain ⟨b,hb,hB⟩:=ih (fun i=>P (inc i)) (fun i=>h (inc i)) (fun i r s hs hrs=>mono (inc i) r s hs hrs)
    obtain ⟨r,hr,hrA,hrB⟩:=minpos a b ha hb
    refine ⟨r,hr,?_⟩
    intro i
    by_cases hi:i.val=0
    · have he:i=0:=Fin.ext hi
      rw[he]
      exact mono 0 a r hr (by grind) hA
    · let j:Fin n:=⟨i.val-1,by have:=i.isLt;omega⟩
      have he:inc j=i:=by apply Fin.ext;change j.val+1=i.val;dsimp[j];omega
      rw[←he]
      exact mono (inc j) b r hr (by grind) (hB j)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_single {n:Nat}(i:Fin n)(a:K):
    sumV (fun j:Fin n=>if j=i then a else 0)=a:=by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only[sumV]
    by_cases hi:i.val=0
    · have he:i=0:=Fin.ext hi
      subst i
      have h:(fun j:Fin n=>if (⟨j.val+1,by omega⟩:Fin (n+1))=0 then a else 0)=(fun _=>0):=by
        funext j
        have hn:(⟨j.val+1,by omega⟩:Fin (n+1))≠0:=by intro h;have hh:=congrArg Fin.val h;change j.val+1=0 at hh;omega
        simp[hn]
      rw[h,sumV_zero]
      grind
    · let j:Fin n:=⟨i.val-1,by omega⟩
      have h0:(0:Fin (n+1))≠i:=by intro h;exact hi (congrArg Fin.val h).symm
      have h:(fun l:Fin n=>if (⟨l.val+1,by omega⟩:Fin (n+1))=i then a else 0)=(fun l=>if l=j then a else 0):=by
        funext l
        have he:((⟨l.val+1,by omega⟩:Fin (n+1))=i)↔l=j:=by
          constructor
          · intro h;apply Fin.ext;have h':=congrArg Fin.val h;change l.val+1=i.val at h';dsimp[j];omega
          · intro h;subst l;apply Fin.ext;change j.val+1=i.val;dsimp[j];omega
        simp [he]
      rw[h,ih j]
      simp [h0]
      grind
def HasFDScalar {n:Nat}(f:Vec (K:=K) n→K)(x grad:Vec (K:=K) n):Prop:=
  ∀ε:K,0<ε→∃r:K,0<r∧∀y,distSq x y<r*r→
  let rem:=f y-f x-sumV (fun i=>grad i*(y i-x i))
  rem*rem≤ε*ε*distSq x y
def axis {n:Nat}(i:Fin n)(a:K):Vec (K:=K) n:=fun j=>if j=i then a else 0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem axis_dot {n:Nat}(i:Fin n)(a:K)(x y:Vec (K:=K) n):
    sumV (fun j=>axis i a j*(y j-x j))=a*(y i-x i):=by
  have he:(fun j=>axis i a j*(y j-x j))=(fun j=>if j=i then a*(y i-x i) else 0):=by
    funext j
    unfold axis
    split
    · subst j;rfl
    · grind
  rw[he,sum_single]
theorem fd_coord {n:Nat}(f:K→K)(x:Vec (K:=K) n)(i:Fin n)(d:K)(hd:HasD f (x i) d):
    HasFDScalar (fun y=>f (y i)) x (axis i d):=by
  intro ε he
  obtain ⟨r,hr,hlocal⟩:=hd ε he
  refine ⟨r,hr,?_⟩
  intro y hy
  dsimp
  rw[axis_dot]
  have hcoord:=radius_coordinate x y r hr hy i
  let h:=y i-x i
  by_cases hz:h=0
  · have heq:y i=x i:=by unfold h at hz;grind
    rw[heq]
    have h0:=OrderedRing.mul_nonneg (sq_nonneg ε) (distSq_nonneg x y)
    grind
  · have hbound:=hlocal h hcoord.1 hcoord.2 hz
    have heq:x i+h=y i:=by unfold h;grind
    rw[heq] at hbound
    have hs:h*h≤distSq x y:=by
      have hh:=coord_sq_le x y i
      unfold h
      grind
    have hh:=OrderedRing.mul_le_mul_of_nonneg_left hs (sq_nonneg ε)
    exact Std.IsPreorder.le_trans _ _ _ hbound hh
theorem fd_const {n:Nat}(c:K)(x:Vec (K:=K) n):HasFDScalar (fun _=>c) x (fun _=>0):=by
  intro ε he
  refine ⟨1,by grind,?_⟩
  intro y _
  dsimp
  have h:(fun i:Fin n=>(0:K)*(y i-x i))=(fun _=>0):=by funext i;grind
  rw[h,sumV_zero]
  have hn:=OrderedRing.mul_nonneg (sq_nonneg ε) (distSq_nonneg x y)
  grind
def HasFDDiag {n:Nat}(f:Vec (K:=K) n→Vec (K:=K) n)(x d:Vec (K:=K) n):Prop:=
  ∀ε:K,0<ε→∃r:K,0<r∧∀y,distSq x y<r*r→
    sumV (fun i=>let z:=f y i-f x i-d i*(y i-x i);z*z)≤ε*ε*distSq x y
theorem fd_diag {n:Nat}(f:Fin n→K→K)(d:Fin n→K→K)(h:∀i t,HasD (f i) t (d i t))(x:Vec (K:=K) n):
    HasFDDiag (fun y i=>f i (y i)) x (fun i=>d i (x i)):=by
  intro ε he
  let P:Fin n→K→Prop:=fun i r=>∀h:K,-r<h→h<r→h≠0→
    let z:=f i (x i+h)-f i (x i)-d i (x i)*h
    z*z≤ε*ε*(h*h)
  have hP:∀i,∃r:K,0<r∧P i r:=fun i=>h i (x i) ε he
  have hm:∀i r s,0<s→s≤r→P i r→P i s:=by
    intro i r s hs hsr hp z h1 h2 hne
    exact hp z (by grind) (by grind) hne
  obtain ⟨r,hr,hR⟩:=finite_radius P hP hm
  refine ⟨r,hr,?_⟩
  intro y hy
  have hc:∀i:Fin n,
    (f i (y i)-f i (x i)-d i (x i)*(y i-x i))*(f i (y i)-f i (x i)-d i (x i)*(y i-x i))
      ≤ ε*ε*((x i-y i)*(x i-y i)):=by
    intro i
    have hcoord:=radius_coordinate x y r hr hy i
    let z:=y i-x i
    by_cases hz:z=0
    · have heq:y i=x i:=by unfold z at hz;grind
      rw[heq];grind
    · have hbound:=hR i z hcoord.1 hcoord.2 hz
      have heq:x i+z=y i:=by unfold z;grind
      dsimp at hbound
      rw[heq] at hbound
      unfold z at hbound
      grind
  have hh:=sumV_mono _ _ hc
  rw[sumV_mul_left] at hh
  exact hh
noncomputable def coJets (exp:K→K){n:Nat}(i:Fin (n+1))(j:Nat)(t:K):K:=
  if i.val=0 then linearJets j t else phiJets exp j t
theorem co_all_orders (exp:K→K)(H:ExpData exp){n:Nat}(i:Fin (n+1)):
    ScalarJets (coJets exp i):=by
  intro j t
  unfold coJets
  by_cases hi:i.val=0
  · simp [hi]
    exact linear_all_orders j t
  · simp [hi]
    exact phi_all_orders exp H j t
noncomputable def jet (exp:K→K){n:Nat}(i:Fin (n+1))(l:List (Fin (n+1)))(x:Vec (K:=K) (n+1)):K:=
  if l.all (fun j=>j==i) then coJets exp i l.length (x i) else 0
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem jet_nil (exp:K→K){n:Nat}(i:Fin (n+1))(x:Vec (K:=K) (n+1)):
    jet exp i [] x=diagMap (phiJets exp 0) x i:=by
  simp [jet,coJets,diagMap,linearJets]
theorem jet_fd (exp:K→K)(H:ExpData exp){n:Nat}(i:Fin (n+1))(l:List (Fin (n+1)))(x:Vec (K:=K) (n+1)):
    HasFDScalar (jet exp i l) x (fun j=>jet exp i (j::l) x):=by
  by_cases hl:l.all (fun j=>j==i)=true
  · have he:jet exp i l=(fun y=>coJets exp i l.length (y i)):=by funext y;simp[jet,hl]
    have he':(fun j=>jet exp i (j::l) x)=axis i (coJets exp i (l.length+1) (x i)):=by
      funext j
      simp [jet,hl,axis]
    rw[he,he']
    exact fd_coord _ x i _ (co_all_orders exp H i l.length (x i))
  · have he:jet exp i l=(fun _=>0):=by funext y;simp[jet,hl]
    have he':(fun j=>jet exp i (j::l) x)=(fun _=>0):=by
      funext j
      simp [jet,hl]
    rw[he,he']
    exact fd_const 0 x
noncomputable def slope (exp:K→K){n:Nat}(x:Vec (K:=K) (n+1))(i:Fin (n+1)):K:=coJets exp i 1 (x i)
theorem fd_actual_map (exp:K→K)(H:ExpData exp){n:Nat}(x:Vec (K:=K) (n+1)):
    HasFDDiag (diagMap (phiJets exp 0)) x (slope exp x):=by
  have he:(fun (y:Vec (K:=K) (n+1)) i=>coJets exp i 0 (y i))=diagMap (phiJets exp 0):=by
    funext y i
    simp [coJets,diagMap,linearJets]
  rw[←he]
  exact fd_diag _ _ (fun i t=>co_all_orders exp H i 0 t) x
theorem slope_pos (exp:K→K)(H:ExpData exp){n:Nat}(x:Vec (K:=K) (n+1))(i:Fin (n+1)):
    0<slope exp x i ∧ slope exp x i≤1:=by
  unfold slope coJets
  split
  · simp [linearJets];grind
  · exact ⟨(phi_plateau exp H (x i)).1,(phi_plateau exp H (x i)).2.1⟩
theorem slope_one (exp:K→K)(H:ExpData exp){n:Nat}(x:Vec (K:=K) (n+1))(i:Fin (n+1)):
    slope exp x i=1↔i.val=0∨x i≤1/2:=by
  unfold slope coJets
  by_cases hi:i.val=0
  · simp [hi,linearJets]
  · simp [hi]
    exact (phi_plateau exp H (x i)).2.2
def gramOp {n:Nat}(d:Vec (K:=K) n)(v:Vec (K:=K) n):Vec (K:=K) n:=fun i=>d i*d i*v i
def dapply {n:Nat}(d:Vec (K:=K) n)(v:Vec (K:=K) n):Vec (K:=K) n:=fun i=>d i*v i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gram_actual {n:Nat}(d:Vec (K:=K) n)(v w:Vec (K:=K) n):
    dot (dapply d v) (dapply d w)=dot v (gramOp d w):=by
  unfold dot
  congr
  funext i
  simp[dapply,gramOp]
  grind
theorem square_one_iff (a:K)(h:0<a)(h1:a≤1):a*a=1↔a=1:=by
  constructor
  · intro he
    by_cases hh:a=1
    · exact hh
    · have hlt:0<(1-a)*(1+a):=OrderedRing.mul_pos (by grind) (by grind)
      grind
  · intro he;rw[he];grind
theorem gram_eigen_le {n:Nat}(d v:Vec (K:=K) n)(lam:K)(hd:∀i,0<d i∧d i≤1)(hn:∃i,v i≠0)
    (he:∀i,gramOp d v i=lam*v i):lam≤1:=by
  obtain ⟨i,hi⟩:=hn
  have h1:=he i
  have h2:=hd i
  have h3:d i*d i=lam:=by unfold gramOp at h1;grind
  have hh:=OrderedRing.mul_nonneg (by grind:0≤1-d i) (by grind:0≤1+d i)
  grind
theorem gram_one_space {n:Nat}(d:Vec (K:=K) n)(k:Nat)(hd:∀i,0<d i∧d i≤1)
    (hone:∀i,d i=1↔i.val<k)(v:Vec (K:=K) n):
    gramOp d v=v ↔ ∀i:Fin n,k≤i.val→v i=0:=by
  constructor
  · intro h i hi
    have he:=congrFun h i
    have hne:d i≠1:=fun h=>(by have hh: i.val<k:=(hone i).mp h;omega)
    have hs:d i*d i≠1:=fun h=>hne ((square_one_iff _ (hd i).1 (hd i).2).mp h)
    unfold gramOp at he
    grind
  · intro h
    funext i
    unfold gramOp
    by_cases hi:i.val<k
    · rw[(hone i).mpr hi];grind
    · rw[h i (by omega)];grind
theorem gram_coordinates {n k:Nat}(d:Vec (K:=K) n)(hk:k≤n)(hd:∀i,0<d i∧d i≤1)(hone:∀i,d i=1↔i.val<k):
    (∀w:Vec (K:=K) k,gramOp d (includeE hk w)=includeE hk w)∧
    (∀w:Vec (K:=K) k,restrictE hk (includeE hk w)=w)∧
    (∀v:Vec (K:=K) n,gramOp d v=v→includeE hk (restrictE hk v)=v):=by
  refine ⟨?_,restrict_include hk,?_⟩
  · intro w
    apply (gram_one_space d k hd hone _).mpr
    intro i hi
    unfold includeE
    rw[dif_neg (by omega)]
  · intro v hv
    apply include_restrict hk v
    exact (eigenspace_one k v).mpr ((gram_one_space d k hd hone v).mp hv)
def OpenStratum (exp:K→K){n:Nat}(k:Nat)(x:Vec (K:=K) (n+1))(r:K):Prop:=
  0<r∧opened x∧∀y,distSq x y<r*r→opened y∧
  (∀i:Fin (n+1),slope exp y i=1↔i.val<k)∧
  (∀v:Vec (K:=K) (n+1),gramOp (slope exp y) v=v↔∀i:Fin (n+1),k≤i.val→v i=0)∧
  (∀lam:K,∀v:Vec (K:=K) (n+1),(∃i,v i≠0)→(∀i,gramOp (slope exp y) v i=lam*v i)→lam≤1)∧
  (∃v:Vec (K:=K) (n+1),(∃i,v i≠0)∧gramOp (slope exp y) v=v)
theorem all_open_strata (exp:K→K)(H:ExpData exp)(n k:Nat)(hk:0<k)(_hk':k≤n+1):
    ∃x:Vec (K:=K) (n+1),∃r:K,OpenStratum exp k x r:=by
  let x:Vec (K:=K) (n+1):=fun i=>if i.val<k then 1/4 else 3/4
  let r:K:=1/16
  have hr:0<r:=positive_div 1 16 (by grind) (by grind)
  have hx:opened x:=by intro i;unfold x;split <;> grind
  refine ⟨x,r,hr,hx,?_⟩
  intro y hy
  have hreg:∀i:Fin (n+1),(i.val<k→0<y i∧y i<1/2)∧(k≤i.val→1/2<y i∧y i<1):=by
    intro i
    have hh:=radius_coordinate x y r hr hy i
    unfold x r at hh
    constructor
    · intro hi;simp[hi] at hh;grind
    · intro hi;simp[Nat.not_lt.mpr hi] at hh;grind
  have hopen:opened y:=by
    intro i
    obtain ⟨h1,h2⟩:=hreg i
    by_cases hi:i.val<k
    · have hh:=h1 hi;grind
    · have hh:=h2 (by omega);grind
  have hone:∀i:Fin (n+1),slope exp y i=1↔i.val<k:=by
    intro i
    rw[slope_one exp H]
    constructor
    · intro hh
      rcases hh with hh|hh
      · omega
      · by_cases hi:i.val<k
        · exact hi
        · have hbad:1/2<y i:=((hreg i).2 (by omega)).1
          grind
    · intro hi
      exact Or.inr (by have hh:=((hreg i).1 hi).2;grind)
  refine ⟨hopen,hone,fun v=>gram_one_space (slope exp y) k (slope_pos exp H y) hone v,
    fun lam v hn hv=>gram_eigen_le (slope exp y) v lam (slope_pos exp H y) hn hv,?_⟩
  let v:Vec (K:=K) (n+1):=axis 0 1
  refine ⟨v,⟨0,by simp[v,axis];grind⟩,?_⟩
  apply (gram_one_space (slope exp y) k (slope_pos exp H y) hone v).mpr
  intro i hi
  have hn:i≠0:=by intro h;rw[h] at hi;change k≤0 at hi;omega
  simp[v,axis,hn]
def AffineMap {n:Nat}(f:Vec (K:=K) n→Vec (K:=K) n):Prop:=
  ∃A:Fin n→Fin n→K,∃b:Vec (K:=K) n,∀x i,f x i=sumV (fun j=>A i j*x j)+b i
theorem phi_not_affine (exp:K→K)(H:ExpData exp):¬∃a b:K,∀t,phiJets exp 0 t=a*t+b:=by
  intro ⟨a,b,h⟩
  have he:phiJets exp 0=(fun t=>a*t+b):=funext h
  have hd:∀t,HasD (phiJets exp 0) t a:=by
    intro t;rw[he];exact d_linear a b t
  have hc:∀t,phiJets exp 1 t=a:=fun t=>d_unique _ _ _ _ (phi_all_orders exp H 0 t) (hd t)
  have h1:phiJets exp 1 (1/4)=1:=(phi_plateau exp H _).2.2.mpr (by grind)
  have h2:phiJets exp 1 (3/4)≠1:=by
    intro he
    have hh: (3:K)/4≤1/2:=(phi_plateau exp H _).2.2.mp he
    grind
  apply h2
  rw[hc,←hc (1/4)]
  exact h1
theorem map_non_affine (exp:K→K)(H:ExpData exp)(n:Nat)(hn:0<n):
    ¬AffineMap (diagMap (phiJets exp 0) (n:=n)):=by
  intro ⟨A,b,h⟩
  let i:Fin (n+1):=⟨1,by omega⟩
  have hi:i.val≠0:=by dsimp[i];omega
  apply phi_not_affine exp H
  refine ⟨A i i,b i,?_⟩
  intro t
  let x:Vec (K:=K) (n+1):=axis i t
  have hh:=h x i
  have hleft:diagMap (phiJets exp 0) x i=phiJets exp 0 t:=by simp[diagMap,hi,x,axis]
  have hs:(fun j=>A i j*x j)=(fun j=>if j=i then A i i*t else 0):=by
    funext j
    unfold x axis
    split
    · subst j;rfl
    · grind
  rw[hleft,hs,sum_single] at hh
  exact hh
theorem full_smooth_example [CompleteOrder K](exp:K→K)(H:ExpData exp)(n:Nat):
    let u:=diagMap (phiJets exp 0) (n:=n)
    TightConstant u∧(∀v,¬TighterOne u v)∧
    (∀x,HasFDDiag u x (slope exp x))∧
    (∀(i:Fin (n+1)) (x:Vec (K:=K) (n+1)),jet exp i [] x=u x i)∧
    (∀(i:Fin (n+1)) (l:List (Fin (n+1))) (x:Vec (K:=K) (n+1)),HasFDScalar (jet exp i l) x (fun j=>jet exp i (j::l) x))∧
    (0<n→¬AffineMap u)∧
    (∀k,0<k→k≤n+1→∃x:Vec (K:=K) (n+1),∃r:K,OpenStratum exp k x r):=by
  have ht:=diag_tight (phiJets exp 0) (phi_contract exp H) (n:=n)
  exact ⟨ht,tight_not_tighter _ ht,fun x=>fd_actual_map exp H x,
    fun i x=>jet_nil exp i x,fun i l x=>jet_fd exp H i l x,
    map_non_affine exp H n,fun k hk hk'=>all_open_strata exp H n k hk hk'⟩
end
end SmartSmooth
#print axioms SmartSmooth.flat_derivative
#print axioms SmartSmooth.flat_all_orders
#print axioms SmartSmooth.phi_all_orders
#print axioms SmartSmooth.phi_contract
#print axioms SmartSmooth.fd_actual_map
#print axioms SmartSmooth.jet_fd
#print axioms SmartSmooth.gram_actual
#print axioms SmartSmooth.gram_coordinates
#print axioms SmartSmooth.map_non_affine
#print axioms SmartSmooth.all_open_strata
#print axioms SmartSmooth.full_smooth_example

