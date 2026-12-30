import Std
namespace OneCopyHeralded
def sumFin {q:Nat} (f:Fin q→Rat) : Rat := ((List.finRange q).map f).sum

theorem sumList_mono {α:Type} (xs:List α) (f g:α→Rat) (h:∀x∈xs,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=h x (by simp)
    have hh:=ih (by intro y hy;exact h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    grind

theorem sumFin_mono {q:Nat} (f g:Fin q→Rat) (h:∀x,f x≤g x) :
    sumFin f≤sumFin g := sumList_mono _ _ _ (fun x _=>h x)

theorem sumList_const {α:Type} (xs:List α) (a:Rat) :
    (xs.map (fun _=>a)).sum=(xs.length:Rat)*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,ih]
    grind

theorem sumFin_const (q:Nat) (a:Rat) : sumFin (fun (_:Fin q)=>a)=(q:Rat)*a := by
  unfold sumFin
  rw [sumList_const,List.length_finRange]

theorem sumList_add {α:Type} (xs:List α) (f g:α→Rat) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp;grind
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];grind

theorem sumList_scale {α:Type} (xs:List α) (a:Rat) (f:α→Rat) :
    (xs.map (fun x=>a*f x)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih];grind

theorem sumFin_add {q:Nat} (f g:Fin q→Rat) :
    sumFin (fun x=>f x+g x)=sumFin f+sumFin g := sumList_add _ _ _

theorem sumFin_scale {q:Nat} (a:Rat) (f:Fin q→Rat) :
    sumFin (fun x=>a*f x)=a*sumFin f := sumList_scale _ _ _

theorem sumList_except_absent {q:Nat} (xs:List (Fin q)) (x:Fin q) (a b:Rat) (h:x∉xs) :
    (xs.map (fun z=>if x=z then a else b)).sum=(xs.length:Rat)*b := by
  induction xs with
  | nil=>simp
  | cons y ys ih=>
    have hy:x≠y:=by intro hh;apply h; simp [hh]
    have hm:x∉ys:=by intro hh;apply h;exact List.mem_cons_of_mem _ hh
    rw [List.map_cons,List.sum_cons,ih hm]
    simp only [hy,if_false,List.length_cons,Rat.natCast_add]
    grind

theorem sumList_except_once {q:Nat} (xs:List (Fin q)) (x:Fin q) (a b:Rat)
    (hn:xs.Nodup) (hm:x∈xs) :
    (xs.map (fun z=>if x=z then a else b)).sum=a+((xs.length:Rat)-1)*b := by
  induction xs with
  | nil=>simp at hm
  | cons y ys ih=>
    have hh:=List.nodup_cons.mp hn
    by_cases hx:x=y
    · subst y
      have he:=sumList_except_absent ys x a b hh.1
      rw [List.map_cons,List.sum_cons,he]
      simp only [List.length_cons,Rat.natCast_add]
      grind
    · have ht:x∈ys:=by simpa [List.mem_cons,hx] using hm
      rw [List.map_cons,List.sum_cons,ih hh.2 ht]
      simp only [hx,if_false,List.length_cons,Rat.natCast_add]
      grind

theorem sumFin_except {q:Nat} (x:Fin q) (a b:Rat) :
    sumFin (fun z=>if x=z then a else b)=a+((q:Rat)-1)*b := by
  unfold sumFin
  rw [sumList_except_once _ _ _ _ (List.nodup_finRange _) (List.mem_finRange _),List.length_finRange]

def C {q:Nat} (a:Rat) (x z:Fin q) : Rat := if x=z then a else (1-a)/((q:Rat)-1)
def action {q:Nat} (eps:Rat) (T:Option (Fin q)→Fin q→Rat) (x z:Fin q) : Rat :=
  (1-eps)*T (some x) z+eps*T none z
def valid {q:Nat} (T:Option (Fin q)→Fin q→Rat) : Prop :=
  (∀ y z,0≤T y z) ∧ (∀y,sumFin (T y)≤1)

theorem C_rows {q:Nat} (hq:2≤q) (a:Rat) (x:Fin q) : sumFin (C a x)=1 := by
  unfold C
  rw [sumFin_except]
  have hq':0<(q:Rat)-1 := by have hh:=(Rat.natCast_le_natCast.mpr hq : (2:Rat)≤q);grind
  grind

theorem success_upper {q:Nat} (hq:2≤q) (eps a p:Rat)
    (_he:0<eps) (he1:eps<1) (_ha:0≤a) (hgap:(q:Rat)*a<eps)
    (T:Option (Fin q)→Fin q→Rat) (hv:valid T)
    (hexact:∀x z:Fin q,action eps T x z=p*C a x z) :
    p≤(1-eps)/(1-(q:Rat)*a) := by
  have hd : ∀ x:Fin q, eps*T none x≤p*a := by
    intro x
    have hh:=hexact x x
    have hn:=Rat.mul_nonneg (show 0≤1-eps by grind) (hv.1 (some x) x)
    simp [C,action] at hh
    grind
  have hs:=sumFin_mono (fun x=>eps*T none x) (fun _=>p*a) hd
  rw [sumFin_scale,sumFin_const] at hs
  have hq0 : 0<q := by omega
  let x:Fin q:=⟨0,hq0⟩
  have hrow:=hv.2 (some x)
  have hsum : sumFin (fun z=>action eps T x z)=sumFin (fun z=>p*C a x z) := by
    congr 1
    funext z
    exact hexact x z
  unfold action at hsum
  rw [sumFin_add,sumFin_scale,sumFin_scale,sumFin_scale,C_rows hq] at hsum
  have hm:=Rat.mul_le_mul_of_nonneg_left hrow (show 0≤1-eps by grind)
  have hbound:p*(1-(q:Rat)*a)≤1-eps := by grind
  have hden : 0<1-(q:Rat)*a := by grind
  have hrel : ((1-eps)/(1-(q:Rat)*a))*(1-(q:Rat)*a)=1-eps := by grind
  rw [←hrel] at hbound
  exact Rat.le_of_mul_le_mul_right hbound hden


def optimum (q:Nat) (eps a:Rat) : Rat := (1-eps)/(1-(q:Rat)*a)
def witness {q:Nat} (eps a:Rat) (y:Option (Fin q)) (z:Fin q) : Rat :=
  match y with
  | some x=>if x=z then 0 else 1/((q:Rat)-1)
  | none=>optimum q eps a*a/eps

theorem optimum_positive (q:Nat) (eps a:Rat) (he1:eps<1) (hgap:(q:Rat)*a<eps) :
    0<optimum q eps a := by
  unfold optimum
  have hden:0<1-(q:Rat)*a := by grind
  rw [Rat.div_def]
  exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hden)

theorem optimum_at_most_one (q:Nat) (eps a:Rat) (he1:eps<1) (hgap:(q:Rat)*a<eps) :
    optimum q eps a≤1 := by
  have hden:0<1-(q:Rat)*a := by grind
  have hrel : optimum q eps a*(1-(q:Rat)*a)=1-eps := by unfold optimum;grind
  have hh:optimum q eps a*(1-(q:Rat)*a)≤1*(1-(q:Rat)*a) := by grind
  exact Rat.le_of_mul_le_mul_right hh hden

theorem witness_valid (q:Nat) (hq:2≤q) (eps a:Rat) (he:0<eps) (he1:eps<1)
    (ha:0≤a) (hgap:(q:Rat)*a<eps) : valid (@witness q eps a) := by
  have hq':0<(q:Rat)-1 := by have hh:=(Rat.natCast_le_natCast.mpr hq : (2:Rat)≤q);grind
  have hp:=optimum_positive q eps a he1 hgap
  have hp1:=optimum_at_most_one q eps a he1 hgap
  constructor
  · intro y z
    cases y with
    | none =>
      unfold witness
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) ha) (by change 0≤eps⁻¹; have h:=Rat.inv_pos.mpr he;grind)
    | some x =>
      unfold witness
      by_cases h:x=z
      · simp [h]
      · simp only [h,if_false,Rat.div_def]
        have hi:=Rat.inv_pos.mpr hq'
        grind
  · intro y
    cases y with
    | some x =>
      change sumFin (fun z=>if x=z then 0 else 1/((q:Rat)-1))≤1
      rw [sumFin_except]
      grind
    | none =>
      change sumFin (fun (_:Fin q)=>optimum q eps a*a/eps)≤1
      rw [sumFin_const]
      have hqa:0≤(q:Rat)*a:=Rat.mul_nonneg Rat.natCast_nonneg ha
      have hm:=Rat.mul_le_mul_of_nonneg_right hp1 hqa
      have hprod:(q:Rat)*(optimum q eps a*a/eps)*eps=optimum q eps a*((q:Rat)*a) := by grind
      have hbd:(q:Rat)*(optimum q eps a*a/eps)*eps≤1*eps := by grind
      exact Rat.le_of_mul_le_mul_right hbd he

theorem witness_exact (q:Nat) (hq:2≤q) (eps a:Rat) (he:0<eps) (he1:eps<1)
    (hgap:(q:Rat)*a<eps) (x z:Fin q) :
    action eps (witness eps a) x z=optimum q eps a*C a x z := by
  have hq':0<(q:Rat)-1 := by have hh:=(Rat.natCast_le_natCast.mpr hq : (2:Rat)≤q);grind
  have hden:0<1-(q:Rat)*a := by grind
  have hrel : optimum q eps a*(1-(q:Rat)*a)=1-eps := by unfold optimum;grind
  by_cases h:x=z <;> simp [action,witness,C,h] <;> grind

theorem exact_one_copy_optimum (q:Nat) (hq:2≤q) (eps a:Rat) (he:0<eps) (he1:eps<1)
    (ha:0≤a) (hgap:(q:Rat)*a<eps) :
    (∃ T:Option (Fin q)→Fin q→Rat,valid T ∧ ∀x z,action eps T x z=optimum q eps a*C a x z) ∧
    (∀ (T:Option (Fin q)→Fin q→Rat) (p:Rat),valid T→
        (∀x z,action eps T x z=p*C a x z)→p≤optimum q eps a) := by
  refine ⟨⟨witness eps a,witness_valid q hq eps a he he1 ha hgap,
    witness_exact q hq eps a he he1 hgap⟩,?_⟩
  intro T p hv hx
  exact success_upper hq eps a p he he1 ha hgap T hv hx

#print axioms sumList_mono
#print axioms sumFin_mono
#print axioms sumList_const
#print axioms sumFin_const
#print axioms sumList_add
#print axioms sumList_scale
#print axioms sumFin_add
#print axioms sumFin_scale
#print axioms sumList_except_absent
#print axioms sumList_except_once
#print axioms sumFin_except
#print axioms C_rows
#print axioms success_upper
#print axioms optimum_positive
#print axioms optimum_at_most_one
#print axioms witness_valid
#print axioms witness_exact
#print axioms exact_one_copy_optimum
end OneCopyHeralded

