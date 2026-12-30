import BellBound
namespace DualRail

def Zvec (k : Nat) (v : Fin k→Fin k→Fin k→Rat) (r a b : Fin k) := aEmbed k v r a b+bEmbed k v r a b

def normS (k : Nat) (v : Fin k→Fin k→Fin k→Rat) := sum3 k (fun r a b=>v r a b*v r a b)

theorem dot_Z (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : sum3 k (fun r a b=>v r a b*Zvec k v r a b)=aNorm k v+bNorm k v := by
  calc
    _ = sum3 k (fun r a b=>v r a b*aEmbed k v r a b+v r a b*bEmbed k v r a b) := by apply sum3_ext; intro r a b; unfold Zvec; rw [Rat.mul_add]
    _ = _ := by rw [sum3_add,dot_A,dot_B]

theorem Z_norm (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : normS k (Zvec k v)=(k:Rat)*(aNorm k v+bNorm k v)+2*abDot k v := by
  unfold normS
  calc
    _ = sum3 k (fun r a b=> (aEmbed k v r a b*aEmbed k v r a b+bEmbed k v r a b*bEmbed k v r a b)+2*(aEmbed k v r a b*bEmbed k v r a b)) := by apply sum3_ext; intro r a b; unfold Zvec; grind
    _ = _ := by rw [sum3_add,sum3_add,sum3_mul,aa_dot,bb_dot,ab_dot]; grind

theorem Z_bound (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : aNorm k v+bNorm k v≤((k:Rat)+1)*normS k v := by
  let c : Rat := (k:Rat)+1
  have hc : 0<c := by have hh : 0≤(k:Rat) := Rat.natCast_nonneg; unfold c; grind
  have hn : 0≤normS k (fun r a b=>c*v r a b-Zvec k v r a b) := by unfold normS; apply sum3_nonneg; intro r a b; exact rat_sq_nonneg _
  have he : normS k (fun r a b=>c*v r a b-Zvec k v r a b) = c*c*normS k v+(-2*c)*(aNorm k v+bNorm k v)+normS k (Zvec k v) := by
    unfold normS
    calc
      _ = sum3 k (fun r a b=> (c*c*(v r a b*v r a b)+(-2*c)*(v r a b*Zvec k v r a b))+Zvec k v r a b*Zvec k v r a b) := by apply sum3_ext; intro r a b; grind
      _ = _ := by rw [sum3_add,sum3_add,sum3_mul,sum3_mul,dot_Z]
  rw [he,Z_norm] at hn
  have hb:=ab_bound k v
  have hlim : c*(aNorm k v+bNorm k v)≤c*(c*normS k v) := by unfold c at *; grind
  exact Rat.le_of_mul_le_mul_left hlim hc

theorem actual_Bell_projector_quadratic_bound (k : Nat) (hk : 0<k) (v : Fin k→Fin k→Fin k→Rat) :
    sum3 k (fun r a b=>v r a b*(BellA k v r a b+BellB k v r a b)) ≤ (1+1/(k:Rat))*normS k v := by
  have h := Z_bound k v
  have hn : 0≤(1/(k:Rat)) := by
    have h := Rat.divInt_nonneg (a:=1) (b:=(k:Int)) (by decide) (by omega)
    rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
    exact h
  have hm := Rat.mul_le_mul_of_nonneg_left h hn
  have hkn : (k:Rat)≠0 := fun he => (Nat.ne_of_gt hk) (Rat.natCast_eq_zero_iff.mp he)
  have hc := Rat.div_mul_cancel (a:=1) hkn
  have he : sum3 k (fun r a b=>v r a b*(BellA k v r a b+BellB k v r a b)) = (1/(k:Rat))*(aNorm k v+bNorm k v) := by
    calc
      _ = sum3 k (fun r a b=>(1/(k:Rat))*(v r a b*Zvec k v r a b)) := by
        apply sum3_ext; intro r a b; unfold BellA BellB Zvec aEmbed bEmbed avec bvec
        by_cases ha : r=a <;> by_cases hb : r=b <;> simp only [ha,hb,↓reduceIte] <;> grind
      _ = _ := by rw [sum3_mul,dot_Z]
  rw [he]
  calc
    _ ≤ (1/(k:Rat))*(((k:Rat)+1)*normS k v) := hm
    _ = _ := by rw [←Rat.mul_assoc,Rat.mul_add,hc,Rat.mul_one]

end DualRail
