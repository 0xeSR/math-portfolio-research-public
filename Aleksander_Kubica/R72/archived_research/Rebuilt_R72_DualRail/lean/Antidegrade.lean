import Repair
namespace DualRail

def sum2 (f : Fin 2 → Rat) := f 0+f 1

def AD (q h : Rat) (rho : Fin 2→Fin 2→Rat) (x y : Fin 2) : Rat :=
  if x=0 then if y=0 then rho 0 0+(1-q)*rho 1 1 else h*rho 0 1
  else if y=0 then h*rho 1 0 else q*rho 1 1

def isoAD (r s : Rat) (x e j : Fin 2) : Rat :=
  if j=0 then if x=0 ∧ e=0 then 1 else 0
  else if x=1 ∧ e=0 then r else if x=0 ∧ e=1 then s else 0

def receiver (r s : Rat) (rho : Fin 2→Fin 2→Rat) (x y : Fin 2) : Rat :=
  sum2 (fun e=>sum2 (fun i=>sum2 (fun j=>isoAD r s x e i*rho i j*isoAD r s y e j)))
def environment (r s : Rat) (rho : Fin 2→Fin 2→Rat) (e f : Fin 2) : Rat :=
  sum2 (fun x=>sum2 (fun i=>sum2 (fun j=>isoAD r s x e i*rho i j*isoAD r s x f j)))

theorem isoAD_normalized (r s : Rat) (h : r*r+s*s=1) (i j : Fin 2) :
    sum2 (fun x=>sum2 (fun e=>isoAD r s x e i*isoAD r s x e j))=if i=j then 1 else 0 := by
  rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl <;> simp [sum2,isoAD] <;> grind

theorem actual_receiver_AD (r s : Rat) (h : r*r+s*s=1) (rho : Fin 2→Fin 2→Rat) (x y : Fin 2) : receiver r s rho x y=AD (r*r) r rho x y := by
  rcases fin2_cases x with rfl|rfl <;> rcases fin2_cases y with rfl|rfl <;> simp [receiver,sum2,isoAD,AD] <;> grind

theorem actual_environment_AD (r s : Rat) (h : r*r+s*s=1) (rho : Fin 2→Fin 2→Rat) (x y : Fin 2) : environment r s rho x y=AD (s*s) s rho x y := by
  rcases fin2_cases x with rfl|rfl <;> rcases fin2_cases y with rfl|rfl <;> simp [environment,sum2,isoAD,AD] <;> grind

theorem AD_composition (q1 h1 q2 h2 : Rat) (rho : Fin 2→Fin 2→Rat) (x y : Fin 2) :
    AD q2 h2 (AD q1 h1 rho) x y = AD (q2*q1) (h2*h1) rho x y := by
  rcases fin2_cases x with rfl|rfl <;> rcases fin2_cases y with rfl|rfl <;> simp [AD] <;> grind

theorem actual_antidegrading_identity (r s : Rat) (h : r*r+s*s=1) (hs : s≠0) (rho : Fin 2→Fin 2→Rat) (x y : Fin 2) :
    AD ((r/s)*(r/s)) (r/s) (environment r s rho) x y = receiver r s rho x y := by
  have he : environment r s rho = AD (s*s) s rho := funext (fun x=>funext (actual_environment_AD r s h rho x))
  rw [he,AD_composition,actual_receiver_AD r s h]
  have hc := Rat.div_mul_cancel (a:=r) hs
  have hd : (r/s)*(r/s)*(s*s)=r*r := by grind
  rw [hd,hc]

-- The simulator is precisely amplitude damping (survival (r/s)^2), with nonnegative jump weight whenever r≤s.
theorem simulator_positive_weight (r s : Rat) (hr : 0≤r) (hs : 0<s) (hle : r≤s) : 0≤1-(r/s)*(r/s) := by
  have hsn : 0≤s := Rat.le_of_lt hs
  have hsnz : s≠0 := fun he=>by rw [he] at hs; exact (Rat.lt_irrefl hs)
  have hc:=Rat.div_mul_cancel (a:=r) hsnz
  have hq : 0≤r/s := by
    apply Rat.le_of_mul_le_mul_left (c:=s) _ hs
    rw [Rat.mul_zero,Rat.mul_comm s (r/s),hc]; exact hr
  have hq1 : r/s≤1 := by
    apply Rat.le_of_mul_le_mul_left (c:=s) _ hs
    rw [Rat.mul_one,Rat.mul_comm s (r/s),hc]; exact hle
  have hh : (r/s)*(r/s)≤(r/s)*1 := Rat.mul_le_mul_of_nonneg_left hq1 hq
  rw [Rat.mul_one] at hh
  grind

end DualRail
