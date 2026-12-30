import ACSKLaw
namespace ACSK
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem prob_bind {A B:Type*} (D:Law A) (F:A→Law B) (P:B→Prop) :
    prob (bindL D F) P=expect D (fun a=>prob (F a) P) := by
  unfold prob; exact expect_bind D F _

theorem prob_map {A B:Type*} (D:Law A) (f:A→B) (P:B→Prop) :
    prob (mapL D f) P=prob D (fun a=>P (f a)) := by
  unfold prob; rw [expect_map]; rfl

theorem prob_pure {A:Type*} (a:A) (P:A→Prop) : prob (pureL a) P=if P a then 1 else 0 := by
  unfold prob; rw [expect_pure]

theorem prob_le_one {A:Type*} (D:Law A) (hD:good D) (P:A→Prop):prob D P≤1 := by
  rw [←hD.2,mass,prob]
  apply expect_mono D hD.1;intro z hz;split_ifs <;> norm_num

theorem expect_indicator_scale {A:Type*} (D:Law A) (P:A→Prop) (p:ℝ) :
    expect D (fun x=>if P x then p else 0)=p*prob D P := by
  rw [prob,←expect_scale]
  congr 1;funext x;by_cases h:P x <;> simp [h]

theorem bind_lower {A B:Type*} (D:Law A) (hD:good D) (F:A→Law B)
    (hF:∀z∈D,good (F z.1)) (P:A→Prop) (Q:B→Prop) (p:ℝ)
    (h:∀z∈D,P z.1→p≤prob (F z.1) Q) : p*prob D P≤prob (bindL D F) Q := by
  rw [prob_bind,←expect_indicator_scale]
  apply expect_mono D hD.1;intro z hz
  by_cases hP:P z.1
  · simp [hP,h z hz hP]
  · simp [hP,prob_nonneg _ (hF z hz) Q]

def draws {A:Type*} (D:Law A) : ℕ→Law (List A)
| 0 =>pureL []
| n+1 =>bindL D (fun a=>mapL (draws D n) (List.cons a))

theorem draws_good {A:Type*} (D:Law A) (hD:good D) (n:ℕ):good (draws D n):=by
  induction n with
  |zero=>exact good_pure _
  |succ n ih=>exact good_bind _ hD _ (fun z _=>good_map _ ih _)

def allP {A:Type*} (P:A→Prop) (L:List A):Prop:=∀x∈L,P x

theorem allP_cons {A:Type*} (P:A→Prop) (a:A) (L:List A):allP P (a::L) ↔ P a ∧ allP P L:=by simp [allP]

theorem draws_all_prob {A:Type*} (D:Law A) (hD:good D) (P:A→Prop) (n:ℕ):
    prob (draws D n) (allP P)=(prob D P)^n := by
  induction n with
  |zero=>rw [draws,prob_pure];simp [allP]
  |succ n ih=>
    rw [draws,prob_bind]
    have he:(fun a=>prob (mapL (draws D n) (List.cons a)) (allP P)) = fun a=>if P a then prob (draws D n) (allP P) else 0 := by
      funext a;rw [prob_map];by_cases hp:P a
      · simp only [allP_cons,hp,true_and,if_true]
      · simp only [allP_cons,hp,false_and,if_false]; unfold prob; simp [expect]
    rw [he,expect_indicator_scale,ih,pow_succ] <;> ring

def firstOnly {A:Type*} (j:A) : List A→Prop
| [] =>False
| a::xs =>a=j ∧ allP (fun x=>x≠j) xs

theorem firstOnly_probability {A:Type*} (D:Law A) (hD:good D) (j:A) (n:ℕ):
    prob (draws D (n+1)) (firstOnly j)=prob D (fun a=>a=j)*(1-prob D (fun a=>a=j))^n := by
  rw [draws,prob_bind]
  have he:(fun a=>prob (mapL (draws D n) (List.cons a)) (firstOnly j)) = fun a=>if a=j then prob (draws D n) (allP (fun x=>x≠j)) else 0 := by
    funext a;rw [prob_map];by_cases h:a=j
    · simp [firstOnly,h]
    · simp [firstOnly,h];unfold prob;simp [expect]
  rw [he,expect_indicator_scale,draws_all_prob D hD]
  have h := prob_compl D hD (fun a=>a=j)
  have heq : prob D (fun x=>x≠j)=1-prob D (fun a=>a=j) := by linarith
  rw [heq];ring

theorem bernoulli (z:ℝ) (hz:0≤z) (hz1:z≤1) (n:ℕ):1-(n:ℝ)*z≤(1-z)^n:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw [pow_succ,Nat.cast_succ];have hh:=mul_le_mul_of_nonneg_right ih (show 0≤1-z by linarith);nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg z)]

theorem firstOnly_lower (k:ℕ) (hk:2≤k) (p:ℝ) (hp:1/(2*(k:ℝ))≤p) (hp1:p≤1/(k:ℝ)) :
    1/(2*(k:ℝ)^2)≤p*(1-p)^(k-1) := by
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hp0:0≤p:=(by positivity : 0≤1/(2*(k:ℝ))).trans hp
  have hp2:p≤1:=hp1.trans (by apply (div_le_iff₀ hk0).2; simpa using (show (1:ℝ)≤k by exact_mod_cast (show 1≤k by omega)))
  have hcast:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by exact_mod_cast Nat.cast_sub (show 1≤k by omega)
  have hb := bernoulli p hp0 hp2 (k-1)
  rw [hcast] at hb
  have hmul:=mul_le_mul_of_nonneg_left hp1 (show 0≤(k:ℝ)-1 by linarith [show (2:ℝ)≤k by exact_mod_cast hk])
  have hh : 1/(k:ℝ)≤(1-p)^(k-1):=by
    have he:(k:ℝ)*(1/(k:ℝ))=1:=by field_simp
    nlinarith [hmul,hb,he]
  calc
    _=(1/(2*(k:ℝ)))*(1/(k:ℝ)):=by field_simp <;> ring
    _≤_:=mul_le_mul hp hh (by positivity) hp0

def chain {A:Type*} (D:Law A) (F:ℕ→A→Law A):ℕ→Law A
| 0 =>D
| n+1 =>bindL (chain D F n) (F n)

theorem chain_good {A:Type*} (D:Law A) (hD:good D) (F:ℕ→A→Law A)
    (hF:∀n a,good (F n a)) (n:ℕ):good (chain D F n):=by
  induction n with
  |zero=>exact hD
  |succ n ih=>exact good_bind _ ih _ (fun z _=>hF n z.1)

theorem chain_lower {A:Type*}(D:Law A)(hD:good D)(F:ℕ→A→Law A)(hF:∀n a,good (F n a))
    (P:ℕ→A→Prop)(p:ℝ)(hp:0≤p)(n:ℕ)
    (h:∀ j<n,∀ z∈chain D F j,P j z.1→p≤prob (F j z.1) (P (j+1))):
    p^n*prob D (P 0)≤prob (chain D F n) (P n):=by
  induction n with
  |zero=>simp [chain]
  |succ n ih=>
    have hi:=ih (fun j hj=>h j (by omega))
    have hb:=bind_lower (chain D F n) (chain_good D hD F hF n) (F n) (fun z _=>hF n z.1) (P n) (P (n+1)) p (h n (by omega))
    rw [pow_succ];change p^n*p*prob D (P 0)≤prob (bindL (chain D F n) (F n)) (P (n+1))
    calc
      _=p*(p^n*prob D (P 0)):=by ring
      _≤p*prob (chain D F n) (P n):=mul_le_mul_of_nonneg_left hi hp
      _≤_:=hb

#print axioms firstOnly_probability
#print axioms firstOnly_lower
#print axioms chain_lower
end
end ACSK
