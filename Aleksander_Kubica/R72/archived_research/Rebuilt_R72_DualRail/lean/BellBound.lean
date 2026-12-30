import Bell
namespace DualRail

theorem sR_add (L : List α) (f g : α → Rat) : sR L (fun x => f x+g x)=sR L f+sR L g := by
  induction L with
  | nil => simp [Rat.zero_add]
  | cons a L ih => simp only [sR_cons,ih]; grind

theorem sR_mul_right (L : List α) (a : Rat) (f : α → Rat) : sR L (fun x => f x*a)=sR L f*a := by
  induction L with
  | nil => simp [Rat.zero_mul]
  | cons b L ih => simp [ih,Rat.add_mul]

theorem sR_swap (L : List α) (M : List β) (f : α → β → Rat) : sR L (fun x => sR M (f x))=sR M (fun y => sR L (fun x => f x y)) := by
  induction L with
  | nil => simp [sR_zero]
  | cons a L ih => simp only [sR_cons,ih]; exact (sR_add M (f a) (fun y => sR L (fun x => f x y))).symm

theorem sR_nonneg (L : List α) (f : α → Rat) (h : ∀ x∈L,0≤f x) : 0≤sR L f := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1:=h a List.mem_cons_self; have h2:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)); simp only [sR_cons]; grind

def sum3 (k : Nat) (f : Fin k → Fin k → Fin k → Rat) : Rat := sR (List.finRange k) (fun b => sR (List.finRange k) (fun a => sR (List.finRange k) (fun r => f r a b)))

theorem sum3_ext (k : Nat) (f g : Fin k → Fin k → Fin k → Rat) (h : ∀ r a b,f r a b=g r a b) : sum3 k f=sum3 k g := by unfold sum3; apply sR_congr; intro b _; apply sR_congr; intro a _; apply sR_congr; intro r _; exact h r a b

theorem sum3_add (k : Nat) (f g : Fin k → Fin k → Fin k → Rat) : sum3 k (fun r a b => f r a b+g r a b)=sum3 k f+sum3 k g := by
  unfold sum3; simp only [sR_add]

theorem sum3_mul (k : Nat) (c : Rat) (f : Fin k → Fin k → Fin k → Rat) : sum3 k (fun r a b => c*f r a b)=c*sum3 k f := by unfold sum3; simp only [sR_mul]

theorem sum3_nonneg (k : Nat) (f : Fin k → Fin k → Fin k → Rat) (h : ∀ r a b,0≤f r a b) : 0≤sum3 k f := by unfold sum3; apply sR_nonneg; intro b _; apply sR_nonneg; intro a _; apply sR_nonneg; intro r _; exact h r a b

def avec (k : Nat) (v : Fin k→Fin k→Fin k→Rat) (b : Fin k) := sR (List.finRange k) (fun r => v r r b)
def bvec (k : Nat) (v : Fin k→Fin k→Fin k→Rat) (a : Fin k) := sR (List.finRange k) (fun r => v r a r)
def aEmbed (k : Nat) (v : Fin k→Fin k→Fin k→Rat) (r a b : Fin k) := if r=a then avec k v b else 0
def bEmbed (k : Nat) (v : Fin k→Fin k→Fin k→Rat) (r a b : Fin k) := if r=b then bvec k v a else 0

def aNorm (k : Nat) (v : Fin k→Fin k→Fin k→Rat) := sR (List.finRange k) (fun x => avec k v x * avec k v x)
def bNorm (k : Nat) (v : Fin k→Fin k→Fin k→Rat) := sR (List.finRange k) (fun x => bvec k v x * bvec k v x)
def abDot (k : Nat) (v : Fin k→Fin k→Fin k→Rat) := sR (List.finRange k) (fun x => avec k v x * bvec k v x)

theorem dot_A (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : sum3 k (fun r a b=>v r a b*aEmbed k v r a b)=aNorm k v := by
  unfold sum3 aNorm
  apply sR_congr; intro b _
  calc
    _ = sR (List.finRange k) (fun a => v a a b*avec k v b) := by
      apply sR_congr; intro a _
      calc
        _ = sR (List.finRange k) (fun r => if r=a then v r a b*avec k v b else 0) := by
          apply sR_congr; intro r _; by_cases he : r=a <;> simp [aEmbed,he,Rat.mul_zero]
        _ = _ := by rw [sR_delta _ (List.nodup_finRange k)]; simp
    _ = _ := by rw [sR_mul_right]; rfl

theorem dot_B (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : sum3 k (fun r a b=>v r a b*bEmbed k v r a b)=bNorm k v := by
  unfold sum3 bNorm
  calc
    _ = sR (List.finRange k) (fun b => sR (List.finRange k) (fun a => v b a b*bvec k v a)) := by
      apply sR_congr; intro b _; apply sR_congr; intro a _
      calc
        _ = sR (List.finRange k) (fun r => if r=b then v r a b*bvec k v a else 0) := by
          apply sR_congr; intro r _; by_cases he : r=b <;> simp [bEmbed,he,Rat.mul_zero]
        _ = _ := by rw [sR_delta _ (List.nodup_finRange k)]; simp
    _ = sR (List.finRange k) (fun a => sR (List.finRange k) (fun b => v b a b*bvec k v a)) := sR_swap ..
    _ = _ := by apply sR_congr; intro a _; rw [sR_mul_right]; rfl

theorem aa_dot (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : sum3 k (fun r a b=>aEmbed k v r a b*aEmbed k v r a b)=(k:Rat)*aNorm k v := by
  unfold sum3 aNorm
  calc
    _ = sR (List.finRange k) (fun b => sR (List.finRange k) (fun _ => avec k v b*avec k v b)) := by
      apply sR_congr; intro b _; apply sR_congr; intro a _
      calc
        _ = sR (List.finRange k) (fun r => if r=a then avec k v b*avec k v b else 0) := by
          apply sR_congr; intro r _; by_cases he : r=a <;> simp [aEmbed,he]
        _ = _ := by rw [sR_delta _ (List.nodup_finRange k)]; simp
    _ = _ := by simp only [sR_const,List.length_finRange,sR_mul]

theorem bb_dot (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : sum3 k (fun r a b=>bEmbed k v r a b*bEmbed k v r a b)=(k:Rat)*bNorm k v := by
  unfold sum3 bNorm
  calc
    _ = sR (List.finRange k) (fun b => sR (List.finRange k) (fun a => bvec k v a*bvec k v a)) := by
      apply sR_congr; intro b _; apply sR_congr; intro a _
      calc
        _ = sR (List.finRange k) (fun r => if r=b then bvec k v a*bvec k v a else 0) := by
          apply sR_congr; intro r _; by_cases he : r=b <;> simp [bEmbed,he]
        _ = _ := by rw [sR_delta _ (List.nodup_finRange k)]; simp
    _ = _ := by rw [sR_const,List.length_finRange]

theorem ab_dot (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : sum3 k (fun r a b=>aEmbed k v r a b*bEmbed k v r a b)=abDot k v := by
  unfold sum3 abDot
  apply sR_congr; intro b _
  calc
    _ = sR (List.finRange k) (fun a => if a=b then avec k v b*bvec k v a else 0) := by
      apply sR_congr; intro a _
      calc
        _ = sR (List.finRange k) (fun r => if r=a then (if r=b then avec k v b*bvec k v a else 0) else 0) := by
          apply sR_congr; intro r _
          unfold aEmbed bEmbed
          by_cases he : r=a
          · simp only [if_pos he]; by_cases hf : r=b
            · simp only [if_pos hf]
            · simp only [if_neg hf,Rat.mul_zero]
          · simp only [if_neg he,Rat.zero_mul]
        _ = _ := by rw [sR_delta _ (List.nodup_finRange k)]; simp
    _ = _ := by rw [sR_delta _ (List.nodup_finRange k)]; simp

theorem rat_sq_nonneg (x : Rat) : 0≤x*x := by
  rcases Rat.le_total (a:=0) (b:=x) with h|h
  · exact Rat.mul_nonneg h h
  have hn : 0≤-x := by grind
  have hh := Rat.mul_nonneg hn hn
  grind

theorem ab_bound (k : Nat) (v : Fin k→Fin k→Fin k→Rat) : 2*abDot k v≤aNorm k v+bNorm k v := by
  have hn : 0≤sR (List.finRange k) (fun x => (avec k v x-bvec k v x)*(avec k v x-bvec k v x)) := by
    apply sR_nonneg; intro x _; exact rat_sq_nonneg _
  have he : sR (List.finRange k) (fun x => (avec k v x-bvec k v x)*(avec k v x-bvec k v x)) = aNorm k v+bNorm k v+(-2)*abDot k v := by
    calc
      _ = sR (List.finRange k) (fun x => (avec k v x*avec k v x+bvec k v x*bvec k v x)+(-2)*(avec k v x*bvec k v x)) := by apply sR_congr; intro x _; grind
      _ = _ := by unfold aNorm bNorm abDot; rw [sR_add,sR_add,sR_mul]
  rw [he] at hn; grind

end DualRail
