import Twirl
namespace DualRail

def probWeight (r s : Rat) (f : Fin 2) := if f=0 then r*r else s*s

theorem one_flag_trace (r s : Rat) (rho : Fin 2 → Fin 2 → Rat) (f : Fin 2) :
    sum4 (fun x => xTwirl r s rho x x f f) = probWeight r s f*(rho 0 0+rho 1 1) := by
  unfold sum4; simp only [exact_flagged_depolarizing_channel]
  rcases fin2_cases f with rfl|rfl <;> simp [twirlTarget,encode,probWeight,Rat.mul_zero,Rat.add_zero,Rat.zero_add] <;> grind

def Density := List (Fin 2) → List (Fin 2) → Rat

def traceHead (rho : Density) : Density := fun a b => rho (0::a) (0::b) + rho (1::a) (1::b)
def flagReduce (r s : Rat) (f : Fin 2) (rho : Density) : Density := fun a b =>
  sum4 (fun x => xTwirl r s (fun i j => rho (i::a) (j::b)) x x f f)
def scale (c : Rat) (rho : Density) : Density := fun a b => c*rho a b

theorem flag_reduce_exact (r s : Rat) (f : Fin 2) (rho : Density) : flagReduce r s f rho = scale (probWeight r s f) (traceHead rho) := by
  funext a b; exact one_flag_trace r s (fun i j => rho (i::a) (j::b)) f

theorem traceHead_scale (c : Rat) (rho : Density) : traceHead (scale c rho) = scale c (traceHead rho) := by
  funext a b; unfold traceHead scale; rw [Rat.mul_add]

def traceN : Nat → Density → Rat
  | 0,rho => rho [] []
  | n+1,rho => traceN n (traceHead rho)

theorem traceN_scale (n : Nat) (c : Rat) (rho : Density) : traceN n (scale c rho) = c*traceN n rho := by
  induction n generalizing rho with
  | zero => rfl
  | succ n ih => simp only [traceN]; rw [traceHead_scale,ih]

def maskProbability (r s : Rat) : List (Fin 2) → Density → Rat
  | [],rho => rho [] []
  | f::fs,rho => maskProbability r s fs (flagReduce r s f rho)
def maskWeight (r s : Rat) : List (Fin 2) → Rat
  | [] => 1
  | f::fs => probWeight r s f * maskWeight r s fs

-- Exact independent erasure-mask law for any number of encoded rails, any matrix (and hence any reference block).
theorem actual_independent_erasure_mask (r s : Rat) (mask : List (Fin 2)) (rho : Density) :
    maskProbability r s mask rho = maskWeight r s mask * traceN mask.length rho := by
  induction mask generalizing rho with
  | nil => simp [maskProbability,maskWeight,traceN,Rat.one_mul]
  | cons f fs ih =>
    simp only [maskProbability,maskWeight,List.length_cons,traceN]
    rw [ih,flag_reduce_exact,traceN_scale]
    rw [←Rat.mul_assoc,Rat.mul_comm (maskWeight r s fs) (probWeight r s f)]

theorem normalized_mask_law (r s : Rat) (mask : List (Fin 2)) (rho : Density) (htrace : traceN mask.length rho=1) :
    maskProbability r s mask rho = maskWeight r s mask := by rw [actual_independent_erasure_mask,htrace,Rat.mul_one]

def allMasks : Nat → List (List (Fin 2))
  | 0 => [[]]
  | n+1 => (allMasks n).map (fun L => 0::L) ++ (allMasks n).map (fun L => 1::L)
def sumR (L : List α) (f : α → Rat) : Rat := (L.map f).sum

theorem sumR_append (L M : List α) (f : α → Rat) : sumR (L++M) f=sumR L f+sumR M f := by
  induction L with
  | nil => simp [sumR,Rat.zero_add]
  | cons a L ih => simp only [List.cons_append,sumR,List.map_cons,List.sum_cons] at *; rw [ih,Rat.add_assoc]

theorem sumR_scale (L : List α) (c : Rat) (f : α → Rat) : sumR L (fun x => c*f x) = c*sumR L f := by
  induction L with
  | nil => simp [sumR,Rat.mul_zero]
  | cons a L ih => simp only [sumR,List.map_cons,List.sum_cons] at *; rw [ih,Rat.mul_add]

theorem masks_normalized (r s : Rat) (n : Nat) (h : r*r+s*s=1) : sumR (allMasks n) (maskWeight r s)=1 := by
  induction n with
  | zero => simp [allMasks,sumR,maskWeight,Rat.add_zero]
  | succ n ih =>
    simp only [allMasks,sumR_append]
    change sumR ((allMasks n).map (fun L => (0:Fin 2)::L)) (maskWeight r s) + sumR ((allMasks n).map (fun L => (1:Fin 2)::L)) (maskWeight r s)=1
    unfold sumR at *
    simp only [List.map_map,Function.comp_def,maskWeight]
    change sumR (allMasks n) (fun L => probWeight r s 0*maskWeight r s L)+sumR (allMasks n) (fun L => probWeight r s 1*maskWeight r s L)=1
    change sumR (allMasks n) (maskWeight r s)=1 at ih
    rw [sumR_scale,sumR_scale,ih]
    simp [probWeight,Rat.mul_one,h]

end DualRail
