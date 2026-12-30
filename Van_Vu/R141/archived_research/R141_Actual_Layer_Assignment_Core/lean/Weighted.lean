import LayerSum
import SlicingAndSeparation
namespace CapLayer
open Burnside
variable {C:Type u} [DecidableEq C]

theorem sum_le (ls:List A) (f g:A→Rat) (h:∀ a∈ls,f a≤g a) :
    sum ls f≤sum ls g := by
  induction ls with
  | nil=>simp
  | cons a ls ih=>
    rw [sum_cons,sum_cons]
    have h1:=h a (by simp)
    have h2:=ih (fun a ha=>h a (by simp [ha]))
    grind

theorem finite_cauchy_list (ls:List A) (f:A→Rat) :
    sum ls f*sum ls f≤(ls.length:Rat)*sum ls (fun a=>f a*f a) := by
  have h:=R141.finite_layer_cauchy (ls.map f)
  have hs:∀ (as:List A),R141.summ (as.map f)=sum as f:=by
    intro as;induction as with
    | nil=>rfl
    | cons a as ih=>simp only [List.map_cons,R141.summ,List.foldr_cons,sum_cons] at *;rw [ih]
  have ht:∀ (as:List A),R141.sumSq (as.map f)=sum as (fun a=>f a*f a):=by
    intro as;induction as with
    | nil=>rfl
    | cons a as ih=>simp only [List.map_cons,R141.sumSq,List.foldr_cons,sum_cons] at *;rw [ih]
  rw [hs,ht,List.length_map] at h
  exact h

def countCover (ls:List C) (cover:C→X→Rat) (x:X):Rat := sum ls (fun c=>cover c x)
def energy (pts:List X) (w:X→Rat) (f:X→Rat):Rat := sum pts (fun x=>w x*f x*f x)

theorem actual_layer_weighted_bound (ls:List C) (pts:List X) (B:Nat)
    (cover:C→X→Rat) (w:X→Rat) (M:Rat)
    (hload:∀ c,load ls c≤B) (hw:∀ x∈pts,0≤w x)
    (hsub:∀ j<B,energy pts w (countCover (layer ls j) cover)≤M*((layer ls j).length:Rat)) :
    energy pts w (countCover ls cover)≤(B:Rat)*M*(ls.length:Rat) := by
  unfold energy at *
  have hpoint:∀ x∈pts, w x*countCover ls cover x*countCover ls cover x≤
      (B:Rat)*sum (List.range B) (fun j=>w x*countCover (layer ls j) cover x*countCover (layer ls j) cover x):=by
    intro x hx
    have hcs:=finite_cauchy_list (List.range B) (fun j=>countCover (layer ls j) cover x)
    have hsum:sum (List.range B) (fun j=>countCover (layer ls j) cover x)=countCover ls cover x:=sum_layers ls B hload (fun c=>cover c x)
    rw [hsum,List.length_range] at hcs
    have hp:=Rat.mul_le_mul_of_nonneg_left hcs (hw x hx)
    have he:=sum_congr (List.range B)
      (fun j=>w x*(countCover (layer ls j) cover x*countCover (layer ls j) cover x))
      (fun j=>w x*countCover (layer ls j) cover x*countCover (layer ls j) cover x) (fun _ _=>by grind)
    rw [sum_left_mul] at he
    rw [←he]
    calc
      _ = w x*(countCover ls cover x*countCover ls cover x) := Rat.mul_assoc ..
      _ ≤ w x*((B:Rat)*sum (List.range B) (fun j=>countCover (layer ls j) cover x*countCover (layer ls j) cover x)) := hp
      _ = _ := by rw [←Rat.mul_assoc,Rat.mul_comm (w x) (B:Rat),Rat.mul_assoc]
  have hsum:=sum_le pts _ _ hpoint
  rw [sum_left_mul,sum_swap] at hsum
  have hh:=sum_le (List.range B)
    (fun j=>sum pts (fun x=>w x*countCover (layer ls j) cover x*countCover (layer ls j) cover x))
    (fun j=>M*((layer ls j).length:Rat)) (fun j hj=>hsub j (List.mem_range.mp hj))
  rw [sum_left_mul,sum_layers_lengths ls B hload] at hh
  have hb:0≤(B:Rat):=by exact_mod_cast Nat.zero_le B
  have hm:=Rat.mul_le_mul_of_nonneg_left hh hb
  grind

theorem actual_layer_weighted_domination (ls:List C) (pts:List X) (B:Nat)
    (cover:C→X→Rat) (N w:X→Rat) (M:Rat)
    (hload:∀ c,load ls c≤B) (hw:∀ x∈pts,0≤w x)
    (hdom:∀ x∈pts,0≤N x∧N x≤countCover ls cover x)
    (hsub:∀ j<B,energy pts w (countCover (layer ls j) cover)≤M*((layer ls j).length:Rat)) :
    energy pts w N≤(B:Rat)*M*(ls.length:Rat) := by
  have h:=actual_layer_weighted_bound ls pts B cover w M hload hw hsub
  have hh:energy pts w N≤energy pts w (countCover ls cover):=by
    unfold energy
    apply sum_le
    intro x hx
    obtain ⟨hn,hd⟩:=hdom x hx
    have hc:0≤countCover ls cover x:=by grind
    have h1:=Rat.mul_le_mul_of_nonneg_right hd hn
    have h2:=Rat.mul_le_mul_of_nonneg_left hd hc
    have h3:N x*N x≤countCover ls cover x*countCover ls cover x:=by grind
    have he:=Rat.mul_le_mul_of_nonneg_left h3 (hw x hx)
    grind
  exact Rat.le_trans hh h


theorem layer_subset (ls:List C) (j:Nat) : layer ls j⊆ls := by
  intro c hc
  unfold layer at hc
  obtain ⟨p,hp,he⟩:=List.mem_map.mp hc
  have ht: p∈assign ls:=(List.mem_filter.mp hp).1
  have hm: c∈(assign ls).map Prod.fst:=List.mem_map.mpr ⟨p,ht,he⟩
  rw [assign_projection] at hm;exact hm

theorem actual_net_subfamily_induction_step (V ls:List C) (pts:List X) (B:Nat)
    (cover:C→X→Rat) (N w:X→Rat) (M:Rat)
    (hls:ls⊆V) (hload:∀ c,load ls c≤B) (hw:∀ x∈pts,0≤w x)
    (hdom:∀ x∈pts,0≤N x∧N x≤countCover ls cover x)
    (hsub:∀ U:List C,U.Nodup→U⊆V→energy pts w (countCover U cover)≤M*(U.length:Rat)) :
    energy pts w N≤(B:Rat)*M*(ls.length:Rat) := by
  apply actual_layer_weighted_domination ls pts B cover N w M hload hw hdom
  intro j _
  exact hsub (layer ls j) (layer_nodup ls j) (fun c hc=>hls (layer_subset ls j hc))

end CapLayer
