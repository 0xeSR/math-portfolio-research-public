import Assignment
import Space
namespace CapLayer
open Burnside
variable {C:Type u} [DecidableEq C]

omit [DecidableEq C] in theorem sum_map_general (ls:List A) (g:A→B) (f:B→Rat) :
    sum (ls.map g) f=sum ls (fun a=>f (g a)) := by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>simp [ih]

omit [DecidableEq C] in theorem sum_filter_general (ls:List A) (p:A→Bool) (f:A→Rat) :
    sum (ls.filter p) f=sum ls (fun a=>if p a then f a else 0) := by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>cases he:p a <;> simp [he,ih,Rat.zero_add]

theorem sum_layers (ls:List C) (B:Nat) (h:∀ c,load ls c≤B) (f:C→Rat) :
    sum (List.range B) (fun j=>sum (layer ls j) f)=sum ls f := by
  have he:=sum_congr (List.range B) (fun j=>sum (layer ls j) f)
    (fun j=>sum (assign ls) (fun p=>if p.2=j then f p.1 else 0))
    (fun j _=>by unfold layer;rw [sum_map_general,sum_filter_general];simp)
  rw [he,sum_swap]
  have hh:=sum_congr (assign ls)
    (fun p=>sum (List.range B) (fun j=>if p.2=j then f p.1 else 0))
    (fun p=>f p.1)
    (fun p hp=>by
      rw [sum_delta _ (List.nodup_range)]
      have ht:=assigned_layer_lt ls p.1 p.2 hp
      have hj:p.2<B:=by have hh:=h p.1;omega
      simp [hj])
  rw [hh,←sum_map_general,assign_projection]

theorem sum_layers_lengths (ls:List C) (B:Nat) (h:∀ c,load ls c≤B) :
    sum (List.range B) (fun j=>((layer ls j).length:Rat))=(ls.length:Rat) := by
  have hs:∀ (as:List C),sum as (fun _=>1)=(as.length:Rat):=by
    intro as;induction as with
    | nil=>rfl
    | cons a as ih=>rw [sum_cons,ih];simp only [List.length_cons];grind
  have he:=sum_congr (List.range B) (fun j=>((layer ls j).length:Rat))
    (fun j=>sum (layer ls j) (fun _=>1)) (fun _ _=>(hs _).symm)
  rw [he,sum_layers ls B h,hs]

end CapLayer
