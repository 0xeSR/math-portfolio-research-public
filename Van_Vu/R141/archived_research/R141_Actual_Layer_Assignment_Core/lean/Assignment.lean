import Mat
namespace CapLayer
open Burnside
variable {C:Type u} [DecidableEq C]

def load (ls:List C) (c:C) : Nat := (ls.filter (fun a=>decide (a=c))).length
def assign (ls:List C) : List (C×Nat) :=
  match ls with
  | []=>[]
  | c::cs=>(c,load cs c)::assign cs

theorem load_cons (c d:C) (ls:List C) :
    load (c::ls) d=load ls d+(if c=d then 1 else 0) := by
  unfold load
  by_cases h:c=d <;> simp [h] <;> omega

theorem assign_projection (ls:List C) : (assign ls).map Prod.fst=ls := by
  induction ls with
  | nil=>rfl
  | cons c cs ih=>simp [assign,ih]

theorem assigned_layer_lt (ls:List C) (c:C) (j:Nat) (hm:(c,j)∈assign ls) :
    j<load ls c := by
  induction ls with
  | nil=>simp [assign] at hm
  | cons a ls ih=>
    rw [assign,List.mem_cons] at hm
    rcases hm with he|ht
    · have h1:c=a:=congrArg Prod.fst he
      have h2:j=load ls a:=congrArg Prod.snd he
      subst a;rw [load_cons];simp;omega
    · have h:=ih ht
      rw [load_cons];omega

theorem assignment_nodup (ls:List C) : (assign ls).Nodup := by
  induction ls with
  | nil=>simp [assign]
  | cons a ls ih=>
    rw [assign,List.nodup_cons]
    refine ⟨fun hm=>?_,ih⟩
    have h:=assigned_layer_lt ls a (load ls a) hm
    omega

def layer (ls:List C) (j:Nat):List C :=
  ((assign ls).filter (fun p=>decide (p.2=j))).map Prod.fst

theorem layer_nodup (ls:List C) (j:Nat) : (layer ls j).Nodup := by
  have h:∀ (as:List (C×Nat)),as.Nodup→(∀ p∈as,p.2=j)→(as.map Prod.fst).Nodup := by
    intro as hn hj
    induction as with
    | nil=>simp
    | cons p ps ih=>
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih (List.nodup_cons.mp hn).2 (fun q hq=>hj q (by simp [hq]))⟩
      intro he
      obtain ⟨q,hq,hpq⟩:=List.mem_map.mp he
      have hqj:=hj q (by simp [hq])
      have hpj:=hj p (by simp)
      have hh:q=p:=Prod.ext hpq (by omega)
      exact (List.nodup_cons.mp hn).1 (hh▸hq)
  apply h
  · exact List.Pairwise.filter _ (assignment_nodup ls)
  · intro p hp;exact of_decide_eq_true (List.mem_filter.mp hp).2

end CapLayer
