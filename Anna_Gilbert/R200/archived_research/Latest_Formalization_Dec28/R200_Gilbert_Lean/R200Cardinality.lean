import R200EdgeRepair
open Lean.Grind GilbertDemand R200Edges
set_option linter.unusedSectionVars false
namespace R200Cardinality

def productRows {A:Type}{m:Nat}(L:List A)(f:A→Fin m→B):List B :=
  L.flatMap (fun i=>List.ofFn (f i))

theorem productRows_mem {A B:Type}{m:Nat}(L:List A)(f:A→Fin m→B)(b:B):
    b∈productRows L f ↔ ∃i∈L,∃j:Fin m,f i j=b := by
  unfold productRows
  simp only [List.mem_flatMap,List.mem_ofFn]

theorem productRows_length {A B:Type}{m:Nat}(L:List A)(f:A→Fin m→B):
    (productRows L f).length=L.length*m := by
  induction L with
  | nil=>simp [productRows]
  | cons i L ih=>
    unfold productRows at *
    simp only [List.flatMap_cons,List.length_append,List.length_ofFn,List.length_cons,ih]
    rw [Nat.add_mul];simp;omega

theorem productRows_nodup {A B:Type}{m:Nat}(L:List A)(f:A→Fin m→B)(hn:L.Nodup)
    (hi:∀i i' j j',f i j=f i' j'→i=i'∧j=j'):
    (productRows L f).Nodup := by
  induction L with
  | nil=>simp [productRows]
  | cons i L ih=>
    have hp:=List.nodup_cons.mp hn
    unfold productRows
    simp only [List.flatMap_cons,List.nodup_append]
    refine ⟨GilbertRail.nodup_ofFn _ (fun j j' h=>(hi i i j j' h).2),ih hp.2,?_⟩
    intro a ha b hb he
    obtain ⟨j,hj⟩:=List.mem_ofFn.mp ha
    obtain ⟨i',hi',j',hj'⟩:=(productRows_mem L f b).mp hb
    have hab:f i j=f i' j':=hj.trans (he.trans hj'.symm)
    exact hp.1 ((hi i i' j j' hab).1 ▸ hi')

def vertices (N M P:Nat):List (V N M P):=
  List.ofFn V.base ++ productRows (List.finRange P) V.priv

def edges (M P:Nat):List (E M P):=
  List.ofFn E.arc ++ productRows (List.finRange P) E.heavy ++ productRows (List.finRange P) E.light

theorem vertices_complete {N M P:Nat}(v:V N M P):v∈vertices N M P := by
  unfold vertices
  cases v with
  | base a=>exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨a,rfl⟩)
  | priv i j=>exact List.mem_append_right _ ((productRows_mem _ _ _).mpr ⟨i,List.mem_finRange _,j,rfl⟩)

theorem edges_complete {M P:Nat}(e:E M P):e∈edges M P := by
  unfold edges
  cases e with
  | arc a=>exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a,rfl⟩))
  | heavy i j=>exact List.mem_append_left _ (List.mem_append_right _ ((productRows_mem _ _ _).mpr ⟨i,List.mem_finRange _,j,rfl⟩))
  | light i j=>exact List.mem_append_right _ ((productRows_mem _ _ _).mpr ⟨i,List.mem_finRange _,j,rfl⟩)

theorem vertices_nodup (N M P:Nat):(vertices N M P).Nodup := by
  unfold vertices
  rw [List.nodup_append]
  refine ⟨GilbertRail.nodup_ofFn _ (by intro a b h;cases h;rfl),
    productRows_nodup _ _ (List.nodup_finRange _) (by intro i i' j j' h;cases h;exact ⟨rfl,rfl⟩),?_⟩
  intro a ha b hb he
  obtain ⟨v,hv⟩:=List.mem_ofFn.mp ha
  obtain ⟨i,_,j,hj⟩:=(productRows_mem _ _ b).mp hb
  have h := hv.trans (he.trans hj.symm)
  cases h

theorem edges_nodup (M P:Nat):(edges M P).Nodup := by
  unfold edges
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨GilbertRail.nodup_ofFn _ (by intro a b h;cases h;rfl),
    productRows_nodup _ _ (List.nodup_finRange _) (by intro i i' j j' h;cases h;exact ⟨rfl,rfl⟩),?_⟩,
    productRows_nodup _ _ (List.nodup_finRange _) (by intro i i' j j' h;cases h;exact ⟨rfl,rfl⟩),?_⟩
  · intro a ha b hb he
    obtain ⟨v,hv⟩:=List.mem_ofFn.mp ha
    obtain ⟨i,_,j,hj⟩:=(productRows_mem _ _ b).mp hb
    have h := hv.trans (he.trans hj.symm)
    cases h
  · intro a ha b hb he
    obtain ⟨i,_,j,hj⟩:=(productRows_mem _ _ b).mp hb
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨v,hv⟩:=List.mem_ofFn.mp ha
      have h := hv.trans (he.trans hj.symm)
      cases h
    · obtain ⟨i',_,j',hj'⟩:=(productRows_mem _ _ a).mp ha
      have h := hj'.trans (he.trans hj.symm)
      cases h

theorem vertex_card (N M P:Nat):(vertices N M P).length=N+(M+1)*P := by
  simp [vertices,productRows_length,Nat.mul_comm]

theorem edge_card (M P:Nat):(edges M P).length=M+2*(M+1)*P := by
  simp [edges,productRows_length]
  rw [Nat.mul_comm P (M+1),Nat.mul_assoc]
  omega

end R200Cardinality
