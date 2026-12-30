import GilbertQ8Sharp
open Lean.Grind GilbertQ8 GilbertQ8Sharp GilbertQ7Core
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace R203Edges

def upper {n:Nat}(G:Graph n)(u v:Fin n):Bool := G.adj u v && decide (u.val<v.val)
def cross {n:Nat}(G:Graph n)(U:Fin n→Bool)(u v:Fin n):Bool :=
  upper G u v && ((U u && !U v)||(!U u && U v))

def rows {n:Nat}(p:Fin n→Fin n→Bool)(L:List (Fin n)):List (Fin n×Fin n) :=
  L.flatMap (fun u=>((List.finRange n).filter (p u)).map (fun v=>(u,v)))
def edgeList {n:Nat}(G:Graph n):List (Fin n×Fin n):=rows (upper G) (List.finRange n)
def boundaryList {n:Nat}(G:Graph n)(U:Fin n→Bool):List (Fin n×Fin n):=rows (cross G U) (List.finRange n)
def subsetList {n:Nat}(U:Fin n→Bool):List (Fin n):=(List.finRange n).filter U
def neighborList {n:Nat}(G:Graph n)(u:Fin n):List (Fin n):=(List.finRange n).filter (G.adj u)

theorem rows_mem {n:Nat}(p:Fin n→Fin n→Bool)(L:List (Fin n))(u v:Fin n):
    (u,v)∈rows p L ↔ u∈L ∧ p u v=true := by
  unfold rows
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,he⟩:=List.mem_map.mp h
    have hxy:x=u ∧ y=v:=Prod.mk.inj he
    rcases hxy with ⟨rfl,rfl⟩
    exact ⟨hx,(List.mem_filter.mp hy).2⟩
  · rintro ⟨hu,hp⟩
    exact ⟨u,hu,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,hp⟩,rfl⟩⟩

theorem row_nodup {n:Nat}(p:Fin n→Fin n→Bool)(u:Fin n):
    (((List.finRange n).filter (p u)).map (fun v=>(u,v))).Nodup := by
  apply List.Pairwise.map _ _
    (List.Pairwise.filter (p u) (List.nodup_finRange n))
  intro a b hab he
  exact hab (Prod.mk.inj he).2

theorem rows_nodup {n:Nat}(p:Fin n→Fin n→Bool)(L:List (Fin n))(hn:L.Nodup):
    (rows p L).Nodup := by
  induction L with
  | nil=>simp [rows]
  | cons u L ih =>
    have hp:=List.nodup_cons.mp hn
    unfold rows
    simp only [List.flatMap_cons,List.nodup_append]
    refine ⟨row_nodup p u,ih hp.2,?_⟩
    intro a ha b hb he
    obtain ⟨v,hv,haeq⟩:=List.mem_map.mp ha
    subst a
    subst b
    have hm:(u,v)∈rows p L:=hb
    exact hp.1 ((rows_mem p L u v).1 hm).1

theorem edgeList_nodup {n:Nat}(G:Graph n):(edgeList G).Nodup :=
  rows_nodup (upper G) _ (List.nodup_finRange n)
theorem boundaryList_nodup {n:Nat}(G:Graph n)(U:Fin n→Bool):(boundaryList G U).Nodup :=
  rows_nodup (cross G U) _ (List.nodup_finRange n)

theorem edgeList_mem {n:Nat}(G:Graph n)(u v:Fin n):
    (u,v)∈edgeList G ↔ G.adj u v=true ∧ u.val<v.val := by
  unfold edgeList
  rw [rows_mem]
  simp [upper]

theorem boundaryList_mem {n:Nat}(G:Graph n)(U:Fin n→Bool)(u v:Fin n):
    (u,v)∈boundaryList G U ↔ G.adj u v=true ∧ u.val<v.val ∧ U u≠U v := by
  unfold boundaryList
  rw [rows_mem]
  unfold cross upper
  cases hu:U u <;> cases hv:U v <;> simp [hu,hv] <;> omega

section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

theorem filter_count_cast {T:Type}(L:List T)(p:T→Bool):
    ((L.filter p).length:K)=(L.map (fun x=>bit (K:=K) (p x))).sum := by
  induction L with
  | nil=>simp;grind
  | cons x L ih =>
    cases hp:p x <;> simp [List.filter_cons,hp,ih,bit,Semiring.natCast_succ] <;> grind

theorem rows_count_cast {n:Nat}(p:Fin n→Fin n→Bool)(L:List (Fin n)):
    ((rows p L).length:K)=(L.map (fun u=>sumFin (fun v=>bit (K:=K) (p u v)))).sum := by
  induction L with
  | nil=>simp [rows];grind
  | cons u L ih =>
    unfold rows
    simp only [List.flatMap_cons,List.length_append,List.length_map,Semiring.natCast_add,List.map_cons,List.sum_cons]
    have hc:=filter_count_cast (K:=K) (List.finRange n) (p u)
    change (((List.finRange n).filter (p u)).length:K)=sumFin (fun v=>bit (K:=K) (p u v)) at hc
    rw [hc]
    unfold rows at ih
    rw [ih]

theorem edge_count_sum {n:Nat}(G:Graph n):
    ((edgeList G).length:K)=sumFin (fun u=>sumFin (fun v=>bit (K:=K) (upper G u v))) := by
  unfold edgeList
  exact rows_count_cast (upper G) (List.finRange n)

theorem boundary_count_sum {n:Nat}(G:Graph n)(U:Fin n→Bool):
    ((boundaryList G U).length:K)=sumFin (fun u=>sumFin (fun v=>bit (K:=K) (cross G U u v))) := by
  unfold boundaryList
  exact rows_count_cast (cross G U) (List.finRange n)

theorem volume_actual_card {n:Nat}(U:Fin n→Bool):
    volume (K:=K) U=((subsetList U).length:K) := by
  unfold volume subsetList sumFin
  exact (filter_count_cast (K:=K) (List.finRange n) U).symm

theorem degree_actual_card {n:Nat}(G:Graph n)(u:Fin n):
    degree (K:=K) G u=((neighborList G u).length:K) := by
  unfold degree neighborList sumFin
  exact (filter_count_cast (K:=K) (List.finRange n) (G.adj u)).symm

theorem upper_pair_identity {n:Nat}(G:Graph n)(u v:Fin n):
    bit (K:=K) (G.adj u v)=bit (upper G u v)+bit (upper G v u) := by
  unfold upper
  rw [←G.symm u v]
  by_cases he:u=v
  · subst v
    rw [G.loopless]
    simp [bit];grind
  · have hne:u.val≠v.val:=fun h=>he (Fin.ext h)
    by_cases hlt:u.val<v.val
    · have hn:¬v.val<u.val:=by omega
      simp [hlt,hn]
      cases G.adj u v <;> simp [bit] <;> grind
    · have hgt:v.val<u.val:=by omega
      simp [hlt,hgt]
      cases G.adj u v <;> simp [bit] <;> grind

/-- Literal handshake identity for actual unordered edges, each listed
once (nodup proved independently). -/
theorem incidence_actual_edges {n:Nat}(G:Graph n):
    incidence (K:=K) G=2*((edgeList G).length:K) := by
  unfold incidence degree
  rw [edge_count_sum]
  have he:(fun u=>sumFin (fun v=>bit (K:=K) (G.adj u v)))=
      (fun u=>sumFin (fun v=>bit (K:=K) (upper G u v)+bit (upper G v u))) := by
    funext u
    congr 1
    funext v
    exact upper_pair_identity G u v
  rw [he]
  simp only [sumFin_add]
  have ht:sumFin (fun u=>sumFin (fun v=>bit (K:=K) (upper G v u)))=
      sumFin (fun u=>sumFin (fun v=>bit (K:=K) (upper G u v))) := sumFin_comm _
  rw [ht]
  grind

theorem crossing_pair_identity {n:Nat}(G:Graph n)(U:Fin n→Bool)(u v:Fin n):
    bit (K:=K) (U u&&G.adj u v&& !U v)+bit (U v&&G.adj v u&& !U u)=
      bit (cross G U u v)+bit (cross G U v u) := by
  unfold cross upper
  rw [←G.symm u v]
  by_cases he:u=v
  · subst v
    rw [G.loopless]
    simp [bit]
  · have hne:u.val≠v.val:=fun h=>he (Fin.ext h)
    by_cases hlt:u.val<v.val
    · have hn:¬v.val<u.val:=by omega
      cases hu:U u <;> cases hv:U v <;> cases G.adj u v <;> simp [hlt,hn,hu,hv,bit] <;> grind
    · have hgt:v.val<u.val:=by omega
      cases hu:U u <;> cases hv:U v <;> cases G.adj u v <;> simp [hlt,hgt,hu,hv,bit] <;> grind

/-- Literal crossing edge count, once per undirected edge. -/
theorem boundary_actual_edges {n:Nat}(G:Graph n)(U:Fin n→Bool):
    boundary (K:=K) G U=((boundaryList G U).length:K) := by
  have h:(sumFin (fun u=>sumFin (fun v=>bit (K:=K) (U u&&G.adj u v&& !U v)+
      bit (U v&&G.adj v u&& !U u))))=
      sumFin (fun u=>sumFin (fun v=>bit (K:=K) (cross G U u v)+bit (cross G U v u))) := by
    congr 1
    funext u
    congr 1
    funext v
    exact crossing_pair_identity G U u v
  simp only [sumFin_add] at h
  have hs:sumFin (fun u=>sumFin (fun v=>bit (K:=K) (U v&&G.adj v u&& !U u)))=
      sumFin (fun u=>sumFin (fun v=>bit (K:=K) (U u&&G.adj u v&& !U v))) := sumFin_comm _
  have ht:sumFin (fun u=>sumFin (fun v=>bit (K:=K) (cross G U v u)))=
      sumFin (fun u=>sumFin (fun v=>bit (K:=K) (cross G U u v))) := sumFin_comm _
  rw [hs,ht] at h
  rw [boundary_count_sum]
  unfold boundary
  grind
end Field

#print axioms edgeList_nodup
#print axioms edgeList_mem
#print axioms incidence_actual_edges
#print axioms boundary_actual_edges
end R203Edges
