import scripts.DefectActualStarSurgery
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
/-! Collision-free actual star rewirings are accepted: removed and newly
added *simple* edge families have the same coordinate endpoint counts,
hence the destination graph is regular and its new neighbor list and
remote edge marks are valid. No admissibility of the switched graph is
assumed in the certificate. -/
noncomputable section
open scoped BigOperators Classical symmDiff
open Vu.DefectActualStarSurgery
namespace Vu.DefectActualStarDegreeBalance
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
def familyGraph (l r : I→V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range (fun k=>s(l k,r k)))
def bits (v x : V) : ℕ:=if v=x then 1 else 0

omit [DecidableEq I] in
theorem family_degree (l r : I→V) (hloop : ∀ k,l k≠r k)
    (hinj : Function.Injective (fun k=>s(l k,r k))) (v : V) :
    (familyGraph l r).degree v=∑ k,(bits v (l k)+bits v (r k)) := by
  let P:=fun k=>s(l k,r k)
  have hinc : (familyGraph l r).incidenceFinset v=
      (Finset.univ.filter (fun k=>v∈P k)).image P := by
    ext e
    simp only [SimpleGraph.mem_incidenceFinset,SimpleGraph.incidenceSet,Set.mem_setOf_eq,
      familyGraph,SimpleGraph.edgeSet_fromEdgeSet,Set.mem_diff,Set.mem_range,
      Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨⟨k,rfl⟩,_⟩,hv⟩
      exact ⟨k,hv,rfl⟩
    · rintro ⟨k,hv,rfl⟩
      exact ⟨⟨⟨k,rfl⟩,by simpa [P] using hloop k⟩,hv⟩
  have hcnt : (∑ k:I,if v∈P k then (1:ℕ) else 0)=(Finset.univ.filter (fun k=>v∈P k)).card := by simp
  rw [←SimpleGraph.card_incidenceFinset_eq_degree,hinc,Finset.card_image_of_injective _ hinj,←hcnt]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hl : v=l k
  · have hr : v≠r k := fun hh=>hloop k (hl.symm.trans hh)
    simp [P,bits,Sym2.mem_iff,hl,hr,hloop k]
  · by_cases hr : v=r k <;> simp [P,bits,Sym2.mem_iff,hl,hr,Ne.symm (hloop k)]

variable {N d j : ℕ}
abbrev Port (d j : ℕ):=Fin j×Fin d×Bool
def l (m : Marks N d j) (p : Port d j) : Fin N :=
  if p.2.2 then m.b p.1 p.2.1 else m.root p.1
def r (m : Marks N d j) (p : Port d j) : Fin N :=
  if p.2.2 then m.a p.1 p.2.1 else m.n p.1 p.2.1
def fam (m : Marks N d j) :=familyGraph (l m) (r m)
def key (m : Marks N d j) (k : Port d j) : Sym2 (Fin N):=s(l m k,r m k)
def simplePorts (m : Marks N d j) : Prop:=
  (∀ k,l m k≠r m k) ∧ Function.Injective (key m)

theorem equal_degrees (m : Marks N d j) (h : simplePorts m) (h' : simplePorts (rev m)) (v : Fin N) :
    (fam m).degree v=(fam (rev m)).degree v := by
  rw [show fam m=familyGraph (l m) (r m) from rfl,
    show fam (rev m)=familyGraph (l (rev m)) (r (rev m)) from rfl,
    family_degree _ _ h.1 h.2,family_degree _ _ h'.1 h'.2]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,l,r,rev,if_true,if_false,
    Bool.false_eq_true,ite_false,ite_true]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  omega

theorem cut_families (m : Marks N d j) :
    SimpleGraph.fromEdgeSet (cut m)=fam m ⊔ fam (rev m) := by
  have hset : cut m=Set.range (key m) ∪ Set.range (key (rev m)) := by
    ext e
    constructor
    · rintro ⟨i,k,h|h⟩
      · rcases h with hh|hh
        · exact Or.inl ⟨(i,k,false),hh.symm⟩
        · exact Or.inr ⟨(i,k,false),hh.symm⟩
      · rcases h with hh|hh
        · exact Or.inr ⟨(i,k,true),hh.symm⟩
        · exact Or.inl ⟨(i,k,true),hh.symm⟩
    · rintro (⟨⟨i,k,s⟩,rfl⟩|⟨⟨i,k,s⟩,rfl⟩)
      · cases s
        · exact ⟨i,k,Or.inl (Or.inl rfl)⟩
        · exact ⟨i,k,Or.inr (Or.inr rfl)⟩
      · cases s
        · exact ⟨i,k,Or.inl (Or.inr rfl)⟩
        · exact ⟨i,k,Or.inr (Or.inl rfl)⟩
  rw [hset]
  ext x y
  simp only [fam,familyGraph,SimpleGraph.fromEdgeSet_adj,SimpleGraph.sup_adj,Set.mem_union,key]
  tauto

theorem cut_change (G : SimpleGraph (Fin N)) (m : Marks N d j)
    (old : fam m≤G) (fresh : ∀ v w,(fam (rev m)).Adj v w → ¬G.Adj v w) (v w : Fin N) :
    (toggled G m).Adj v w ↔ (G.Adj v w ∧ ¬(fam m).Adj v w) ∨ (fam (rev m)).Adj v w := by
  have ho:=@old v w
  have hn:=fresh v w
  simp only [toggled,cut_families,symmDiff_def,SimpleGraph.sup_adj,SimpleGraph.sdiff_adj]
  tauto

theorem toggled_degree (G : SimpleGraph (Fin N)) (m : Marks N d j)
    (h : simplePorts m) (h' : simplePorts (rev m)) (old : fam m≤G)
    (fresh : ∀ v w,(fam (rev m)).Adj v w → ¬G.Adj v w) (v : Fin N) :
    (toggled G m).degree v=G.degree v := by
  have hp (w : Fin N) :
      (if (toggled G m).Adj v w then 1 else 0)+(if (fam m).Adj v w then 1 else 0)=
      (if G.Adj v w then 1 else 0)+(if (fam (rev m)).Adj v w then 1 else 0) := by
    rw [cut_change G m old fresh]
    have hOld : (fam m).Adj v w → G.Adj v w := fun h=>old h
    have hNew:=fresh v w
    by_cases hG : G.Adj v w <;> by_cases ho : (fam m).Adj v w <;>
      by_cases hn : (fam (rev m)).Adj v w <;> simp_all
  have hh:=Finset.sum_congr (s₁:=(Finset.univ:Finset (Fin N))) rfl (fun w _=>hp w)
  simp only [Finset.sum_add_distrib,←SimpleGraph.degree_eq_sum_if_adj (R:=ℕ)] at hh
  norm_cast at hh
  have hdeg:=equal_degrees m h h' v
  omega

theorem new_key_adj (m : Marks N d j) (h : simplePorts m) (k : Port d j) :
    (fam m).Adj (l m k) (r m k) :=
  (SimpleGraph.fromEdgeSet_adj (Set.range (key m))).2 ⟨⟨k,rfl⟩,h.1 k⟩

theorem old_present (G : SimpleGraph (Fin N)) (m : Marks N d j) (h : consistent G m) :
    fam m≤G := by
  intro v w hv
  obtain ⟨⟨⟨i,k,s⟩,hk⟩,_⟩:=(SimpleGraph.fromEdgeSet_adj (Set.range (key m))).1 hv
  have hold : G.Adj (l m (i,k,s)) (r m (i,k,s)) := by
    cases s
    · exact ((h.1 i).2 _).2 ⟨k,rfl⟩
    · exact h.2 i k
  rcases Sym2.eq_iff.mp hk with hh|hh
  · simpa [←hh.1,←hh.2] using hold
  · simpa [←hh.1,←hh.2] using hold.symm

theorem destination_valid (G : SimpleGraph (Fin N)) (m : Marks N d j) (hg : G.IsRegularOfDegree d)
    (hm : consistent G m) (h : simplePorts m) (h' : simplePorts (rev m))
    (fresh : ∀ v w,(fam (rev m)).Adj v w → ¬G.Adj v w)
    (distinctNew : ∀ i,Function.Injective (m.a i)) : valid (flip (G,m)) := by
  let H:=toggled G m
  have hp:=old_present G m hm
  have hr : H.IsRegularOfDegree d := fun v =>
    (toggled_degree G m h h' hp fresh v).trans (hg.degree_eq v)
  have hnew (p : Port d j) : H.Adj (l (rev m) p) (r (rev m) p) :=
    (cut_change G m hp fresh _ _).2 (Or.inr (new_key_adj (rev m) h' p))
  refine ⟨hr,?_,?_⟩
  · intro i
    refine ⟨distinctNew i,?_⟩
    let f : Fin d→H.neighborSet (m.root i):=fun k=>⟨m.a i k,hnew (i,k,false)⟩
    have hcard : Fintype.card (Fin d)=Fintype.card (H.neighborSet (m.root i)) := by
      rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,hr.degree_eq]
    have hf:=Fintype.bijective_iff_injective_and_card f
    have hsur : Function.Surjective f := (hf.mpr ⟨fun _ _ hh=>distinctNew i (congrArg Subtype.val hh),hcard⟩).2
    intro v
    constructor
    · intro hv
      obtain ⟨k,hk⟩:=hsur ⟨v,hv⟩
      exact ⟨k,congrArg Subtype.val hk⟩
    · rintro ⟨k,rfl⟩
      exact hnew (i,k,false)
  · intro i k
    exact hnew (i,k,true)

#print axioms equal_degrees
#print axioms toggled_degree
#print axioms destination_valid
end Vu.DefectActualStarDegreeBalance
