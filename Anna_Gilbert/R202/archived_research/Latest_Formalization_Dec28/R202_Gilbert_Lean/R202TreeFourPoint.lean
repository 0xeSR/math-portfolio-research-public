import R202FullSupport
open Lean.Grind GilbertQ7Core R202Ambient R202Measure R202Weighted R202FullSupport
set_option linter.unusedSectionVars false
namespace R202Tree

def Prefix {T:Type}(u v:List T):Prop:=∃s,u++s=v

theorem prefix_mem {T:Type}{u v:List T}(h:Prefix u v){a:T}(ha:a∈u):a∈v := by
  obtain ⟨s,hs⟩:=h
  rw [←hs]
  exact List.mem_append_left _ ha

theorem prefix_trans {T:Type}{u v w:List T}(h1:Prefix u v)(h2:Prefix v w):Prefix u w := by
  obtain ⟨s,hs⟩:=h1
  obtain ⟨t,ht⟩:=h2
  refine ⟨s++t,?_⟩
  rw [←List.append_assoc,hs,ht]

theorem prefix_comparable {T:Type}(u v w:List T)(hu:Prefix u w)(hv:Prefix v w):
    Prefix u v ∨ Prefix v u := by
  induction u generalizing v w with
  | nil => exact Or.inl ⟨v,rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr ⟨a::u,rfl⟩
    | cons b v =>
      obtain ⟨s,hs⟩:=hu
      obtain ⟨t,ht⟩:=hv
      have he:(a::u)++s=(b::v)++t:=hs.trans ht.symm
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨hab,he⟩:=he
      subst b
      have hh:=ih v (u++s) ⟨s,rfl⟩ ⟨t,he.symm⟩
      cases hh with
      | inl h =>
        obtain ⟨r,hr⟩:=h
        exact Or.inl ⟨r,by simp [hr]⟩
      | inr h =>
        obtain ⟨r,hr⟩:=h
        exact Or.inr ⟨r,by simp [hr]⟩

/-- Finite rooted tree in root-path coordinates. The path to a vertex contains
that vertex, and every ancestor's path is a prefix. Ordinary rooted tree
paths satisfy these structural conditions; no metric/four-point property
is built into the representation. -/
structure RootPaths (T:Type) where
  path:T→List T
  self_mem:∀v,v∈path v
  ancestor_prefix:∀a v,a∈path v→Prefix (path a) (path v)

theorem descendant_laminar {T:Type}(R:RootPaths T)(a b:T):
    (∀v,a∈R.path v→b∈R.path v) ∨
    (∀v,b∈R.path v→a∈R.path v) ∨
    (∀v,a∈R.path v→b∉R.path v) := by
  classical
  by_cases h:∃v,a∈R.path v ∧ b∈R.path v
  · obtain ⟨v,ha,hb⟩:=h
    have hcomp:=prefix_comparable (R.path a) (R.path b) (R.path v)
      (R.ancestor_prefix a v ha) (R.ancestor_prefix b v hb)
    cases hcomp with
    | inl hab =>
      right;left
      intro w hw
      exact prefix_mem (prefix_trans hab (R.ancestor_prefix b w hw)) (R.self_mem a)
    | inr hba =>
      left
      intro w hw
      exact prefix_mem (prefix_trans hba (R.ancestor_prefix a w hw)) (R.self_mem b)
  · right;right
    intro v ha hb
    exact h ⟨v,ha,hb⟩

def cutSep (a b:Bool):Nat:=if a=b then 0 else 1
def opp1 (a b c d:Bool):Nat:=cutSep a b+cutSep c d
def opp2 (a b c d:Bool):Nat:=cutSep a c+cutSep b d
def opp3 (a b c d:Bool):Nat:=cutSep a d+cutSep b c

def compatibleBits (a b c d p q r s:Bool):Prop:=
  ((a=true→p=true) ∧ (b=true→q=true) ∧ (c=true→r=true) ∧ (d=true→s=true)) ∨
  ((p=true→a=true) ∧ (q=true→b=true) ∧ (r=true→c=true) ∧ (s=true→d=true)) ∨
  ((a=true→p=false) ∧ (b=true→q=false) ∧ (c=true→r=false) ∧ (d=true→s=false))

/-- Exact exhaustive Boolean quartet obstruction: compatible split cuts
cannot have different smaller opposite-pair types. -/
theorem compatible_cut_quartet (a b c d p q r s:Bool)
    (h:compatibleBits a b c d p q r s)
    (h12:opp1 a b c d<opp2 a b c d):
    opp2 p q r s≤opp3 p q r s := by
  cases a <;> cases b <;> cases c <;> cases d <;>
  cases p <;> cases q <;> cases r <;> cases s <;>
  simp [compatibleBits,opp1,opp2,opp3,cutSep] at * <;> omega

def memberBit {T:Type}[DecidableEq T](R:RootPaths T)(e v:T):Bool:=decide (e∈R.path v)

theorem memberBit_compatible {T:Type}[DecidableEq T](R:RootPaths T)(e f x y z w:T):
    compatibleBits (memberBit R e x) (memberBit R e y) (memberBit R e z) (memberBit R e w)
      (memberBit R f x) (memberBit R f y) (memberBit R f z) (memberBit R f w) := by
  have h:=descendant_laminar R e f
  unfold compatibleBits memberBit
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  cases h with
  | inl h => exact Or.inl ⟨h x,h y,h z,h w⟩
  | inr h =>
    cases h with
    | inl h => exact Or.inr (Or.inl ⟨h x,h y,h z,h w⟩)
    | inr h => exact Or.inr (Or.inr ⟨h x,h y,h z,h w⟩)

section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

def treeDist {T:Type}[DecidableEq T](R:RootPaths T)(edges:List T)(weight:T→K)(x y:T):K :=
  (edges.map (fun e=>weight e*(cutSep (memberBit R e x) (memberBit R e y):K))).sum

theorem tree_opp1 {T:Type}[DecidableEq T](R:RootPaths T)(edges:List T)(weight:T→K)(x y z w:T):
    treeDist R edges weight x y+treeDist R edges weight z w=
      (edges.map (fun e=>weight e*(opp1 (memberBit R e x) (memberBit R e y) (memberBit R e z) (memberBit R e w):K))).sum := by
  unfold treeDist
  rw [←sumList_add]
  have he : (fun e=>weight e*(cutSep (memberBit R e x) (memberBit R e y):K)+
      weight e*(cutSep (memberBit R e z) (memberBit R e w):K))=
      (fun e=>weight e*(opp1 (memberBit R e x) (memberBit R e y) (memberBit R e z) (memberBit R e w):K)) := by
    funext e;unfold opp1;grind
  rw [he]

theorem tree_opp2 {T:Type}[DecidableEq T](R:RootPaths T)(edges:List T)(weight:T→K)(x y z w:T):
    treeDist R edges weight x z+treeDist R edges weight y w=
      (edges.map (fun e=>weight e*(opp2 (memberBit R e x) (memberBit R e y) (memberBit R e z) (memberBit R e w):K))).sum := by
  exact tree_opp1 R edges weight x z y w

theorem tree_opp3 {T:Type}[DecidableEq T](R:RootPaths T)(edges:List T)(weight:T→K)(x y z w:T):
    treeDist R edges weight x w+treeDist R edges weight y z=
      (edges.map (fun e=>weight e*(opp3 (memberBit R e x) (memberBit R e y) (memberBit R e z) (memberBit R e w):K))).sum := by
  exact tree_opp1 R edges weight x w y z

/-- Actual finite rooted weighted path-tree four-point inequality. It is
derived from root-path laminar cuts, not assumed as a metric axiom. -/
theorem rooted_tree_four_point {T:Type}[DecidableEq T](R:RootPaths T)(edges:List T)(weight:T→K)
    (hw:∀e∈edges,0≤weight e)(x y z w:T):
    treeDist R edges weight x z+treeDist R edges weight y w≤treeDist R edges weight x y+treeDist R edges weight z w ∨
    treeDist R edges weight x z+treeDist R edges weight y w≤treeDist R edges weight x w+treeDist R edges weight y z := by
  let a:=fun e=>memberBit R e x
  let b:=fun e=>memberBit R e y
  let c:=fun e=>memberBit R e z
  let d:=fun e=>memberBit R e w
  rw [tree_opp2,tree_opp1,tree_opp3]
  change (edges.map (fun e=>weight e*(opp2 (a e) (b e) (c e) (d e):K))).sum≤
     (edges.map (fun e=>weight e*(opp1 (a e) (b e) (c e) (d e):K))).sum ∨
     (edges.map (fun e=>weight e*(opp2 (a e) (b e) (c e) (d e):K))).sum≤
     (edges.map (fun e=>weight e*(opp3 (a e) (b e) (c e) (d e):K))).sum
  by_cases h:∃e∈edges,opp1 (a e) (b e) (c e) (d e)<opp2 (a e) (b e) (c e) (d e)
  · right
    obtain ⟨e,he,hlt⟩:=h
    apply sumList_mono
    intro f hf
    have hc:=memberBit_compatible R e f x y z w
    have hl:=compatible_cut_quartet (a e) (b e) (c e) (d e) (a f) (b f) (c f) (d f) hc hlt
    exact mul_le_left (natCast_le (K:=K) hl) (hw f hf)
  · left
    apply sumList_mono
    intro e he
    have hl:opp2 (a e) (b e) (c e) (d e)≤opp1 (a e) (b e) (c e) (d e) := by
      by_cases hh:opp2 (a e) (b e) (c e) (d e)≤opp1 (a e) (b e) (c e) (d e)
      · exact hh
      · exact False.elim (h ⟨e,he,by omega⟩)
    exact mul_le_left (natCast_le (K:=K) hl) (hw e he)

theorem rooted_tree_fit_four_point {N:Nat}{T:Type}[DecidableEq T](R:RootPaths T)(edges:List T)(weight:T→K)
    (hw:∀e∈edges,0≤weight e)(embed:Vertex N→T):
    AmbientFourPoint (fun i j=>treeDist R edges weight (embed i) (embed j)) := by
  intro i j k l
  exact rooted_tree_four_point R edges weight hw (embed i) (embed j) (embed k) (embed l)

/-- Full-support weighted obstruction, now explicitly for every finite
rooted weighted path-tree fit. -/
theorem full_support_rooted_tree_obstruction (N:Nat)(hn:1≤N)
    (Tg:∀i j k:Vertex N,AmbientTriangle i j k)
    {T:Type}[DecidableEq T](R:RootPaths T)(edges:List T)(weight:T→K)
    (hw:∀e∈edges,0≤weight e)(embed:Vertex N→T):
    let eps:K:=epsilon N
    mixMean eps (fun x=>mixMean eps (fun y=>mixMean eps (fun z=>scaledSlim (K:=K) Tg x y z)))≤13 ∧
    (1-eps)*(1-eps)*nMark N≤mixMean eps (fun x=>mixMean eps (fun y=>
      scaledError (fun i j=>treeDist R edges weight (embed i) (embed j)) x y)) := by
  have h:=full_support_weighted_obstruction (K:=K) N hn
  exact h.2.2.2.2 Tg _ (rooted_tree_fit_four_point R edges weight hw embed)

end Field
#print axioms descendant_laminar
#print axioms compatible_cut_quartet
#print axioms rooted_tree_four_point
#print axioms full_support_rooted_tree_obstruction
end R202Tree
