import AC2Graph

namespace AC2Connected
open AC2Graph
noncomputable section

def linked {r:ℕ}(u v:V r):Prop:=
  Relation.ReflTransGen (fun a b:V r=>0<adjWeight r a b) u v

lemma one_link {r:ℕ}(u v:V r)(h:0<adjWeight r u v):linked u v:=
  Relation.ReflTransGen.single h

lemma link_refl {r:ℕ}(u:V r):linked u u:=Relation.ReflTransGen.refl
lemma link_trans {r:ℕ}{u v w:V r}(h:linked u v)(h':linked v w):linked u w:=h.trans h'
lemma link_symm {r:ℕ}{u v:V r}(h:linked u v):linked v u:=by
  induction h with
  |refl=>exact link_refl _
  |tail h hstep ih=>
    exact link_trans (one_link _ _ (by simpa [weight_symm] using hstep)) ih

lemma leaf_to_booster {r:ℕ}(g:Gadget r)(i:NC r):linked (leaf g i) (booster g):=by
  let j:NC r:=⟨r+1,by unfold N;omega⟩
  change linked (leaf g i) (leaf g j)
  by_cases he:i=j
  · subst i;exact link_refl _
  · apply one_link
    rw [clique_weight g i j he]
    exact eps_pos r

lemma center_to_booster {r:ℕ}(g:Gadget r):linked (center g) (booster g):=by
  have h:0<adjWeight r (center g) (A g):=by norm_num [adjWeight,center,A,leaf,spokeWeight]
  exact link_trans (one_link _ _ h) (leaf_to_booster g _)

lemma vertex_to_booster {r:ℕ}(u:V r):linked u (booster u.1):=by
  rcases u with ⟨g,u⟩
  cases u with
  |inl a=>cases a;exact center_to_booster g
  |inr a=>exact leaf_to_booster g a

lemma bridge_link {r:ℕ}(g h:Gadget r)(hh:g.val+1=h.val):
    linked (booster g) (booster h):=by
  have hne:g≠h:=by intro he;subst h;omega
  apply one_link
  simp [adjWeight,booster,leaf,hne,hh]

lemma root_booster_link {r:ℕ}(g:Gadget r):
    linked (booster (⟨0,by unfold R;positivity⟩:Gadget r)) (booster g):=by
  have aux (j:ℕ)(hj:j<R r):
      linked (booster (⟨0,by unfold R;positivity⟩:Gadget r)) (booster (⟨j,hj⟩:Gadget r)):=by
    induction j with
    |zero=>exact link_refl _
    |succ j ih=>
      have hj':j<R r:=by omega
      exact link_trans (ih hj') (bridge_link _ _ rfl)
  exact aux g.val g.isLt

/-- Every pair of vertices in the original graph is joined by positive-weight
edges: stars reach their tiny cliques, and booster bridges connect the
gadget chain. The source factor thus has only the constant kernel. -/
theorem actual_graph_connected (r:ℕ)(u v:V r):linked u v:=
  link_trans (vertex_to_booster u)
    (link_trans (link_symm (root_booster_link u.1))
      (link_trans (root_booster_link v.1) (link_symm (vertex_to_booster v))))

#print axioms actual_graph_connected
end
end AC2Connected
