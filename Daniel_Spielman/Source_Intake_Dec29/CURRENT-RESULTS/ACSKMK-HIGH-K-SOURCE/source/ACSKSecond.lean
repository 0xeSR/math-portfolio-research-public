import ACSKPrefix
namespace ACSK
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- One actual weak bridge edge, split into k original copies. -/
def weak (k:ℕ):ℝ:=101/(100*(k:ℝ))

theorem selectedWeight_cons {V:Type*}(g:Group V)(gs:List (Group V))(P:V→Prop):
    selectedWeight (g::gs) P=(if P g.vertex then g.weight else 0)+selectedWeight gs P:=by
  simp only [selectedWeight,List.map_cons,List.sum_cons]

theorem total_perm {V:Type*}{gs hs:List (Group V)}(h:gs.Perm hs):total gs=total hs:=
  (h.map Group.weight).sum_eq
theorem selected_perm {V:Type*}{gs hs:List (Group V)}(h:gs.Perm hs)(P:V→Prop):
    selectedWeight gs P=selectedWeight hs P:=
  by unfold selectedWeight; exact (h.map (fun g : Group V => @ite ℝ (P g.vertex) (Classical.propDecidable _) g.weight 0)).sum_eq

lemma total_le_of_mem {V:Type*}(gs:List (Group V))(g:Group V)(h:∀z∈gs,0≤z.weight)(hg:g∈gs):g.weight≤total gs:=by
  induction gs with
  | nil => simp at hg
  | cons x xs ih =>
    change g.weight≤x.weight+total xs
    rw [List.mem_cons] at hg
    rcases hg with rfl|hg
    · have hn:=total_nonneg xs (fun z hz=>h z (by simp [hz]));linarith
    · have hx:=h x (by simp);have hr:=ih (fun z hz=>h z (by simp [hz])) hg;linarith

lemma selected_unique {V:Type*}(gs:List (Group V))(b:Group V)(j:V)
    (hU:gs.Pairwise (fun a b=>a.vertex≠b.vertex))(hb:b∈gs)(hj:b.vertex=j):
    selectedWeight gs (fun x=>x=j)=b.weight:=by
  induction gs with
  |nil=>simp at hb
  |cons g gs ih=>
    rw [List.pairwise_cons] at hU
    rw [List.mem_cons] at hb
    rw [selectedWeight_cons]
    rcases hb with rfl|hb
    · have hz:∀a∈gs,a.vertex≠j:=by intro a ha;exact fun he=>hU.1 a ha (hj.trans he.symm)
      have he:selectedWeight gs (fun x=>x=j)=0:=by
        unfold selectedWeight
        have he':(gs.map (fun a=>if a.vertex=j then a.weight else 0))=gs.map (fun _=>0):=by
          apply List.map_congr_left;intro a ha;simp [hz a ha]
        rw [he',map_const_sum];ring
      rw [if_pos hj,he,add_zero]
    · have hn:g.vertex≠j:=fun he=>hU.1 b hb (he.trans hj.symm)
      rw [if_neg hn,zero_add,ih hU.2 hb]

/-- On a marked prefix hit, the actual emitted pair has one copy and the
exact SM2.3 edge weight. All other draws in this group miss the recipient. -/
theorem firstOnly_emit_pair {V:Type*}[DecidableEq V](k:ℕ)(d:ℝ)(g:Group V)(tail:List (Group V))(ys:List V)(j:V)
    (hd:g.vertex≠j)(hy:firstOnly j ys):
    fillC (emit k d g tail ys) g.vertex j=1 ∧
    fillW (emit k d g tail ys) g.vertex j=newWeight k d g tail:=by
  cases ys with
  |nil=>exact False.elim hy
  |cons y ys=>
    change y=j ∧ allP (fun x=>x≠j) ys at hy
    obtain ⟨heq,hy⟩:=hy
    subst y
    have hzero:∀ x∈ys,x≠j:=hy
    constructor
    · simp only [emit,fillC,List.map_map,Function.comp_def,List.map_cons,List.sum_cons]
      simp [hd]
      have he:(ys.map (fun x=>if (g.vertex=g.vertex ∧ x=j) ∨ (g.vertex=j ∧ x=g.vertex) then (1:ℕ) else 0))=ys.map (fun _=>0):=by
        apply List.map_congr_left;intro x hx;simp [hd,hzero x hx]
      simp [hd] at he
      rw [he];simp
    · simp only [emit,fillW,List.map_map,Function.comp_def,List.map_cons,List.sum_cons]
      simp [hd]
      have he:(ys.map (fun x=>if (g.vertex=g.vertex ∧ x=j) ∨ (g.vertex=j ∧ x=g.vertex) then newWeight k d g tail else 0))=ys.map (fun _=>0):=by
        apply List.map_congr_left;intro x hx;simp [hd,hzero x hx]
      simp [hd] at he
      rw [he];simp

/-- A pair can be emitted only by its earlier source group. In particular
if a group is neither pair endpoint, its draws cannot alter that pair. -/
theorem emit_other_pair_zero {V:Type*}[DecidableEq V](k:ℕ)(d:ℝ)(g:Group V)(tail:List (Group V))(ys:List V)(i j:V)
    (hi:g.vertex≠i)(hj:g.vertex≠j):
    fillC (emit k d g tail ys) i j=0 ∧ fillW (emit k d g tail ys) i j=0:=by
  simp [emit,fillC,fillW,List.map_map,Function.comp_def,hi,hj]

/-- Uniform exact lower bound for each second-pivot singleton draw. All
marked vertices precede the unique bridge because they are strictly lighter. -/
theorem v_local (k:ℕ)(hk:3≤k){V:Type*}(gs:List (Group V))(M:Group V→Prop)(j:V)
    (hpos:∀g∈gs,0<g.weight)(horder:gs.Pairwise (fun a b=>a.weight≤b.weight))
    (huniq:gs.Pairwise (fun a b=>a.vertex≠b.vertex))
    (htotal:total gs≤6*(k:ℝ)+3)
    (hmarked:∀g∈gs,M g→g.weight<weak k ∧ g.multiplicity=1 ∧ ∃b∈gs,b.vertex=j ∧ b.weight=weak k):
    localBounds k M (fun _=>allP (fun x=>x=j)) (1/(7*(k:ℝ)^2)) gs:=by
  induction gs with
  |nil=>trivial
  |cons g gs ih=>
    have htailPos:∀a∈gs,0<a.weight:=fun a ha=>hpos a (by simp [ha])
    have htailTotal:total gs≤6*(k:ℝ)+3:=by
      change g.weight+total gs≤_ at htotal;linarith [hpos g (by simp)]
    rw [List.pairwise_cons] at horder huniq
    have htailMark:∀a∈gs,M a→a.weight<weak k ∧ a.multiplicity=1 ∧ ∃b∈gs,b.vertex=j ∧ b.weight=weak k:=by
      intro a ha hm;obtain ⟨hw,hc,b,hb,hj,hbw⟩:=hmarked a (by simp [ha]) hm
      refine ⟨hw,hc,b,?_,hj,hbw⟩
      rw [List.mem_cons] at hb
      rcases hb with rfl|hb
      · exact False.elim ((not_le_of_gt hw) (hbw ▸ horder.1 a ha))
      · exact hb
    have hfirst: M g→∃b∈gs,b.vertex=j ∧ b.weight=weak k:=by
      intro hm;obtain ⟨hw,hc,b,hb,hj,hbw⟩:=hmarked g (by simp) hm
      rw [List.mem_cons] at hb
      rcases hb with rfl|hb
      · exact False.elim ((ne_of_lt hw) hbw)
      · exact ⟨b,hb,hj,hbw⟩
    cases gs with
    |nil=>exact fun hm=>by simpa using hfirst hm
    |cons t ts=>
      refine ⟨?_,ih htailPos horder.2 huniq.2 htailTotal htailMark⟩
      intro hm
      obtain ⟨b,hb,hj,hbw⟩:=hfirst hm
      have hl:=total_le_of_mem (t::ts) b (fun a ha=>(htailPos a ha).le) hb
      rw [hbw] at hl
      have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
      have hk2:(3:ℝ)≤k:=by exact_mod_cast hk
      have ha:0<weak k:=by unfold weak;positivity
      have ht:0<total (t::ts):=ha.trans_le hl
      have hc:copies k g=1:=by unfold copies;rw [(hmarked g (by simp) hm).2.1];omega
      rw [singleton_copy_prob k g _ _ (fun a ha=>(htailPos a ha).le) ht hc,selected_unique (t::ts) b j huniq.2 hb hj,hbw]
      apply (div_le_div_iff₀ (by positivity) ht).2
      unfold weak
      have hx:101/(100*(k:ℝ))*(7*(k:ℝ)^2)=707*(k:ℝ)/100:=by field_simp;ring
      rw [hx];linarith

theorem v_prefix_probability (k q:ℕ)(hk:3≤k){V:Type*}(gs:List (Group V))(M:Group V→Prop)(j:V)
    (hpos:∀g∈gs,0<g.weight)(horder:gs.Pairwise (fun a b=>a.weight≤b.weight))
    (huniq:gs.Pairwise (fun a b=>a.vertex≠b.vertex))
    (htotal:total gs≤6*(k:ℝ)+3)(hcount:markedCount M gs=q)
    (hmarked:∀g∈gs,M g→g.weight<weak k ∧ g.multiplicity=1 ∧ ∃b∈gs,b.vertex=j ∧ b.weight=weak k):
    (1/(7*(k:ℝ)^2))^q≤prob (starRecord k gs) (recordsGood M (fun _=>allP (fun x=>x=j))):=by
  have h:=marked_star_probability k gs hpos M (fun _=>allP (fun x=>x=j)) (1/(7*(k:ℝ)^2)) (by positivity) (v_local k hk gs M j hpos horder huniq htotal hmarked)
  rwa [hcount] at h

/-- Exact weight of the marked single copy after u. -/
theorem u_weight_bounds (k q l:ℕ)(hk:2≤k)(hl:l<q):
    (1-(q:ℝ)/(2*(k:ℝ)))/(k:ℝ)≤newWeight k ((q:ℝ)+2*(k+1:ℝ)) (uGroup k l) (uGroups k (q-l-1) (l+1)) ∧
    newWeight k ((q:ℝ)+2*(k+1:ℝ)) (uGroup k l) (uGroups k (q-l-1) (l+1))<weak k :=by
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hq:((q-l-1:ℕ):ℝ)≤q:=by exact_mod_cast (show q-l-1≤q by omega)
  have hq0:0≤((q-l-1:ℕ):ℝ):=by positivity
  have hqn:0≤(q:ℝ):=by positivity
  have hd:0<(q:ℝ)+2*(k+1:ℝ):=by positivity
  have hcopies:copies k (uGroup k l)=k:=by simp [copies,uGroup]
  unfold newWeight;rw [hcopies,u_total];change _≤1/(k:ℝ)*(((q-l-1:ℕ):ℝ)+2*(k+1:ℝ))/((q:ℝ)+2*(k+1:ℝ)) ∧ _<_
  constructor
  · have hdiv:(q:ℝ)/((q:ℝ)+2*(k+1:ℝ))≤(q:ℝ)/(2*(k:ℝ)):=div_le_div_of_nonneg_left hqn (by positivity) (by linarith)
    have hratio:1-(q:ℝ)/(2*(k:ℝ))≤(((q-l-1:ℕ):ℝ)+2*(k+1:ℝ))/((q:ℝ)+2*(k+1:ℝ)):=by
      calc
        _≤1-(q:ℝ)/((q:ℝ)+2*(k+1:ℝ)):=by linarith
        _≤_:=by apply (le_div_iff₀ hd).2;field_simp; nlinarith
    rw [div_eq_mul_inv (1-(q:ℝ)/(2*(k:ℝ))),mul_comm, mul_div_assoc]; simpa [one_div] using mul_le_mul_of_nonneg_left hratio (show 0≤(k:ℝ)⁻¹ by positivity)
  · unfold weak
    have hr:(((q-l-1:ℕ):ℝ)+2*(k+1:ℝ))/((q:ℝ)+2*(k+1:ℝ))≤1:=(div_le_one₀ hd).2 (by linarith)
    rw [mul_div_assoc]
    calc
      _≤1/(k:ℝ)*1:=mul_le_mul_of_nonneg_left hr (by positivity)
      _<_:=by field_simp;norm_num

#print axioms firstOnly_emit_pair
#print axioms emit_other_pair_zero
#print axioms v_prefix_probability
#print axioms u_weight_bounds
end
end ACSK
