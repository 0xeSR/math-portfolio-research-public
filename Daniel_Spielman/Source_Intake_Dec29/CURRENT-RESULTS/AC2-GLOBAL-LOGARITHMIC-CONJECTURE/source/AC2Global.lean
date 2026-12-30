import AC2Event
open Classical
namespace AC2
noncomputable section

def positiveEdges {V:Type*}(es:List (Edge V)):Prop:=∀e∈es,0<e.weight

lemma energy_nonneg {V:Type*}(es:List (Edge V))(h:positiveEdges es)(x:V→ℝ):0≤energy x es:=by
  induction es with
  |nil=>simp [energy]
  |cons e es ih=>
    rw [energy_cons]
    exact add_nonneg (mul_nonneg (h e (by simp)).le (sq_nonneg _))
      (ih (fun b hb=>h b (by simp [hb])))

lemma sampleOne_support {V:Type*}(d:ℝ)(hd:0<d)(a:Neighbor V)(ha:0<a.weight∧0<a.copies)
    (ns:List (Neighbor V))(h:validN ns)(hn:ns≠[]):
    ∀z∈sampleOne d a ns,0<z.1.weight∧z.1.left=a.vertex∧∃b∈ns,z.1.right=b.vertex:=by
  intro z hz
  unfold sampleOne mapL at hz
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hz
  unfold drawNeighbors at hu
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hu
  have ht:0<(sourceCopies a:ℝ):=by exact_mod_cast (show 0<sourceCopies a from Nat.lt_min.mpr ⟨ha.2,by decide⟩)
  exact ⟨div_pos (mul_pos (div_pos ha.1 ht) (dmass_pos ns h hn)) hd,rfl,b,hb,rfl⟩

theorem sampler_support {V:Type*}(d:ℝ)(hd:0<d)(ns:List (Neighbor V))(h:validN ns):
    ∀z∈sampler d ns,∀e∈z.1,0<e.weight∧
      (∃a∈ns,e.left=a.vertex)∧(∃b∈ns,e.right=b.vertex):=by
  induction ns with
  |nil=>intro z hz e he;simp [sampler,pureL] at hz;subst z;simp at he
  |cons a ns ih=>
    have ha:=h a (by simp)
    have hb:validN ns:=fun b hb=>h b (by simp [hb])
    by_cases hn:ns=[]
    · intro z hz e he
      simp [sampler,hn,pureL] at hz;subst z;simp at he
    · intro z hz e he
      simp only [sampler,if_neg hn,bindL] at hz
      obtain ⟨es,hes,hz⟩:=List.mem_flatMap.mp hz
      obtain ⟨zs,hzs,rfl⟩:=List.mem_map.mp hz
      simp only [mapL] at hzs
      obtain ⟨rest,hrest,rfl⟩:=List.mem_map.mp hzs
      rcases List.mem_append.mp he with he|he
      · have hw:=draws_support _ (sourceCopies a)
          (fun e:Edge V=>0<e.weight∧e.left=a.vertex∧∃b∈ns,e.right=b.vertex)
          (fun c hc=>sampleOne_support d hd a ha ns hb hn c hc) es hes e he
        obtain ⟨hw,hl,b,hbm,hr⟩:=hw
        exact ⟨hw,⟨a,by simp,hl⟩,⟨b,by simp [hbm],hr⟩⟩
      · obtain ⟨hw,⟨c,hc,hl⟩,⟨b,hbm,hr⟩⟩:=ih hb rest hrest e he
        exact ⟨hw,⟨c,by simp [hc],hl⟩,⟨b,by simp [hbm],hr⟩⟩

/-- Actual grouping of multiedges by their neighbor: one increases
the copy count and weight of an existing neighbor, or appends a new one. -/
def addNeighbor {V:Type*}(u:V)(w:ℝ):List (Neighbor V)→List (Neighbor V)
  | [] =>[⟨u,w,1⟩]
  | a::ns =>if a.vertex=u then ⟨u,a.weight+w,a.copies+1⟩::ns else a::addNeighbor u w ns

lemma addNeighbor_sum {V:Type*}(u:V)(w:ℝ)(ns:List (Neighbor V))(f:V→ℝ):
    sumN (addNeighbor u w ns) (fun a=>a.weight*f a.vertex)=
      sumN ns (fun a=>a.weight*f a.vertex)+w*f u:=by
  induction ns with
  |nil=>simp [addNeighbor,sumN]
  |cons a ns ih=>
    by_cases h:a.vertex=u
    · simp [addNeighbor,h,sumN];ring
    · simp only [addNeighbor,if_neg h]
      change a.weight*f a.vertex+sumN (addNeighbor u w ns) _=
        a.weight*f a.vertex+sumN ns _+w*f u
      rw [ih];ring

lemma addNeighbor_valid {V:Type*}(u:V)(w:ℝ)(hw:0<w)(ns:List (Neighbor V))(h:validN ns):
    validN (addNeighbor u w ns):=by
  induction ns with
  |nil=>intro a ha;simp [addNeighbor] at ha;subst a;exact ⟨hw,by norm_num⟩
  |cons a ns ih=>
    have ha:=h a (by simp)
    have hb:validN ns:=fun b hb=>h b (by simp [hb])
    by_cases he:a.vertex=u
    · rw [addNeighbor,if_pos he]
      intro b hb'
      rcases List.mem_cons.mp hb' with hba|hb'
      · subst b;exact ⟨add_pos ha.1 hw,by change 0<a.copies+1;omega⟩
      · exact hb b hb'
    · rw [addNeighbor,if_neg he]
      intro b hb'
      rcases List.mem_cons.mp hb' with hba|hb'
      · subst b;exact ha
      · exact ih hb b hb'

def touch {V:Type*}(v:V)(e:Edge V):Prop:=e.left=v∨e.right=v
def other {V:Type*}(v:V)(e:Edge V):V:=if e.left=v then e.right else e.left

def outsideEdges {V:Type*}(v:V):List (Edge V)→List (Edge V)
  | [] =>[]
  | a::es =>if touch v a then outsideEdges v es else a::outsideEdges v es

def group {V:Type*}(v:V):List (Edge V)→List (Neighbor V)
  | [] =>[]
  | a::es =>if touch v a then addNeighbor (other v a) a.weight (group v es) else group v es

lemma group_valid {V:Type*}(v:V)(es:List (Edge V))(h:positiveEdges es):validN (group v es):=by
  induction es with
  |nil=>simp [group,validN]
  |cons a es ih=>
    have hb:positiveEdges es:=fun b hb=>h b (by simp [hb])
    by_cases ha:touch v a
    · rw [group,if_pos ha]
      exact addNeighbor_valid _ _ (h a (by simp)) _ (ih hb)
    · rw [group,if_neg ha];exact ih hb

lemma outside_positive {V:Type*}(v:V)(es:List (Edge V))(h:positiveEdges es):
    positiveEdges (outsideEdges v es):=by
  induction es with
  |nil=>simp [outsideEdges,positiveEdges]
  |cons a es ih=>
    have hb:=ih (fun b hb=>h b (by simp [hb]))
    by_cases ha:touch v a
    · simpa [outsideEdges,ha] using hb
    · intro b hb'
      rw [outsideEdges,if_neg ha] at hb'
      rcases List.mem_cons.mp hb' with rfl|hb'
      · exact h b (by simp)
      · exact hb b hb'

lemma touched_energy {V:Type*}(v:V)(e:Edge V)(h:touch v e)(x:V→ℝ):
    edgeEnergy x e=e.weight*(x v-x (other v e))^2:=by
  unfold touch at h
  rcases h with h|h
  · simp [edgeEnergy,other,h]
  · by_cases h':e.left=v
    · simp [edgeEnergy,other,h,h']
    · unfold edgeEnergy other;rw [if_neg h',h];ring

/-- Actual graph energy partitions into nonincident edges plus the grouped
star; no abstract covariance or clique identity is assumed. -/
theorem graph_partition {V:Type*}(v:V)(es:List (Edge V))(x:V→ℝ):
    energy x es=energy x (outsideEdges v es)+suffixQuad x v (group v es):=by
  induction es with
  |nil=>simp [energy,outsideEdges,suffixQuad,group,sumN]
  |cons a es ih=>
    rw [energy_cons,ih]
    by_cases h:touch v a
    · rw [outsideEdges,group,if_pos h,if_pos h,touched_energy _ _ h]
      unfold suffixQuad
      rw [addNeighbor_sum (other v a) a.weight (group v es) (fun u=>(x v-x u)^2)]
      ring
    · rw [outsideEdges,group,if_neg h,if_neg h,energy_cons]
      ring

lemma sumN_perm {V:Type*}(a b:List (Neighbor V))(h:a.Perm b)(f:Neighbor V→ℝ):
    sumN a f=sumN b f:=(h.map f).sum_eq
lemma validN_perm {V:Type*}(a b:List (Neighbor V))(h:a.Perm b)(ha:validN a):validN b:=
  fun z hz=>ha z ((h.mem_iff).mpr hz)

/-- Source state retains the actual residual multi-edge list and all
previous rank-one Cholesky columns (as pivot star data). -/
structure ElimState (V:Type*) where
  edges : List (Edge V)
  pivots : List (V×List (Neighbor V))

def factorEnergy {V:Type*}(s:ElimState V)(x:V→ℝ):ℝ:=
  (s.pivots.map fun a=>pivotEnergy x a.1 a.2).sum
def totalEnergy {V:Type*}(s:ElimState V)(x:V→ℝ):ℝ:=energy x s.edges+factorEnergy s x
def validState {V:Type*}(s:ElimState V):Prop:=positiveEdges s.edges∧∀z∈s.pivots,validN z.2

lemma pivot_nonneg {V:Type*}(x:V→ℝ)(v:V)(ns:List (Neighbor V))(h:validN ns):0≤pivotEnergy x v ns:=by
  by_cases hn:ns=[]
  · subst ns;simp [pivotEnergy,dmass,firstM,sumN]
  · exact div_nonneg (sq_nonneg _) (dmass_pos ns h hn).le

lemma factor_nonneg {V:Type*}(s:ElimState V)(hs:validState s)(x:V→ℝ):0≤factorEnergy s x:=by
  unfold factorEnergy
  apply List.sum_nonneg
  intro y hy
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
  exact pivot_nonneg _ _ _ (hs.2 z hz)

lemma total_nonneg {V:Type*}(s:ElimState V)(hs:validState s)(x:V→ℝ):0≤totalEnergy s x:=
  add_nonneg (energy_nonneg s.edges hs.1 x) (factor_nonneg s hs x)
lemma factor_le_total {V:Type*}(s:ElimState V)(hs:validState s)(x:V→ℝ):factorEnergy s x≤totalEnergy s x:=by
  unfold totalEnergy;linarith [energy_nonneg s.edges hs.1 x]

/-- A source step for any ordering of the grouped neighbors. The
weight-sorted source is a special case; the moment proof covers all. -/
def sourceStep {V:Type*}(s:ElimState V)(v:V)(ns:List (Neighbor V)):Law (ElimState V):=
  mapL (sampler (dmass ns) ns) (fun fill=>⟨outsideEdges v s.edges++fill,(v,ns)::s.pivots⟩)

lemma sourceStep_good {V:Type*}(s:ElimState V)(v:V)(ns:List (Neighbor V))
    (hs:validState s)(ho:(group v s.edges).Perm ns):
    good (sourceStep s v ns):=
  good_map _ (sampler_good _ _ (validN_perm _ _ ho (group_valid _ _ hs.1))) _

lemma sourceStep_valid {V:Type*}(s:ElimState V)(v:V)(ns:List (Neighbor V))
    (hs:validState s)(ho:(group v s.edges).Perm ns):
    ∀z∈sourceStep s v ns,validState z.1:=by
  have hn:=validN_perm _ _ ho (group_valid _ _ hs.1)
  intro z hz
  unfold sourceStep mapL at hz
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hz
  constructor
  · intro e he
    change e∈outsideEdges v s.edges++f.1 at he
    rcases List.mem_append.mp he with hout|hfill
    · exact outside_positive _ _ hs.1 e hout
    · by_cases hnil:ns=[]
      · subst ns
        have hEq:f=([],1):=by simpa [sampler,pureL] using hf
        rw [hEq] at hfill
        exact False.elim (List.not_mem_nil hfill)
      · exact (sampler_support _ (dmass_pos ns hn hnil) ns hn f hf e hfill).1
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hn
    · exact hs.2 a ha

/-- The exact accumulated energy is a martingale for the actual
source step with grouped multiedges, sampled fill, and retained pivot. -/
theorem sourceStep_moment {V:Type*}(s:ElimState V)(v:V)(ns:List (Neighbor V))
    (hs:validState s)(ho:(group v s.edges).Perm ns)(x:V→ℝ):
    expect (sourceStep s v ns) (fun s'=>totalEnergy s' x)=totalEnergy s x:=by
  have hn:=validN_perm _ _ ho (group_valid _ _ hs.1)
  have hpart:=graph_partition v s.edges x
  have hg:suffixQuad x v (group v s.edges)=suffixQuad x v ns:=sumN_perm _ _ ho _
  rw [hg] at hpart
  unfold sourceStep
  rw [expect_map]
  have he:(fun a:List (Edge V)=>totalEnergy ⟨outsideEdges v s.edges++a,(v,ns)::s.pivots⟩ x)=
      fun a=>(energy x (outsideEdges v s.edges)+pivotEnergy x v ns+factorEnergy s x)+energy x a:=by
    funext a
    unfold totalEnergy
    rw [energy_append]
    change energy x (outsideEdges v s.edges)+energy x a+(pivotEnergy x v ns+factorEnergy s x)=_
    ring
  change expect (sampler (dmass ns) ns) (fun a=>totalEnergy ⟨outsideEdges v s.edges++a,(v,ns)::s.pivots⟩ x)=_
  rw [he,expect_add,expect_const,(sampler_good _ _ hn).2,one_mul,sampler_expect _ _ hn]
  unfold totalEnergy
  by_cases hnil:ns=[]
  · subst ns
    simp [suffixQuad,pivotEnergy,cliqueNumer,sumN,dmass,firstM] at hpart ⊢
    linarith
  · have hp:=star_pivot_identity x v ns (dmass_pos ns hn hnil)
    linarith

lemma sourceStep_factor_mono {V:Type*}(s:ElimState V)(v:V)(ns:List (Neighbor V))
    (hs:validState s)(ho:(group v s.edges).Perm ns)(x:V→ℝ):
    ∀z∈sourceStep s v ns,factorEnergy s x≤factorEnergy z.1 x:=by
  intro z hz
  unfold sourceStep mapL at hz
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
  change factorEnergy s x≤pivotEnergy x v ns+factorEnergy s x
  linarith [pivot_nonneg x v ns (validN_perm _ _ ho (group_valid _ _ hs.1))]

#print axioms graph_partition
#print axioms sourceStep_moment
#print axioms sourceStep_valid
#print axioms sourceStep_factor_mono
end
end AC2
