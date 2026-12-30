import ACSKUGraph
import ACSKSingletonBridge

namespace ACSKGraph
open ACSK
noncomputable section

abbrev uGS (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) :=
  grouped (initialGraph N q k P hN M) .u (uNeighbors N q k P hN)

def postU {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ)
    (z : List (ACSK.Group (V N P) × List (V N P))) : Graph (V N P) :=
  updated (initialGraph N q k P hN M) .u (recordFills k (total (uGS N q k P hN M)) z)

/-- Every pair incident to a non-neighbor of u survives u's *actual* update
unchanged (unless the pair itself touches u). No mark event is required. -/
theorem postU_outside {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z ∈ starRecord k (uGS N q k P hN M))
    (i j : V N P) (hi : i ∉ uNeighbors N q k P hN) (hiu : i ≠ .u) (hju : j ≠ .u) :
    (postU hN M z.1).weight i j = (initialGraph N q k P hN M).weight i j ∧
    (postU hN M z.1).count i j = (initialGraph N q k P hN M).count i j := by
  have hmiss : ∀ g ∈ uGS N q k P hN M, g.vertex ≠ i := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    exact fun h => hi (h ▸ hx)
  obtain ⟨hc,hw⟩ := recordFills_missing_pair k (total (uGS N q k P hN M)) i j
    (starRecord_support k _ z hz) hmiss
  obtain ⟨hw',hc'⟩ := update_away (initialGraph N q k P hN M) .u i j
    (recordFills k (total (uGS N q k P hN M)) z.1) hiu hju
  simp only [postU,hw',hc',hw,hc,add_zero, and_self]

def anchorV {N q k P : ℕ} (hN : q+4*k<N) (i : Fin (3*k)) : V N P :=
  .h ⟨q+k+i.val, by omega⟩

def bridgeV {N q k P : ℕ} (hN : q+4*k<N) : V N P := .j ⟨0,by omega⟩

theorem anchor_not_u_neighbor {N q k P : ℕ} (hN : q+4*k<N) (i : Fin (3*k)) :
    anchorV (P:=P) hN i ∉ uNeighbors N q k P hN := by
  simp [uNeighbors,anchorV,excV,ordV,Fin.ext_iff]
  constructor <;> intro x <;> have h := x.isLt <;> omega

theorem bridge_not_u_neighbor {N q k P : ℕ} (hN : q+4*k<N) :
    bridgeV (P:=P) hN ∉ uNeighbors N q k P hN := by
  simp [uNeighbors,bridgeV,excV,ordV]

lemma fillW_comm {V : Type*} [DecidableEq V] (es : List (Fill V)) (i j : V) :
    fillW es i j = fillW es j i := by simp only [fillW,or_comm]
lemma fillC_comm {V : Type*} [DecidableEq V] (es : List (Fill V)) (i j : V) :
    fillC es i j = fillC es j i := by simp only [fillC,or_comm]

theorem postU_symm {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ)
    (z : List (ACSK.Group (V N P) × List (V N P))) (x y : V N P) :
    (postU hN M z).weight x y = (postU hN M z).weight y x ∧
    (postU hN M z).count x y = (postU hN M z).count y x := by
  simp only [postU,updated,initialGraph,pairWeight,pairCount,Sym2.eq_swap,or_comm,
    fillW_comm,fillC_comm,and_self]

/-- The actual second pivot has the unaltered weak bridge of multiplicity k
for every possible first-pivot record, not only marked records. -/
theorem postU_bridge {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z ∈ starRecord k (uGS N q k P hN M)) :
    (postU hN M z.1).weight .v (bridgeV hN) = weak k ∧
    (postU hN M z.1).count .v (bridgeV hN) = k := by
  obtain ⟨hs,ht⟩ := postU_symm hN M z.1 .v (bridgeV hN)
  obtain ⟨hw,hc⟩ := postU_outside hN M hz (bridgeV hN) .v (bridge_not_u_neighbor hN) (by simp [bridgeV]) (by simp)
  obtain ⟨hw',hc'⟩ := source_initial_graph_exact N q k P hN M
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) (bridgeV hN) .v (by simp [bridgeV,endpoint,Sym2.eq_swap])
  rw [hs,ht,hw,hc,hw',hc'];simp [weight,weak,div_div]

/-- All 3k disjoint unit anchors survive in the real post-u graph. -/
theorem postU_anchor {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z ∈ starRecord k (uGS N q k P hN M)) (i : Fin (3*k)) :
    (postU hN M z.1).weight .v (anchorV hN i) = 1 ∧
    (postU hN M z.1).count .v (anchorV hN i) = k := by
  obtain ⟨hs,ht⟩ := postU_symm hN M z.1 .v (anchorV hN i)
  obtain ⟨hw,hc⟩ := postU_outside hN M hz (anchorV hN i) .v (anchor_not_u_neighbor hN i) (by simp [anchorV]) (by simp)
  obtain ⟨hw',hc'⟩ := source_initial_graph_exact N q k P hN M
    (.inr (.inr (.inr (.inr (.inr (.inl i)))))) (anchorV hN i) .v (by simp [anchorV,endpoint,Sym2.eq_swap])
  rw [hs,ht,hw,hc,hw',hc'];exact ⟨rfl,rfl⟩

#print axioms postU_outside
#print axioms postU_bridge
#print axioms postU_anchor
end
end ACSKGraph

namespace ACSKGraph
open ACSK
noncomputable section
lemma valid_pop {T : Type*} {k : ℕ} {a : ACSK.Group T} {bs : List (ACSK.Group T)}
    {zs : List (ACSK.Group T × List T)} (hr : ValidRecord k (a::bs) zs) :
    ∃ ys ts, zs = (a,ys)::ts ∧ ValidRecord k bs ts := by
  cases hr with
  | last => exact ⟨[],[],rfl,.nil⟩
  | cons _ _ _ ys ts _ _ h => exact ⟨ys,ts,rfl,h⟩

lemma valid_split {T : Type*} {k : ℕ} (pre : List (ACSK.Group T)) (g : ACSK.Group T)
    (tail : List (ACSK.Group T)) {zs : List (ACSK.Group T × List T)}
    (hr : ValidRecord k (pre ++ g::tail) zs) :
    ∃ ps ys ts, zs = ps ++ (g,ys)::ts ∧ ps.map Prod.fst = pre ∧ ValidRecord k tail ts := by
  induction pre generalizing zs with
  | nil =>
    obtain ⟨ys,ts,he,ht⟩ := valid_pop hr
    exact ⟨[],ys,ts,he,rfl,ht⟩
  | cons a pre ih =>
    obtain ⟨as,t,rfl,ht⟩ := valid_pop hr
    obtain ⟨ps,ys,ts,rfl,hps,hv⟩ := ih ht
    exact ⟨(a,as)::ps,ys,ts,rfl,by simp [hps],hv⟩

def excG {N q k P : ℕ} (hN : q+4*k<N) (i : Fin q) : ACSK.Group (V N P) :=
  ⟨excV N q k P hN i,1,k⟩

def baseTail {N q k P : ℕ} (hN : q+4*k<N) : List (ACSK.Group (V N P)) :=
  ⟨.v,2,k⟩ :: (List.finRange k).map (fun t => ⟨ordV N q k P hN t,2,k⟩)

def realMarked {N q k P : ℕ} (hN : q+4*k<N) (g : ACSK.Group (V N P)) : Prop :=
  ∃ i : Fin q, g.vertex = excV N q k P hN i

theorem v_exc_original_zero {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (i : Fin q) :
    (initialGraph N q k P hN M).weight (excV N q k P hN i) .v = 0 ∧
    (initialGraph N q k P hN M).count (excV N q k P hN i) .v = 0 := by
  apply source_initial_graph_nonedge
  intro e he
  have ht := congrArg (Sym2.map tag) he
  rcases e with a | a | a | a | a | a | a | a
  all_goals simp only [endpoint,excV] at ht
  all_goals simp only [tag_h_clique,tag_j_clique,Sym2.map_mk] at ht
  all_goals simp only [tag,Sym2.eq_iff] at ht
  all_goals try norm_num at ht
  simp [endpoint,excV,Sym2.eq_iff,Fin.ext_iff] at he
  have hh := i.isLt
  omega

lemma tail_total {N q k P : ℕ} (hN : q+4*k<N) (after : List (Fin q)) :
    total (after.map (excG (P:=P) hN) ++ baseTail hN) = (after.length:ℝ) + 2 * ((k:ℝ)+1) := by
  simp [total,excG,baseTail,List.map_map,Function.comp_def,map_const_sum]
  ring

theorem actual_exceptional_singletons {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hk : 2 ≤ k)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z ∈ starRecord k (uGS N q k P hN M))
    (hm : recordsGood (realMarked hN) (fun _ => firstOnly .v) z.1)
    (i : Fin q) :
    (postU hN M z.1).count .v (excV N q k P hN i) = 1 ∧
    (1-(q:ℝ)/(2*(k:ℝ)))/(k:ℝ) ≤ (postU hN M z.1).weight .v (excV N q k P hN i) ∧
    (postU hN M z.1).weight .v (excV N q k P hN i) < weak k := by
  obtain ⟨pre,aft,hlist⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  have hgs : uGS N q k P hN M =
      pre.map (excG hN) ++ excG hN i :: (aft.map (excG hN) ++ baseTail hN) := by
    rw [uGS,grouped_u_exact,hlist]
    simp [excG,baseTail,List.append_assoc, List.map_cons] <;> rfl
  obtain ⟨ps,ys,ts,hz',hps,hr⟩ := valid_split _ _ _ (hgs ▸ starRecord_support k _ z hz)
  have hn := List.nodup_finRange q
  rw [hlist,List.nodup_append,List.nodup_cons] at hn
  have hip : i ∉ pre := by intro hip;exact hn.2.2 i hip i (by simp) rfl
  have hia := hn.2.1.1
  have hd : ∀ b ∈ (aft.map (excG (P:=P) hN) ++ baseTail hN), b.vertex ≠ excV N q k P hN i := by
    intro b hb
    simp [baseTail] at hb
    rcases hb with (⟨x,hx,rfl⟩|rfl|⟨x,_,rfl⟩)
    · intro he
      have he' : x = i := by simpa [excG,excV,Fin.ext_iff] using he
      exact hia (he' ▸ hx)
    · simp [excV]
    · simp [excV,ordV,Fin.ext_iff];have hi := i.isLt;omega
  have hpr : ∀ b ∈ ps, b.1.vertex ≠ (excG hN i : ACSK.Group (V N P)).vertex ∧ b.1.vertex ≠ .v := by
    intro b hb
    have hb' := List.mem_map_of_mem (f:=Prod.fst) hb
    rw [hps] at hb'
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hb'
    rw [←he]
    constructor
    · intro he';have hh : x = i := by simpa [excG,excV,Fin.ext_iff] using he'
      exact hip (hh ▸ hx)
    · simp [excG,excV]
  have hm' := hm (excG hN i,ys) (by rw [hz'];simp) ⟨i,rfl⟩
  have hbase := v_exc_original_zero (P:=P) hN M i
  let d := total (uGS N q k P hN M)
  have htail : aft.map (excG (P:=P) hN) ++ baseTail hN ≠ [] := by simp [baseTail]
  obtain ⟨h,tail,he⟩ := List.exists_cons_of_ne_nil htail
  rw [he] at hr hd
  obtain ⟨hc,hw⟩ := updated_marked_singleton k d ps (initialGraph N q k P hN M) .u .v hpr hr hd
    (by simp [excG,excV]) hm' (by simp [excG,excV]) (by simp) hbase.1 hbase.2
  rw [←hz'] at hc hw
  obtain ⟨hws,hcs⟩ := postU_symm hN M z.1 .v (excV N q k P hN i)
  rw [hws,hcs]
  refine ⟨hc,?_⟩
  change _ ≤ (updated _ _ (recordFills k d z.1)).weight (excG hN i).vertex .v ∧ (updated _ _ (recordFills k d z.1)).weight (excG hN i).vertex .v < _
  rw [hw,←he]
  have hlen := congrArg List.length hlist
  simp at hlen
  have hd' : d = (q:ℝ)+2*((k:ℝ)+1) := by
    change total (uGS N q k P hN M) = _
    have hh : uGS N q k P hN M = (List.finRange q).map (excG hN) ++ baseTail hN :=
      grouped_u_exact N q k P hN M
    simp [hh,tail_total]
  have ha : (aft.length:ℝ) = ((q-pre.length-1:ℕ):ℝ) := by exact_mod_cast (show aft.length=q-pre.length-1 by omega)
  have hh := u_weight_bounds k q pre.length hk (by omega)
  simpa [newWeight,excG,copies,hd',tail_total,ha,uGroup,u_total] using hh

#print axioms actual_exceptional_singletons
end
end ACSKGraph
