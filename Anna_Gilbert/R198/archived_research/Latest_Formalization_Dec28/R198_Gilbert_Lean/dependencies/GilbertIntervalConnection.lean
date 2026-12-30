import GilbertQ3
import GilbertIntervalCharge
namespace GilbertIntervalConnection
open Lean.Grind
open GilbertQ3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast

theorem cross_symm (i j:Bin) (h:Cross (K:=K) i j) : Cross (K:=K) j i := by
  obtain ⟨x,hi,hj⟩:=h
  exact ⟨x,hj,hi⟩

theorem put_pairwise (i:Bin) (L:List Bin) (gi:Good (K:=K) i)
    (gL:∀j∈L,Good (K:=K) j)
    (hL:L.Pairwise (fun i j=>¬Cross (K:=K) i j)) :
    (put i L).Pairwise (fun i j=>¬Cross (K:=K) i j) := by
  induction L generalizing i with
  | nil => simp [put]
  | cons j L ih =>
    have gj:=gL j (by simp)
    have gt:∀k∈L,Good (K:=K) k:=fun k hk=>gL k (by simp [hk])
    rw [List.pairwise_cons] at hL
    by_cases h:cross i j=true
    · have hc:Cross (K:=K) i j:=(cross_iff i j gi gj).mp h
      have gu:Good (K:=K) (unionBin i j):=good_of_mem ((union_iff i j hc (i.lo:K)).mpr (Or.inl (left_mem i gi)))
      rw [put,if_pos h]
      exact ih (unionBin i j) gu gt hL.2
    · rw [put,if_neg h,List.pairwise_cons]
      constructor
      · intro k hk hc
        obtain ⟨x,hjx,hkx⟩:=hc
        have he:Contains (put i L) x:=⟨k,hk,hkx⟩
        rcases (put_iff i L gi gt x).mp he with hi|ht
        · exact h ((cross_iff i j gi gj).mpr ⟨x,hi,hjx⟩)
        · obtain ⟨b,hb,hbx⟩:=ht
          exact hL.1 b hb ⟨x,hjx,hbx⟩
      · exact ih i gi gt hL.2

theorem tidy_pairwise (L:List Bin) :
    (tidy L).Pairwise (fun i j=>¬Cross (K:=K) i j) := by
  induction L with
  | nil => simp [tidy]
  | cons i L ih =>
    by_cases h:valid i=true
    · rw [tidy,if_pos h]
      exact put_pairwise i (tidy L) ((valid_iff i).mp h) (tidy_good L) ih
    · rwa [tidy,if_neg h]

theorem row_pairwise (iomr:Bool)(p:Plan)(C c:Nat)(hc:c≤C):
  (read (table iomr p C) c).Pairwise (fun i j=>¬Cross (K:=K) i j) := by
  cases p with
  | leaf w =>rw [row_leaf _ _ _ _ hc];simp
  | par p q =>rw [row_par _ _ _ _ _ hc];exact tidy_pairwise _
  | ser p q =>rw [row_ser _ _ _ _ _ hc];exact tidy_pairwise _

theorem pairwise_disjoint {L:List Bin}
    (hL:L.Pairwise (fun i j=>¬Cross (K:=K) i j))
    (i j:Bin) (hi:i∈L) (hj:j∈L) (hne:i≠j): ¬Cross (K:=K) i j := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.mp hi with e|hi
    · subst i
      rcases List.mem_cons.mp hj with e|hj
      · exact False.elim (hne e.symm)
      · exact hL.1 j hj
    · rcases List.mem_cons.mp hj with e|hj
      · subst j
        intro h
        exact hL.1 i hi (cross_symm i a h)
      · exact ih hL.2 hi hj

theorem earlier_bound (L:List Bin) (a u:K) (hu:u<a)
    (he:∀j∈L,(j.lo:K)<a→j.ray=false∧(j.hi:K)<a):
    ∃b:K,u≤b∧b<a∧∀j∈L,(j.lo:K)<a→j.ray=false∧(j.hi:K)≤b := by
  induction L with
  | nil => exact ⟨u,by grind,hu,by simp⟩
  | cons j L ih =>
    obtain ⟨b,hb,hba,hL⟩:=ih (fun j hj=>he j (by simp[hj]))
    by_cases h:(j.lo:K)<a
    · obtain ⟨hr,hja⟩:=he j (by simp) h
      classical
      let v:=if b≤(j.hi:K) then (j.hi:K) else b
      have hv1:b≤v:=by unfold v;split <;> grind
      have hv2:(j.hi:K)≤v:=by unfold v;split <;> grind
      have hv3:v<a:=by unfold v;split <;> grind
      refine ⟨v,by grind,hv3,?_⟩
      intro k hk hka
      rcases List.mem_cons.mp hk with e|hk
      · subst k;exact ⟨hr,hv2⟩
      · obtain ⟨hkr,hkb⟩:=hL k hk hka
        exact ⟨hkr,by grind⟩
    · refine ⟨b,hb,hba,?_⟩
      intro k hk hka
      rcases List.mem_cons.mp hk with e|hk
      · subst k;exact False.elim (h hka)
      · exact hL k hk hka

theorem gap_before (L:List Bin) (i:Bin) (hi:i∈L)
    (gL:∀j∈L,Good (K:=K) j)
    (hL:L.Pairwise (fun i j=>¬Cross (K:=K) i j))
    (u:K) (hu:u<(i.lo:K)) :
    ∃t:K,u≤t∧t<(i.lo:K)∧¬Contains L t := by
  let a:K:=(i.lo:K)
  have hEarlier:∀j∈L,(j.lo:K)<a→j.ray=false∧(j.hi:K)<a:=by
    intro j hj hja
    have hiA:Mem i a:=left_mem i (gL i hi)
    have hne:i≠j:=by intro e;subst j;exact (by grind:False)
    have hn:=pairwise_disjoint hL i j hi hj hne
    have hjM:¬Mem j a:=fun hm=>hn ⟨a,hiA,hm⟩
    unfold Mem at hjM
    have h1:j.ray=false:=by cases h:j.ray <;> grind
    exact ⟨h1,by grind⟩
  obtain ⟨b,hb,hba,hL'⟩:=earlier_bound L a u hu hEarlier
  have h2:(2:K)≠0:=by grind
  have hhalf:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel h2
  let t:K:=(b+a)*(2:K)⁻¹
  have htw:(2:K)*t=b+a:=by unfold t;grind
  have hbt:b<t:=by
    have hpos:(0:K)<2:=by grind
    by_cases h:t≤b
    · have hmul:=OrderedRing.mul_le_mul_of_nonneg_left h (by grind:(0:K)≤2)
      grind
    · grind
  have hta:t<a:=by
    by_cases h:a≤t
    · have hmul:=OrderedRing.mul_le_mul_of_nonneg_left h (by grind:(0:K)≤2)
      grind
    · grind
  refine ⟨t,by grind,hta,?_⟩
  rintro ⟨j,hj,hm⟩
  have hjlo:(j.lo:K)<a:=by have h:=hm.1;grind
  obtain ⟨hr,hjhi⟩:=hL' j hj hjlo
  unfold Mem at hm
  grind

theorem band_start {f:K→Nat} {M c:Nat} {L:List Bin}
    (hc:c<M) (hL:L.Pairwise (fun i j=>¬Cross (K:=K) i j))
    (gL:∀j∈L,Good (K:=K) j)
    (he:∀x,Contains L x ↔ 0≤x∧f x≤c)
    (i:Bin) (hi:i∈L) :
    GilbertIntervalCharge.Start f M (c,(i.lo:K)) := by
  have hm:Contains L (i.lo:K):=⟨i,hi,left_mem i (gL i hi)⟩
  have hf:=(he _).mp hm
  refine ⟨hc,hf.1,hf.2,?_⟩
  intro u hu j
  by_cases h:(i.lo:K)≤u
  · exact h
  · have hu':u<(i.lo:K):=by grind
    obtain ⟨t,hut,hti,hn⟩:=gap_before L i hi gL hL u hu'
    have hft:=j t (by unfold GilbertIntervalCharge.Between;grind)
    exact False.elim (hn ((he _).mpr ⟨by grind,hft⟩))

theorem feasible_nonneg (io:Bool) (p:Plan) (c:Nat) (x:K)
    (h:Feasible io p c x):0≤x := by
  induction p generalizing c x with
  | leaf w =>
    have hh:=h.1
    exact Std.le_trans (cast_nonneg _) hh
  | par p q hp hq =>
    obtain ⟨i,hi,hp',hq'⟩:=h
    exact hp i x hp'
  | ser p q hp hq =>
    obtain ⟨i,hi,u,v,hp',hq',ht⟩:=h
    exact ht.2.2.1

theorem feasible_mono (io:Bool) (p:Plan) (c d:Nat) (x:K) (hcd:c≤d)
    (h:Feasible io p c x):Feasible io p d x := by
  induction p generalizing c d x with
  | leaf w =>
    change Mem (leafBin io w c) x at h
    change Mem (leafBin io w d) x
    by_cases hw:w=0
    · simp [leafBin,hw] at *
      exact h
    · by_cases hc:c=0
      · subst c
        by_cases hd:d=0
        · subst d;exact h
        · cases io <;> simp [leafBin,hw,hd,Mem] at *
          · have h0:0≤(w:K):=cast_nonneg _
            grind
          · grind
      · have hd:d≠0:=by omega
        simpa [leafBin,hw,hc,hd] using h
  | par p q hp hq =>
    obtain ⟨i,hi,hl,hr⟩:=h
    exact ⟨i,by omega,hl,hq _ _ x (by omega) hr⟩
  | ser p q hp hq =>
    obtain ⟨i,hi,u,v,hl,hr,ht⟩:=h
    exact ⟨i,by omega,u,v,hl,hq _ _ v (by omega) hr,ht⟩

def costPred (io:Bool) (p:Plan) (M:Nat) (x:K) (c:Nat):Prop :=
  c=M ∨ Feasible io p c x
noncomputable def cost (io:Bool) (p:Plan) (M:Nat) (x:K):Nat :=
  Classical.choose (GilbertIntervalCharge.nat_least (costPred io p M x) ⟨M,Or.inl rfl⟩)

theorem cost_props (io:Bool) (p:Plan) (M:Nat) (x:K) :
    costPred io p M x (cost io p M x) ∧
    ∀c, costPred io p M x c→cost io p M x≤c :=
  Classical.choose_spec (GilbertIntervalCharge.nat_least (costPred io p M x) ⟨M,Or.inl rfl⟩)

theorem cost_le (io:Bool) (p:Plan) (M:Nat) (x:K):cost io p M x≤M :=
  (cost_props io p M x).2 M (Or.inl rfl)

theorem cost_iff (io:Bool) (p:Plan) (M c:Nat) (x:K) (hc:c<M):
    cost io p M x≤c ↔ Feasible io p c x := by
  constructor
  · intro h
    rcases (cost_props io p M x).1 with he|hf
    · omega
    · exact feasible_mono io p _ _ x h hf
  · intro h
    exact (cost_props io p M x).2 c (Or.inr h)

theorem cost_par (io:Bool) (p q:Plan) (M:Nat) (x:K):
    cost io (.par p q) M x=min M (cost io p M x+cost io q M x) := by
  let h:=cost io (.par p q) M x
  let f:=cost io p M x
  let g:=cost io q M x
  change h=min M (f+g)
  have hM:h≤M:=cost_le _ _ _ _
  have hh:min M (f+g)≤h:=by
    by_cases hc:h<M
    · have hf:Feasible io (.par p q) h x:=(cost_iff _ _ _ _ _ hc).mp (Nat.le_refl _)
      obtain ⟨i,hi,hp,hq⟩:=hf
      have hl:f≤i:=(cost_props _ _ _ _).2 _ (Or.inr hp)
      have hr:g≤h-i:=(cost_props _ _ _ _).2 _ (Or.inr hq)
      omega
    · omega
  have hl:h≤min M (f+g):=by
    by_cases hc:f+g<M
    · have hf:Feasible io p f x:=(cost_iff _ _ _ _ _ (by omega)).mp (Nat.le_refl _)
      have hg:Feasible io q g x:=(cost_iff _ _ _ _ _ (by omega)).mp (Nat.le_refl _)
      have hfe:Feasible io (.par p q) (f+g) x:=by
        refine ⟨f,by omega,hf,?_⟩
        simpa using hg
      have he: h≤f+g:=(cost_props _ _ _ _).2 _ (Or.inr hfe)
      omega
    · omega
  omega

theorem charge_tri_iff (x y z:K):
    GilbertIntervalCharge.Tri x y z ↔ GilbertQ3.Tri x y z := Iff.rfl

theorem cost_ser_rule (io:Bool) (p q:Plan) (M:Nat) (x y z:K)
    (ht:GilbertIntervalCharge.Tri x y z):
    cost io (.ser p q) M z≤cost io p M x+cost io q M y := by
  let f:=cost io p M x
  let g:=cost io q M y
  let h:=cost io (.ser p q) M z
  change h≤f+g
  by_cases hc:f+g<M
  · have hf:Feasible io p f x:=(cost_iff _ _ _ _ _ (by omega)).mp (Nat.le_refl _)
    have hg:Feasible io q g y:=(cost_iff _ _ _ _ _ (by omega)).mp (Nat.le_refl _)
    have hfe:Feasible io (.ser p q) (f+g) z:=by
      refine ⟨f,by omega,x,y,hf,?_,(charge_tri_iff _ _ _).mp ht⟩
      simpa using hg
    exact (cost_props _ _ _ _).2 _ (Or.inr hfe)
  · have hM:h≤M:=cost_le _ _ _ _
    omega

theorem cost_ser_realize (io:Bool) (p q:Plan) (M:Nat) (z:K)
    (_hz:0≤z) (hc:cost io (.ser p q) M z<M):
    ∃x y,GilbertIntervalCharge.Tri x y z∧cost io p M x+cost io q M y≤cost io (.ser p q) M z := by
  let h:=cost io (.ser p q) M z
  have hf:Feasible io (.ser p q) h z:=(cost_iff _ _ _ _ _ hc).mp (Nat.le_refl _)
  obtain ⟨i,hi,u,v,hp,hq,ht⟩:=hf
  have ha:cost io p M u≤i:=(cost_props _ _ _ _).2 _ (Or.inr hp)
  have hb:cost io q M v≤h-i:=(cost_props _ _ _ _).2 _ (Or.inr hq)
  exact ⟨u,v,(charge_tri_iff _ _ _).mpr ht,by omega⟩

def budgetRows (io:Bool) (p:Plan) (C c:Nat) : List (GilbertIntervalCharge.Row K) :=
  (read (table io p C) c).map (fun i=>(c,(i.lo:K)))

def allRows (io:Bool) (p:Plan) (C:Nat) : List (GilbertIntervalCharge.Row K) :=
  (List.range (C+1)).flatMap (budgetRows io p C)

theorem budgetRows_nodup (io:Bool) (p:Plan) (C c:Nat) (hc:c≤C) :
    (budgetRows (K:=K) io p C c).Nodup := by
  unfold budgetRows
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (row_pairwise (K:=K) io p C c hc).imp_of_mem
  intro i j hi hj hn he
  have a : (i.lo:K)=(j.lo:K) := congrArg Prod.snd he
  have gi:=row_good (K:=K) io p C c hc i hi
  have gj:=row_good (K:=K) io p C c hc j hj
  have hm:=left_mem i gi
  have hm':Mem j (i.lo:K):=by rw [a];exact left_mem j gj
  exact hn ⟨_,hm,hm'⟩

theorem budgetRows_label (io:Bool) (p:Plan) (C c:Nat)
    (r:GilbertIntervalCharge.Row K) (hr:r∈budgetRows io p C c) : r.1=c := by
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
  rfl

theorem flatMap_nodup {α β:Type}(L:List α)(f:α→List β)(h:L.Nodup)
    (hn:∀a∈L,(f a).Nodup)
    (hd:∀a∈L,∀b∈L,a≠b→∀x∈f a,∀y∈f b,x≠y):(L.flatMap f).Nodup:=by
  induction L with
  | nil=>simp
  | cons a L ih=>
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hn a (by simp),ih h.2 (fun b hb=>hn b (by simp[hb]))
      (fun b hb c hc=>hd b (by simp[hb]) c (by simp[hc])),?_⟩
    intro x hx y hy
    obtain ⟨b,hb,hy'⟩:=List.mem_flatMap.mp hy
    exact hd a (by simp) b (by simp[hb]) (fun he=>h.1 (by simpa [he] using hb)) x hx y hy'

theorem allRows_nodup (io:Bool) (p:Plan) (C:Nat) :
    (allRows (K:=K) io p C).Nodup := by
  unfold allRows
  apply flatMap_nodup _ _ List.nodup_range
  · intro c hc
    exact budgetRows_nodup _ _ _ _ (by have h:=List.mem_range.mp hc;omega)
  · intro a ha b hb hne x hx y hy he
    have h1:=budgetRows_label _ _ _ _ x hx
    have h2:=budgetRows_label _ _ _ _ y hy
    rw [he] at h1
    exact hne (h1.symm.trans h2)

theorem canonical_actual (io:Bool) (p:Plan) (C:Nat) :
    GilbertIntervalCharge.Table (cost io p (C+1)) (C+1) (allRows (K:=K) io p C) := by
  constructor
  · exact allRows_nodup _ _ _
  · intro r hr
    obtain ⟨c,hc,hrc⟩:=List.mem_flatMap.mp hr
    have hc':c<C+1:=List.mem_range.mp hc
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hrc
    apply band_start hc' (row_pairwise _ _ _ _ (by omega)) (row_good _ _ _ _ (by omega)) _ i hi
    intro x
    rw [table_correct _ _ _ _ (by omega),cost_iff _ _ _ _ _ hc']
    exact ⟨fun h=>⟨feasible_nonneg _ _ _ _ h,h⟩,fun h=>h.2⟩
  · intro c hc x hx hcost
    have hf:Feasible io p c x:=(cost_iff _ _ _ _ _ hc).mp hcost
    obtain ⟨i,hi,hm⟩:=(table_correct io p C c (by omega) x).mpr hf
    refine ⟨(i.lo:K),List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,List.mem_map.mpr ⟨i,hi,rfl⟩⟩,?_⟩
    intro t ht
    have hiT:Mem i t:=by
      unfold Mem at *
      unfold GilbertIntervalCharge.Between at ht
      grind
    exact (cost_iff _ _ _ _ _ hc).mpr ((table_correct io p C c (by omega) t).mp ⟨i,hi,hiT⟩)

def leaves : Plan→Nat
  | .leaf _=>1
  | .par p q=>leaves p+leaves q
  | .ser p q=>leaves p+leaves q

theorem actual_built (io:Bool) (p:Plan) (C:Nat) :
    GilbertIntervalCharge.Built (C+1) (leaves p) (cost io p (C+1)) (allRows (K:=K) io p C) := by
  induction p with
  | leaf w =>
    apply GilbertIntervalCharge.Built.leaf (canonical_actual _ _ _)
    intro r hr s hs he
    obtain ⟨c,hc,hrc⟩:=List.mem_flatMap.mp hr
    obtain ⟨d,hd,hsd⟩:=List.mem_flatMap.mp hs
    have h1:=budgetRows_label _ _ _ _ r hrc
    have h2:=budgetRows_label _ _ _ _ s hsd
    have hcd:c=d:=h1.symm.trans (he.trans h2)
    rw [←hcd] at hsd
    have hc':c≤C:=by have hh:=List.mem_range.mp hc;omega
    unfold budgetRows at hrc hsd
    rw [row_leaf _ _ _ _ hc'] at hrc hsd
    simp at hrc hsd
    exact hrc.trans hsd.symm
  | par p q hp hq =>
    exact GilbertIntervalCharge.Built.parallel hp hq (canonical_actual _ _ _) (cost_par _ _ _ _)
  | ser p q hp hq =>
    exact GilbertIntervalCharge.Built.series hp hq (canonical_actual _ _ _)
      (cost_ser_rule _ _ _ _) (cost_ser_realize _ _ _ _)

theorem actual_table_count (io:Bool) (p:Plan) (C:Nat) :
    (allRows (K:=K) io p C).length≤leaves p*(C+1) :=
  (GilbertIntervalCharge.table_bound (actual_built (K:=K) io p C)).2

theorem flatMap_length_sum {α β:Type}(L:List α)(f:α→List β):
    (L.flatMap f).length=(L.map (fun a=>(f a).length)).sum := by
  induction L with
  | nil=>rfl
  | cons a L ih=>simp [List.flatMap_cons,ih]

theorem actual_records_eq (io:Bool) (p:Plan) (C:Nat) :
    (allRows (K:=K) io p C).length =
    ((List.range (C+1)).map (fun c=>(read (table io p C) c).length)).sum := by
  unfold allRows
  rw [flatMap_length_sum]
  simp [budgetRows]

theorem literal_record_bound (io:Bool) (p:Plan) (C:Nat)
    (_field : K) :
    ((List.range (C+1)).map (fun c=>(read (table io p C) c).length)).sum
       ≤ leaves p*(C+1) := by
  rw [←actual_records_eq (K:=K)]
  exact actual_table_count _ _ _

#print axioms literal_record_bound
#print axioms actual_table_count
#print axioms canonical_actual
#print axioms row_pairwise
#print axioms cost_par
#print axioms cost_ser_rule
#print axioms cost_ser_realize
#print axioms band_start
end GilbertIntervalConnection

