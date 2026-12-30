import ACSKTies
namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

lemma take_record_suffix {T : Type*} {k : ℕ} (pre : List (ACSK.Group T)) (suf : List (ACSK.Group T))
    {zs : List (ACSK.Group T × List T)} (hr : ValidRecord k (pre++suf) zs) :
    ∃ ps ss, zs=ps++ss ∧ ps.map Prod.fst=pre ∧ ValidRecord k suf ss := by
  induction pre generalizing zs with
  | nil => exact ⟨[],zs,rfl,rfl,hr⟩
  | cons a pre ih =>
    obtain ⟨ys,ts,rfl,hv⟩ := valid_pop hr
    obtain ⟨ps,ss,rfl,hm,ht⟩ := ih hv
    exact ⟨(a,ys)::ps,ss,rfl,by simp [hm],ht⟩

lemma recordFills_append_mem {T : Type*} {k : ℕ} {d : ℝ} (pre : List (ACSK.Group T × List T))
    {zs : List (ACSK.Group T × List T)} {f : Fill T} (hf : f∈recordFills k d zs) :
    f∈recordFills k d (pre++zs) := by
  induction pre with
  | nil => exact hf
  | cons a pre ih =>
    cases he : pre++zs with
    | nil => rw [he] at ih; simp [recordFills] at ih
    | cons b bs =>
      rw [he] at ih
      rw [List.cons_append,he]
      exact List.mem_append_right _ ih 

lemma selected_emit_mem {T : Type*} {k : ℕ} {d : ℝ} (pre : List (ACSK.Group T))
    (g h : ACSK.Group T) (tail : List (ACSK.Group T)) {zs : List (ACSK.Group T × List T)}
    {j : T} {mark : ACSK.Group T → Prop} (hr : ValidRecord k (pre++g::h::tail) zs)
    (hm : recordsGood mark (fun _ => allP (fun x => x=j)) zs)
    (hg : mark g) (hc : copies k g=1) :
    (⟨g.vertex,j,newWeight k d g (h::tail)⟩ : Fill T) ∈ recordFills k d zs := by
  obtain ⟨ps,ss,rfl,_,hs⟩ := take_record_suffix pre _ hr
  cases hs with
  | cons _ _ _ ys ts hl _ ht =>
    have hj := hm (g,ys) (by simp) hg
    cases ys with
    | nil => simp [hc] at hl
    | cons y ys =>
      have he : y=j := hj y (by simp)
      subst y
      apply recordFills_append_mem ps
      rw [recordFills_cons ht]
      apply List.mem_append_left
      simp [emit]

lemma fillW_of_mem {T : Type*} [DecidableEq T] (es : List (Fill T)) (f : Fill T)
    (hf : f∈es) (hn : ∀ e∈es, 0≤e.weight) : f.weight≤fillW es f.src f.dst := by
  have hnon (xs : List (Fill T)) (hp : ∀ e∈xs,0≤e.weight) : 0≤ fillW xs f.src f.dst := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> first | exact hp e he | exact le_rfl
  induction es with
  | nil => simp at hf
  | cons a as ih =>
    obtain rfl|hf := List.mem_cons.mp hf
    · have hh := hnon as (fun e he => hn e (by simp [he])); simpa [fillW] using hh
    · have hi := ih hf (fun e he => hn e (by simp [he]))
      unfold fillW
      simp only [List.map_cons,List.sum_cons]
      apply le_add_of_nonneg_of_le _ hi
      split_ifs <;> first | exact hn a (by simp) | exact le_rfl

def vgAt {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (z : List (ACSK.Group (V N P) × List (V N P)))
    (y : V N P) : ACSK.Group (V N P) :=
  ⟨y,(postU hN M z).weight .v y,(postU hN M z).count .v y⟩

lemma vg_mem {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (z : List (ACSK.Group (V N P) × List (V N P)))
    (y : V N P) (hy : 0<(postU hN M z).weight .v y) : vgAt hN M z y ∈ vGS hN M z := by
  exact List.mem_map.mpr ⟨y,(neigh_mem _ _ _).mpr hy,rfl⟩

lemma anchor_suffix_mass {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z ∈ starRecord k (uGS N q k P hN M))
    {g : ACSK.Group (V N P)} {pre tail : List (ACSK.Group (V N P))}
    (hs : vGS hN M z.1=pre++g::tail) (hw : g.weight<1) : 3*(k:ℝ)≤total tail := by
  classical
  let A (i : Fin (3*k)) := vgAt hN M z.1 (anchorV hN i)
  have hA (i : Fin (3*k)) : (A i).weight=1 := (postU_anchor hN M hz i).1
  have hm (i : Fin (3*k)) : A i ∈ vGS hN M z.1 :=
    vg_mem _ _ _ _ (by rw [(postU_anchor hN M hz i).1];norm_num)
  have ho : (vGS hN M z.1).Pairwise (fun a b => a.weight≤b.weight) := actual_order _ _
  rw [hs,List.pairwise_append] at ho
  have hat (i : Fin (3*k)) : A i∈tail := by
    have hh := hm i
    rw [hs,List.mem_append,List.mem_cons] at hh
    rcases hh with hp|he|ht
    · have hh := ho.2.2 (A i) hp g (by simp); linarith [hA i]
    · exact False.elim (by have h := hA i; rw [he] at h; linarith)
    · exact ht
  have hn : (vGS hN M z.1).Pairwise (fun a b => a.vertex≠b.vertex) := actual_uniq _ _
  rw [hs,List.pairwise_append,List.pairwise_cons] at hn
  have hu : tail.Nodup := by
    apply List.Pairwise.imp (R:=fun a b : ACSK.Group (V N P) => a.vertex≠b.vertex) (S:=(·≠·)) _ hn.2.1.2
    intro a b h he;exact h (congrArg ACSK.Group.vertex he)
  have hinj : Function.Injective A := by
    intro i j hij
    have he := congrArg ACSK.Group.vertex hij
    simpa [A,vgAt,anchorV,Fin.ext_iff] using he
  have hh : ∑ x∈univ.image A, x.weight=3*(k:ℝ) := by
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    simp [hA]
  rw [←hh,show total tail=∑ x∈tail.toFinset,x.weight by rw [List.sum_toFinset _ hu];rfl]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hat i)
  · intro x hx _
    have hx' : x∈vGS hN M z.1 := by rw [hs];simp [List.mem_toFinset.mp hx]
    exact (actual_positive (postU hN M z.1) .v x hx').le

/-- Every one of the q marked sources in the actual v state contributes at
least 1/(6k) to its edge to the actual bridge, not to an abstract cut. -/
theorem actual_v_fill_lower {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M)
    (hk : 3≤k) (hq : q≤k) {z w : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z∈starRecord k (uGS N q k P hN M)) (hw : w∈starRecord k (vGS hN M z.1))
    (hm : recordsGood (realMarked hN) (fun _ => firstOnly .v) z.1)
    (hm' : recordsGood (realMarked hN) (fun _ => allP (fun x => x=bridgeV hN)) w.1)
    (i : Fin q) :
    1/(6*(k:ℝ)) ≤ fillW (recordFills k (total (vGS hN M z.1)) w.1)
        (excV N q k P hN i) (bridgeV hN) := by
  let g := vgAt hN M z.1 (excV N q k P hN i)
  have hu := actual_exceptional_singletons hN M (by omega) hz hm i
  have hk' : (3:ℝ)≤k := by exact_mod_cast hk
  have hk0 : 0<(k:ℝ) := by linarith
  have hq' : (q:ℝ)≤k := by exact_mod_cast hq
  have hsmall : (q:ℝ)/(2*(k:ℝ))≤1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hlow : 1/(2*(k:ℝ)) ≤ g.weight := by
    calc
      _ = (1/2)/(k:ℝ) := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right (by linarith : (1:ℝ)/2≤1-(q:ℝ)/(2*(k:ℝ))) hk0.le).trans hu.2.1
  have hg : g∈vGS hN M z.1 := vg_mem _ _ _ _ ((by positivity : 0<1/(2*(k:ℝ))).trans_le hlow)
  obtain ⟨pre,tail,hs⟩ := List.mem_iff_append.mp hg
  have hwm : g.weight<1 := hu.2.2.trans (by unfold weak;apply (div_lt_one₀ (by positivity)).2;linarith)
  have ht := anchor_suffix_mass hN M hz hs hwm
  have hne : tail≠[] := by rintro rfl; simp [total] at ht;linarith
  obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil hne
  have hr := starRecord_support k _ w hw
  have hc : copies k g=1 := by simp [g,vgAt,copies,hu.1,Nat.min_eq_left (show 1≤k by omega)]
  have hmem := selected_emit_mem (d:=total (vGS hN M z.1)) pre g a as (hs ▸ hr) hm' ⟨i,rfl⟩ hc
  have hd := v_degree_lower hN M hz
  have hd' := actual_v_mass hN M hM (by omega) hq hz
  have hpos : 0<total (vGS hN M z.1) := by linarith
  have hratio : 1/3 ≤ total (a::as)/total (vGS hN M z.1) := (le_div_iff₀ hpos).2 (by linarith)
  have hn := fills_nonneg k _ hr (fun b hb => (actual_positive (postU hN M z.1) .v b hb).le) hpos.le
  have he := fillW_of_mem _ _ hmem hn
  apply le_trans _ he
  change _ ≤ newWeight k _ g (a::as)
  rw [newWeight,hc,Nat.cast_one,div_one,mul_div_assoc]
  calc
    _ = (1/(2*(k:ℝ)))*(1/3) := by ring
    _ ≤ _ := mul_le_mul hlow hratio (by norm_num) ((by positivity : 0≤1/(2*(k:ℝ))).trans hlow)

#print axioms actual_v_fill_lower
end
end ACSKGraph
