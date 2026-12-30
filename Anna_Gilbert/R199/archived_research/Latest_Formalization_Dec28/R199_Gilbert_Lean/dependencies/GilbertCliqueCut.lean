import Std
namespace GilbertCliqueCut
structure Inst where
  k : Nat
  m : Nat
  u : Nat
  hk : 2 ≤ k
  hm : 1 ≤ m
  col : Fin u → Fin k
  a : Fin k × Fin k → Nat → Fin u
  b : Fin k × Fin k → Nat → Fin u
  ha : ∀ g r, col (a g r) = g.1
  hb : ∀ g r, col (b g r) = g.2
abbrev Pair (I : Inst) := Fin I.k × Fin I.k
abbrev Gad (I : Inst) := Pair I × Fin (I.k+1)
def Inst.Clique (I : Inst) : Prop :=
  ∃ x : Fin I.k → Fin I.u, ∀ i j, i < j → ∃ r, 1 ≤ r ∧ r ≤ I.m ∧ I.a (i,j) r = x i ∧ I.b (i,j) r = x j
def Inst.A (I : Inst) : Nat := I.m*I.m+2*I.m+1
def Inst.ell (I : Inst) : Nat := I.m+I.A+4
def allPairs (I : Inst) : List (Pair I) :=
  (List.finRange I.k).flatMap fun i => ((List.finRange I.k).filter (fun j => i < j)).map fun j => (i,j)
def allGads (I : Inst) : List (Gad I) :=
  (allPairs I).flatMap fun p => (List.finRange (I.k+1)).map fun c => (p,c)
def Inst.K (I : Inst) : Nat := 2*(allGads I).length+I.k
theorem mem_allPairs {I : Inst} {p : Pair I} : p ∈ allPairs I ↔ p.1 < p.2 := by
  simp [allPairs,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨i,j,h,hij⟩
    cases hij
    exact h
  · intro h
    exact ⟨p.1,p.2,h,rfl⟩
theorem mem_allGads {I : Inst} {g : Gad I} : g ∈ allGads I ↔ g.1.1 < g.1.2 := by
  unfold allGads
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p,h,hp⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    exact mem_allPairs.mp h
  · intro h
    exact ⟨g.1,mem_allPairs.mpr h,List.mem_map.mpr ⟨g.2,List.mem_finRange _,rfl⟩⟩
theorem nodup_map {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.imp fun hn he => hn (hf _ _ he)
theorem nodup_flatMap {α β : Type} (f : α → List β) {l : List α} (h : l.Nodup)
    (hn : ∀ a, a ∈ l → (f a).Nodup)
    (hd : ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ z, z ∈ f a → z ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.nodup_append]
    have hh := List.nodup_cons.mp h
    refine ⟨hn a (by simp), ih hh.2 (fun b hb => hn b (by simp [hb]))
      (fun b c hb hc hbc => hd b c (by simp [hb]) (by simp [hc]) hbc), ?_⟩
    intro z hz w hw he
    subst w
    obtain ⟨b,hb,hzb⟩ := List.mem_flatMap.mp hw
    exact hd a b (by simp) (by simp [hb]) (fun e => hh.1 (e ▸ hb)) z hz hzb
theorem allPairs_nodup (I : Inst) : (allPairs I).Nodup := by
  unfold allPairs
  apply nodup_flatMap _ (List.nodup_finRange _)
  · intro i _
    apply nodup_map
    · intro a b h
      exact congrArg Prod.snd h
    · exact List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  · intro a b _ _ h z ha hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j',_,he⟩ := List.mem_map.mp hb
    exact h (congrArg Prod.fst he).symm
theorem allGads_nodup (I : Inst) : (allGads I).Nodup := by
  unfold allGads
  apply nodup_flatMap _ (allPairs_nodup I)
  · intro p _
    exact nodup_map _ (fun a b h => congrArg Prod.snd h) (List.nodup_finRange _)
  · intro a b _ _ h z ha hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j',_,he⟩ := List.mem_map.mp hb
    exact h (congrArg Prod.fst he).symm
inductive Pt (I : Inst)
| S | T | c (g : Gad I) (i : Nat) | x (u : Fin I.u)
deriving DecidableEq
inductive HE (I : Inst)
| start (g : Gad I) | fin (g : Gad I) | byp (g : Gad I) (r : Fin I.m)
| jump (g : Gad I) (j : Fin (I.m+1)) | enda (g : Gad I) (r : Fin I.m) | endb (g : Gad I) (r : Fin I.m)
deriving DecidableEq
def HE.gad {I : Inst} : HE I → Gad I
| .start g | .fin g | .byp g _ | .jump g _ | .enda g _ | .endb g _ => g
def src {I : Inst} : HE I → Pt I
| .start _ => .S
| .fin g => .c g (2*I.m+1)
| .byp g r => .c g r
| .jump g j => .c g j
| .enda g r | .endb g r => .c g (I.m+1+r)
def dst {I : Inst} : HE I → Pt I
| .start g => .c g 0
| .fin _ => .T
| .byp g r => .c g (r+1)
| .jump g j => .c g (I.m+1+j)
| .enda g r => .x (I.a g.1 (r+1))
| .endb g r => .x (I.b g.1 (r+1))
def len {I : Inst} : HE I → Nat
| .start _ | .fin _ => 2
| .byp _ r => r+2
| .jump _ _ => I.A
| .enda _ r | .endb _ r => I.A-1-2*r
theorem two_le_len {I : Inst} (e : HE I) : 2 ≤ len e := by
  have hm := I.hm
  have h0 : I.m ≤ I.m*I.m := Nat.le_mul_of_pos_left _ hm
  cases e <;> simp only [len,Inst.A] <;> try omega
  all_goals rename_i g r; have := r.isLt; omega
inductive V (I : Inst)
| main (p : Pt I) | inner (e : HE I) (c : Fin (I.K+1)) (i : Nat)
deriving DecidableEq
inductive E (I : Inst)
| ce (g : Gad I) (i : Nat) | xe (u : Fin I.u) | hard (e : HE I) (c : Fin (I.K+1)) (i : Nat)
deriving DecidableEq
def track {I : Inst} (e : HE I) (c : Fin (I.K+1)) (i : Nat) : V I :=
  if i = 0 then .main (src e) else if i = len e then .main (dst e) else .inner e c i
def esrc {I : Inst} : E I → V I
| .ce g i => .main (.c g i)
| .xe u => .main (.x u)
| .hard e c i => track e c i
def edst {I : Inst} : E I → V I
| .ce g i => .main (.c g (i+1))
| .xe _ => .main .T
| .hard e c i => track e c (i+1)
def valid {I : Inst} : E I → Prop
| .ce g i => g ∈ allGads I ∧ i ≤ 2*I.m
| .xe _ => True
| .hard e _ i => e.gad ∈ allGads I ∧ i < len e
inductive Reach {I : Inst} (F : List (E I)) : V I → V I → Nat → Prop
| nil (u) : Reach F u u 0
| step {u v n} (e : E I) : Reach F u (esrc e) n → valid e → e ∉ F → v = edst e → Reach F u v (n+1)
| back {u v n} (e : E I) : Reach F u (edst e) n → valid e → e ∉ F → v = esrc e → Reach F u v (n+1)
def Cut {I : Inst} (F : List (E I)) : Prop :=
  F.length ≤ I.K ∧ ∀ n, Reach F (.main .S) (.main .T) n → I.ell < n
theorem reach_track {I : Inst} {F : List (E I)} {u : V I} {n : Nat}
    (e : HE I) (c : Fin (I.K+1)) (hg : e.gad ∈ allGads I) (hF : ∀ i, E.hard e c i ∉ F)
    (h : Reach F u (.main (src e)) n) : Reach F u (.main (dst e)) (n+len e) := by
  have hh : ∀ i, i ≤ len e → Reach F u (track e c i) (n+i) := by
    intro i
    induction i with
    | zero => intro _; simpa [track] using h
    | succ i ih =>
      intro hi
      exact Reach.step (.hard e c i) (ih (by omega)) ⟨hg,by omega⟩ (hF i) rfl
  have hl := two_le_len e
  simpa [track,show len e ≠ 0 by omega] using hh (len e) (by omega)
theorem reach_hard {I : Inst} {F : List (E I)} {u : V I} {n : Nat}
    (e : HE I) (hg : e.gad ∈ allGads I) (hK : F.length ≤ I.K)
    (h : Reach F u (.main (src e)) n) : Reach F u (.main (dst e)) (n+len e) := by
  classical
  have hc : ∃ c : Fin (I.K+1), ∀ i, E.hard e c i ∉ F := by
    apply Classical.byContradiction
    intro hn
    have hbad : ∀ c : Fin (I.K+1), ∃ i, E.hard e c i ∈ F := by
      intro c
      apply Classical.byContradiction
      intro hh
      exact hn ⟨c,fun i hi => hh ⟨i,hi⟩⟩
    let pick := fun c => Classical.choose (hbad c)
    let l := (List.finRange (I.K+1)).map fun c => E.hard e c (pick c)
    have hn : l.Nodup := nodup_map _ (by intro a b h; cases h; rfl) (List.nodup_finRange _)
    have hs : l ⊆ F := by
      intro z hz
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
      exact Classical.choose_spec (hbad c)
    have := hn.length_le_of_subset hs
    simp [l] at this
    omega
  obtain ⟨c,hc⟩ := hc
  exact reach_track e c hg hc h
theorem reach_chain {I : Inst} {F : List (E I)} {u : V I} {n p : Nat}
    (g : Gad I) (hg : g ∈ allGads I) (d : Nat) (hd : p+d ≤ 2*I.m+1)
    (hF : ∀ i, p ≤ i → i < p+d → E.ce g i ∉ F)
    (h : Reach F u (.main (.c g p)) n) : Reach F u (.main (.c g (p+d))) (n+d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    exact Reach.step (.ce g (p+d)) (ih (by omega) (fun i hi hj => hF i hi (by omega)))
      ⟨hg,by omega⟩ (hF _ (by omega) (by omega)) (by simp [edst]; omega)
def Short {I : Inst} (F : List (E I)) (v : Pt I) (n : Nat) : Prop :=
  ∃ d, d ≤ n ∧ Reach F (.main .S) (.main v) d
theorem short_mono {I : Inst} {F : List (E I)} {v : Pt I} {n n' : Nat}
    (h : Short F v n) (hn : n ≤ n') : Short F v n' := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,by omega,h⟩
theorem short_hard {I : Inst} {F : List (E I)} {n : Nat} (e : HE I)
    (hg : e.gad ∈ allGads I) (hK : F.length ≤ I.K) (h : Short F (src e) n) :
    Short F (dst e) (n+len e) := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d+len e,by omega,reach_hard e hg hK h⟩
theorem short_chain {I : Inst} {F : List (E I)} {n p : Nat}
    (g : Gad I) (hg : g ∈ allGads I) (d : Nat) (hd : p+d ≤ 2*I.m+1)
    (hF : ∀ i, p ≤ i → i < p+d → E.ce g i ∉ F)
    (h : Short F (.c g p) n) : Short F (.c g (p+d)) (n+d) := by
  obtain ⟨d',hd',h⟩ := h
  exact ⟨d'+d,by omega,reach_chain g hg d hd hF h⟩
theorem short_xe {I : Inst} {F : List (E I)} {n : Nat} (u : Fin I.u)
    (hF : E.xe u ∉ F) (h : Short F (.x u) n) : Short F .T (n+1) := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d+1,by omega,Reach.step (.xe u) h trivial hF rfl⟩
theorem no_short {I : Inst} {F : List (E I)} (h : Cut F) (h' : Short F .T I.ell) : False := by
  obtain ⟨n,hn,h'⟩ := h'
  have := h.2 n h'
  omega
theorem start_reach {I : Inst} {F : List (E I)} (g : Gad I) (hg : g ∈ allGads I) (h : Cut F) :
    Short F (.c g 0) 2 := short_hard (.start g) hg h.1 ⟨0,by omega,Reach.nil _⟩
theorem cut_first {I : Inst} {F : List (E I)} (g : Gad I) (hg : g ∈ allGads I) (h : Cut F) :
    ∃ i, i < I.m ∧ E.ce g i ∈ F := by
  classical
  apply Classical.byContradiction
  intro hn
  have h1 := short_chain g hg I.m (p:=0) (by omega)
    (fun i _ hi hF => hn ⟨i,by omega,hF⟩) (start_reach g hg h)
  simp only [Nat.zero_add] at h1
  have h2 := short_hard (.jump g ⟨I.m,by omega⟩) hg h.1 h1
  have h3 : Short F (.c g (2*I.m+1)) (2+I.m+I.A) := by
    simpa [dst,len,show I.m+1+I.m=2*I.m+1 by omega] using h2
  have h4 := short_hard (.fin g) hg h.1 h3
  exact no_short h (short_mono h4 (by simp [Inst.ell,len]; omega))
theorem cut_second {I : Inst} {F : List (E I)} (g : Gad I) (hg : g ∈ allGads I) (h : Cut F) :
    ∃ i, I.m ≤ i ∧ i ≤ 2*I.m ∧ E.ce g i ∈ F := by
  classical
  apply Classical.byContradiction
  intro hn
  have h1 : ∀ q, q ≤ I.m → Short F (.c g q) (2+q*(I.m+1)) := by
    intro q
    induction q with
    | zero => intro _; simpa using start_reach g hg h
    | succ q ih =>
      intro hq
      have h2 := short_hard (.byp g ⟨q,by omega⟩) hg h.1 (ih (by omega))
      apply short_mono h2
      simp [len,Nat.succ_mul]
      omega
  have h2 := short_chain g hg (I.m+1) (p:=I.m) (by omega)
    (fun i hi hj hF => hn ⟨i,hi,by omega,hF⟩) (h1 I.m (by omega))
  have h3 : Short F (.c g (2*I.m+1)) (2+I.m*(I.m+1)+(I.m+1)) := by
    simpa [show I.m+(I.m+1)=2*I.m+1 by omega] using h2
  apply no_short h
  apply short_mono (short_hard (.fin g) hg h.1 h3)
  simp [len,Inst.ell,Inst.A,Nat.mul_add]
  omega
theorem select_edge {I : Inst} {F : List (E I)} (g : Gad I) (hg : g ∈ allGads I) (h : Cut F)
    (h2 : ∀ i j l, E.ce g i ∈ F → E.ce g j ∈ F → E.ce g l ∈ F → i=j ∨ i=l ∨ j=l) :
    ∃ r, 1 ≤ r ∧ r ≤ I.m ∧ E.xe (I.a g.1 r) ∈ F ∧ E.xe (I.b g.1 r) ∈ F := by
  obtain ⟨i,hi,hiF⟩ := cut_first g hg h
  obtain ⟨j,hj,hj',hjF⟩ := cut_second g hg h
  have only : ∀ l, E.ce g l ∈ F → l=i ∨ l=j := by
    intro l hl
    rcases h2 i j l hiF hjF hl with he|he|he <;> omega
  have hs := short_chain g hg i (p:=0) (by omega)
    (fun l _ hl hF => by rcases only l hF with he|he <;> omega) (start_reach g hg h)
  simp only [Nat.zero_add] at hs
  have hji : I.m+1+i ≤ j := by
    apply Classical.byContradiction
    intro hn
    have h1 := short_hard (.jump g ⟨i,by omega⟩) hg h.1 hs
    have h2 := short_chain g hg (I.m-i) (p:=I.m+1+i) (by omega)
      (fun l hl _ hF => by rcases only l hF with he|he <;> omega) h1
    have h3 : Short F (.c g (2*I.m+1)) (2+i+I.A+(I.m-i)) := by
      simpa [dst,len,show I.m+1+i+(I.m-i)=2*I.m+1 by omega] using h2
    exact no_short h (short_mono (short_hard (.fin g) hg h.1 h3) (by simp [len,Inst.ell]; omega))
  have h1 := short_hard (.byp g ⟨i,hi⟩) hg h.1 hs
  have h3 := short_chain g hg I.m (p:=i+1) (by omega)
    (fun l hl hl' hF => by rcases only l hF with he|he <;> omega) h1
  have h4 : Short F (.c g (I.m+1+i)) (2+i+(i+2)+I.m) := by
    simpa [dst,len,show i+1+I.m=I.m+1+i by omega] using h3
  have hA := I.hm
  have hM : I.m ≤ I.m*I.m := Nat.le_mul_of_pos_left _ hA
  refine ⟨i+1,by omega,by omega,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    exact no_short h (short_mono (short_xe _ hn (short_hard (.enda g ⟨i,hi⟩) hg h.1 h4)) (by simp [len,Inst.ell,Inst.A]; omega))
  · apply Classical.byContradiction
    intro hn
    exact no_short h (short_mono (short_xe _ hn (short_hard (.endb g ⟨i,hi⟩) hg h.1 h4)) (by simp [len,Inst.ell,Inst.A]; omega))
noncomputable def firstCut {I : Inst} {F : List (E I)} (h : Cut F) (g : Gad I) : Nat :=
  if hg : g ∈ allGads I then Classical.choose (cut_first g hg h) else 0
noncomputable def secondCut {I : Inst} {F : List (E I)} (h : Cut F) (g : Gad I) : Nat :=
  if hg : g ∈ allGads I then Classical.choose (cut_second g hg h) else 0
theorem first_spec {I : Inst} {F : List (E I)} (h : Cut F) {g : Gad I} (hg : g ∈ allGads I) :
    firstCut h g < I.m ∧ E.ce g (firstCut h g) ∈ F := by
  simpa [firstCut,hg] using Classical.choose_spec (cut_first g hg h)
theorem second_spec {I : Inst} {F : List (E I)} (h : Cut F) {g : Gad I} (hg : g ∈ allGads I) :
    I.m ≤ secondCut h g ∧ secondCut h g ≤ 2*I.m ∧ E.ce g (secondCut h g) ∈ F := by
  simpa [secondCut,hg] using Classical.choose_spec (cut_second g hg h)
noncomputable def baseline {I : Inst} {F : List (E I)} (h : Cut F) : List (E I) :=
  (allGads I).map (fun g => E.ce g (firstCut h g)) ++ (allGads I).map (fun g => E.ce g (secondCut h g))
theorem baseline_len {I : Inst} {F : List (E I)} (h : Cut F) :
    (baseline h).length = 2*(allGads I).length := by simp [baseline]; omega
theorem baseline_sub {I : Inst} {F : List (E I)} (h : Cut F) : baseline h ⊆ F := by
  intro e he
  simp only [baseline,List.mem_append,List.mem_map] at he
  rcases he with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
  · exact (first_spec h hg).2
  · exact (second_spec h hg).2.2
theorem baseline_nodup {I : Inst} {F : List (E I)} (h : Cut F) : (baseline h).Nodup := by
  unfold baseline
  rw [List.nodup_append]
  refine ⟨nodup_map _ (by intro a b he; cases he; rfl) (allGads_nodup I),
    nodup_map _ (by intro a b he; cases he; rfl) (allGads_nodup I),?_⟩
  intro e he e' he' hEq
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
  obtain ⟨g',hg',rfl⟩ := List.mem_map.mp he'
  injection hEq with hgEq hiEq
  subst g'
  have h1 := (first_spec h hg).1
  have h2 := (second_spec h hg).1
  omega
theorem baseline_is_chain {I : Inst} {F : List (E I)} (h : Cut F) {e : E I}
    (he : e ∈ baseline h) : ∃ g i, e = E.ce g i := by
  simp only [baseline,List.mem_append,List.mem_map] at he
  rcases he with ⟨g,_,rfl⟩|⟨g,_,rfl⟩ <;> exact ⟨_,_,rfl⟩
theorem good_copy {I : Inst} {F : List (E I)} (h : Cut F) (p : Pair I) (_hp : p.1 < p.2) :
    ∃ c : Fin (I.k+1), ∀ l, E.ce (p,c) l ∈ F → l=firstCut h (p,c) ∨ l=secondCut h (p,c) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hbad : ∀ c : Fin (I.k+1), ∃ l, E.ce (p,c) l ∈ F ∧ l ≠ firstCut h (p,c) ∧ l ≠ secondCut h (p,c) := by
    intro c
    apply Classical.byContradiction
    intro hh
    apply hn
    refine ⟨c,?_⟩
    intro l hl
    apply Classical.byContradiction
    intro hnot
    exact hh ⟨l,hl,fun e => hnot (Or.inl e),fun e => hnot (Or.inr e)⟩
  let extra := (List.finRange (I.k+1)).map fun c => E.ce (p,c) (Classical.choose (hbad c))
  have hx : extra ⊆ F := by
    intro e he
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
    exact (Classical.choose_spec (hbad c)).1
  have hnd : extra.Nodup := nodup_map _ (by intro a b he; cases he; rfl) (List.nodup_finRange _)
  have hd : (baseline h ++ extra).Nodup := by
    rw [List.nodup_append]
    refine ⟨baseline_nodup h,hnd,?_⟩
    intro e he e' he' hEq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he'
    subst e
    simp only [baseline,List.mem_append,List.mem_map] at he
    have hspec := (Classical.choose_spec (hbad c)).2
    rcases he with ⟨g,_,hg⟩|⟨g,_,hg⟩
    · injection hg with hg1 hg2
      rw [hg1] at hg2
      exact hspec.1 hg2.symm
    · injection hg with hg1 hg2
      rw [hg1] at hg2
      exact hspec.2 hg2.symm
  have hsub : baseline h ++ extra ⊆ F := by
    intro e he
    rcases List.mem_append.mp he with he|he
    · exact baseline_sub h he
    · exact hx he
  have hlen := hd.length_le_of_subset hsub
  simp only [List.length_append,baseline_len] at hlen
  have he : extra.length = I.k+1 := by simp [extra]
  have hK := h.1
  unfold Inst.K at hK
  omega
theorem good_pair {I : Inst} {F : List (E I)} (h : Cut F) (p : Pair I) (hp : p.1 < p.2) :
    ∃ r, 1 ≤ r ∧ r ≤ I.m ∧ E.xe (I.a p r) ∈ F ∧ E.xe (I.b p r) ∈ F := by
  obtain ⟨c,hc⟩ := good_copy h p hp
  apply select_edge (p,c) (mem_allGads.mpr hp) h
  intro i j l hi hj hl
  rcases hc i hi with hi1|hi1 <;> rcases hc j hj with hj1|hj1 <;> rcases hc l hl with hl1|hl1 <;> omega
theorem represented {I : Inst} {F : List (E I)} (h : Cut F) (i : Fin I.k) :
    ∃ u, I.col u = i ∧ E.xe u ∈ F := by
  have hk := I.hk
  by_cases hi : i.val=0
  · let j : Fin I.k := ⟨1,by omega⟩
    have hij : i < j := by show i.val < 1; omega
    obtain ⟨r,_,_,hr,_⟩ := good_pair h (i,j) hij
    exact ⟨I.a (i,j) r,I.ha _ _,hr⟩
  · let j : Fin I.k := ⟨0,by omega⟩
    have hij : j < i := by show 0 < i.val; omega
    obtain ⟨r,_,_,_,hr⟩ := good_pair h (j,i) hij
    exact ⟨I.b (j,i) r,I.hb _ _,hr⟩
theorem clique_of_cut {I : Inst} {F : List (E I)} (h : Cut F) : I.Clique := by
  classical
  let y : Fin I.k → Fin I.u := fun i => Classical.choose (represented h i)
  have hy (i : Fin I.k) : I.col (y i)=i ∧ E.xe (y i) ∈ F := Classical.choose_spec (represented h i)
  let verts := (List.finRange I.k).map fun i => E.xe (y i)
  have hv : verts ⊆ F := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact (hy i).2
  have hn : verts.Nodup := nodup_map _ (by
    intro i j he
    have he' : y i = y j := by injection he
    rw [← (hy i).1,← (hy j).1,he']) (List.nodup_finRange _)
  have hb : (baseline h ++ verts).Nodup := by
    rw [List.nodup_append]
    refine ⟨baseline_nodup h,hn,?_⟩
    intro e he e' he' hEq
    obtain ⟨g,i,rfl⟩ := baseline_is_chain h he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he'
    contradiction
  have hsub : baseline h ++ verts ⊆ F := by
    intro e he
    rcases List.mem_append.mp he with he|he
    · exact baseline_sub h he
    · exact hv he
  have hlen : (baseline h ++ verts).length = I.K := by simp [baseline_len,verts,Inst.K]
  have uniq (u : Fin I.u) (hu : E.xe u ∈ F) : u=y (I.col u) := by
    apply Classical.byContradiction
    intro hnu
    have hn : E.xe u ∉ baseline h ++ verts := by
      intro he
      rcases List.mem_append.mp he with he|he
      · obtain ⟨g,i,hg⟩ := baseline_is_chain h he
        contradiction
      · obtain ⟨i,_,hi⟩ := List.mem_map.mp he
        have h' : y i=u := by injection hi
        have hc := (hy i).1
        rw [h'] at hc
        exact hnu (hc.symm ▸ h'.symm)
    have hn' : (E.xe u :: (baseline h ++ verts)).Nodup := List.nodup_cons.mpr ⟨hn,hb⟩
    have hs : (E.xe u :: (baseline h ++ verts)) ⊆ F := by
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact hu
      · exact hsub he
    have hbig := hn'.length_le_of_subset hs
    simp only [List.length_cons,hlen] at hbig
    have := h.1
    omega
  refine ⟨y,fun i j hij => ?_⟩
  obtain ⟨r,hr,hr',ha,hb⟩ := good_pair h (i,j) hij
  refine ⟨r,hr,hr',?_,?_⟩
  · simpa [I.ha] using uniq _ ha
  · simpa [I.hb] using uniq _ hb
open Classical in
noncomputable def pot {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat) : Pt I → Int
| .S => 0
| .T => (I.ell : Int)+1
| .c g i => if i ≤ rho g then (i : Int)+2 else if i ≤ I.m+1+rho g then (i : Int)+rho g+3 else (I.A : Int)+2-I.m+i
| .x u => if ∃ i, x i=u then (I.ell : Int)-1 else I.ell
theorem pot_hard {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat)
    (hr : ∀ g, g ∈ allGads I → rho g < I.m)
    (ha : ∀ g, g ∈ allGads I → I.a g.1 (rho g+1)=x g.1.1)
    (hb : ∀ g, g ∈ allGads I → I.b g.1 (rho g+1)=x g.1.2)
    (e : HE I) (hg : e.gad ∈ allGads I) :
    pot x rho (dst e) ≤ pot x rho (src e)+len e ∧ pot x rho (src e) ≤ pot x rho (dst e)+len e := by
  have hm := I.hm
  have h0 : I.m ≤ I.m*I.m := Nat.le_mul_of_pos_left _ hm
  cases e with
  | start g =>
    have h := hr g hg
    simp only [src,dst,len,pot]
    split <;> omega
  | fin g =>
    have h := hr g hg
    simp only [src,dst,len,pot,Inst.ell,Inst.A]
    split <;> omega
  | byp g r =>
    have h := hr g hg
    have hh := r.isLt
    simp only [src,dst,len,pot,Inst.A]
    repeat' first | split | omega
  | jump g j =>
    have h := hr g hg
    have hh := j.isLt
    simp only [src,dst,len,pot,Inst.A]
    repeat' first | split | omega
  | enda g r =>
    have h := hr g hg
    have hh := r.isLt
    have hsel : r.val = rho g → ∃ i, x i = I.a g.1 (r.val+1) := by
      intro he
      exact ⟨g.1.1,by rw [he,ha g hg]⟩
    by_cases he : r.val = rho g
    · have hz := hsel he
      simp only [src,dst,len,pot,Inst.A,Inst.ell,if_pos hz]
      repeat' first | split | omega
    · simp only [src,dst,len,pot,Inst.A,Inst.ell]
      repeat' first | split | omega
  | endb g r =>
    have h := hr g hg
    have hh := r.isLt
    have hsel : r.val = rho g → ∃ i, x i = I.b g.1 (r.val+1) := by
      intro he
      exact ⟨g.1.2,by rw [he,hb g hg]⟩
    by_cases he : r.val = rho g
    · have hz := hsel he
      simp only [src,dst,len,pot,Inst.A,Inst.ell,if_pos hz]
      repeat' first | split | omega
    · simp only [src,dst,len,pot,Inst.A,Inst.ell]
      repeat' first | split | omega
noncomputable def potV {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat) : V I → Int
| .main u => pot x rho u
| .inner e _ i => min (pot x rho (src e)+(i : Int)) (pot x rho (dst e)+(len e : Int)-i)
theorem min_lip (a b : Int) (L i : Nat) :
    min (a+(i+1 : Nat)) (b+(L : Int)-(i+1 : Nat)) ≤ min (a+i) (b+(L : Int)-i)+1 ∧
    min (a+i) (b+(L : Int)-i) ≤ min (a+(i+1 : Nat)) (b+(L : Int)-(i+1 : Nat))+1 := by
  omega
theorem pot_track {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat)
    (e : HE I) (c : Fin (I.K+1)) (i : Nat) (_hi : i ≤ len e)
    (hh : pot x rho (dst e) ≤ pot x rho (src e)+len e ∧ pot x rho (src e) ≤ pot x rho (dst e)+len e) :
    potV x rho (track e c i) = min (pot x rho (src e)+i) (pot x rho (dst e)+(len e : Int)-i) := by
  have hl := two_le_len e
  unfold track
  split
  · rename_i he
    subst i
    simp [potV]
    omega
  · split
    · rename_i he
      subst i
      simp [potV]
      omega
    · rfl
theorem pot_chain {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat)
    (g : Gad I) (i : Nat) (h1 : i ≠ rho g) (h2 : i ≠ I.m+1+rho g) :
    pot x rho (.c g (i+1)) ≤ pot x rho (.c g i)+1 ∧
    pot x rho (.c g i) ≤ pot x rho (.c g (i+1))+1 := by
  simp only [pot]
  repeat' first | split | omega
noncomputable def cliqueCuts {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat) : List (E I) :=
  (allGads I).map (fun g => E.ce g (rho g)) ++
  (allGads I).map (fun g => E.ce g (I.m+1+rho g)) ++
  (List.finRange I.k).map (fun i => E.xe (x i))
theorem cliqueCuts_len {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat) :
    (cliqueCuts x rho).length = I.K := by simp [cliqueCuts,Inst.K]; omega
theorem pot_surviving {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat)
    (hr : ∀ g, g ∈ allGads I → rho g < I.m)
    (ha : ∀ g, g ∈ allGads I → I.a g.1 (rho g+1)=x g.1.1)
    (hb : ∀ g, g ∈ allGads I → I.b g.1 (rho g+1)=x g.1.2)
    (e : E I) (hv : valid e) (hu : e ∉ cliqueCuts x rho) :
    potV x rho (edst e) ≤ potV x rho (esrc e)+1 ∧ potV x rho (esrc e) ≤ potV x rho (edst e)+1 := by
  cases e with
  | ce g i =>
    have h1 : i ≠ rho g := by
      intro h
      apply hu
      simp only [cliqueCuts,List.mem_append,List.mem_map]
      exact Or.inl (Or.inl ⟨g,hv.1,by rw [h]⟩)
    have h2 : i ≠ I.m+1+rho g := by
      intro h
      apply hu
      simp only [cliqueCuts,List.mem_append,List.mem_map]
      exact Or.inl (Or.inr ⟨g,hv.1,by rw [h]⟩)
    exact pot_chain x rho g i h1 h2
  | xe u =>
    have hn : ¬∃ i, x i=u := by
      intro ⟨i,hi⟩
      apply hu
      simp only [cliqueCuts,List.mem_append,List.mem_map]
      exact Or.inr ⟨i,List.mem_finRange _,by rw [hi]⟩
    simp [esrc,edst,potV,pot,hn]; omega
  | hard e c i =>
    have hh := pot_hard x rho hr ha hb e hv.1
    have hi := hv.2
    simp only [esrc,edst,pot_track x rho e c i (by omega) hh,pot_track x rho e c (i+1) (by omega) hh]
    exact min_lip _ _ _ _
theorem pot_walk {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat)
    (hr : ∀ g, g ∈ allGads I → rho g < I.m)
    (ha : ∀ g, g ∈ allGads I → I.a g.1 (rho g+1)=x g.1.1)
    (hb : ∀ g, g ∈ allGads I → I.b g.1 (rho g+1)=x g.1.2)
    {u v : V I} {n : Nat} (h : Reach (cliqueCuts x rho) u v n) :
    potV x rho v ≤ potV x rho u+n := by
  induction h with
  | nil => omega
  | step e _ hv hu he ih =>
    subst_vars
    have hh := (pot_surviving x rho hr ha hb e hv hu).1
    omega
  | back e _ hv hu he ih =>
    subst_vars
    have hh := (pot_surviving x rho hr ha hb e hv hu).2
    omega
theorem clique_select {I : Inst} (h : I.Clique) :
    ∃ x : Fin I.k → Fin I.u, ∃ rho : Gad I → Nat,
    (∀ g, g ∈ allGads I → rho g < I.m) ∧
    (∀ g, g ∈ allGads I → I.a g.1 (rho g+1)=x g.1.1) ∧
    (∀ g, g ∈ allGads I → I.b g.1 (rho g+1)=x g.1.2) := by
  classical
  obtain ⟨x,hx⟩ := h
  have hex (g : Gad I) (hg : g ∈ allGads I) : ∃ r, r<I.m ∧ I.a g.1 (r+1)=x g.1.1 ∧ I.b g.1 (r+1)=x g.1.2 := by
    obtain ⟨r,hr,hr',ha,hb⟩ := hx _ _ (mem_allGads.mp hg)
    exact ⟨r-1,by omega,by simpa [show r-1+1=r by omega] using ha,by simpa [show r-1+1=r by omega] using hb⟩
  let rho := fun g => if hg : g ∈ allGads I then Classical.choose (hex g hg) else 0
  have hs (g : Gad I) (hg : g ∈ allGads I) : rho g<I.m ∧ I.a g.1 (rho g+1)=x g.1.1 ∧ I.b g.1 (rho g+1)=x g.1.2 := by
    simpa [rho,hg] using Classical.choose_spec (hex g hg)
  exact ⟨x,rho,fun g hg => (hs g hg).1,fun g hg => (hs g hg).2.1,fun g hg => (hs g hg).2.2⟩
theorem cut_of_clique {I : Inst} (h : I.Clique) : ∃ F : List (E I), Cut F := by
  obtain ⟨x,rho,hr,ha,hb⟩ := clique_select h
  refine ⟨cliqueCuts x rho,by rw [cliqueCuts_len]; omega,?_⟩
  intro n hn
  have hh := pot_walk x rho hr ha hb hn
  simp [potV,pot] at hh
  omega
theorem clique_iff_cut (I : Inst) : I.Clique ↔ ∃ F : List (E I), Cut F :=
  ⟨cut_of_clique,fun ⟨_,h⟩ => clique_of_cut h⟩
inductive RV (I : Inst)
| old (v : V I) | leaf (j : Fin (I.K+1)) (b : Bool)
deriving DecidableEq
inductive RE (I : Inst)
| old (e : E I) | pend (j : Fin (I.K+1)) (b : Bool) | heavy (j : Fin (I.K+1))
deriving DecidableEq
def rsrc {I : Inst} : RE I → RV I
| .old e => .old (esrc e)
| .pend j b => .leaf j b
| .heavy j => .leaf j false
def rdst {I : Inst} : RE I → RV I
| .old e => .old (edst e)
| .pend _ b => .old (.main (if b then .T else .S))
| .heavy j => .leaf j true
def rvalid {I : Inst} : RE I → Prop
| .old e => valid e
| _ => True
def wt {I : Inst} : RE I → Nat
| .heavy _ => 2*I.ell+5
| _ => 2
inductive RWalk {I : Inst} (w : RE I → Nat) : RV I → RV I → Nat → Prop
| nil (u) : RWalk w u u 0
| step {u v n} (e : RE I) : RWalk w u (rsrc e) n → rvalid e → v=rdst e → RWalk w u v (n+w e)
| back {u v n} (e : RE I) : RWalk w u (rdst e) n → rvalid e → v=rsrc e → RWalk w u v (n+w e)
def Consistent {I : Inst} (w : RE I → Nat) : Prop :=
  ∀ e, rvalid e → ∀ n, RWalk w (rsrc e) (rdst e) n → w e ≤ n
def Repair {I : Inst} (F : List (RE I)) (w : RE I → Nat) : Prop :=
  F.length ≤ I.K ∧ (∀ e, rvalid e → e ∉ F → w e=wt e) ∧ Consistent w
def IORepair {I : Inst} (F : List (RE I)) (w : RE I → Nat) : Prop :=
  Repair F w ∧ ∀ e, rvalid e → wt e ≤ w e
theorem walk_append {I : Inst} {w : RE I → Nat} {u v z : RV I} {n m : Nat}
    (h : RWalk w u v n) (h' : RWalk w v z m) : RWalk w u z (n+m) := by
  induction h' with
  | nil => simpa using h
  | step e _ he hz ih =>
    have hh := RWalk.step e ih he hz
    simpa [Nat.add_assoc] using hh
  | back e _ he hz ih =>
    have hh := RWalk.back e ih he hz
    simpa [Nat.add_assoc] using hh
theorem valid_ne {I : Inst} {e : E I} (h : valid e) : esrc e ≠ edst e := by
  cases e with
  | ce g i => simp [esrc,edst]
  | xe u => simp [esrc,edst]
  | hard e c i =>
    have hi := h.2
    have hl := two_le_len e
    simp only [esrc,edst,track]
    repeat' first | split | simp_all | omega
theorem rvalid_ne {I : Inst} {e : RE I} (h : rvalid e) : rsrc e ≠ rdst e := by
  cases e with
  | old e => intro he; exact valid_ne h (RV.old.inj he)
  | pend j b => simp [rsrc,rdst]
  | heavy j => simp [rsrc,rdst]
def clip (H : Nat) (a : Int) : Nat := min H (2*a.natAbs)
theorem clip_symm (H : Nat) (a b : Int) : clip H (a-b) = clip H (b-a) := by
  have he : a-b=-(b-a) := by omega
  rw [he]
  simp [clip]
theorem clip_triangle (H : Nat) (a b c : Int) : clip H (a-c) ≤ clip H (a-b)+clip H (b-c) := by
  have he : a-c=(a-b)+(b-c) := by omega
  have h := Int.natAbs_add_le (a-b) (b-c)
  rw [← he] at h
  unfold clip
  omega
def dist (H : Nat) {α : Type} [DecidableEq α] (f : α → Int) (u v : α) : Nat :=
  if u=v then 0 else max 2 (clip H (f u-f v))
theorem dist_symm {α : Type} [DecidableEq α] (H : Nat) (f : α → Int) (u v : α) :
    dist H f u v = dist H f v u := by
  by_cases h : u=v
  · subst v; simp [dist]
  · simp [dist,h,Ne.symm h,clip_symm H (f u) (f v)]
theorem dist_triangle {α : Type} [DecidableEq α] (H : Nat) (f : α → Int) (u v z : α) :
    dist H f u z ≤ dist H f u v + dist H f v z := by
  by_cases h : u=z
  · subst z; simp [dist]
  by_cases h' : u=v
  · subst v; simp [dist]
  by_cases h'' : v=z
  · subst z; simp [dist]
  simp only [dist,h,h',h'',if_false]
  have hh := clip_triangle H (f u) (f v) (f z)
  omega
def metricW {I : Inst} (f : RV I → Int) (e : RE I) : Nat :=
  dist (2*I.ell+5) f (rsrc e) (rdst e)
theorem metricW_walk {I : Inst} (f : RV I → Int) {u v : RV I} {n : Nat} (h : RWalk (metricW f) u v n) :
    dist (2*I.ell+5) f u v ≤ n := by
  induction h with
  | nil => simp [dist]
  | @step v' n' e _ hv he ih =>
    subst v'
    have hh := dist_triangle (2*I.ell+5) f u (rsrc e) (rdst e)
    simp only [metricW]
    omega
  | @back v' n' e _ hv he ih =>
    subst v'
    have hh := dist_triangle (2*I.ell+5) f u (rdst e) (rsrc e)
    rw [dist_symm _ _ (rdst e) (rsrc e)] at hh
    simp only [metricW]
    omega
theorem metricW_consistent {I : Inst} (f : RV I → Int) : Consistent (metricW f) :=
  fun _ _ _ h => metricW_walk f h
noncomputable def phi {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat) : RV I → Int
| .old v => potV x rho v
| .leaf _ b => if b then (I.ell : Int)+2 else -1
theorem small_weight {α : Type} [DecidableEq α] (H : Nat) (f : α → Int) (u v : α) (hne : u≠v)
    (h1 : f v ≤ f u+1) (h2 : f u ≤ f v+1) : dist H f u v = 2 := by
  simp [dist,hne,clip]
  omega
theorem clique_repair_weights {I : Inst} (x : Fin I.k → Fin I.u) (rho : Gad I → Nat)
    (hr : ∀ g, g ∈ allGads I → rho g < I.m)
    (ha : ∀ g, g ∈ allGads I → I.a g.1 (rho g+1)=x g.1.1)
    (hb : ∀ g, g ∈ allGads I → I.b g.1 (rho g+1)=x g.1.2)
    (e : RE I) (hv : rvalid e) :
    wt e ≤ metricW (phi x rho) e ∧ (e ∉ (cliqueCuts x rho).map RE.old → metricW (phi x rho) e=wt e) := by
  have hne := rvalid_ne hv
  cases e with
  | old e =>
    constructor
    · simp [wt,metricW,dist,hne]; omega
    · intro hn
      have hh := pot_surviving x rho hr ha hb e hv (fun h => hn (List.mem_map.mpr ⟨e,h,rfl⟩))
      exact small_weight _ _ _ _ hne hh.1 hh.2
  | pend j b =>
    have hh : metricW (phi x rho) (.pend j b) = 2 := by
      apply small_weight _ _ _ _ hne <;> cases b <;> simp [rsrc,rdst,phi,potV,pot] <;> omega
    simp [hh,wt]
  | heavy j =>
    have hh : metricW (phi x rho) (.heavy j) = 2*I.ell+5 := by
      simp [metricW,dist,clip,rsrc,rdst,phi]
      omega
    simp [hh,wt]
theorem io_of_clique {I : Inst} (h : I.Clique) : ∃ (F : List (RE I)) (w : RE I → Nat), IORepair F w := by
  obtain ⟨x,rho,hr,ha,hb⟩ := clique_select h
  let F := (cliqueCuts x rho).map RE.old
  let w := metricW (phi x rho)
  exact ⟨F,w,⟨by simp [F,cliqueCuts_len],fun e hv hn => (clique_repair_weights x rho hr ha hb e hv).2 hn,
    metricW_consistent _⟩,fun e hv => (clique_repair_weights x rho hr ha hb e hv).1⟩
def oldFilter {I : Inst} (F : List (RE I)) : List (E I) :=
  F.filterMap fun e => match e with | .old a => some a | _ => none
theorem oldFilter_mem {I : Inst} (F : List (RE I)) (e : E I) : e ∈ oldFilter F ↔ RE.old e ∈ F := by
  induction F with
  | nil => simp [oldFilter]
  | cons a F ih =>
    cases a <;> simp [oldFilter] at * <;> simp [ih]
theorem oldFilter_len {I : Inst} (F : List (RE I)) : (oldFilter F).length ≤ F.length := by
  unfold oldFilter
  exact List.length_filterMap_le _ _
theorem one_intact {I : Inst} {F : List (RE I)} (hK : F.length ≤ I.K) :
    ∃ j : Fin (I.K+1), RE.pend j false ∉ F ∧ RE.pend j true ∉ F ∧ RE.heavy j ∉ F := by
  classical
  apply Classical.byContradiction
  intro h
  have hex (j : Fin (I.K+1)) : ∃ e, e ∈ F ∧ (e=RE.pend j false ∨ e=RE.pend j true ∨ e=RE.heavy j) := by
    by_cases h1 : RE.pend j false ∈ F
    · exact ⟨_,h1,Or.inl rfl⟩
    by_cases h2 : RE.pend j true ∈ F
    · exact ⟨_,h2,Or.inr (Or.inl rfl)⟩
    by_cases h3 : RE.heavy j ∈ F
    · exact ⟨_,h3,Or.inr (Or.inr rfl)⟩
    exact False.elim (h ⟨j,h1,h2,h3⟩)
  let pick := fun j => Classical.choose (hex j)
  let l := (List.finRange (I.K+1)).map pick
  have hs : l ⊆ F := by
    intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact (Classical.choose_spec (hex j)).1
  have hn : l.Nodup := nodup_map _ (by
    intro a b he
    change Classical.choose (hex a) = Classical.choose (hex b) at he
    have ha := (Classical.choose_spec (hex a)).2
    have hb := (Classical.choose_spec (hex b)).2
    rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
      rw [ha,hb] at he <;> cases he <;> rfl) (List.nodup_finRange _)
  have hh := hn.length_le_of_subset hs
  simp [l] at hh
  omega
theorem lift_old {I : Inst} {F : List (RE I)} {w : RE I → Nat} (h : Repair F w)
    {u v : V I} {n : Nat} (p : Reach (oldFilter F) u v n) :
    RWalk w (.old u) (.old v) (2*n) := by
  induction p with
  | nil => exact RWalk.nil _
  | step e _ hv hF he ih =>
    have hwt : w (.old e)=2 := h.2.1 _ hv (fun hh => hF ((oldFilter_mem F e).mpr hh))
    have hh := RWalk.step (.old e) ih hv (congrArg RV.old he)
    rw [hwt] at hh
    simpa [Nat.mul_add] using hh
  | back e _ hv hF he ih =>
    have hwt : w (.old e)=2 := h.2.1 _ hv (fun hh => hF ((oldFilter_mem F e).mpr hh))
    have hh := RWalk.back (.old e) ih hv (congrArg RV.old he)
    rw [hwt] at hh
    simpa [Nat.mul_add] using hh
theorem cut_of_repair {I : Inst} {F : List (RE I)} {w : RE I → Nat} (h : Repair F w) :
    Cut (oldFilter F) := by
  refine ⟨Nat.le_trans (oldFilter_len F) h.1,?_⟩
  intro n p
  obtain ⟨j,h1,h2,h3⟩ := one_intact h.1
  have h1' : w (.pend j false)=2 := h.2.1 _ trivial h1
  have h2' : w (.pend j true)=2 := h.2.1 _ trivial h2
  have h3' : w (.heavy j)=2*I.ell+5 := h.2.1 _ trivial h3
  have hA : RWalk w (.leaf j false) (.old (.main .S)) 2 := by
    have hh := RWalk.step (w:=w) (.pend j false) (RWalk.nil (.leaf j false)) trivial rfl
    simpa [h1',rdst] using hh
  have hB := walk_append hA (lift_old h p)
  have hC : RWalk w (.leaf j false) (.leaf j true) (2+2*n+2) := by
    have hh := RWalk.back (.pend j true) hB trivial rfl
    rw [h2'] at hh
    exact hh
  have hD := h.2.2 (.heavy j) trivial _ hC
  rw [h3'] at hD
  omega
theorem clique_iff_repairs (I : Inst) :
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Nat), Repair F w) ∧
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Nat), IORepair F w) := by
  refine ⟨⟨?_,fun ⟨F,w,h⟩ => clique_of_cut (cut_of_repair h)⟩,⟨io_of_clique,fun ⟨F,w,h⟩ => clique_of_cut (cut_of_repair h.1)⟩⟩
  intro h
  obtain ⟨F,w,h⟩ := io_of_clique h
  exact ⟨F,w,h.1⟩
end GilbertCliqueCut
#print axioms GilbertCliqueCut.pot_hard
#print axioms GilbertCliqueCut.pot_surviving
#print axioms GilbertCliqueCut.reach_hard
#print axioms GilbertCliqueCut.select_edge
#print axioms GilbertCliqueCut.clique_of_cut
#print axioms GilbertCliqueCut.metricW_consistent
#print axioms GilbertCliqueCut.io_of_clique
#print axioms GilbertCliqueCut.cut_of_repair
#print axioms GilbertCliqueCut.clique_iff_cut
#print axioms GilbertCliqueCut.clique_iff_repairs

