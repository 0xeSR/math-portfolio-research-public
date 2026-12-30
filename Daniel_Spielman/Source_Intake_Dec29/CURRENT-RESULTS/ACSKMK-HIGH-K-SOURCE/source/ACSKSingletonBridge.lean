import ACSKRecord
namespace ACSK
noncomputable section

lemma recordFills_cons {V:Type*}{k:ℕ}{d:ℝ}{g h:Group V}{tail:List (Group V)}{ys:List V}{zs:List (Group V×List V)}
    (hr:ValidRecord k (h::tail) zs):
    recordFills k d ((g,ys)::zs)=emit k d g (h::tail) ys++recordFills k d zs:=by
  have hgroups:=ValidRecord.groups hr
  cases hz:zs with
  |nil=>rw [hz] at hgroups;simp at hgroups
  |cons a as=>simp only [recordFills];rw [←hz,hgroups]

lemma emit_missing_pair {V:Type*}[DecidableEq V](k:ℕ)(d:ℝ)(g:Group V)(tail:List (Group V))(ys:List V)(i j:V)
    (hgi:g.vertex≠i)(hyi:∀y∈ys,y≠i):
    fillC (emit k d g tail ys) i j=0 ∧ fillW (emit k d g tail ys) i j=0:=by
  constructor
  · unfold emit fillC;rw [List.map_map]
    have he:(ys.map (fun x=>if (g.vertex=i ∧ x=j) ∨ (g.vertex=j ∧ x=i) then (1:ℕ) else 0))=ys.map (fun _=>0):=by
      apply List.map_congr_left;intro x hx;simp [hgi,hyi x hx]
    change (ys.map (fun x=>if (g.vertex=i ∧ x=j) ∨ (g.vertex=j ∧ x=i) then (1:ℕ) else 0)).sum=0
    rw [he];simp
  · unfold emit fillW;rw [List.map_map]
    have he:(ys.map (fun x=>if (g.vertex=i ∧ x=j) ∨ (g.vertex=j ∧ x=i) then newWeight k d g tail else 0))=ys.map (fun _=>0):=by
      apply List.map_congr_left;intro x hx;simp [hgi,hyi x hx]
    change (ys.map (fun x=>if (g.vertex=i ∧ x=j) ∨ (g.vertex=j ∧ x=i) then newWeight k d g tail else 0)).sum=0
    rw [he];simp

theorem recordFills_missing_pair {V:Type*}[DecidableEq V](k:ℕ)(d:ℝ)(i j:V)
    {gs:List (Group V)}{zs:List (Group V×List V)}(hr:ValidRecord k gs zs)
    (hmiss:∀g∈gs,g.vertex≠i):
    fillC (recordFills k d zs) i j=0 ∧ fillW (recordFills k d zs) i j=0:=by
  induction hr with
  |nil=>simp [recordFills,fillC,fillW]
  |last g=>simp [recordFills,fillC,fillW]
  |cons g h tail ys zs hl hm hr ih=>
    rw [recordFills_cons hr,fillC_append,fillW_append]
    have hg:=hmiss g (by simp)
    have hy:∀y∈ys,y≠i:=by intro y hy;obtain ⟨b,hb,hbe⟩:=hm y hy;rw [←hbe];exact hmiss b (by simp [hb])
    obtain ⟨hc,hw⟩:=emit_missing_pair k d g (h::tail) ys i j hg hy
    obtain ⟨hc',hw'⟩:=ih (fun a ha=>hmiss a (by simp [ha]))
    simp [hc,hw,hc',hw']

/-- The marked group's first hit produces exactly one aggregate edge even
after every later group at u has emitted its own edges. -/
theorem full_marked_pair_singleton {V:Type*}[DecidableEq V](k:ℕ)(d:ℝ)
    {g h:Group V}{tail:List (Group V)}{ys:List V}{zs:List (Group V×List V)}(j:V)
    (hr:ValidRecord k (h::tail) zs)(huniq:∀b∈h::tail,b.vertex≠g.vertex)
    (hd:g.vertex≠j)(hy:firstOnly j ys):
    fillC (recordFills k d ((g,ys)::zs)) g.vertex j=1 ∧
    fillW (recordFills k d ((g,ys)::zs)) g.vertex j=newWeight k d g (h::tail):=by
  rw [recordFills_cons hr,fillC_append,fillW_append]
  obtain ⟨hc,hw⟩:=firstOnly_emit_pair k d g (h::tail) ys j hd hy
  obtain ⟨hc',hw'⟩:=recordFills_missing_pair k d g.vertex j hr huniq
  simp [hc,hw,hc',hw']

/-- Prior groups neither marked vertex nor v cannot contaminate the edge.
Hence the singleton survives the entire star, including earlier groups. -/
theorem full_marked_pair_prefix {V:Type*}[DecidableEq V](k:ℕ)(d:ℝ)(i j:V)
    (ys:List (Group V×List V))(tail:List (Group V×List V))
    (hprior:∀z∈ys,z.1.vertex≠i ∧ z.1.vertex≠j)
    (ht:tail≠[]):
    fillC (recordFills k d (ys++tail)) i j=fillC (recordFills k d tail) i j ∧
    fillW (recordFills k d (ys++tail)) i j=fillW (recordFills k d tail) i j:=by
  induction ys with
  |nil=>simp
  |cons a ys ih=>
    have ha:=hprior a (by simp)
    have hn:ys++tail≠[]:=by simp [ht]
    have hp:=ih (fun z hz=>hprior z (by simp [hz]))
    rw [List.cons_append]
    cases he:ys++tail with
    |nil=>exact False.elim (hn he)
    |cons h hs=>
      rw [he] at hp
      simp only [recordFills,fillC_append,fillW_append]
      obtain ⟨hc,hw⟩:=emit_other_pair_zero k d a.1 (h.1 :: hs.map Prod.fst) a.2 i j ha.1 ha.2
      simpa [hc,hw] using hp

/-- The singleton produced in the original zero pair is exactly the group
weight and multiplicity seen at the second pivot in the actual graph update. -/
theorem updated_marked_singleton {V:Type*}[DecidableEq V](k:ℕ)(d:ℝ)
    {g h:Group V}{tail:List (Group V)}{ys:List V}{zs:List (Group V×List V)}
    (prior:List (Group V×List V))(G:Graph V)(u j:V)
    (hprior:∀z∈prior,z.1.vertex≠g.vertex ∧ z.1.vertex≠j)
    (hr:ValidRecord k (h::tail) zs)(huniq:∀b∈h::tail,b.vertex≠g.vertex)
    (hd:g.vertex≠j)(hy:firstOnly j ys)(hgu:g.vertex≠u)(hju:j≠u)
    (hW:G.weight g.vertex j=0)(hC:G.count g.vertex j=0):
    (updated G u (recordFills k d (prior++(g,ys)::zs))).count g.vertex j=1 ∧
    (updated G u (recordFills k d (prior++(g,ys)::zs))).weight g.vertex j=newWeight k d g (h::tail):=by
  obtain ⟨hpc,hpw⟩:=full_marked_pair_prefix k d g.vertex j prior ((g,ys)::zs) hprior (by simp)
  obtain ⟨hsc,hsw⟩:=full_marked_pair_singleton k d j hr huniq hd hy
  obtain ⟨hw,hc⟩:=update_away G u g.vertex j (recordFills k d (prior++(g,ys)::zs)) hgu hju
  rw [hc,hw,hW,hC,hpc,hpw,hsc,hsw,zero_add,zero_add]; exact ⟨rfl,rfl⟩

#print axioms full_marked_pair_singleton
#print axioms full_marked_pair_prefix
#print axioms updated_marked_singleton
end
end ACSK
