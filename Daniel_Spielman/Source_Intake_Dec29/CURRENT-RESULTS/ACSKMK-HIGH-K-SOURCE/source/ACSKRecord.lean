import ACSKSecond
namespace ACSK
noncomputable section
local instance recordDecidable (p:Prop):Decidable p:=Classical.propDecidable p

/-- Support of the exact iid recipient draws. -/
theorem draws_support {V:Type*}(D:Law V)(n:ℕ)(z:List V×ℝ)(hz:z∈draws D n):
    z.1.length=n ∧ ∀y∈z.1,∃w∈D,w.1=y:=by
  induction n generalizing z with
  |zero=>
    simp [draws,pureL] at hz
    subst z;simp
  |succ n ih=>
    obtain ⟨a,ha,hw⟩:=List.mem_flatMap.mp hz
    obtain ⟨b,hb,he⟩:=List.mem_map.mp hw
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb
    subst z
    have h:=ih c hc
    constructor
    · simp [h.1]
    · intro y hy;rw [List.mem_cons] at hy
      rcases hy with rfl|hy
      · exact ⟨a,ha,rfl⟩
      · exact h.2 _ hy

theorem groupDraw_support {V:Type*}(k:ℕ)(g:Group V)(tail:List (Group V))(z:List V×ℝ)
    (hz:z∈groupDraw k g tail):
    z.1.length=copies k g ∧ ∀y∈z.1,∃w∈tail,w.vertex=y:=by
  obtain ⟨hl,ha⟩:=draws_support (recipientLaw tail) (copies k g) z hz
  refine ⟨hl,?_⟩
  intro y hy;obtain ⟨w,hw,he⟩:=ha y hy
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hw
  exact ⟨b,hb,he⟩

/-- Complete source-history certificate: original neighbor order and actual
number of draws, each strictly in the surviving suffix. -/
inductive ValidRecord {V:Type*}(k:ℕ):List (Group V)→List (Group V×List V)→Prop
| nil:ValidRecord k [] []
| last (g:Group V):ValidRecord k [g] [(g,[])]
| cons (g h:Group V)(tail:List (Group V))(ys:List V)(zs:List (Group V×List V))
    (hlen:ys.length=copies k g)(hmem:∀y∈ys,∃b∈h::tail,b.vertex=y)
    (hrest:ValidRecord k (h::tail) zs):
    ValidRecord k (g::h::tail) ((g,ys)::zs)

theorem starRecord_support {V:Type*}(k:ℕ)(gs:List (Group V))(z:List (Group V×List V)×ℝ)(hz:z∈starRecord k gs):
    ValidRecord k gs z.1:=by
  induction gs generalizing z with
  |nil=>simp [starRecord,pureL] at hz;subst z;exact ValidRecord.nil
  |cons g gs ih=>
    cases gs with
    |nil=>simp [starRecord,pureL] at hz;subst z;exact ValidRecord.last g
    |cons h tail=>
      obtain ⟨a,ha,hw⟩:=List.mem_flatMap.mp hz
      obtain ⟨b,hb,he⟩:=List.mem_map.mp hw
      obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb
      subst z
      have hdraw:=groupDraw_support k g (h::tail) a ha
      exact ValidRecord.cons g h tail a.1 c.1 hdraw.1 hdraw.2 (ih c hc)

def recordFills {V:Type*}(k:ℕ)(d:ℝ):List (Group V×List V)→List (Fill V)
| []=>[]
| [_]=>[]
| z::h::tail=>emit k d z.1 ((h::tail).map Prod.fst) z.2++recordFills k d (h::tail)

theorem ValidRecord.groups {V:Type*}{k:ℕ}{gs:List (Group V)}{zs:List (Group V×List V)}
    (h:ValidRecord k gs zs):zs.map Prod.fst=gs:=by
  induction h with
  |nil=>rfl
  |last g=>rfl
  |cons g h tail ys zs hlen hmem hr ih=>simpa using congrArg (List.cons g) ih

theorem mapL_mapL {A B C:Type*}(D:Law A)(f:A→B)(g:B→C):
    mapL (mapL D f) g=mapL D (g∘f):=by simp [mapL,List.map_map,Function.comp_def]
theorem mapL_bindL {A B C:Type*}(D:Law A)(F:A→Law B)(f:B→C):
    mapL (bindL D F) f=bindL D (fun a=>mapL (F a) f):=by
  simp [mapL,bindL,List.map_flatMap,List.map_map,Function.comp_def]

/-- The recorded law and emitted-fill law agree exactly. -/
theorem record_law_eq {V:Type*}(k:ℕ)(d:ℝ)(gs:List (Group V)):
    mapL (starRecord k gs) (recordFills k d)=starLaw k d gs:=by
  induction gs with
  |nil=>rfl
  |cons g gs ih=>
    cases gs with
    |nil=>rfl
    |cons h tail=>
      rw [starRecord,starLaw,mapL_bindL]
      congr 1;funext ys
      rw [mapL_mapL]
      rw [←ih,mapL_mapL]
      unfold mapL
      apply List.map_congr_left
      intro z hz
      have hr:=starRecord_support k (h::tail) z hz
      have hg:=ValidRecord.groups hr
      cases he:z.1 with
      |nil=>rw [he] at hg;simp at hg
      |cons b bs=>
        dsimp [Function.comp_def]
        rw [he] at hg
        change (emit k d g ((b::bs).map Prod.fst) ys++recordFills k d (b::bs),z.2)=(emit k d g (h::tail) ys++recordFills k d (b::bs),z.2)
        rw [hg]

lemma fillC_append {V:Type*}[DecidableEq V](a b:List (Fill V))(i j:V):
    fillC (a++b) i j=fillC a i j+fillC b i j:=by simp [fillC]
lemma fillW_append {V:Type*}[DecidableEq V](a b:List (Fill V))(i j:V):
    fillW (a++b) i j=fillW a i j+fillW b i j:=by simp [fillW]

/-- Source total fill cannot exceed total old star weight. -/
theorem validRecord_fill_total {V:Type*}(k:ℕ)(d:ℝ)(gs:List (Group V))(zs:List (Group V×List V))
    (hr:ValidRecord k gs zs)(hpos:∀g∈gs,0≤g.weight)(hc:∀g∈gs,0<copies k g)(hd:0<d)(hdeg:total gs≤d):
    ((recordFills k d zs).map Fill.weight).sum≤total gs:=by
  induction hr with
  |nil=>simp [recordFills,total]
  |last g=>simp [recordFills,total];exact hpos g (by simp)
  |cons g h tail ys zs hlen hmem hr ih=>
    have hg:=hpos g (by simp)
    have hh:total (h::tail)≤d:=by change g.weight+total (h::tail)≤d at hdeg;linarith
    have hi:=ih (fun a ha=>hpos a (by simp [ha])) (fun a ha=>hc a (by simp [ha])) hh
    have hgroups:=ValidRecord.groups hr
    have he:recordFills k d ((g,ys)::zs)=emit k d g (h::tail) ys++recordFills k d zs:=by
      cases hz:zs with
      |nil=>rw [hz] at hgroups;simp at hgroups
      |cons a as=>simp only [recordFills];rw [←hz,hgroups]
    rw [he,List.map_append,List.sum_append,emit_total k d g _ ys hlen (hc g (by simp))]
    change _≤g.weight+total (h::tail)
    have hx:g.weight*total (h::tail)/d≤g.weight:=by rw [mul_div_assoc];exact (mul_le_mul_of_nonneg_left ((div_le_one₀ hd).2 hh) hg).trans_eq (mul_one _)
    linarith

#print axioms draws_support
#print axioms starRecord_support
#print axioms record_law_eq
#print axioms validRecord_fill_total
end
end ACSK
