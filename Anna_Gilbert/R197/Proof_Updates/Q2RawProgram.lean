import Q2LegChoices
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2RawProgram
open Q2Profiles Q2StarProgram Q2LegChoices Q2GraphGlue Q2RetainedActual Q2LocalChoices
open GilbertQ2JointReplay GilbertQ2PermutationBridge GilbertQ2TraceOpBridge Q2Offsets

def rawPair (K : Int) (i : Fin 3) (b : Band) : List Q2TraceBuild.Op :=
  [if b.hi<K then .upper i b.hi else .idle,if 0<b.lo then .lower i b.lo else .idle]

def rawStar (K : Int) (io : Bool) (W : Legs) (b : Flags) : List Q2TraceBuild.Op :=
  rawPair K 0 (pairBand (legBand K io (W 0) (b 0)) (legBand K io (W 1) (b 1)))++
  rawPair K 1 (pairBand (legBand K io (W 0) (b 0)) (legBand K io (W 2) (b 2)))++
  rawPair K 2 (pairBand (legBand K io (W 1) (b 1)) (legBand K io (W 2) (b 2)))

def dropPerm (i : Fin 3) : Perm :=
  if i=0 then idPerm else if i=1 then ⟨0,2,1,by decide,by decide,by decide⟩ else ⟨2,1,0,by decide,by decide,by decide⟩

def dropVertex (drop i : Fin 3) : Fin 3 :=
  if i=0 then drop else if i=drop then 0 else i

def dropLegs (drop : Fin 3) (W : Legs) : Legs := fun i=>W (dropVertex drop i)
def dropFlags (drop : Fin 3) (b : Flags) : Flags := fun i=>b (dropVertex drop i)

def rawMiddle (K : Int) (c : Fin 3) (io : Bool) (w : Option Int) (b : Bool) : Q2TraceBuild.Op :=
  match w with
  | none=>.remove c 0 K false
  | some w=>if b then .remove c w K io else .keep c w

def rawSlide (K : Int) (drop : Fin 3) (io : Bool) (W : Legs) (b : Flags) : List Q2TraceBuild.Op :=
  let p:=dropPerm drop
  let Ws:=dropLegs drop W
  let bs:=dropFlags drop b
  [rawMiddle K p.c io (Ws 0) (bs 0)]++
  rawPair K p.a (legBand K io (Ws 1) (bs 1))++
  rawPair K p.b (legBand K io (Ws 2) (bs 2))++[.idle]

theorem convert_pair (K : Int) (p : Perm) (i : Fin 3) (b : Band) :
    (rawPair K (oldSlot p i) b).map (fun o=>convert (permOp p o))=pairOps K i b := by
  rcases p with ⟨a,d,c,had,hac,hdc⟩
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases d with rfl|rfl|rfl <;>
    rcases fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals
    rcases fin3_cases i with rfl|rfl|rfl <;>
      unfold rawPair pairOps upperPad lowerPad <;> split <;> split <;> rfl

theorem convert_middle (K : Int) (p : Perm) (io : Bool) (w : Option Int) (b : Bool) :
    convert (permOp p (rawMiddle K p.c io w b))=middle (slideChoice io w b) := by
  have ha:=p.ac
  have hb:=p.bc
  cases w <;> cases b <;> cases io <;>
    simp [rawMiddle,permOp,newSlot,convert,ha.symm,hb.symm,middle,slideChoice]

theorem convert_star (K : Int) (io : Bool) (W : Legs) (b : Flags) :
    (rawStar K io W b).map (fun o=>convert (permOp idPerm o))=starCode K io W b := by
  unfold rawStar starCode starOps
  rw [List.map_append,List.map_append]
  have h0:=convert_pair K idPerm 0 (pairBand (legBand K io (W 0) (b 0)) (legBand K io (W 1) (b 1)))
  have h1:=convert_pair K idPerm 1 (pairBand (legBand K io (W 0) (b 0)) (legBand K io (W 2) (b 2)))
  have h2:=convert_pair K idPerm 2 (pairBand (legBand K io (W 1) (b 1)) (legBand K io (W 2) (b 2)))
  rw [show oldSlot idPerm 0=0 by rfl] at h0
  rw [show oldSlot idPerm 1=1 by rfl] at h1
  rw [show oldSlot idPerm 2=2 by rfl] at h2
  rw [h0,h1,h2]

theorem convert_slide (K : Int) (drop : Fin 3) (io : Bool) (W : Legs) (b : Flags) :
    (rawSlide K drop io W b).map (fun o=>convert (permOp (dropPerm drop) o))=
      slideCode K io (dropLegs drop W) (dropFlags drop b)++[.ident] := by
  let p:=dropPerm drop
  let Ws:=dropLegs drop W
  let bs:=dropFlags drop b
  unfold rawSlide slideCode slideOps
  change (([rawMiddle K p.c io (Ws 0) (bs 0)]++rawPair K p.a (legBand K io (Ws 1) (bs 1))++
    rawPair K p.b (legBand K io (Ws 2) (bs 2))++[Q2TraceBuild.Op.idle]).map (fun o=>convert (permOp p o)))=_
  simp only [List.map_append,List.map_cons,List.map_nil]
  rw [convert_middle]
  have h0:=convert_pair K p 0 (legBand K io (Ws 1) (bs 1))
  have h1:=convert_pair K p 1 (legBand K io (Ws 2) (bs 2))
  rw [show oldSlot p 0=p.a by rfl] at h0
  rw [show oldSlot p 1=p.b by rfl] at h1
  rw [h0,h1]
  rfl

theorem raw_pair_length (K : Int) (i : Fin 3) (b : Band) : (rawPair K i b).length=2 := rfl
theorem raw_star_length (K : Int) (io : Bool) (W : Legs) (b : Flags) : (rawStar K io W b).length=6 := rfl
theorem raw_slide_length (K : Int) (drop : Fin 3) (io : Bool) (W : Legs) (b : Flags) : (rawSlide K drop io W b).length=6 := rfl

theorem pair_motion_zero (K : Int) (i : Fin 3) (b : Band) (a : Q2TraceBuild.Op)
    (h : a∈rawPair K i b) : ∀ j,motion a j=0 := by
  intro j
  unfold rawPair at h
  split at h <;> split at h <;> simp at h
  all_goals rcases h with rfl|rfl <;> rfl

theorem middle_motion (K : Int) (c : Fin 3) (io : Bool) (w : Option Int) (b : Bool) (i : Fin 3) :
    motion (rawMiddle K c io w b) i=(if i=c then 0 else w.getD 0) := by
  cases w <;> cases b <;> simp [rawMiddle,motion]

theorem raw_star_motion (K : Int) (io : Bool) (W : Legs) (b : Flags) (a : Q2TraceBuild.Op)
    (h : a∈rawStar K io W b) : ∀ i,motion a i=0 := by
  unfold rawStar at h
  simp only [List.mem_append] at h
  rcases h with (h|h)|h <;> exact pair_motion_zero _ _ _ _ h

theorem raw_slide_motion (K : Int) (drop : Fin 3) (io : Bool) (W : Legs) (b : Flags) (j : Nat) (i : Fin 3)
    (hj:j<6) :
    motion ((rawSlide K drop io W b).getD j .idle) i=
      (if j=0 ∧ i≠(dropPerm drop).c then (W drop).getD 0 else 0) := by
  have hj':j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [rawSlide,rawPair,middle_motion,dropLegs,dropVertex]
  all_goals
    unfold rawSlide rawPair
    simp only [List.cons_append,List.nil_append,List.getD_cons_succ,List.getD_cons_zero]
    first | rfl | (split <;> rfl)

def permTriangle (p : Perm) (t : Triangle) : Triangle := ⟨value t p.a,value t p.b,value t p.c⟩

theorem fits_perm (p : Perm) (q : P) (t : Triangle) :
    fits (permP p q) (permTriangle p t) ↔ fits q t := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;>
    rcases fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals simp [fits,bounds,permP,pD,pR,permTriangle,value,Bounds.fit,Band.fit,Triangle.valid,GilbertQ2Repair.Tri] <;> omega

def swapOpt (drop : Fin 3) : Option (Fin 3)→Option (Fin 3)
| none=>none
| some i=>some (dropVertex drop i)

def swapMetric (drop : Fin 3) (d : Option (Fin 3)→Option (Fin 3)→Int) :=
  fun i j=>d (swapOpt drop i) (swapOpt drop j)

def outT (drop : Fin 3) (d : Option (Fin 3)→Option (Fin 3)→Int) : Triangle :=
  let out:=Q2PlanConstruct.outOf (some drop)
  ⟨d (out 0) (out 1),d (out 0) (out 2),d (out 1) (out 2)⟩

theorem dropVertex_involutive (drop i : Fin 3) : dropVertex drop (dropVertex drop i)=i := by
  rcases fin3_cases drop with rfl|rfl|rfl <;> rcases fin3_cases i with rfl|rfl|rfl <;> rfl

theorem swapMetric_twice (drop : Fin 3) (d : Option (Fin 3)→Option (Fin 3)→Int) :
    swapMetric drop (swapMetric drop d)=d := by
  funext i j
  cases i <;> cases j <;> simp [swapMetric,swapOpt,dropVertex_involutive]

theorem old_swap (drop : Fin 3) (d : Option (Fin 3)→Option (Fin 3)→Int) (hd : PMetric d) :
    oldT (swapMetric drop d)=permTriangle (dropPerm drop) (oldT d) := by
  rcases fin3_cases drop with rfl|rfl|rfl
  · rfl
  · change Triangle.mk (d (some 1) (some 0)) (d (some 1) (some 2)) (d (some 0) (some 2))=_
    rw [hd.symm (some 1) (some 0)]
    rfl
  · change Triangle.mk (d (some 2) (some 1)) (d (some 2) (some 0)) (d (some 1) (some 0))=_
    rw [hd.symm (some 2) (some 1),hd.symm (some 2) (some 0),hd.symm (some 1) (some 0)]
    rfl

theorem new_swap (drop : Fin 3) (d : Option (Fin 3)→Option (Fin 3)→Int) (hd : PMetric d) :
    newT (swapMetric drop d)=permTriangle (dropPerm drop) (outT drop d) := by
  rcases fin3_cases drop with rfl|rfl|rfl
  · rfl
  · change Triangle.mk (d none (some 0)) (d none (some 2)) (d (some 0) (some 2))=
      Triangle.mk (d (some 0) none) (d none (some 2)) (d (some 0) (some 2))
    rw [hd.symm none (some 0)]
  · change Triangle.mk (d none (some 1)) (d none (some 0)) (d (some 1) (some 0))=
      Triangle.mk (d (some 1) none) (d (some 0) none) (d (some 0) (some 1))
    rw [hd.symm none (some 1),hd.symm none (some 0),hd.symm (some 1) (some 0)]

theorem triangle_perm_involutive (drop : Fin 3) (t : Triangle) :
    permTriangle (dropPerm drop) (permTriangle (dropPerm drop) t)=t := by
  rcases fin3_cases drop with rfl|rfl|rfl <;> cases t <;> rfl

theorem capTriangle_perm (p : Perm) (K : Int) (t : Triangle) :
    capTriangle K (permTriangle p t) ↔ capTriangle K t := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;>
    rcases fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals simp [capTriangle,permTriangle,value] <;> omega

theorem run_perm (K : Int) (p : Perm) (q : P) (ops : List Q2TraceBuild.Op) :
    permP p (run K q (ops.map convert))=run K (permP p q) (ops.map fun o=>convert (permOp p o)) := by
  induction ops generalizing q with
  | nil=>rfl
  | cons o ops ih=>
    simp only [List.map_cons,run]
    rw [←perm_advance,ih]

theorem legal_perm_run (K : Int) (p : Perm) (q : P) (ops : List Q2TraceBuild.Op) :
    legalRun K q (ops.map convert)↔legalRun K (permP p q) (ops.map fun o=>convert (permOp p o)) := by
  induction ops generalizing q with
  | nil=>rfl
  | cons o ops ih=>
    simp only [List.map_cons,legalRun]
    rw [←perm_advance,←ih,perm_legal]

theorem leg_swap (drop : Fin 3) (d : Option (Fin 3)→Option (Fin 3)→Int) (i : Fin 3) :
    legValues (swapMetric drop d) i=legValues d (dropVertex drop i) := rfl

theorem norm_perm (p : Perm) (q : P) : FullNorm (bounds (permP p q)) ↔ FullNorm (bounds q) := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;>
    rcases fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals simp [FullNorm,bounds,Band.ok,permP,pD,pR] <;> omega

theorem capRow_perm (p : Perm) (q : P) (K : Int) : capRow K (permP p q) ↔ capRow K q := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;>
    rcases fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals simp [capRow,permP,pD] <;> omega

theorem slide_raw_graph_exact (K : Int) (drop : Fin 3) (io : Bool) (W : Legs) (b : Flags) (q : P) (t : Triangle)
    (hp : FullNorm (bounds q)) (hcap : capRow K q) (hK : 0≤K)
    (hW : ∀ i w,W i=some w→0<w∧w≤K) (ht : capTriangle K t) :
    (legalRun K q ((rawSlide K drop io W b).map convert) ∧ fits (run K q ((rawSlide K drop io W b).map convert)) t) ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ outT drop d=t ∧
        fits q (oldT d) ∧ ∀ i,(legBand K io (W i) (b i)).fit (legValues d i) := by
  let p:=dropPerm drop
  let Ws:=dropLegs drop W
  let bs:=dropFlags drop b
  let code:=slideCode K io Ws bs
  have hRun:=run_perm K p q (rawSlide K drop io W b)
  rw [convert_slide,run_append] at hRun
  change permP p (run K q ((rawSlide K drop io W b).map convert))=run K (permP p q) code at hRun
  have hLeg:=legal_perm_run K p q (rawSlide K drop io W b)
  rw [convert_slide,legal_append] at hLeg
  change legalRun K q ((rawSlide K drop io W b).map convert)↔legalRun K (permP p q) code ∧ True∧True at hLeg
  have hFit:=fits_perm p (run K q ((rawSlide K drop io W b).map convert)) t
  rw [hRun] at hFit
  have hMid:(middleBand K (slideChoice io (Ws 0) (bs 0))).ok := by
    rw [middleBand_exact]
    exact band_ok K io (Ws 0) (bs 0) hK (hW (dropVertex drop 0))
  have hLocal:=slideOps_graph_exact K (permP p q) (permTriangle p t) (slideChoice io (Ws 0) (bs 0))
    (legBand K io (Ws 1) (bs 1)) (legBand K io (Ws 2) (bs 2))
    ((norm_perm p q).mpr hp) ((capRow_perm p q K).mpr hcap) hK hMid ((capTriangle_perm p K t).mpr ht)
  constructor
  · rintro ⟨hl,hf⟩
    obtain ⟨d,hd,he,hp',h0,h1,h2⟩:=hLocal.mp ⟨(hLeg.mp hl).1,hFit.mpr hf⟩
    rw [middleBand_exact] at h0
    let d' := swapMetric drop d
    have hd' : PMetric d' := pullback hd (swapOpt drop)
    have hOld:=old_swap drop d' hd'
    have hNew:=new_swap drop d' hd'
    rw [show swapMetric drop d'=d by exact swapMetric_twice drop d] at hOld hNew
    rw [he] at hNew
    have he' : outT drop d'=t := by
      have hh:=congrArg (permTriangle p) hNew
      simpa [p,triangle_perm_involutive] using hh.symm
    have hPrev : fits q (oldT d') := by
      apply (fits_perm p q (oldT d')).mp
      rw [←hOld]
      exact hp'
    have hBands : ∀ i,(legBand K io (Ws i) (bs i)).fit (legValues d i) := by
      intro i
      rcases fin3_cases i with rfl|rfl|rfl
      · exact h0
      · exact h1
      · exact h2
    refine ⟨d',hd',he',hPrev,?_⟩
    intro i
    have h:=hBands (dropVertex drop i)
    change (legBand K io (W (dropVertex drop (dropVertex drop i))) (b (dropVertex drop (dropVertex drop i)))).fit
      (legValues d (dropVertex drop i)) at h
    rw [dropVertex_involutive] at h
    exact h
  · rintro ⟨d,hd,he,hPrev,hBands⟩
    let d' := swapMetric drop d
    have hd' : PMetric d' := pullback hd (swapOpt drop)
    have hOld:=old_swap drop d hd
    have hNew:=new_swap drop d hd
    have hNew' : newT d'=permTriangle p t := by rw [←he]; exact hNew
    have hPrev': fits (permP p q) (oldT d') := by rw [hOld]; exact (fits_perm p q _).mpr hPrev
    have hBands' (i : Fin 3) : (legBand K io (Ws i) (bs i)).fit (legValues d' i) :=
      hBands (dropVertex drop i)
    have h0:(middleBand K (slideChoice io (Ws 0) (bs 0))).fit (legValues d' 0) := by
      rw [middleBand_exact]
      exact hBands' 0
    obtain ⟨hl,hf⟩:=hLocal.mpr ⟨d',hd',hNew',hPrev',h0,hBands' 1,hBands' 2⟩
    exact ⟨hLeg.mpr ⟨hl,True.intro,True.intro⟩,hFit.mp hf⟩

theorem star_raw_graph_exact (K : Int) (io : Bool) (W : Legs) (b : Flags) (q : P) (t : Triangle)
    (hK : 0≤K) (hW : ∀ i w,W i=some w→0<w∧w≤K) (ht : capTriangle K t) :
    (legalRun K q ((rawStar K io W b).map convert) ∧ fits (run K q ((rawStar K io W b).map convert)) t) ↔
      ∃ d : Option (Fin 3)→Option (Fin 3)→Int, PMetric d ∧ oldT d=t ∧
        fits q (oldT d) ∧ ∀ i,(legBand K io (W i) (b i)).fit (legValues d i) := by
  have hc:=convert_star K io W b
  have hh : (rawStar K io W b).map (fun o=>convert (permOp idPerm o))=(rawStar K io W b).map convert := by
    apply List.map_congr_left
    intro a _
    rw [permOp_id]
  rw [hh] at hc
  rw [hc]
  have h0:=band_ok K io (W 0) (b 0) hK (hW 0)
  have h1:=band_ok K io (W 1) (b 1) hK (hW 1)
  have h2:=band_ok K io (W 2) (b 2) hK (hW 2)
  have h:=starOps_graph_exact K q t _ _ _ h0 h1 h2 ht
  constructor
  · intro h'
    obtain ⟨d,hd,he,hp,ha,hb,hc⟩:=h.mp h'
    refine ⟨d,hd,he,hp,?_⟩
    intro i; rcases fin3_cases i with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  · rintro ⟨d,hd,he,hp,hb⟩
    exact h.mpr ⟨d,hd,he,hp,hb 0,hb 1,hb 2⟩

#print axioms star_raw_graph_exact
#print axioms slide_raw_graph_exact
#print axioms fits_perm
#print axioms old_swap
#print axioms new_swap
#print axioms run_perm
#print axioms legal_perm_run
#print axioms convert_star
#print axioms convert_slide
#print axioms raw_star_length
#print axioms raw_slide_length
#print axioms raw_star_motion
#print axioms raw_slide_motion
end Q2RawProgram
