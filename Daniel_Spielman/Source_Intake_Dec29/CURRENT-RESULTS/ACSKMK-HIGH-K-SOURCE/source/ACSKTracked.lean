import ACSKFullEndpoint
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T:Type*} [Fintype T] [DecidableEq T]

/-- Among the uneliminated vertex labels, choose an exact minimum of the current
number of distinct positive neighbors. The default is never reached on a
nonempty remainder. A pivot label is erased regardless of its degree. -/
def minAt (G:Graph T) (S:Finset T) (a:T) := if hs:S.Nonempty then
  Classical.choose (Finset.exists_min_image S (degree G) hs) else a
theorem minAt_spec (G:Graph T) (S:Finset T) (a:T) (hs:S.Nonempty) :
  minAt G S a ∈ S ∧ ∀b∈S,degree G (minAt G S a)≤degree G b := by
  simpa [minAt, hs] using Classical.choose_spec (Finset.exists_min_image S (degree G) hs)

def minFinish (k:ℕ) (a:T) : ℕ→Finset T→FullFactor T→Law (FullFactor T)
| 0,_,s=>pureL s
| n+1,S,s=>
  let p:=minAt s.graph S a
  bindL (fullStep k p s) (minFinish k a n (S.erase p))

theorem minFinish_good (k:ℕ) (a:T) (n:ℕ) (S:Finset T) (s:FullFactor T) :
    good (minFinish k a n S s) := by
  induction n generalizing S s with
  | zero => exact good_pure _
  | succ n ih =>
    apply good_bind
    · unfold fullStep;apply good_map;exact starRecord_good _ _ (actual_positive _ _)
    · intro z _;exact ih _ z.1

theorem minFinish_diags (k:ℕ) (d a j:T) (n:ℕ) (S:Finset T) (s:FullFactor T) (ha:inactive s.graph a)
    {t:FullFactor T×ℝ} (ht:t∈minFinish k d n S s) :
    gramDiag t.1.columns a=gramDiag s.columns a ∧ gramDiag s.columns j≤gramDiag t.1.columns j := by
  induction n generalizing S s t with
  | zero => simp [minFinish,pureL] at ht;subst t;exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨b,hb,hh⟩:=List.mem_flatMap.mp ht
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hh
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hb
    have hn:=inactive_preserved k s.graph (minAt s.graph S d) a ha he
    have hh:=ih _ _ hn hc
    constructor
    · simpa [gramDiag,sourceColumn_sq,inactive_col_zero _ _ _ ha] using hh.1
    · apply le_trans _ hh.2
      simp [gramDiag,sourceColumn_sq,diagCol_nonneg]

abbrev prefix3 {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) :=
  bindL (joint (P:=0) hN M) (fullAfter hN M D 0 (fun _=>.u))

theorem prefix3_good {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) (hk:0<k) : good (prefix3 hN M D) := by
  apply good_bind
  · apply good_bind
    · exact starRecord_good _ _ (fun g hg=>(u_pos_copies hN M hk g hg).1)
    · intro z _;apply good_map;exact starRecord_good _ _ (actual_positive _ _)
  · intro z _;apply good_bind
    · unfold fullStep;apply good_map;exact starRecord_good _ _ (actual_positive _ _)
    · intro _ _;exact good_pure _

theorem prefix3_inactive {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ)
    {s:FullFactor (V N 0) ×ℝ} (hs:s∈prefix3 hN M D) : inactive s.1.graph .u := by
  obtain ⟨zw,hzwh,hout⟩:=List.mem_flatMap.mp hs
  obtain ⟨out,hout',rfl⟩:=List.mem_map.mp hout
  obtain ⟨z,hz,hs⟩:=List.mem_flatMap.mp hzwh
  obtain ⟨b,hb,hh⟩:=List.mem_map.mp hs
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hb
  subst zw
  obtain ⟨jout,hjo,ht'⟩:=List.mem_flatMap.mp hout'
  obtain ⟨last,hl,rfl⟩:=List.mem_map.mp ht'
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hjo
  simp only [fullFinish,pureL,List.mem_singleton] at hl
  subst last
  exact inactive_preserved k _ _ _ (pre_inactive hN M D z.1 hw) hr

theorem prefix3_witness {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (D:ℕ)
    (hk:3≤k) (hq:q≤k) (hNM:(N:ℝ)*M≤weak k) :
    prefixBound k q ≤ prob (prefix3 hN M D) (fun s=>Witness hN M D (projection .u (bridgeV hN) s)) := by
  rw [←prob_map]
  simp only [prefix3,mapL_bindL,fullAfter_projection]
  exact new_factor_endpoint hN M hM D 0 (fun _=>.u) hk hq hNM

def remaining {N q k:ℕ} (hN:q+4*k<N) : Finset (V N 0) :=
  ((univ.erase .u).erase .v).erase (bridgeV hN)

def trackedLaw {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) :=
  bindL (prefix3 hN M D) (minFinish k .u ((remaining hN).card-1) (remaining hN))

theorem tracked_witness {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (D:ℕ)
    (hk:3≤k) (hq:q≤k) (hNM:(N:ℝ)*M≤weak k) :
    prefixBound k q ≤ prob (trackedLaw hN M D) (fun s=>Witness hN M D (projection .u (bridgeV hN) s)) := by
  let P:=fun s:FullFactor (V N 0)=> Witness hN M D (projection .u (bridgeV hN) s)
  let F:=minFinish k (V.u:V N 0) ((remaining hN).card-1) (remaining hN)
  have hf (s):good (F s):=minFinish_good _ _ _ _ _
  have h:=bind_lower (prefix3 hN M D) (prefix3_good _ _ _ (by omega)) F (fun z _=>hf z.1) P P 1 (by
    intro s hs hw
    have ha:=prefix3_inactive hN M D hs
    have hu : prob (F s.1) (fun _=>True)=1 := by unfold prob;simp only [if_true];exact (hf _).2
    rw [←hu];apply prob_mono _ (hf _) _ _
    intro t ht _
    have hh:=minFinish_diags k .u .u (bridgeV hN) _ _ s.1 ha ht
    exact ⟨hh.1.trans hw.1,hw.2.trans hh.2⟩)
  exact (prefix3_witness hN M hM D hk hq hNM).trans (by simpa [trackedLaw,P,F] using h)

#print axioms minAt_spec
#print axioms tracked_witness
end
end ACSKGraph
