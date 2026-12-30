import SpielmanISMPDegenerateRound
namespace ISMPDegenerateRound
open Set Finset Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {I E:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A failed consistency test returns the original approximate point. Otherwise
the closest solution to the selected equalities is the Euclidean projection. -/
def affineRound (A:E→L[ℝ]Y I)(b:Y I)(T:Finset I)(x:E):E:=by
  classical
  exact if h:∃y:E,y∈equations A b T then
    letI : Nonempty (equations A b T):=⟨⟨Classical.choose h,Classical.choose_spec h⟩⟩
    EuclideanGeometry.orthogonalProjection (equations A b T) x
  else x

lemma affineRound_isProjection (A:E→L[ℝ]Y I)(b:Y I)(T:Finset I)(x:E)
    (h:∃z,isProjection A b T x z):isProjection A b T x (affineRound A b T x):=by
  classical
  obtain ⟨w,hw⟩:=h
  have hE:∃y:E,y∈equations A b T:=⟨w,hw.1⟩
  unfold affineRound
  rw [dif_pos hE]
  letI : Nonempty (equations A b T):=⟨⟨Classical.choose hE,Classical.choose_spec hE⟩⟩
  refine ⟨EuclideanGeometry.orthogonalProjection_mem x,?_⟩
  intro z hz
  have hh:dist x (EuclideanGeometry.orthogonalProjection (equations A b T) x:E)≤dist x z:=by
    rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem hz
  simpa [dist_comm,dist_eq_norm,norm_sub_rev] using hh

/-- At most m+1 projection candidates, together with the original point. -/
def candidates (A:E→L[ℝ]Y I)(b:Y I)(x:E):Finset E:=by
  classical
  exact insert x ((prefixes (slack A b x)).image (fun T=>affineRound A b T x))

theorem candidates_card (A:E→L[ℝ]Y I)(b:Y I)(x:E):
    (candidates A b x).card≤Fintype.card I+2:=by
  classical
  unfold candidates
  calc
    _≤((prefixes (slack A b x)).image (fun T=>affineRound A b T x)).card+1:=Finset.card_insert_le _ _
    _≤(prefixes (slack A b x)).card+1:=Nat.add_le_add_right Finset.card_image_le _
    _≤_:=by have hh:=prefixes_card (slack A b x);omega

def validCandidates (A:E→L[ℝ]Y I)(b:Y I)(x:E):Finset E:=by
  classical
  exact (candidates A b x).filter (feasible A b)

lemma validCandidates_nonempty (A:E→L[ℝ]Y I)(b:Y I)(x:E)(hx:feasible A b x):
    (validCandidates A b x).Nonempty:=by
  classical
  refine ⟨x,Finset.mem_filter.mpr ⟨?_,hx⟩⟩
  simp [candidates]

def actualChoice (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(x:E):E:=by
  classical
  exact if h:(validCandidates A b x).Nonempty then
    Classical.choose (Finset.exists_max_image (validCandidates A b x) (fun z=>c z) h)
  else x

lemma actualChoice_max (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(x:E)(hx:feasible A b x):
    actualChoice A b c x ∈validCandidates A b x ∧
    ∀z∈validCandidates A b x,c z≤c (actualChoice A b c x):=by
  classical
  unfold actualChoice
  rw [dif_pos (validCandidates_nonempty A b x hx)]
  exact Classical.choose_spec (Finset.exists_max_image (validCandidates A b x) (fun z=>c z) (validCandidates_nonempty A b x hx))

theorem objective_defect (A:E→L[ℝ]Y I)(b dualW:Y I)(c:E→L[ℝ]ℝ)
    (hdual:∀x:E,c x=∑i,dualW i*A x i)(x:E):
    defect A b dualW x=(∑i,dualW i*b i)-c x:=by
  rw [hdual]
  simp only [defect,slack,Pi.sub_apply,mul_sub,sum_sub_distrib]

/-- Actual finite candidate algorithm maximizes the original objective at a
feasible point, from any approximate feasible point with sufficiently small gap.
No primal or dual uniqueness, no boundedness of the optimal face. The ordinary
LP dual optimal certificate is proof data, not an input to the rounding algorithm. -/
theorem actual_degenerate_LP_termination (A:E→L[ℝ]Y I)(b dualW:Y I)
    (c:E→L[ℝ]ℝ)(hdualW:∀i,0≤dualW i)
    (hdual:∀x:E,c x=∑i,dualW i*A x i):
    ∃δ:ℝ,0<δ∧∀x:E,feasible A b x→(∑i,dualW i*b i)-c x<δ→
      feasible A b (actualChoice A b c x) ∧
      c (actualChoice A b c x)=(∑i,dualW i*b i) ∧
      ∀w:E,feasible A b w→c w≤c (actualChoice A b c x):=by
  classical
  obtain ⟨δ,hδ,h⟩:=exact_degenerate_termination A b dualW hdualW
  refine ⟨δ,hδ,?_⟩
  intro x hx hg
  have hgap : defect A b dualW x < δ := by rwa [objective_defect A b dualW c hdual x]
  obtain ⟨T,hT,hE,hP⟩:=h x hx hgap
  let z:=affineRound A b T x
  have hZ:isProjection A b T x z:=affineRound_isProjection A b T x hE
  obtain ⟨hz,hz0⟩:=hP z hZ
  have hzc:c z=(∑i,dualW i*b i):=by
    rw [objective_defect A b dualW c hdual z] at hz0
    linarith
  have hzmem:z∈validCandidates A b x:=by
    unfold validCandidates candidates
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨T,hT,rfl⟩),hz⟩
  obtain ⟨hW,hmax⟩:=actualChoice_max A b c x hx
  have hX:feasible A b (actualChoice A b c x):=(Finset.mem_filter.mp hW).2
  have hub (w:E)(hw:feasible A b w):c w≤(∑i,dualW i*b i):=by
    have hh:0≤defect A b dualW w:=Finset.sum_nonneg fun i _=>mul_nonneg (hdualW i) (hw i)
    rw [objective_defect A b dualW c hdual w] at hh
    linarith
  have he:c (actualChoice A b c x)=(∑i,dualW i*b i):=by
    apply le_antisymm (hub _ hX)
    rw [← hzc]
    exact hmax z hzmem
  refine ⟨hX,he,?_⟩
  intro w hw
  rw [he]
  exact hub w hw


/-- The capped uniform accuracy threshold, as in the source's δ definition,
but using the rank-degenerate slack-prefix projector. -/
def successfulGaps (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(opt:ℝ):Set ℝ :=
  {d | 0≤d ∧ d≤1 ∧ ∀x:E,feasible A b x→ opt-c x<d→
    feasible A b (actualChoice A b c x) ∧ c (actualChoice A b c x)=opt}

def extendedDelta (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(opt:ℝ):ℝ :=
  sSup (successfulGaps A b c opt)

theorem extended_delta_correct (A:E→L[ℝ]Y I)(b dualW:Y I)(c:E→L[ℝ]ℝ)
    (hdualW:∀i,0≤dualW i)(hdual:∀x:E,c x=∑i,dualW i*A x i):
    let opt:=∑i,dualW i*b i
    0<extendedDelta A b c opt ∧ extendedDelta A b c opt≤1 ∧
    ∀x:E,feasible A b x→ opt-c x<extendedDelta A b c opt→
      feasible A b (actualChoice A b c x) ∧ c (actualChoice A b c x)=opt := by
  dsimp only
  obtain ⟨δ,hδ,h⟩:=actual_degenerate_LP_termination A b dualW c hdualW hdual
  let opt:ℝ:=∑i,dualW i*b i
  let d:=min δ 1
  have hd:0<d:=lt_min hδ (by norm_num)
  have hm:d∈successfulGaps A b c opt:=by
    refine ⟨hd.le,min_le_right _ _,?_⟩
    intro x hx hg
    obtain ⟨hf,he,_⟩:=h x hx (hg.trans_le (min_le_left _ _))
    exact ⟨hf,he⟩
  have hb:BddAbove (successfulGaps A b c opt):=⟨1,fun x hx=>hx.2.1⟩
  have hn:(successfulGaps A b c opt).Nonempty:=⟨d,hm⟩
  refine ⟨hd.trans_le (le_csSup hb hm),csSup_le hn (fun x hx=>hx.2.1),?_⟩
  intro x hx hg
  obtain ⟨e,he,hlt⟩:=exists_lt_of_lt_csSup hn hg
  exact he.2.2 x hx hlt

#print axioms extended_delta_correct

#print axioms affineRound_isProjection
#print axioms candidates_card
#print axioms objective_defect
#print axioms actual_degenerate_LP_termination
end
end ISMPDegenerateRound
