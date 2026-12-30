import LPMeasurable
namespace LPLine
open Set Finset MeasureTheory
noncomputable section
open Classical
variable {I J : Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]

def scale (A : AMat I J) : ℝ := 1+∑j,∑i,|A j i|
theorem scale_pos (A : AMat I J) : 0<scale A := by unfold scale; positivity
theorem one_le_scale (A : AMat I J) : 1≤scale A := by unfold scale; simpa only [le_add_iff_nonneg_right] using (show 0 ≤ ∑ j,∑ i,|A j i| by positivity)
theorem scale_cont : Continuous (scale (I:=I) (J:=J)) := by unfold scale; fun_prop

def margin (r : ℝ) (A : AMat I J) := r/scale A
def gapCut (r : ℝ) (A : AMat I J) := r^2/(scale A)^2

theorem margin_cont (r : ℝ) : Continuous (margin (I:=I) (J:=J) r) :=
  continuous_const.div scale_cont (fun A=>(scale_pos A).ne')
theorem gapCut_cont (r : ℝ) : Continuous (gapCut (I:=I) (J:=J) r) :=
  continuous_const.div (scale_cont.pow _) (fun A=>pow_ne_zero _ (scale_pos A).ne')

def uniqueData (d : Data I J) := d∈valEvent univ ∧ d∉nonunique
theorem uniqueData_iff (d : Data I J) :
    uniqueData d ↔ ∃ x,uniqueOpt (feasible d.1 d.2.1) (dot d.2.2) x := by
  unfold uniqueData nonunique
  rw [mem_valEvent,mem_valEvent]
  constructor
  · rintro ⟨⟨t,ht,_⟩,hn⟩
    obtain ⟨⟨x,hx,hxv⟩,hm⟩ := id ht
    refine ⟨x,⟨hx,fun y hy=>by rw [hxv];exact hm y hy⟩,?_⟩
    intro y hy he
    by_contra hne
    exact hn ⟨t,ht,⟨y,x,⟨hy,he.trans hxv⟩,⟨hx,hxv⟩,hne⟩⟩
  · rintro ⟨x,hx⟩
    let t := dot d.2.2 x
    have ht : (d,t)∈valGraph := ⟨⟨x,hx.1.1,rfl⟩,hx.1.2⟩
    refine ⟨⟨t,ht,mem_univ _⟩,?_⟩
    rintro ⟨u,hu,y,z,hy,hz,hne⟩
    have he := congrArg Prod.snd (val_inj ht hu rfl)
    have hy' : y=x := hx.2 _ hy.1 (hy.2.trans he.symm)
    have hz' : z=x := hx.2 _ hz.1 (hz.2.trans he.symm)
    exact hne (hy'.trans hz'.symm)

def tinyV (r : ℝ) (k : Index I J) : Set (DVal I J) :=
  {z|∃ x,atValue z x ∧ 0<slack z.1.1 z.1.2.1 k x ∧ slack z.1.1 z.1.2.1 k x ≤ margin r z.1.1}

def downV (r : ℝ) (k : Index I J) : Set (DVal I J) :=
  {z|∃ x y,atValue z x ∧ y∈feasible z.1.1 z.1.2.1 ∧
    margin r z.1.1≤slack z.1.1 z.1.2.1 k x ∧ slack z.1.1 z.1.2.1 k y≤margin r z.1.1/2 ∧
    z.2-dot z.1.2.2 y≤gapCut r z.1.1}

def upV (r : ℝ) (k : Index I J) : Set (DVal I J) :=
  {z|∃ x y,atValue z x ∧ y∈feasible z.1.1 z.1.2.1 ∧
    slack z.1.1 z.1.2.1 k x=0 ∧ margin r z.1.1/2≤slack z.1.1 z.1.2.1 k y ∧
    z.2-dot z.1.2.2 y≤gapCut r z.1.1}

theorem tinyV_measurable (r : ℝ) (k : Index I J) : MeasurableSet (tinyV r k) := by
  have h (a:ℝ) : 0<a ↔ ∃ n:ℕ,(1:ℝ)/(n+1:ℕ)≤a := by
    constructor
    · intro hp; obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
      have hj := (div_lt_iff₀ hp).mp hn
      refine ⟨n,?_⟩; push_cast; exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    · rintro ⟨n,hn⟩; exact (show 0<(1:ℝ)/(n+1:ℕ) by positivity).trans_le hn
  rw [show tinyV r k=⋃ n:ℕ,{z|∃ x,atValue z x ∧ (1:ℝ)/(n+1:ℕ)≤slack z.1.1 z.1.2.1 k x ∧ slack z.1.1 z.1.2.1 k x≤margin r z.1.1} by
    ext z; simp [tinyV,h]; aesop]
  apply MeasurableSet.iUnion; intro n
  refine exists_closed_measurable {z:DVal I J×V I | atValue z.1 z.2 ∧ (1:ℝ)/(n+1:ℕ)≤slack z.1.1.1 z.1.1.2.1 k z.2 ∧ slack z.1.1.1 z.1.1.2.1 k z.2≤margin r z.1.1.1} ?_
  have hsl := (sl_cont k).comp (show Continuous (fun z:DVal I J×V I=>(z.1.1,z.2)) by fun_prop)
  exact atValue_closed.inter ((isClosed_le continuous_const hsl).inter (isClosed_le hsl ((margin_cont r).comp (show Continuous (fun z:DVal I J×V I => z.1.1.1) by fun_prop))))

theorem downV_measurable (r : ℝ) (k : Index I J) : MeasurableSet (downV r k) := by
  let S : Set (DVal I J × (V I×V I)) := {z | atValue z.1 z.2.1 ∧ z.2.2∈feasible z.1.1.1 z.1.1.2.1 ∧
    margin r z.1.1.1≤slack z.1.1.1 z.1.1.2.1 k z.2.1 ∧ slack z.1.1.1 z.1.1.2.1 k z.2.2≤margin r z.1.1.1/2 ∧ z.1.2-dot z.1.1.2.2 z.2.2≤gapCut r z.1.1.1}
  suffices h : IsClosed S by
    simpa only [downV, S, Set.mem_setOf_eq, Prod.exists] using exists_closed_measurable S h
  let f : DVal I J × (V I×V I) → Data I J×V I := fun z=>(z.1.1,z.2.1)
  let g : DVal I J × (V I×V I) → Data I J×V I := fun z=>(z.1.1,z.2.2)
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have hm := (margin_cont (I:=I) (J:=J) r).comp (show Continuous (fun z:DVal I J × (V I×V I)=>z.1.1.1) by fun_prop)
  have hgap := (gapCut_cont (I:=I) (J:=J) r).comp (show Continuous (fun z:DVal I J × (V I×V I)=>z.1.1.1) by fun_prop)
  exact (atValue_closed.preimage (show Continuous (fun z:DVal I J × (V I×V I)=>(z.1,z.2.1)) by fun_prop)).inter ((FS_closed.preimage hg).inter ((isClosed_le hm ((sl_cont k).comp hf)).inter
    ((isClosed_le ((sl_cont k).comp hg) (hm.div_const 2)).inter (isClosed_le ((continuous_snd.comp continuous_fst).sub (obj_cont.comp hg)) hgap))))

theorem upV_measurable (r : ℝ) (k : Index I J) : MeasurableSet (upV r k) := by
  let S : Set (DVal I J × (V I×V I)) := {z | atValue z.1 z.2.1 ∧ z.2.2∈feasible z.1.1.1 z.1.1.2.1 ∧
    slack z.1.1.1 z.1.1.2.1 k z.2.1=0 ∧ margin r z.1.1.1/2≤slack z.1.1.1 z.1.1.2.1 k z.2.2 ∧ z.1.2-dot z.1.1.2.2 z.2.2≤gapCut r z.1.1.1}
  suffices h : IsClosed S by
    simpa only [upV, S, Set.mem_setOf_eq, Prod.exists] using exists_closed_measurable S h
  let f : DVal I J × (V I×V I) → Data I J×V I := fun z=>(z.1.1,z.2.1)
  let g : DVal I J × (V I×V I) → Data I J×V I := fun z=>(z.1.1,z.2.2)
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have hm := (margin_cont (I:=I) (J:=J) r).comp (show Continuous (fun z:DVal I J × (V I×V I)=>z.1.1.1) by fun_prop)
  have hgap := (gapCut_cont (I:=I) (J:=J) r).comp (show Continuous (fun z:DVal I J × (V I×V I)=>z.1.1.1) by fun_prop)
  exact (atValue_closed.preimage (show Continuous (fun z:DVal I J × (V I×V I)=>(z.1,z.2.1)) by fun_prop)).inter ((FS_closed.preimage hg).inter ((isClosed_eq ((sl_cont k).comp hf) continuous_const).inter
    ((isClosed_le (hm.div_const 2) ((sl_cont k).comp hg)).inter (isClosed_le ((continuous_snd.comp continuous_fst).sub (obj_cont.comp hg)) hgap))))

def tiny (r : ℝ) (k : Index I J) := valEvent (tinyV r k) \ nonunique
def down (r : ℝ) (k : Index I J) := valEvent (downV r k)
def up (r : ℝ) (k : Index I J) := valEvent (upV r k)

theorem tiny_measurable (r : ℝ) (k : Index I J) : MeasurableSet (tiny r k) :=
  (valEvent_measurable _ (tinyV_measurable r k)).diff nonunique_measurable
theorem down_measurable (r : ℝ) (k : Index I J) : MeasurableSet (down r k) := valEvent_measurable _ (downV_measurable r k)
theorem up_measurable (r : ℝ) (k : Index I J) : MeasurableSet (up r k) := valEvent_measurable _ (upV_measurable r k)

theorem tiny_witness {r : ℝ} {k : Index I J} {d : Data I J} (h : d∈tiny r k) :
    ∃ x,uniqueOpt (feasible d.1 d.2.1) (dot d.2.2) x ∧ 0<slack d.1 d.2.1 k x ∧ slack d.1 d.2.1 k x≤margin r d.1 := by
  obtain ⟨hv,hn⟩ := h
  obtain ⟨t,ht,x,hx,hp,hs⟩ := (mem_valEvent _ _).mp hv
  refine ⟨x,⟨⟨hx.1,fun y hy=>by rw [hx.2]; exact ht.2 y hy⟩,?_⟩,hp,hs⟩
  intro y hy he
  by_contra hne
  exact hn ((mem_valEvent _ _).mpr ⟨t,ht,y,x,⟨hy,he.trans hx.2⟩,hx,hne⟩)

theorem down_witness {r : ℝ} {k : Index I J} {d : Data I J} (h : d∈down r k) :
    ∃ x y,optimum (feasible d.1 d.2.1) (dot d.2.2) x ∧ y∈feasible d.1 d.2.1 ∧
    margin r d.1≤slack d.1 d.2.1 k x ∧ slack d.1 d.2.1 k y≤margin r d.1/2 ∧
    dot d.2.2 x-dot d.2.2 y≤gapCut r d.1 := by
  obtain ⟨t,ht,x,y,hx,hy,h1,h2,hgap⟩ := (mem_valEvent _ _).mp h
  exact ⟨x,y,⟨hx.1,fun w hw=>by rw [hx.2];exact ht.2 w hw⟩,hy,h1,h2,by rwa [hx.2]⟩

theorem up_witness {r : ℝ} {k : Index I J} {d : Data I J} (h : d∈up r k) :
    ∃ x y,optimum (feasible d.1 d.2.1) (dot d.2.2) x ∧ y∈feasible d.1 d.2.1 ∧
    slack d.1 d.2.1 k x=0 ∧ margin r d.1/2≤slack d.1 d.2.1 k y ∧
    dot d.2.2 x-dot d.2.2 y≤gapCut r d.1 := by
  obtain ⟨t,ht,x,y,hx,hy,h1,h2,hgap⟩ := (mem_valEvent _ _).mp h
  exact ⟨x,y,⟨hx.1,fun w hw=>by rw [hx.2];exact ht.2 w hw⟩,hy,h1,h2,by rwa [hx.2]⟩

#print axioms tiny_measurable
#print axioms down_measurable
#print axioms up_measurable
end
end LPLine
