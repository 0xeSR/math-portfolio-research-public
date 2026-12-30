import GilbertWidthGraphRepair
namespace GilbertIntegerRepair
open Lean.Grind GilbertQ3 GilbertMetricGlue GilbertPlanMetric GilbertWidthCompletion GilbertBagElimination GilbertWalkMetric GilbertWidthGraphRepair
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
variable {V:Type}
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem min_ge (a b c:K)(ha:c≤a)(hb:c≤b):c≤minK a b:=by unfold minK;split <;> grind
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem min_left_eq (a b:K)(h:a≤b):minK a b=a:=by unfold minK;rw[if_pos h]
omit [Field K] [LT K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem min_right_eq (a b:K)(h:b≤a):minK a b=b:=by
 unfold minK
 split <;> grind
noncomputable def clip (M:Nat)(d:V→V→K)(x y:V):K:=minK (d x y) (M:K)
theorem clip_PM {S:V→Prop}{d:V→V→K}(h:PM S d)(M:Nat):PM S (clip M d):=by
 have hM:0≤(M:K):=cast_nonneg M
 refine ⟨?_,?_,?_⟩
 · intro x hx;unfold clip;rw[h.zero x hx,min_left_eq _ _ hM]
 · intro x hx y hy;unfold clip;rw[h.symm x hx y hy]
 · intro x hx y hy z hz
   have hT:=h.tri x hx y hy z hz
   have hxy:=nonneg h x y hx hy
   have hyz:=nonneg h y z hy hz
   have hC:=min_le_both (d x z) (M:K)
   have hC1:=min_ge _ _ 0 hxy hM
   have hC2:=min_ge _ _ 0 hyz hM
   unfold clip
   by_cases h1:d x y≤(M:K)
   · rw[min_left_eq _ _ h1]
     by_cases h2:d y z≤(M:K)
     · rw[min_left_eq _ _ h2]
       exact Std.le_trans hC.1 hT
     · rw[min_right_eq (d y z) (M:K) (by grind)]
       grind
   · rw[min_right_eq (d x y) (M:K) (by grind)]
     grind
noncomputable def ceilNat (M:Nat)(a:K):Nat:=
 Classical.choose (GilbertQ7Core.nat_minimum (fun n=>minK a (M:K)≤(n:K)) ⟨M,(min_le_both _ _).2⟩)
theorem ceil_spec (M:Nat)(a:K):
 minK a (M:K)≤(ceilNat M a:K)∧∀n:Nat,minK a (M:K)≤(n:K)→ceilNat M a≤n:=
 Classical.choose_spec (GilbertQ7Core.nat_minimum (fun n=>minK a (M:K)≤(n:K)) ⟨M,(min_le_both _ _).2⟩)
theorem ceil_bound (M:Nat)(a:K):ceilNat M a≤M:=(ceil_spec M a).2 M (min_le_both _ _).2
theorem ceil_cast_fixed (M n:Nat)(h:n≤M):ceilNat (K:=K) M (n:K)=n:=by
 have hC:(n:K)≤(M:K):=cast_le_iff.mpr h
 have H:=ceil_spec M (n:K)
 rw[min_left_eq _ _ hC] at H
 exact Nat.le_antisymm (H.2 n (Std.le_refl _)) (cast_le_iff.mp H.1)
noncomputable def roundMetric (M:Nat)(d:V→V→K)(x y:V):K:=(ceilNat M (d x y):K)
theorem round_PM {S:V→Prop}{d:V→V→K}(h:PM S d)(M:Nat):PM S (roundMetric M d):=by
 have hc:=clip_PM h M
 refine ⟨?_,?_,?_⟩
 · intro x hx;unfold roundMetric;rw[h.zero x hx]
   have H:=ceil_cast_fixed (K:=K) M 0 (Nat.zero_le _)
   rw[Semiring.natCast_zero] at H
   rw[H,Semiring.natCast_zero]
 · intro x hx y hy;unfold roundMetric;rw[h.symm x hx y hy]
 · intro x hx y hy z hz
   have H:=hc.tri x hx y hy z hz
   have h1:clip M d x y≤roundMetric M d x y:=(ceil_spec M (d x y)).1
   have h2:clip M d y z≤roundMetric M d y z:=(ceil_spec M (d y z)).1
   have h3:clip M d x z≤roundMetric M d x y+roundMetric M d y z:=by grind
   change minK (d x z) (M:K)≤(ceilNat M (d x y):K)+(ceilNat M (d y z):K) at h3
   rw[←Semiring.natCast_add] at h3
   have h4:ceilNat M (d x z)≤ceilNat M (d x y)+ceilNat M (d y z):=(ceil_spec M _).2 _ h3
   change (ceilNat M (d x z):K)≤(ceilNat M (d x y):K)+(ceilNat M (d y z):K)
   rw[←Semiring.natCast_add]
   exact cast_le_iff.mpr h4
theorem round_positive (M:Nat)(hM:1≤M)(d:V→V→K)(h:∀x y,x≠y→1≤d x y):
 ∀x y,x≠y→1≤roundMetric M d x y:=by
 intro x y hne
 have hM':(1:K)≤(M:K):=by simpa only[Semiring.natCast_one] using (cast_le_iff (K:=K) (n:=1) (m:=M)).mpr hM
 exact Std.le_trans (min_ge _ _ 1 (h x y hne) hM') (ceil_spec M (d x y)).1
theorem round_inc (M:Nat)(d:V→V→K)(io:Bool)(w:V→V→Nat)(E:EList V)
 (hW:∀e∈E,w e.1 e.2≤M)(hI:IncOK io w d E):
 IncOK io w (roundMetric M d) E:=by
 intro hi e he
 have H:=hI hi e he
 have hM:(w e.1 e.2:K)≤(M:K):=cast_le_iff.mpr (hW e he)
 exact Std.le_trans (min_ge _ _ _ H hM) (ceil_spec M (d e.1 e.2)).1
theorem round_edit_cost (M:Nat)(d:V→V→K)(w:V→V→Nat)(E:EList V)(hW:∀e∈E,w e.1 e.2≤M):
 editCost w (roundMetric M d) E≤editCost w d E:=by
 induction E with
 |nil=>simp[editCost]
 |cons e E ih=>
   have h:=ih (fun e he=>hW e (by simp[he]))
   by_cases he:d e.1 e.2=(w e.1 e.2:K)
   · have H:roundMetric M d e.1 e.2=(w e.1 e.2:K):=by
       unfold roundMetric
       rw[he,ceil_cast_fixed M _ (hW e (by simp))]
     simp only[editCost,if_pos he,if_pos H]
     omega
   · simp only[editCost,if_neg he];split <;> omega
def IntegralRepair (io:Bool)(w:V→V→Nat)(D:V→V→Prop)(E:EList V)(c M:Nat):Prop:=
 ∃l:V→V→Nat,(∀x y,D x y→1≤l x y∧l x y≤M)∧
  (∀x y,D x y→l x y=l y x)∧Consistent D (fun x y=>(l x y:K))∧
  editCost w (fun x y=>(l x y:K)) E≤c∧IncOK io w (fun x y=>(l x y:K)) E
theorem positive_integral_iff (io:Bool)(w:V→V→Nat)(D:V→V→Prop)(S:V→Prop)(L:List V)(E:EList V)(c M:Nat)
 (hD:∀x y,D x y→S x∧S y∧x≠y)(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y)
 (hL:∀x,S x→x∈L)(hList:Listing D D E)(hM:1≤M)(hW:∀e∈E,w e.1 e.2≤M):
 WalkRepair (K:=K) io w D E c↔IntegralRepair (K:=K) io w D E c M:=by
 constructor
 · intro h
   obtain ⟨d,hd,hp,hc,hi⟩:=(graph_positive_iff io w D S L E c hD hSym hPos hL hList).mp h
   let l:=fun x y=>ceilNat M (d x y)
   have hR:=round_PM hd M
   have hP:=round_positive M hM d hp
   have hC:=round_edit_cost M d w E hW
   have hI:=round_inc M d io w E hW hi
   refine ⟨l,?_,?_,?_,Std.le_trans hC hc,hI⟩
   · intro x y hE
     have h1:=hP x y (hD x y hE).2.2
     change (1:K)≤(l x y:K) at h1
     have h2:((1:Nat):K)≤(l x y:K):=by simpa only[Semiring.natCast_one] using h1
     exact ⟨cast_le_iff.mp h2,ceil_bound M _⟩
   · intro x y hE
     have H:=hR.symm x (hD x y hE).1 y (hD x y hE).2.1
     change (l x y:K)=(l y x:K) at H
     exact Nat.le_antisymm (cast_le_iff.mp (Std.le_of_eq H)) (cast_le_iff.mp (Std.le_of_eq H.symm))
   · exact PM_walk (fun x y h=>⟨(hD x y h).1,(hD x y h).2.1⟩) (roundMetric M d) (roundMetric M d) hR (fun _ _ _=>rfl)
 · intro h
   obtain ⟨l,hp,hs,hC,hCost,hI⟩:=h
   refine ⟨fun x y=>(l x y:K),?_,?_,hC,hCost,hI⟩
   · intro x y hE
     have h1:=cast_le_iff (K:=K) (n:=1) (m:=l x y)
     have H:=h1.mpr (hp x y hE).1
     rw[Semiring.natCast_one] at H
     grind
   · intro x y hE;change (l x y:K)=(l y x:K);rw[hs x y hE]
end GilbertIntegerRepair
#print axioms GilbertIntegerRepair.round_PM
#print axioms GilbertIntegerRepair.positive_integral_iff
