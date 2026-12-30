import R141ActualSectionGeometry
import R141ActivePolarBound
namespace R141PointwiseMultiplicity
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem fin_list_nodup (n:Nat):(List.ofFn (fun i:Fin n=>i)).Nodup:=by
 induction n with
 |zero=>exact List.Pairwise.nil
 |succ n ih=>
   rw[List.ofFn_succ]
   have he:List.ofFn (fun i:Fin n=>i.succ)=(List.ofFn (fun i:Fin n=>i)).map Fin.succ:=by rw[List.map_ofFn];rfl
   rw[he,List.nodup_cons]
   refine ⟨?_,?_⟩
   · intro h
     obtain ⟨i,hi,he⟩:=List.mem_map.mp h
     exact Fin.succ_ne_zero i he
   · apply List.pairwise_map.mpr
     exact List.Pairwise.imp (fun h he=>h (Fin.succ_inj.mp he)) ih
theorem nodup_get_injective {X:Type}(l:List X)(h:l.Nodup)(i j:Fin l.length)(he:l.get i=l.get j):i=j:=by
 have hh:=List.pairwise_iff_getElem.mp h
 by_cases h1:i.val<j.val
 · exact False.elim (hh i.val j.val i.isLt j.isLt h1 he)
 · by_cases h2:j.val<i.val
   · exact False.elim (hh j.val i.val j.isLt i.isLt h2 he.symm)
   · apply Fin.ext;omega
noncomputable def activeList {m:Nat}(p:Fin m→Prop):List (Fin m):=open Classical in (List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i))
theorem active_list_mem {m:Nat}(p:Fin m→Prop)(i:Fin m):i∈activeList p↔p i:=by
 classical
 unfold activeList
 rw[List.mem_filter]
 exact ⟨fun h=>of_decide_eq_true h.2,fun h=>⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true h⟩⟩
theorem active_list_nodup {m:Nat}(p:Fin m→Prop):(activeList p).Nodup:=by
 classical
 unfold activeList
 exact List.Pairwise.filter _ (fin_list_nodup m)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem active_count_cast {m:Nat}(p:Fin m→Prop):
 ((activeList p).length:K)=sumV (fun i=>indicator (K:=K) (fun _:Unit=>p i) ()):=by
 classical
 induction m with
 |zero=>change ((0:Nat):K)=0;grind
 |succ m ih=>
   unfold activeList
   rw[←List.countP_eq_length_filter,List.ofFn_succ,List.countP_cons]
   have he:List.ofFn (fun i:Fin m=>i.succ)=(List.ofFn (fun i:Fin m=>i)).map Fin.succ:=by rw[List.map_ofFn];rfl
   rw[he,List.countP_map,Semiring.natCast_add,sum_head_tail]
   have htail:(↑(List.countP ((fun i=>decide (p i))∘Fin.succ) (List.ofFn (fun i:Fin m=>i))):K)=sumV (fun i:Fin m=>indicator (K:=K) (fun _:Unit=>p i.succ) ()):=by
     have h:=ih (fun i=>p i.succ)
     unfold activeList at h
     rw[←List.countP_eq_length_filter] at h
     exact h
   rw[htail]
   by_cases h:p 0
   · rw[if_pos (decide_eq_true h),ind_eq_one (fun _:Unit=>p 0) () h];grind
   · rw[if_neg (fun he=>h (of_decide_eq_true he)),ind_eq_zero (fun _:Unit=>p 0) () h];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem active_count_set {X:Type}{m:Nat}(D:Fin m→X→Prop)(x:X):
 ((activeList (fun i=>D i x)).length:K)=countSet (K:=K) D x:=by
 rw[active_count_cast]
 unfold countSet
 congr 1
theorem actual_pointwise_polar_bound (sup:SupExists (K:=K)){A:Type}{d m:Nat}(M:AffineVolumeModel (d+1) K)(L:LinearVolume M)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:M.valid (Body normal off))
 (x:V (K:=K) (d+1))(hx:Body normal off x)
 (data:PolarBodyData M normal (shiftOffsets normal off x))
 (u p:Fin m→V (K:=K) (d+1))(a:Fin m→K)(part:Fin m→V (K:=K) (d+1)→Prop)
 (hu:∀i,∃j,u i j≠0)(hp:∀i,Body normal off (p i))(hMin:∀i y,Body normal off y→dot (u i) (p i)≤dot (u i) y)
 (hPart:∀i,M.valid (part i))(hSub:∀i y,part i y→Capped (Body normal off) (u i) (a i) y)
 (hDis:∀i j y,i≠j→part i y→¬part j y)
 (s lo hi:K)(hs:0<s)(hlo:0<lo)(hhi:0<hi)
 (hPvol:∀i,lo*s≤M.vol (part i))(hCvol:∀i,M.vol (Capped (Body normal off) (u i) (a i))≤hi*s):
 power (countSet (K:=K) (fun i=>Capped (Body normal off) (u i) (a i)) x) (d+1)≤
 polarMultiplicityConstant (d+1) lo hi*power (s*(symmetricVolumeAt M (Body normal off) x)⁻¹) d:=by
 classical
 let A0:=Body normal off
 let D:=fun i=>Capped A0 (u i) (a i)
 let l:=activeList (fun i=>D i x)
 let ν:=shiftOffsets normal off x
 let S:=Body normal ν
 have hS: S=TransSet (neg x) A0:=shifted_body_eq normal off x
 have hSv:M.valid S:=by rw[hS];exact M.trans_valid _ _ hAv
 have h0:S zeroV:=by
   rw[hS]
   refine ⟨x,hx,?_⟩
   funext i;unfold zeroV add neg;grind
 let f:=fun i:Fin l.length=>l.get i
 have hf:∀i,D (f i) x:=fun i=>(active_list_mem (fun i=>D i x) (f i)).mp (List.get_mem l i)
 have hfI:∀i j,f i=f j→i=j:=fun i j=>nodup_get_injective l (active_list_nodup _) i j
 let v:=fun i=>u (f i)
 let b:=fun i=>a (f i)-dot (v i) x
 let pp:=fun i=>add (neg x) (p (f i))
 let part':=fun i=>TransSet (neg x) (part (f i))
 have hB:∀i,0≤b i:=by intro i;have h:dot (u (f i)) x≤a (f i):=(hf i).2;unfold b v;grind
 have hp':∀i,S (pp i):=by intro i;rw[hS];exact ⟨p (f i),hp (f i),rfl⟩
 have hMin':∀i y,S y→dot (v i) (pp i)≤dot (v i) y:=by
   intro i y hy
   rw[hS] at hy
   obtain ⟨z,hz,he⟩:=hy
   rw[he]
   unfold pp v
   rw[dot_add,dot_add]
   have h:=hMin (f i) z hz
   grind
 have hEq:∀i,Capped S (v i) (b i)=TransSet (neg x) (D (f i)):=by intro i;rw[hS];exact (shifted_cap_eq A0 x (v i) (a (f i))).symm
 have hSub':∀i y,part' i y→Capped S (v i) (b i) y:=by
   intro i y hy
   rw[hEq]
   obtain ⟨z,hz,he⟩:=hy
   exact ⟨z,hSub _ _ hz,he⟩
 have hDis':∀i j y,i≠j→part' i y→¬part' j y:=by
   intro i j y hij hy hz
   obtain ⟨v,hv,he⟩:=hy
   obtain ⟨w,hw,he'⟩:=hz
   have heq:v=w:=by
     funext k
     have h1:=congrArg (fun q:V (K:=K) (d+1)=>q k) he
     have h2:=congrArg (fun q:V (K:=K) (d+1)=>q k) he'
     unfold add at h1 h2
     grind
   rw[←heq] at hw
   exact hDis (f i) (f j) v (fun h=>hij (hfI i j h)) hv hw
 have hPvol':∀i,lo*s≤M.vol (part' i):=by intro i;unfold part';rw[M.trans _ _ (hPart _)];exact hPvol _
 have hCvol':∀i,M.vol (Capped S (v i) (b i))≤hi*s:=by intro i;rw[hEq,M.trans _ _ (M.cap_valid _ hAv _ _)];exact hCvol _
 have H:=actual_active_polar_bound sup M L normal ν hSv h0 data v pp b part' (fun i=>hu (f i)) hB hp' hMin' (fun i=>M.trans_valid _ _ (hPart _)) hSub' hDis' s lo hi hs hlo hhi hPvol' hCvol'
 have hv:M.vol (SymRegion S)=symmetricVolumeAt M A0 x:=by rw[hS];rfl
 rw[hv] at H
 have hc:(l.length:K)=countSet (K:=K) D x:=active_count_set D x
 rw[←hc]
 exact H
end R141PointwiseMultiplicity
#print axioms R141PointwiseMultiplicity.actual_pointwise_polar_bound

