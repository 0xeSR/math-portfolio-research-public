import InradiusProjectionSeries
namespace InradiusActualSeries
open Lean.Grind SandpileField SandpileGrid SandpileWalk SandpileMass DictionaryFinite InradiusDirection InradiusRestricted InradiusAxisExpect InradiusOneAxis InradiusProjection InradiusVectorWalk InradiusExact InradiusProjectionSeries SmartMatrixLimit SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
noncomputable def massPartial {d:Nat}(N:Nat)(q:Fin d→Int):K:=sumN N (fun j=>(n (j+1))⁻¹*vectorMass (K:=K) (j+1) q)
theorem weighted_mass_nonneg {d:Nat}(hd:0<d)(j:Nat)(q:Fin d→Int):0≤(n (K:=K) (j+1))⁻¹*vectorMass (K:=K) (j+1) q:=
 OrderedRing.mul_nonneg (by have h:=inv_pos _ (n_pos (K:=K) (j+1) (by omega));grind) (vector_nonneg hd (j+1) q)
theorem partial_nonneg {d:Nat}(hd:0<d)(N:Nat)(q:Fin d→Int):0≤massPartial (K:=K) N q:=
 sum_nonneg N _ (fun i _=>weighted_mass_nonneg hd i q)
theorem partial_monotone {d:Nat}(hd:0<d)(q:Fin d→Int):MonotoneSeq (fun N=>massPartial (K:=K) N q):=by
 intro i j h
 induction j with
 | zero=>
   have h0:i=0:=by omega
   subst i
   grind
 | succ j ih=>
   by_cases hi:i=j+1
   · subst i;grind
   · have h1:=ih (by omega)
     have h2:=weighted_mass_nonneg (K:=K) hd j q
     change massPartial (K:=K) i q≤massPartial (K:=K) j q at h1
     change massPartial (K:=K) i q≤massPartial (K:=K) (j+1) q
     unfold massPartial at h1 ⊢
     rw[sum_succ]
     grind
theorem sumL_scaleMap {A:Type}(L:List A)(a:K)(f:A→K):
 sumL (L.map (fun q=>a*f q))=a*sumL (L.map f):=by
 induction L with
 | nil=>change (0:K)=a*0;grind
 | cons q qs ih=>
   change a*f q+sumL (qs.map (fun q=>a*f q))=a*(f q+sumL (qs.map f))
   rw[ih];grind
theorem sumL_sumN {A:Type}(L:List A)(N:Nat)(f:Nat→A→K):
 sumL (L.map (fun q=>sumN N (fun j=>f j q)))=sumN N (fun j=>sumL (L.map (f j))):=by
 induction N with
 | zero=>
   rw[sum_zero]
   apply sumL_zero
   intro a ha
   obtain ⟨q,hq,hQ⟩:=List.mem_map.mp ha
   rw[←hQ,sum_zero]
 | succ N ih=>
   rw[sum_succ]
   have he:(fun q=>sumN (N+1) (fun j=>f j q))=(fun q=>sumN N (fun j=>f j q)+f N q):=by funext q;rw[sum_succ]
   rw[he,sumL_addMap,ih]
theorem finite_mass_partial {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K)(i:Fin d)(hi:p i≠0)(N:Nat)(x:K)
 (L:List (Fin d→Int))(hn:L.Nodup)(hL:∀q∈L,intDot p q=x):
 sumL (L.map (massPartial (K:=K) N))≤6*n d:=by
 unfold massPartial
 rw[sumL_sumN]
 have h:sumN N (fun j=>sumL (L.map (fun q=>(n (K:=K) (j+1))⁻¹*vectorMass (K:=K) (j+1) q)))≤sumN N (fun j=>(n (K:=K) (j+1))⁻¹*projectionMass p (j+1) x):=by
   apply SandpileMass.sum_le
   intro j hj
   rw[sumL_scaleMap]
   have h1:=finite_projection hd p (j+1) x L hn hL
   have hI:=inv_pos _ (n_pos (K:=K) (j+1) (by omega))
   exact OrderedRing.mul_le_mul_of_nonneg_left h1 (by grind)
 have h2:=sum_projection_bound sup hd p i hi N x
 grind
theorem partial_bounded {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(N:Nat)(q:Fin d→Int):massPartial (K:=K) N q≤6*n d:=by
 let i:Fin d:=⟨0,hd⟩
 let p:Fin d→K:=fun _=>1
 have h:=finite_mass_partial sup hd p i (by dsimp[p];grind) N (intDot p q) [q] (by simp) (by
   intro a ha
   have h:a=q:=by simpa using ha
   rw[h])
 change massPartial (K:=K) N q+0≤6*n d at h
 grind
theorem series_exists {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(q:Fin d→Int):∃a:K,Conv (fun N=>massPartial (K:=K) N q) a:=
 monotone_converges sup _ (partial_monotone hd q) ⟨6*n d,fun N=>partial_bounded sup hd N q⟩
noncomputable def coefficient {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(q:Fin d→Int):K:= -Classical.choose (series_exists sup hd q)
theorem coefficient_conv {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(q:Fin d→Int):
 Conv (fun N=> -massPartial (K:=K) N q) (coefficient sup hd q):=
 conv_neg _ _ (Classical.choose_spec (series_exists sup hd q))
theorem coefficient_nonpos {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(q:Fin d→Int):coefficient sup hd q≤0:=
 conv_le _ _ _ _ (coefficient_conv sup hd q) (conv_const 0) (fun N=>by have h:=partial_nonneg (K:=K) hd N q;grind)
theorem conv_sumL {A:Type}(L:List A)(f:A→Nat→K)(a:A→K)(h:∀q∈L,Conv (f q) (a q)):
 Conv (fun N=>sumL (L.map (fun q=>f q N))) (sumL (L.map a)):=by
 induction L with
 | nil=>exact conv_const 0
 | cons q qs ih=>
   exact conv_add _ _ _ _ (h q List.mem_cons_self) (ih (fun r hr=>h r (List.mem_cons_of_mem _ hr)))
theorem finite_coefficient_bound {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K)(i:Fin d)(hi:p i≠0)(x:K)
 (L:List (Fin d→Int))(hn:L.Nodup)(hL:∀q∈L,intDot p q=x):
 -(6*n (K:=K) d)≤sumL (L.map (coefficient sup hd)):=by
 have hConv:=conv_sumL L (fun q N=> -massPartial (K:=K) N q) (coefficient sup hd) (fun q hq=>coefficient_conv sup hd q)
 apply conv_le _ _ _ _ (conv_const (-(6*n (K:=K) d))) hConv
 intro N
 have h:=finite_mass_partial sup hd p i hi N x L hn hL
 have he:sumL (L.map (fun q=> -massPartial (K:=K) N q))= -sumL (L.map (massPartial (K:=K) N)):=by
   have hh:(fun q:Fin d→Int=> -massPartial (K:=K) N q)=(fun q=>(-1:K)*massPartial (K:=K) N q):=by funext q;grind
   rw[hh,sumL_scaleMap];grind
 rw[he]
 grind
#print axioms weighted_mass_nonneg
#print axioms partial_nonneg
#print axioms partial_monotone
#print axioms sumL_scaleMap
#print axioms sumL_sumN
#print axioms finite_mass_partial
#print axioms partial_bounded
#print axioms series_exists
#print axioms coefficient_conv
#print axioms coefficient_nonpos
#print axioms conv_sumL
#print axioms finite_coefficient_bound
end InradiusActualSeries

