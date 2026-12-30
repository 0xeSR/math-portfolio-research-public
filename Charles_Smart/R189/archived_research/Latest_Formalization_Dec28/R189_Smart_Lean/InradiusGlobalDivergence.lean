import InradiusActualResolution
namespace InradiusGlobalDivergence
open Lean.Grind SandpileField SandpileGrid SandpileWalk SandpileMass SandpileSurvival DictionaryFinite InradiusDirection InradiusRestricted InradiusAxisExpect InradiusOneAxis InradiusProjection InradiusVectorWalk InradiusExact InradiusProjectionSeries InradiusActualSeries InradiusActualResolution SmartMatrixLimit SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
theorem sign_one {d:Nat}(xs:List (Fin d))(q:Fin d→Int):signExpect xs (fun _=>(1:K)) q=1:=by
 induction xs generalizing q with
 | nil=>rfl
 | cons i is ih=>
   rw[signExpect,ih,ih]
   have h:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
   grind
theorem sign_congr_local {d:Nat}(xs:List (Fin d))(f g:(Fin d→Int)→K)(q:Fin d→Int)(N:Nat)
 (h:∀v,(∀j,-(N+xs.length:Int)≤v j∧v j≤(N+xs.length:Int))→f v=g v)
 (hq:∀j,-(N:Int)≤q j∧q j≤(N:Int)):
 signExpect xs f q=signExpect xs g q:=by
 induction xs generalizing q N with
 | nil=>
   apply h q
   simpa using hq
 | cons i is ih=>
   rw[signExpect,signExpect]
   have hT:∀v,(∀j,-(N+1+is.length:Int)≤v j∧v j≤(N+1+is.length:Int))→f v=g v:=by
     intro v hv
     apply h v
     intro j
     have hvj:=hv j
     simp only[List.length_cons]
     omega
   have hQ:∀j,-((N+1):Int)≤plus i q j∧plus i q j≤((N+1):Int):=by
     intro j
     have hqj:=hq j
     unfold plus InradiusVectorWalk.unit
     split <;> omega
   have hQ':∀j,-((N+1):Int)≤minus i q j∧minus i q j≤((N+1):Int):=by
     intro j
     have hqj:=hq j
     unfold minus InradiusVectorWalk.unit
     split <;> omega
   rw[ih (plus i q) (N+1) hT hQ,ih (minus i q) (N+1) hT hQ']
theorem expect_congr_length (d N:Nat)(f g:List (Fin d)→K)(h:∀xs,xs.length=N→f xs=g xs):
 expect d N f=expect d N g:=by
 induction N generalizing f g with
 | zero=>exact h [] rfl
 | succ N ih=>
   rw[expect,expect]
   congr 1
   apply sumF_congr
   intro i
   apply ih
   intro xs hx
   apply h
   simp[hx]
theorem box_full_mass {d:Nat}(hd:0<d)(N B:Nat)(hNB:N≤B):
 sumL ((vectors d B).map (vectorMass (K:=K) N))=1:=by
 classical
 unfold vectorMass
 rw[←expect_list d N hd]
 have he:expect d N (fun xs=>sumL ((vectors d B).map (fun q=>signExpect xs (indicator (K:=K) q) (fun _=>0))))=expect d N (fun _=>1):=by
   apply expect_congr_length d N
   intro xs hx
   rw[←sign_list]
   have h:=sign_congr_local xs (fun v=>sumL ((vectors d B).map (fun q=>indicator (K:=K) q v))) (fun _=>1) (fun _=>0) 0 (by
     intro v hv
     rw[indicator_sum _ (vectors_nodup d B)]
     have hV:v∈vectors d B:=by
       apply (vectors_mem_iff d B v).2
       intro i
       have hh:=hv i
       omega
     rw[if_pos hV]) (by intro j;omega)
   rw[h,sign_one]
 rw[he,expect_const d hd N 1]
theorem coefficient_majorizes_partial {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(N:Nat)(q:Fin d→Int):
 coefficient sup hd q≤ -massPartial (K:=K) N q:=by
 by_cases h:coefficient sup hd q≤ -massPartial (K:=K) N q
 · exact h
 · let eps:=(coefficient sup hd q+massPartial (K:=K) N q)*(2:K)⁻¹
   have he:0<eps:=OrderedRing.mul_pos (by grind) (inv_pos (2:K) (by grind))
   obtain ⟨M,hM⟩:=coefficient_conv sup hd q eps he
   have h1:=hM (max M N) (by omega)
   have h2:=partial_monotone (K:=K) hd q N (max M N) (by omega)
   unfold SmartSupConvolution.Bound at h1
   dsimp[eps] at he h1
   have hI:=inv_pos (2:K) (by grind)
   have hC:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
   have hB:=h1.1
   have hD:0<coefficient sup hd q+massPartial (K:=K) N q:=by grind
   have hMul:=OrderedRing.mul_pos hD hI
   grind
theorem sumL_leMap {A:Type}(L:List A)(f g:A→K)(h:∀a∈L,f a≤g a):
 sumL (L.map f)≤sumL (L.map g):=by
 induction L with
 | nil=>change (0:K)≤0;grind
 | cons a L ih=>
   have ha:=h a List.mem_cons_self
   have hT:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   change f a+sumL (L.map f)≤g a+sumL (L.map g)
   grind
def harmonic (N:Nat):K:=sumN N (fun j=>(n (j+1))⁻¹)
theorem full_box_harmonic {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(N:Nat):
 sumL ((vectors d N).map (coefficient sup hd))≤ -harmonic (K:=K) N:=by
 have h:=sumL_leMap (vectors d N) (coefficient sup hd) (fun q=> -massPartial (K:=K) N q)
    (fun q _=>coefficient_majorizes_partial sup hd N q)
 have he:(fun q:Fin d→Int=> -massPartial (K:=K) N q)=(fun q=>(-1:K)*massPartial (K:=K) N q):=by funext q;grind
 rw[he,sumL_scaleMap] at h
 have hE:sumL ((vectors d N).map (massPartial (K:=K) N))=harmonic (K:=K) N:=by
   unfold massPartial harmonic
   rw[sumL_sumN]
   apply sum_congr
   intro j hj
   rw[sumL_scaleMap,box_full_mass hd (j+1) N (by omega)]
   grind
 rw[hE] at h
 grind
theorem inv_le_of_le (a b:K)(ha:0<a)(hab:a≤b):b⁻¹≤a⁻¹:=by
 have hb:0<b:=by grind
 have hAi:=inv_pos _ ha
 have hBi:=inv_pos _ hb
 have hA:=Field.mul_inv_cancel (show a≠0 by grind)
 have hB:=Field.mul_inv_cancel (show b≠0 by grind)
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hab (show 0≤a⁻¹*b⁻¹ from OrderedRing.mul_nonneg (by grind) (by grind))
 have e1:a*(a⁻¹*b⁻¹)=(a*a⁻¹)*b⁻¹:=by grind
 have e2:b*(a⁻¹*b⁻¹)=(b*b⁻¹)*a⁻¹:=by grind
 rw[e1,e2,hA,hB] at h
 grind
theorem harmonic_double (m:Nat)(hm:0<m):
 harmonic (K:=K) (m+m)≥harmonic m+(2:K)⁻¹:=by
 unfold harmonic
 rw[sum_split]
 have hPos:=n_pos (K:=K) m hm
 have hPos2:0<(2:K)*n m:=by grind
 have hI:=inv_pos _ hPos2
 have hA:=Field.mul_inv_cancel (show n (K:=K) m≠0 by grind)
 have hB:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 have hC:=Field.mul_inv_cancel (show (2:K)*n m≠0 by grind)
 have hLower:sumN m (fun _=>(2*n (K:=K) m)⁻¹)≤sumN m (fun i=>(n (K:=K) (m+i+1))⁻¹):=by
   apply sum_le
   intro i hi
   apply inv_le_of_le
   · exact n_pos _ (by omega)
   · have h:=n_le (K:=K) (m+i+1) (m+m) (by omega)
     have he:n (K:=K) (m+m)=2*n m:=by rw[n_add];grind
     rwa[he] at h
 rw[sum_const] at hLower
 have hE:n (K:=K) m*(2*n m)⁻¹=(2:K)⁻¹:=by
   have he:2*(n (K:=K) m*(2*n m)⁻¹)=2*n m*(2*n m)⁻¹:=by grind
   rw[hC] at he
   grind
 rw[hE] at hLower
 grind
def doubling : Nat→Nat
 |0=>1
 |j+1=>doubling j+doubling j
theorem doubling_pos (j:Nat):0<doubling j:=by
 induction j with
 | zero=>decide
 | succ j ih=>rw[doubling];omega
theorem harmonic_unbounded (j:Nat):n (K:=K) j*(2:K)⁻¹≤harmonic (doubling j):=by
 induction j with
 |zero=>
   unfold harmonic
   change n (K:=K) 0*2⁻¹≤sumN 1 (fun j=>(n (j+1))⁻¹)
   rw[n_zero,sum_succ,sum_zero,n_one]
   have h:=Field.mul_inv_cancel (show (1:K)≠0 by grind)
   grind
 |succ j ih=>
   rw[n_succ,doubling]
   have h:=harmonic_double (K:=K) (doubling j) (doubling_pos j)
   grind
theorem nat_cofinal_exact (sup:SupExists (K:=K))(a:K):∃L:Nat,a<n (K:=K) L:=by
 by_cases h:∃L:Nat,a<n (K:=K) L
 · exact h
 · exfalso
   let S:K→Prop:=fun x=>∃L:Nat,n (K:=K) L=x
   have hne:∃x,S x:=⟨n 0,0,rfl⟩
   have hB:∃M,∀x,S x→x≤M:=by
     refine ⟨a,?_⟩
     intro x hx
     obtain ⟨L,hL⟩:=hx
     rw[←hL]
     by_cases hh:n (K:=K) L≤a
     · exact hh
     · exfalso;exact h ⟨L,by grind⟩
   obtain ⟨b,hb,hNear⟩:=sup S hne hB
   have he:0<(2:K)⁻¹:=inv_pos _ (by grind)
   obtain ⟨x,hx,hxNear⟩:=hNear (2:K)⁻¹ he
   obtain ⟨L,hL⟩:=hx
   have h1:=hb (n (K:=K) (L+1)) ⟨L+1,rfl⟩
   rw[n_succ,hL] at h1
   have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
theorem actual_global_divergence {d:Nat}(sup:SupExists (K:=K))(hd:0<d):
 ∀B:K,∃N:Nat,sumL ((vectors d N).map (coefficient sup hd))<B:=by
 intro B
 obtain ⟨j,hj⟩:=nat_cofinal_exact sup (-2*B)
 refine ⟨doubling j,?_⟩
 have hC:=full_box_harmonic sup hd (doubling j)
 have hH:=harmonic_unbounded (K:=K) j
 have hI:=inv_pos (2:K) (by grind)
 have h2:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 have hM:=OrderedRing.mul_lt_mul_of_pos_right hj hI

 grind
#print axioms sign_one
#print axioms sign_congr_local
#print axioms expect_congr_length
#print axioms box_full_mass
#print axioms coefficient_majorizes_partial
#print axioms sumL_leMap
#print axioms full_box_harmonic
#print axioms inv_le_of_le
#print axioms harmonic_double
#print axioms doubling_pos
#print axioms harmonic_unbounded
#print axioms nat_cofinal_exact
#print axioms actual_global_divergence
end InradiusGlobalDivergence

