import SmartNetworkF
namespace SmartNetworkGeometry
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scalar_energy_gap {V m:Nat}(G:Network (K:=K) V m)(h v:Fin V→K)(hh:harmonic G h)(hb:∀i,G.bdry i→v i=h i):
 energy G v=energy G h+energy G (fun i=>v i-h i):=by
 let w:=fun i=>v i-h i
 have hw:zeroBd G w:=by intro i hi;unfold w;rw[hb i hi];grind
 have he:(fun i=>h i+w i)=v:=by funext i;unfold w;grind
 have hx:=energy_expand G h w
 rw[he,hh w hw] at hx
 grind
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem vector_energy_gap {V m d:Nat}(G:Network (K:=K) V m)(h v:Fin V→Vec (K:=K) d)
 (hh:∀k,harmonic G (fun i=>h i k))(hb:∀i,G.bdry i→v i=h i):
 vectorEnergy G v=vectorEnergy G h+vectorEnergy G (fun i k=>v i k-h i k):=by
 rw[vectorEnergy_components,vectorEnergy_components,vectorEnergy_components,←sum_add]
 congr 1;funext k
 exact scalar_energy_gap G _ _ (hh k) (fun i hi=>congrArg (fun x=>x k) (hb i hi))
omit [CompleteOrder K] in
theorem vector_energy_definite {V m d:Nat}(G:Network (K:=K) V m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(v:Fin V→Vec (K:=K) d)(hv:∀i,G.bdry i→v i=fun _=>0)
 (he:vectorEnergy G v=0):∀i,v i=fun _=>0:=by
 have hw0:∀e,0≤G.weight e:=fun e=>by have:=hw e;grind
 rw[vectorEnergy_components] at he
 have hh:∀k,0≤energy G (fun i=>v i k):=fun k=>bil_nonneg G hw0 _
 intro i;funext k
 have hk:=sumV_coord_le _ hh k
 rw[he] at hk
 have hk':energy G (fun i=>v i k)=0:=by have:=hh k;grind
 exact connected_definite G hw hc (fun i=>v i k) (fun i hi=>congrArg (fun x=>x k) (hv i hi)) hk' i
omit [CompleteOrder K] in
theorem vector_minimum_unique {V m d:Nat}(G:Network (K:=K) V m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(f h v:Fin V→Vec (K:=K) d)
 (hh:∀i,G.bdry i→h i=f i)(hv:∀i,G.bdry i→v i=f i)
 (hmin:∀w,(∀i,G.bdry i→w i=f i)→vectorEnergy G h≤vectorEnergy G w)
 (hvmin:∀w,(∀i,G.bdry i→w i=f i)→vectorEnergy G v≤vectorEnergy G w):
 h=v:=by
 let H:=fun i k=>Classical.choose (harmonic_exists G hw hc (fun j=>f j k)) i
 have hH:∀i,G.bdry i→H i=f i:=by
   intro i hi;funext k
   exact (Classical.choose_spec (harmonic_exists G hw hc (fun j=>f j k))).1 i hi
 have hharm:∀k,harmonic G (fun i=>H i k):=fun k=>(Classical.choose_spec (harmonic_exists G hw hc (fun j=>f j k))).2
 have hu:∀w,(∀i,G.bdry i→w i=f i)→vectorEnergy G w≤vectorEnergy G H→w=H:=by
   intro w hwB hE
   have hbd:∀i,G.bdry i→w i=H i:=by intro i hi;rw[hwB i hi,hH i hi]
   have hgap:=vector_energy_gap G H w hharm hbd
   have hnon:0≤vectorEnergy G (fun i k=>w i k-H i k):=by
     unfold vectorEnergy
     exact sumV_nonneg _ (fun e=>OrderedRing.mul_nonneg (by have:=hw e;grind) (distSq_nonneg _ _))
   have hzero:vectorEnergy G (fun i k=>w i k-H i k)=0:=by grind
   have hres:=vector_energy_definite G hw hc (fun i k=>w i k-H i k)
     (fun i hi=>by funext k;have he:=congrArg (fun x=>x k) (hbd i hi);grind) hzero
   funext i k
   have he:=congrArg (fun x=>x k) (hres i)
   change w i k-H i k=0 at he;grind
 rw[hu h hh (hmin H hH),hu v hv (hvmin H hH)]
omit [CompleteOrder K] in
theorem vector_harmonic_center_cube {V m d:Nat}(G:Network (K:=K) V m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(f h:Fin V→Vec (K:=K) d)
 (hh:∀i,G.bdry i→h i=f i)(hmin:∀w,(∀i,G.bdry i→w i=f i)→vectorEnergy G h≤vectorEnergy G w)
 (A B:K)(hAB:A≤B)(hf:∀i,G.bdry i→Cube A B (f i)):∀i,Cube A B (h i):=by
 let v:=fun i=>clipVec A B (h i)
 have hv:∀i,G.bdry i→v i=f i:=by
   intro i hi;unfold v;rw[hh i hi];exact clip_cube_fixed A B _ (hf i hi)
 have hE:vectorEnergy G v≤vectorEnergy G h:=by
   unfold vectorEnergy
   apply sumV_mono
   intro e
   exact OrderedRing.mul_le_mul_of_nonneg_left (clip_distance A B hAB (h (G.src e)) (h (G.dst e))) (by have:=hw e;grind)
 have hvmin:∀w,(∀i,G.bdry i→w i=f i)→vectorEnergy G v≤vectorEnergy G w:=by
   intro w hw;have hh:=hmin w hw;grind
 have he:=vector_minimum_unique G hw hc f h v hh hv hmin hvmin
 intro i
 rw[he];exact clip_cube A B hAB _
structure PointNetwork {n:Nat}(U:Vec (K:=K) n→Prop)(p:Vec (K:=K) n) where
 V:Nat
 m:Nat
 G:Network (K:=K) V m
 label:Fin V→Vec (K:=K) n
 point:Fin V
 geometry:GeoNetwork U G label
 positive:∀e,0<G.weight e
 pointLabel:label point=p
noncomputable def pointNetworkOf {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)(p outside:Vec (K:=K) n)(hp:U p)(hout:¬U outside):
 PointNetwork U p:=by
 classical
 let h:=finite_legal_augmentation U hOpen p outside hp hout [] (by simp)
 let F:=Classical.choose h
 have hs:=Classical.choose_spec h
 let G:=listGraph U F
 have hm:p∈vertexList F:=(vertex_mem F p).mpr hs.2.2.2.1
 let k:=indexOf (vertexList F) p hm
 exact ⟨_,_,G,(vertexList F).get,k,actual_list_geometric_network U F hs.2.2.1 hs.2.2.2.2,fun e=>by change 0<(1:K);grind,label_index _ _ hm⟩
def edgeBudget {n:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(ell:Vec (K:=K) n→Vec (K:=K) n→K)(G:PointNetwork U p):K:=
 sumV (fun e=>G.G.weight e*(ell (G.label (G.G.src e)) (G.label (G.G.dst e))*ell (G.label (G.G.src e)) (G.label (G.G.dst e))))
omit [CompleteOrder K] in
theorem point_harmonic_ball_exists {n d:Nat}(U:Vec (K:=K) n→Prop)(p:Vec (K:=K) n)(hp:U p)(G:PointNetwork U p)
 (phi:Vec (K:=K) n→Vec (K:=K) d):
 ∃h R,0<R∧(∀i,G.G.bdry i→h i=phi (G.label i))∧
 (∀v,(∀i,G.G.bdry i→v i=phi (G.label i))→vectorEnergy G.G h≤vectorEnergy G.G v)∧
 (∀z,(∃v,(∀i,G.G.bdry i→v i=phi (G.label i))∧v G.point=z∧vectorEnergy G.G v=vectorEnergy G.G h+distSq z (h G.point)/R)∧
 (∀v,(∀i,G.G.bdry i→v i=phi (G.label i))→v G.point=z→vectorEnergy G.G h+distSq z (h G.point)/R≤vectorEnergy G.G v)):=by
 have hnp:¬G.G.bdry G.point:=by
   intro hh;have h:Boundary U (G.label G.point):=(G.geometry.bdry _).mp hh
   rw[G.pointLabel] at h;exact h.2 hp
 exact full_finite_network_ball G.G G.positive G.geometry.reachBoundary G.point hnp (fun i=>phi (G.label i))
noncomputable def networkH {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) d):Fin G.V→Vec (K:=K) d:=
 Classical.choose (point_harmonic_ball_exists U p hp G phi)
noncomputable def networkR {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) d):K:=
 Classical.choose (Classical.choose_spec (point_harmonic_ball_exists U p hp G phi))
noncomputable def center {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) d):Vec (K:=K) d:=networkH hp G phi G.point
noncomputable def networkE {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) d):K:=vectorEnergy G.G (networkH hp G phi)
noncomputable def radiusSq {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) d)(ell:Vec (K:=K) n→Vec (K:=K) n→K):K:=(edgeBudget ell G-networkE hp G phi)*networkR hp G phi
omit [CompleteOrder K] in
theorem network_data_spec {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) d):
 0<networkR hp G phi∧(∀i,G.G.bdry i→networkH hp G phi i=phi (G.label i))∧
 (∀v,(∀i,G.G.bdry i→v i=phi (G.label i))→networkE hp G phi≤vectorEnergy G.G v)∧
 (∀z,(∃v,(∀i,G.G.bdry i→v i=phi (G.label i))∧v G.point=z∧vectorEnergy G.G v=networkE hp G phi+distSq z (center hp G phi)/networkR hp G phi)∧
 (∀v,(∀i,G.G.bdry i→v i=phi (G.label i))→v G.point=z→networkE hp G phi+distSq z (center hp G phi)/networkR hp G phi≤vectorEnergy G.G v)):=
 Classical.choose_spec (Classical.choose_spec (point_harmonic_ball_exists U p hp G phi))
omit [CompleteOrder K] in
theorem network_ball_iff {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(G:PointNetwork U p)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(ell:Vec (K:=K) n→Vec (K:=K) n→K)(z:Vec (K:=K) d):
 Ball (center hp G phi) (radiusSq hp G phi ell) z↔
 ∃v,(∀i,G.G.bdry i→v i=phi (G.label i))∧v G.point=z∧vectorEnergy G.G v≤edgeBudget ell G:=by
 have hs:=network_data_spec hp G phi
 have hr:=hs.1
 have he:distSq z (center hp G phi)/networkR hp G phi*networkR hp G phi=distSq z (center hp G phi):=by grind
 unfold Ball radiusSq
 constructor
 · intro h
   obtain ⟨v,hvb,hvp,hve⟩:=(hs.2.2.2 z).1
   refine ⟨v,hvb,hvp,?_⟩
   by_cases hh:vectorEnergy G.G v≤edgeBudget ell G
   · exact hh
   · have hp:=OrderedRing.mul_lt_mul_of_pos_right (by grind:edgeBudget ell G-networkE hp G phi<distSq z (center hp G phi)/networkR hp G phi) hr
     rw[he] at hp;grind
 · rintro ⟨v,hvb,hvp,hve⟩
   have hh:=(hs.2.2.2 z).2 v hvb hvp
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:distSq z (center hp G phi)/networkR hp G phi≤edgeBudget ell G-networkE hp G phi) (by grind:0≤networkR hp G phi)
   rw[he] at hm;exact hm
omit [CompleteOrder K] in
theorem point_network_center_cube {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}(hp:U p)(G:PointNetwork U p)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(A B:K)(hAB:A≤B)(hf:∀x,Boundary U x→Cube A B (phi x)):
 Cube A B (center hp G phi):=by
 have hs:=network_data_spec hp G phi
 exact vector_harmonic_center_cube G.G G.positive G.geometry.reachBoundary (fun i=>phi (G.label i)) (networkH hp G phi) hs.2.1 hs.2.2.1 A B hAB
   (fun i hi=>hf _ ((G.geometry.bdry i).mp hi)) G.point
#print axioms SmartNetworkGeometry.network_ball_iff
#print axioms SmartNetworkGeometry.point_network_center_cube
end Field
end SmartNetworkGeometry
