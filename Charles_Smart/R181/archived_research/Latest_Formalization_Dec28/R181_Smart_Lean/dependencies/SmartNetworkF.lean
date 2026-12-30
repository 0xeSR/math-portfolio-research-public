import SmartNetworkN
namespace SmartNetworkF
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
theorem finite_segments_continuum_at_closure {n d:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (p p0 b0:Vec (K:=K) n)(hp:Closure U p)(hp0:U p0)(hb0:Boundary U b0)
 (ell:Vec (K:=K) n→Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hell:∀u v,Closure U u→Closure U v→SegmentInterior U u v→0≤ell u v∧ell u v≤L*distance u v)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(hphi:GlobalLip (Boundary U) phi L)
 (rho:Vec (K:=K) n→K)(hrho:∀x,U x→0≤rho x)
 (hLocal:∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀y z,distSq y x<r*r→distSq z x<r*r→SegmentInterior U y z∧ell y z≤c*distance y z)
 (A B C D:K)(hAB:A≤B)(hCD:C≤D)
 (hX:∀x,Closure U x→Cube A B x)(hPhi:∀x,Boundary U x→Cube C D (phi x))
 (z:Vec (K:=K) d)(hz:Cube C D z)
 (oracle:∀E:List (Vec (K:=K) n×Vec (K:=K) n),(∀e,e∈E→Legal U e)→
 ∃f:Vec (K:=K) n→Vec (K:=K) d,(∀x,Boundary U x→f x=phi x)∧f p=z∧
 ∀e,e∈E→distSq (f e.1) (f e.2)≤ell e.1 e.2*ell e.1 e.2):
 ∃f:Vec (K:=K) n→Vec (K:=K) d,∃Lf:Vec (K:=K) n→K,
 GlobalLip (Closure U) f L∧(∀x,Boundary U x→f x=phi x)∧f p=z∧∀x,U x→ExactLip U f x (Lf x)∧Lf x≤rho x:=by
 classical
 have hcover:∀x,Closure U x→U x∨Boundary U x:=by intro x hx;by_cases h:U x;exact Or.inl h;exact Or.inr ⟨hx,h⟩
 obtain ⟨a0,k0,ha0,hkp0,hbd0⟩:=dense_domain_boundary_seq (Closure U) U (Boundary U) (closure_inside U) (fun _ h=>h.1) hcover A B hAB hX p0 b0 hp0 hb0
 let a:Nat→Vec (K:=K) n:=fun i=>match i with | 0=>p | k+1=>a0 k
 let k:=0
 have hkp:a k=p:=rfl
 have ha:DenseSeq (Closure U) a:=by
   refine ⟨?_,?_⟩
   · intro i;cases i with | zero=>exact hp | succ j=>exact ha0.1 j
   · intro x hx r hr;obtain ⟨i,hi⟩:=ha0.2 x hx r hr;exact ⟨i+1,hi⟩
 have hbd:∀x,Boundary U x→∀r:K,0<r→∃i,Boundary U (a i)∧distSq (a i) x<r*r:=by
   intro x hx r hr;obtain ⟨i,hi⟩:=hbd0 x hx r hr;exact ⟨i+1,hi⟩
 let b:=fun i j=>if SegmentInterior U (a i) (a j) then ell (a i) (a j)*ell (a i) (a j) else L*L*distSq (a i) (a j)
 have hglob:∀i j,b i j≤L*L*distSq (a i) (a j):=by
   intro i j;unfold b;split
   · rename_i hs
     have h:=hell _ _ (ha.1 i) (ha.1 j) hs
     have hsquare:=square_mono _ _ h.1 h.2
     have he:(L*distance (a i) (a j))*(L*distance (a i) (a j))=L*L*distSq (a i) (a j):=by rw[←(distance_spec _ _).2];grind
     rw[he] at hsquare;exact hsquare
   · grind
 have hlocal':∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀i j,distSq (a i) x<r*r→distSq (a j) x<r*r→b i j≤c*c*distSq (a i) (a j):=by
   intro x hx c hc
   obtain ⟨r,hr,hlocal⟩:=hLocal x hx c hc
   refine ⟨r,hr,?_⟩
   intro i j hi hj
   obtain ⟨hs,h⟩:=hlocal _ _ hi hj
   unfold b;rw[if_pos hs]
   have hpos:0≤ell (a i) (a j):=(hell _ _ (ha.1 i) (ha.1 j) hs).1
   have hsquare:=square_mono _ _ hpos h
   have he:(c*distance (a i) (a j))*(c*distance (a i) (a j))=c*c*distSq (a i) (a j):=by rw[←(distance_spec _ _).2];grind
   rw[he] at hsquare;exact hsquare
 have hfinite:∀N:Nat,∃v:Nat→Vec (K:=K) d,(∀i,Cube C D (v i))∧(∀i,Boundary U (a i)→v i=phi (a i))∧v k=z∧
  ∀i j:Nat,i<N→j<N→distSq (v i) (v j)≤b i j:=by
   intro N
   let witness:=fun (i j:Fin N)=>finite_pair_segment_witness U hOpen (a i) (a j) (ha.1 i) (ha.1 j) ell L hL hell phi hphi
   let Eij:=fun i j=>Classical.choose (witness i j)
   have hspec:∀i j, _ :=fun i j=>Classical.choose_spec (witness i j)
   let E:=((List.ofFn (fun i:Fin N=>((List.ofFn (fun j:Fin N=>Eij i j)).flatten))).flatten)
   have hmem:∀i j e,e∈Eij i j→e∈E:=by
     intro i j e he;unfold E
     apply List.mem_flatten.mpr
     refine ⟨(List.ofFn (fun j:Fin N=>Eij i j)).flatten,by simp,?_⟩
     apply List.mem_flatten.mpr
     exact ⟨Eij i j,by simp,he⟩
   have hlegal:∀e,e∈E→Legal U e:=by
     intro e he;unfold E at he
     obtain ⟨l,hl,he⟩:=List.mem_flatten.mp he
     obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl
     obtain ⟨m,hm,he⟩:=List.mem_flatten.mp he
     obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hm
     exact (hspec i j).1 e he
   obtain ⟨f,hf,hfp,hE⟩:=oracle E hlegal
   let v:=fun i=>clipVec C D (f (a i))
   refine ⟨v,fun i=>clip_cube C D hCD _,?_,?_,?_⟩
   · intro i hi;unfold v;rw[hf _ hi];exact clip_cube_fixed _ _ _ (hPhi _ hi)
   · unfold v;rw[hkp,hfp];exact clip_cube_fixed _ _ _ hz
   · intro i j hi hj
     have hp:distSq (f (a i)) (f (a j))≤L*L*distSq (a i) (a j)∧
       (SegmentInterior U (a i) (a j)→distSq (f (a i)) (f (a j))≤ell (a i) (a j)*ell (a i) (a j)):=
       (hspec ⟨i,hi⟩ ⟨j,hj⟩).2 f hf (fun e he=>hE e (hmem _ _ e he))
     have hclip:=clip_distance C D hCD (f (a i)) (f (a j))
     unfold b;split
     · rename_i hh;have :=hp.2 hh;unfold v;grind
     · have:=hp.1;unfold v;grind
 obtain ⟨f,Lf,hG,hB,hP,hL⟩:=dense_continuum_feasibility (Closure U) U (Boundary U) (closure_inside U) (fun _ h=>h.1) a ha hbd phi L hL hphi k z rho hrho L C D hL hCD b hglob hlocal' hfinite
 rw[hkp] at hP
 exact ⟨f,Lf,hG,hB,hP,hL⟩

def NetworkFreeTest {n d:Nat}(U:Vec (K:=K) n→Prop)(ell:Vec (K:=K) n→Vec (K:=K) n→K)(phi:Vec (K:=K) n→Vec (K:=K) d):Prop:=
 ∀(V m:Nat)(G:Network (K:=K) V m)(label:Fin V→Vec (K:=K) n),
 GeoNetwork U G label→(∀e,0<G.weight e)→
 ∃v:Fin V→Vec (K:=K) d,(∀i,G.bdry i→v i=phi (label i))∧
 vectorEnergy G v≤sumV (fun e=>G.weight e*(ell (label (G.src e)) (label (G.dst e))*ell (label (G.src e)) (label (G.dst e))))
theorem finite_segment_oracle_free {n d:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (p outside:Vec (K:=K) n)(hp:U p)(hout:¬U outside)
 (ell:Vec (K:=K) n→Vec (K:=K) n→K)(phi:Vec (K:=K) n→Vec (K:=K) d)
 (hW:NetworkFreeTest U ell phi)
 (E:List (Edge (K:=K) n))(hE:∀e,e∈E→Legal U e):
 ∃f:Vec (K:=K) n→Vec (K:=K) d,(∀x,Boundary U x→f x=phi x)∧
 ∀e,e∈E→distSq (f e.1) (f e.2)≤ell e.1 e.2*ell e.1 e.2:=by
 classical
 let E':=E.filter (fun e=>decide (e.1≠e.2))
 have hproper:∀e,e∈E'→ProperLegal U e:=by
   intro e he
   obtain ⟨he,hn⟩:=List.mem_filter.mp he
   exact ⟨hE e he,of_decide_eq_true hn⟩
 obtain ⟨F,hinc,hne,hleg,hpF,hconn⟩:=finite_legal_augmentation U hOpen p outside hp hout E' hproper
 let L:=vertexList F
 let G:=listGraph U F
 let lab:=L.get
 have hgeo:GeoNetwork U G lab:=actual_list_geometric_network U F hleg hconn
 let fixed:=G.bdry
 let fdata:=fun i=>phi (lab i)
 let b:=fun e=>ell (lab (G.src e)) (lab (G.dst e))*ell (lab (G.src e)) (lab (G.dst e))
 have hweights:∀w:Fin F.length→K,(∀e,0<w e)→∃v:Fin L.length→Vec (K:=K) d,(∀i,fixed i→v i=fdata i)∧vectorEnergy (reweight G w) v≤sumV (fun e=>w e*b e):=by
   intro w hw
   have hgeo':GeoNetwork U (reweight G w) lab:=by
     refine ⟨hgeo.injective,hgeo.vertices,hgeo.bdry,hgeo.proper,?_,?_⟩
     · intro i;obtain ⟨j,hj,hr⟩:=hgeo.reachBoundary i
       refine ⟨j,hj,?_⟩
       clear hj
       induction hr with
       | refl=>exact Reach.refl _
       | forward j k e hs ht _ ih=>exact Reach.forward _ _ _ e hs ht ih
       | backward j k e hs ht _ ih=>exact Reach.backward _ _ _ e hs ht ih
     · intro i;obtain ⟨j,hj,hr⟩:=hgeo.reachInterior i
       refine ⟨j,hj,?_⟩
       clear hj
       induction hr with
       | refl=>exact Reach.refl _
       | forward j k e hs ht _ ih=>exact Reach.forward _ _ _ e hs ht ih
       | backward j k e hs ht _ ih=>exact Reach.backward _ _ _ e hs ht ih
   exact hW L.length F.length (reweight G w) lab hgeo' hw
 obtain ⟨v,hv,he⟩:=graph_weighted_feasibility_nonempty G (List.length_pos_iff.mpr hne) fixed fdata b (fun e=>sq_nonneg _) hweights
 let f:=fun x=>if h:x∈L then v (indexOf L x h) else phi x
 have hlabel:∀i:Fin L.length,f (lab i)=v i:=by
   intro i
   unfold f
   rw[dif_pos (List.get_mem _ i),index_label L (uniqueList_nodup _) i]
 have hboundary:∀x,Boundary U x→f x=phi x:=by
   intro x hx
   unfold f
   by_cases h:x∈L
   · rw[dif_pos h]
     let i:=indexOf L x h
     have hix:lab i=x:=label_index L x h
     have hbd:G.bdry i:=(hgeo.bdry i).mpr (by rw[hix];exact hx)
     have hh:=hv i hbd
     unfold fdata at hh
     rw[hix] at hh;exact hh
   · rw[dif_neg h]
 refine ⟨f,hboundary,?_⟩
 intro e hei
 by_cases h:e.1=e.2
 · rw[h,distSq_same];exact sq_nonneg _
 · have he':e∈E':=List.mem_filter.mpr ⟨hei,decide_eq_true h⟩
   obtain ⟨i,hi⟩:=List.get_of_mem (hinc e he')
   have hs:lab (G.src i)=e.1:=by unfold lab G L;rw[graph_src_label,hi]
   have ht:lab (G.dst i)=e.2:=by unfold lab G L;rw[graph_dst_label,hi]
   have hf:=he i
   unfold b at hf
   rw[hs,ht] at hf
   rw[←hs,←ht,hlabel,hlabel,hs,ht]
   exact hf
theorem F_exact_upper_integral {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p:Vec (K:=K) (n+1))(hp:U p)
 (rho:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
 (hrho:∀x,U x→0≤rho x∧rho x≤L)
 (husc:∀x,U x→∀c,rho x<c→∃r:K,0<r∧∀y,U y→distSq y x<r*r→rho y≤c)
 (phi:Vec (K:=K) (n+1)→Vec (K:=K) d)(hphi:GlobalLip (Boundary U) phi L)
 (A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x):
 NetworkFreeTest U (arcUpperIntegral rho) phi↔
 ∃f:Vec (K:=K) (n+1)→Vec (K:=K) d,∃Lf:Vec (K:=K) (n+1)→K,∃L':K,
 0≤L'∧GlobalLip (Closure U) f L'∧(∀x,Boundary U x→f x=phi x)∧
 ∀x,U x→ExactLip U f x (Lf x)∧Lf x≤rho x:=by
 constructor
 · intro hW
   let outside:Vec (K:=K) (n+1):=fun _=>B+1
   have hout:¬U outside:=by
     intro h;have hB:=(hX outside (closure_inside U outside h)) 0;unfold outside at hB;grind
   obtain ⟨b0,hb0,_⟩:=interior_anchor U hOpen outside p hout hp
   obtain ⟨C,D,hCD,hPhi,hz⟩:=boundary_and_point_bounded (Closure U) (Boundary U) (fun _ h=>h.1) A B hAB hX b0 hb0 phi L hL hphi (phi b0)
   let ell:=arcUpperIntegral rho
   have hBudget:SegmentBudget U rho ell:=arc_upper_budget U rho L hL (fun x hx=>(hrho x hx).2)
   have hell:∀x y,Closure U x→Closure U y→SegmentInterior U x y→0≤ell x y∧ell x y≤L*distance x y:=by
     intro x y hx hy hs
     have h:=hBudget x y ⟨hx,hy,hs⟩
     exact ⟨h.1,h.2 L hL (fun t ht0 ht1=>(hrho _ (hs t ht0 ht1)).2)⟩
   have horacle:∀E:List (Edge (K:=K) (n+1)),(∀e,e∈E→Legal U e)→
     ∃f:Vec (K:=K) (n+1)→Vec (K:=K) d,(∀x,Boundary U x→f x=phi x)∧f b0=phi b0∧
      ∀e,e∈E→distSq (f e.1) (f e.2)≤ell e.1 e.2*ell e.1 e.2:=by
     intro E hE
     obtain ⟨f,hf,hfE⟩:=finite_segment_oracle_free U hOpen p outside hp hout ell phi hW E hE
     exact ⟨f,hf,hf b0 hb0,hfE⟩
   obtain ⟨f,Lf,hG,hB,hP,hF⟩:=finite_segments_continuum_at_closure U hOpen b0 p b0 hb0.1 hp hb0 ell L hL hell phi hphi rho
     (fun x hx=>(hrho x hx).1) (segment_budget_local U hOpen rho (fun x hx=>(hrho x hx).1) ell hBudget husc)
     A B C D hAB hCD hX hPhi (phi b0) hz horacle
   exact ⟨f,Lf,L,hL,hG,hB,hF⟩
 · rintro ⟨f,Lf,L',hL',hG,hf,hF⟩
   have hN:=N_forward U rho L hL (fun x hx=>(hrho x hx).2) phi p (f p) f L' hL' hG hf rfl Lf
     (fun x hx=>(hF x hx).1) (fun x hx=>(hF x hx).2)
   intro V m G lab hgeo hw
   let v:=fun i=>f (lab i)
   refine ⟨v,fun i hi=>hf _ ((hgeo.bdry i).mp hi),?_⟩
   unfold vectorEnergy
   apply sumV_mono
   intro e
   have h:=arc_upper_forward U rho f L' L hL' hL hG (lab (G.src e)) (lab (G.dst e)) (hgeo.proper e).1 Lf
     (fun x hx=>(hF x hx).1) (fun x hx=>(hF x hx).2) (fun x hx=>(hrho x hx).2)
   exact OrderedRing.mul_le_mul_of_nonneg_left h (by have:=hw e;grind)
#print axioms SmartNetworkF.F_exact_upper_integral
end Field
end SmartNetworkF
