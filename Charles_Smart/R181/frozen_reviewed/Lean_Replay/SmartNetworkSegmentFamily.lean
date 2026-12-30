import SmartNetworkSegments
namespace SmartNetworkSegmentFamily
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
omit [CompleteOrder K] [Std.LawfulOrderLT K] in
theorem closure_inside {n:Nat}(U:Vec (K:=K) n→Prop)(x:Vec (K:=K) n)(h:U x):Closure U x:=by
 intro r hr;refine ⟨x,h,?_⟩;rw[distSq_same];exact OrderedRing.mul_pos hr hr
omit [CompleteOrder K] in
theorem clip_cube {d:Nat}(A B:K)(hAB:A≤B)(v:Vec (K:=K) d):Cube A B (clipVec A B v):=
 fun i=>clip_bound A B (v i) hAB
omit [CompleteOrder K] in
theorem clip_cube_fixed {d:Nat}(A B:K)(v:Vec (K:=K) d)(h:Cube A B v):clipVec A B v=v:=by
 funext i;exact clip_fixed _ _ _ (h i).1 (h i).2
omit [CompleteOrder K] in
theorem clip_distance {d:Nat}(A B:K)(hAB:A≤B)(v w:Vec (K:=K) d):
 distSq (clipVec A B v) (clipVec A B w)≤distSq v w:=by
 unfold distSq;apply sumV_mono;intro i;exact clip_nonexpansive A B (v i) (w i) hAB
def Legal {n:Nat}(U:Vec (K:=K) n→Prop)(e:Vec (K:=K) n×Vec (K:=K) n):Prop:=
 Closure U e.1∧Closure U e.2∧SegmentInterior U e.1 e.2
theorem finite_segments_continuum {n d:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (p b0:Vec (K:=K) n)(hp:U p)(hb0:Boundary U b0)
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
 obtain ⟨a,k,ha,hkp,hbd⟩:=dense_domain_boundary_seq (Closure U) U (Boundary U) (closure_inside U) (fun _ h=>h.1) hcover A B hAB hX p b0 hp hb0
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
#print axioms SmartNetworkSegmentFamily.finite_segments_continuum
end Field
end SmartNetworkSegmentFamily
