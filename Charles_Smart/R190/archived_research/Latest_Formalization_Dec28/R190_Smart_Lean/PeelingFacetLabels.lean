import PeelingLaws
namespace PeelingFacetLabels
open Lean.Grind PeelingProfiles PeelingTaylor PeelingInterlace
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def sameSign (a b:K):Prop:=(0<a↔0<b)∧(a<0↔b<0)
theorem sign_eventually (f:Nat→K)(a:K)(h:Lim f a)(ha:a≠0):Ev (fun n=>sameSign a (f n)):=by
 by_cases hp:0<a
 · obtain ⟨N,hN⟩:=h (a/2) (div_pos _ _ hp (by grind))
   refine ⟨N,?_⟩
   intro n hn
   have h1:=hN n hn
   unfold AbsLE at h1
   unfold sameSign
   grind
 · have hn:a<0:=by grind
   obtain ⟨N,hN⟩:=h ((-a)/2) (div_pos _ _ (by grind) (by grind))
   refine ⟨N,?_⟩
   intro n hn'
   have h1:=hN n hn'
   unfold AbsLE at h1
   unfold sameSign
   grind
theorem finite_event_all {A:Type}(L:List A)(P:A→Nat→Prop)(h:∀a∈L,Ev (P a)):
 Ev (fun n=>∀a∈L,P a n):=by
 induction L with
 |nil=>exact ⟨0,by intro n hn a ha;exact False.elim (List.not_mem_nil ha)⟩
 |cons a L ih=>
   obtain ⟨N,hN⟩:=h a List.mem_cons_self
   obtain ⟨M,hM⟩:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   refine ⟨max N M,?_⟩
   intro n hn b hb
   rcases List.mem_cons.mp hb with he|ht
   · rw[he];exact hN n (by omega)
   · exact hM n (by omega) b ht
def facet {n d:Nat}(O:(Fin d→Fin n)→Fin n→K)(L:List (Fin n))(q:Fin d→Fin n):Prop:=
 (∀i,q i∈L)∧Function.Injective q∧
   ((∀j∈L,(∀i,q i≠j)→0<O q j)∨(∀j∈L,(∀i,q i≠j)→O q j<0))
def isVertex {n d:Nat}(O:(Fin d→Fin n)→Fin n→K)(L:List (Fin n))(j:Fin n):Prop:=
 ∃q:Fin d→Fin n,facet O L q∧∃i,q i=j
theorem facet_sign_invariant {n d:Nat}(O O':(Fin d→Fin n)→Fin n→K)(L:List (Fin n))
 (h:∀q:Fin d→Fin n,∀j, Function.Injective q→(∀i,q i≠j)→sameSign (O q j) (O' q j))(q:Fin d→Fin n):
 facet O L q↔facet O' L q:=by
 unfold facet
 constructor
 · intro hf
   refine ⟨hf.1,hf.2.1,?_⟩
   rcases hf.2.2 with hP|hN
   · exact Or.inl (fun j hj hq=>(h q j hf.2.1 hq).1.mp (hP j hj hq))
   · exact Or.inr (fun j hj hq=>(h q j hf.2.1 hq).2.mp (hN j hj hq))
 · intro hf
   refine ⟨hf.1,hf.2.1,?_⟩
   rcases hf.2.2 with hP|hN
   · exact Or.inl (fun j hj hq=>(h q j hf.2.1 hq).1.mpr (hP j hj hq))
   · exact Or.inr (fun j hj hq=>(h q j hf.2.1 hq).2.mpr (hN j hj hq))
theorem vertex_sign_invariant {n d:Nat}(O O':(Fin d→Fin n)→Fin n→K)(L:List (Fin n))
 (h:∀q:Fin d→Fin n,∀j, Function.Injective q→(∀i,q i≠j)→sameSign (O q j) (O' q j))(j:Fin n):
 isVertex O L j↔isVertex O' L j:=by
 constructor
 · intro hh
   obtain ⟨q,hq,hj⟩:=hh
   exact ⟨q,(facet_sign_invariant O O' L h q).mp hq,hj⟩
 · intro hh
   obtain ⟨q,hq,hj⟩:=hh
   exact ⟨q,(facet_sign_invariant O O' L h q).mpr hq,hj⟩
noncomputable def peelNext {n d:Nat}(O:(Fin d→Fin n)→Fin n→K)(L:List (Fin n)):List (Fin n):=by
 classical
 exact L.filter (fun j=>decide (¬isVertex O L j))
theorem peel_next_invariant {n d:Nat}(O O':(Fin d→Fin n)→Fin n→K)(L:List (Fin n))
 (h:∀q:Fin d→Fin n,∀j, Function.Injective q→(∀i,q i≠j)→sameSign (O q j) (O' q j)):
 peelNext O L=peelNext O' L:=by
 classical
 unfold peelNext
 congr 1
 funext j
 have hh:=vertex_sign_invariant O O' L h j
 by_cases ht:isVertex O L j
 · have ht':isVertex O' L j:=hh.mp ht
   have hn:¬(¬isVertex O L j):=fun h=>h ht
   have hn':¬(¬isVertex O' L j):=fun h=>h ht'
   simp[hn,hn']
 · have ht':¬isVertex O' L j:=fun h'=>ht (hh.mpr h')
   simp[ht,ht']
noncomputable def peelLabels {n d:Nat}(O:(Fin d→Fin n)→Fin n→K)(L:List (Fin n)):Nat→List (Fin n)
 |0=>L
 |t+1=>peelNext O (peelLabels O L t)
theorem peel_labels_invariant {n d:Nat}(O O':(Fin d→Fin n)→Fin n→K)(L:List (Fin n))
 (h:∀q:Fin d→Fin n,∀j, Function.Injective q→(∀i,q i≠j)→sameSign (O q j) (O' q j))(t:Nat):
 peelLabels O L t=peelLabels O' L t:=by
 induction t with
 |zero=>rfl
 |succ t ih=>rw[peelLabels,peelLabels,ih,peel_next_invariant O O' _ h]
theorem finite_orientations_eventually {n d:Nat}(O:(Fin d→Fin n)→Fin n→K)(ON:Nat→(Fin d→Fin n)→Fin n→K)
 (tests:List ((Fin d→Fin n)×Fin n))
 (hCover:∀q:Fin d→Fin n,∀j,Function.Injective q→(∀i,q i≠j)→(q,j)∈tests)
 (hNonzero:∀p∈tests,O p.1 p.2≠0)
 (hLim:∀p∈tests,Lim (fun N=>ON N p.1 p.2) (O p.1 p.2)):
 Ev (fun N=>∀L:List (Fin n),∀t,peelLabels O L t=peelLabels (ON N) L t):=by
 have h:=finite_event_all tests (fun p N=>sameSign (O p.1 p.2) (ON N p.1 p.2))
    (fun p hp=>sign_eventually _ _ (hLim p hp) (hNonzero p hp))
 obtain ⟨N,hN⟩:=h
 refine ⟨N,?_⟩
 intro m hm L t
 exact peel_labels_invariant O (ON m) L (fun q j hI hq=>hN m hm (q,j) (hCover q j hI hq)) t
#print axioms sign_eventually
#print axioms finite_event_all
#print axioms facet_sign_invariant
#print axioms vertex_sign_invariant
#print axioms peel_next_invariant
#print axioms peel_labels_invariant
#print axioms finite_orientations_eventually
end PeelingFacetLabels

