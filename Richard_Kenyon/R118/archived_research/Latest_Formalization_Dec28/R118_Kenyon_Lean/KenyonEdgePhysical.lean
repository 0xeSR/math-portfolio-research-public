import KenyonEdgeCoordinates
namespace KenyonEdgePhysical
open Lean.Grind R04PauliOperator R118Elimination R118Degree R118RimGraph R118Gauge KenyonMarginChamber KenyonRimFiber KenyonEdgeCoordinates
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
theorem pre_congr_local (a b:Nat→K)(m:Nat)(h:∀i,i<m→a i=b i):pre a m=pre b m:=by
 induction m with
 |zero=>rfl
 |succ m ih=>rw[prefix_succ,prefix_succ,ih (fun i hi=>h i (by omega)),h m (by omega)]
theorem pre_zero_local (m:Nat):pre (fun _:Nat=>(0:K)) m=0:=by
 induction m with
 |zero=>rfl
 |succ m ih=>rw[prefix_succ,ih];grind
theorem suffix_pre (a:Nat→K)(m s:Nat)(hs:s<m):
 suffixSum a m s=pre a m-pre a (s+1):=by
 unfold suffixSum
 rw[←prefix_range]
 induction m with
 |zero=>omega
 |succ m ih=>
   by_cases he:s=m
   · subst s
     have hzero:pre (fun j=>if m<j then a j else 0) (m+1)=0:=by
       rw[pre_congr_local _ (fun _=>0) _ (fun i hi=>by rw[if_neg (by omega)]),pre_zero_local]
     rw[hzero]
     grind
   · rw[prefix_succ,if_pos (by omega),ih (by omega),prefix_succ a m]
     grind
def originalA (m:Nat)(w:Rim K)(s:Nat):K:=
 sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>normalizedMatching w.a w.b w.r w.c m i j*fieldIndicator (aEdge i j s)))
def originalB (m:Nat)(w:Rim K)(s:Nat):K:=
 sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>normalizedMatching w.a w.b w.r w.c m i j*fieldIndicator (bEdge i j s)))
def physicalEdges (m:Nat)(w:Rim K):EdgeData K:=
 ⟨fun i=>if i<m then originalA m w i else 0,fun i=>if i<m then originalB m w i else 0,
  fun i=>if i<m then normalizedRow w.a w.b w.r w.c m i else 0,
  fun i=>if i<m then normalizedCol w.a w.b w.r w.c m i else 0⟩
theorem canonical_edge_equal (m:Nat)(w:Rim K)(r c:Nat→K)(t:K)(s:Nat)
 (h:∀i j,i<m→j<m→normalizedMatching w.a w.b w.r w.c m i j=table r c t i j):
 originalA m w s=aMarginal r c t m s∧originalB m w s=bMarginal r c t m s:=by
 constructor
 · unfold originalA aMarginal
   apply sumOn_congr
   intro i hi
   apply sumOn_congr
   intro j hj
   rw[h i j (List.mem_range.mp hi) (List.mem_range.mp hj)]
 · unfold originalB bMarginal
   apply sumOn_congr
   intro i hi
   apply sumOn_congr
   intro j hj
   rw[h i j (List.mem_range.mp hi) (List.mem_range.mp hj)]
theorem physical_rim_marginals (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v)(w:Rim K)(hw:RimTarget m v w)
 (s:Nat)(hs:s<m):
 originalA m w s=1-v.R s-v.T-delta v.R v.C s∧originalB m w s=v.T+delta v.R v.C (s+1):=by
 obtain ⟨r,c,t,ht,hN,he,hTotal⟩:=every_rim_weight_table_is_canonical w.a w.b w.r w.c m hm
   (fun i hi=>(hw.1.1 i hi).1) (fun i hi=>(hw.1.1 i hi).2.1)
   (fun i hi=>(hw.1.1 i hi).2.2.1) (fun i hi=>(hw.1.1 i hi).2.2.2) hw.1.2
 have hM:=original_canonical_marginals w.a w.b w.r w.c r c t m he
 have hR:∀i,i<m→rowSum r c t m i=v.R i:=fun i hi=>((hM.1 i hi).1).symm.trans (hw.2.1 i hi).1
 have hC:∀i,i<m→colSum r c t m i=v.C i:=fun i hi=>((hM.1 i hi).2).symm.trans (hw.2.1 i hi).2
 have hT:triangular r c t m=v.T:=hM.2.symm.trans hw.2.2
 have hSuffixR:suffixSum (rowSum r c t m) m s=suffixSum v.R m s:=by
   unfold suffixSum
   apply sumOn_congr
   intro i hi
   rw[hR i (List.mem_range.mp hi)]
 have hSuffixC:suffixSum (colSum r c t m) m s=suffixSum v.C m s:=by
   unfold suffixSum
   apply sumOn_congr
   intro i hi
   rw[hC i (List.mem_range.mp hi)]
 have hB:bMarginal r c t m s=v.T+delta v.R v.C (s+1):=by
   rw[b_marginal_affine,hT,hSuffixC,hSuffixR,suffix_pre v.C m s hs,suffix_pre v.R m s hs,hn.1,hn.2.1]
   unfold delta
   grind
 have hA:aMarginal r c t m s=1-v.R s-v.T-delta v.R v.C s:=by
   rw[a_marginal_affine r c t m s hs hTotal,hC s hs,hB,delta_succ]
   grind
 have hh:=canonical_edge_equal m w r c t s he
 exact ⟨hh.1.trans hA,hh.2.trans hB⟩
theorem physical_encode (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v)(w:Rim K)(hw:RimTarget m v w):
 physicalEdges m w=encode m v:=by
 have hA:(physicalEdges m w).A=(encode m v).A:=by
   funext i
   change (if i<m then originalA m w i else 0)=(if i<m then 1-v.R i-v.T-delta v.R v.C i else 0)
   by_cases hi:i<m
   · rw[if_pos hi,if_pos hi,(physical_rim_marginals m hm v hn w hw i hi).1]
   · rw[if_neg hi,if_neg hi]
 have hB:(physicalEdges m w).B=(encode m v).B:=by
   funext i
   change (if i<m then originalB m w i else 0)=(if i<m then v.T+delta v.R v.C (i+1) else 0)
   by_cases hi:i<m
   · rw[if_pos hi,if_pos hi,(physical_rim_marginals m hm v hn w hw i hi).2]
   · rw[if_neg hi,if_neg hi]
 have hR:(physicalEdges m w).R=(encode m v).R:=by
   funext i
   change (if i<m then normalizedRow w.a w.b w.r w.c m i else 0)=v.R i
   by_cases hi:i<m
   · rw[if_pos hi,(hw.2.1 i hi).1]
   · rw[if_neg hi,(hn.2.2 i (by omega)).1]
 have hC:(physicalEdges m w).C=(encode m v).C:=by
   funext i
   change (if i<m then normalizedCol w.a w.b w.r w.c m i else 0)=v.C i
   by_cases hi:i<m
   · rw[if_pos hi,(hw.2.1 i hi).2]
   · rw[if_neg hi,(hn.2.2 i (by omega)).2]
 have ext:∀x y:EdgeData K,x.A=y.A→x.B=y.B→x.R=y.R→x.C=y.C→x=y:=by intro x y ha hb hr hc;cases x;cases y;simp_all
 exact ext _ _ hA hB hR hC
theorem original_B_last (m:Nat)(w:Rim K):
 originalB m w (m-1)=normalizedTriangular w.a w.b w.r w.c m:=by
 unfold originalB normalizedTriangular
 apply sumOn_congr
 intro i hi
 apply sumOn_congr
 intro j hj
 have he:=b_last_iff m i j (List.mem_range.mp hi) (List.mem_range.mp hj)
 unfold fieldIndicator
 by_cases h:j<i
 · rw[if_pos h,if_pos (he.mpr h)]
   grind
 · have hh:¬bEdge i j (m-1)=true:=fun h'=>h (he.mp h')
   rw[if_neg h,if_neg hh]
   grind
def EdgeTarget (m:Nat)(E:EdgeData K)(w:Rim K):Prop:=NonzeroRim w.a w.b w.r w.c m∧physicalEdges m w=E
theorem edge_target_iff (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v)(w:Rim K):
 EdgeTarget m (encode m v) w↔RimTarget m v w:=by
 constructor
 · rintro ⟨hNon,he⟩
   refine ⟨hNon,?_,?_⟩
   · intro i hi
     have hR:=congrArg (fun x:EdgeData K=>x.R i) he
     have hC:=congrArg (fun x:EdgeData K=>x.C i) he
     change (if i<m then normalizedRow w.a w.b w.r w.c m i else 0)=v.R i at hR
     change (if i<m then normalizedCol w.a w.b w.r w.c m i else 0)=v.C i at hC
     rw[if_pos hi] at hR hC
     exact ⟨hR,hC⟩
   · have hB:=congrArg (fun x:EdgeData K=>x.B (m-1)) he
     change (if m-1<m then originalB m w (m-1) else 0)=(encode m v).B (m-1) at hB
     rw[if_pos (by omega),original_B_last,encode_B_last m hm v hn] at hB
     exact hB
 · intro hw
   exact ⟨hw.1,physical_encode m hm v hn w hw⟩
end KenyonEdgePhysical
#print axioms KenyonEdgePhysical.physical_rim_marginals
#print axioms KenyonEdgePhysical.physical_encode
#print axioms KenyonEdgePhysical.edge_target_iff

