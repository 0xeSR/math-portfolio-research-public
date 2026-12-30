import R118RootCount
namespace R118Complete
open Lean.Grind R04PauliOperator R118Elimination R118Degree R118RimGraph R118Symmetric R118SymmetricInverse
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
theorem prefix_congr (a b:Nat→F)(m:Nat)(h:∀i,i<m→a i=b i):pre a m=pre b m:=by
 rw[prefix_range,prefix_range]
 apply sumOn_congr;intro i hi;exact h i (List.mem_range.mp hi)
theorem raw_forward_cross (r c:Nat→F)(t:F)(m i:Nat)(hi:i<m)(hc:pre c m=1)(ht:t≠1):
 (kval r t m-delta (rowSum r c t m) (colSum r c t m) (i+1))*Xval c t i=
 (kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i)*Xval c t (i+1):=by
 have hA:=forward_delta_identity r c t m i (by omega) hc ht
 have hB:=forward_delta_identity r c t m (i+1) (by omega) hc ht
 rw[prefix_succ r i] at hB
 have hR:=row_formula r c t m i (by omega)
 rw[hc] at hR
 change rowSum r c t m i=r i*Xval c t i at hR
 grind
theorem automatic_X_nonzero (r c:Nat→F)(t:F)(m:Nat)(hc:pre c m=1)(ht:t≠0)
 (hR:∀i,i<m→rowSum r c t m i≠0):
 ∀i,i≤m→Xval c t i≠0:=by
 intro i hi
 by_cases h:i=m
 · subst i;rw[X_end c t m hc];exact ht
 · have him:i<m:=by omega
   have he:=row_formula r c t m i hi
   rw[hc] at he
   change rowSum r c t m i=r i*Xval c t i at he
   intro hh;rw[hh] at he
   exact hR i him (by grind)
theorem automatic_denominators (r c:Nat→F)(t:F)(m:Nat)(hc:pre c m=1)(ht:t≠1)(ht0:t≠0)
 (hR:∀i,i<m→rowSum r c t m i≠0)(hC:∀i,i<m→colSum r c t m i≠0):
 ∀i,i<m→kval r t m-delta (rowSum r c t m) (colSum r c t m) (i+1)≠0∧
 kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i≠0:=by
 intro i hi
 have hx:=automatic_X_nonzero r c t m hc ht0 hR
 have hxi:=hx i (by omega)
 have hxj:=hx (i+1) (by omega)
 have hrec:=raw_forward_cross r c t m i hi hc ht
 have hdel:=delta_succ (rowSum r c t m) (colSum r c t m) i
 have hci:=hC i hi
 constructor
 · intro ha
   have hb:kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i=0:=by
     rw[ha] at hrec
     have hh:=congrArg (fun x=>x*(Xval c t (i+1))⁻¹) hrec;grind
   exact hci (by grind)
 · intro hb
   have ha:kval r t m-delta (rowSum r c t m) (colSum r c t m) (i+1)=0:=by
     rw[hb] at hrec
     have hh:=congrArg (fun x=>x*(Xval c t i)⁻¹) hrec;grind
   exact hci (by grind)
theorem complete_normalized_elimination (r c:Nat→F)(t:F)(m:Nat)(hc:pre c m=1)(ht:t≠1)(ht0:t≠0)
 (hN:sumOn (List.range m) (rowSum r c t m)=1)
 (hR:∀i,i<m→rowSum r c t m i≠0)(hC:∀i,i<m→colSum r c t m i≠0):
 let k:=kval r t m
 let R:=rowSum r c t m
 let C:=colSum r c t m
 let P:=Pval R C m k
 let Q:=Qval R C m k
 P≠0∧Q≠0∧P-Q≠0∧t=P/Q∧triangular r c t m=P/(P-Q)-k∧
 (∀i,i<m→inverseR R C k i=r i∧inverseC R C m k i=c i):=by
 let hx:=automatic_X_nonzero r c t m hc ht0 hR
 let hd:=automatic_denominators r c t m hc ht ht0 hR hC
 have hq:=fun i hi=>(hd i hi).2
 have hp:=fun i hi=>(hd i hi).1
 have he:=forward_elimination r c t m hc ht hN hx hq
 exact ⟨product_prefix_nonzero _ _ hp,he.1,he.2.1,he.2.2.1,he.2.2.2,fun i hi=>forward_recover_weights r c t m i hi hc ht hx hq⟩
theorem normalize_c_possible (r c:Nat→F)(t:F)(m:Nat)(hm:0<m)(hR0:rowSum r c t m 0≠0):
 pre c m≠0:=by
 have h:=row_formula r c t m 0 (by omega)
 change rowSum r c t m 0=r 0*(pre c m+(t-1)*0) at h
 intro hz;rw[hz] at h;exact hR0 (by grind)
def normalizedR (r c:Nat→F)(m i:Nat):F:=r i*pre c m
def normalizedC (c:Nat→F)(m i:Nat):F:=c i/pre c m
theorem normalized_weights_same_table (r c:Nat→F)(t:F)(m:Nat)(hc:pre c m≠0)(i j:Nat):
 table (normalizedR r c m) (normalizedC c m) t i j=table r c t i j:=by unfold table normalizedR normalizedC;grind
theorem normalized_c_sum (c:Nat→F)(m:Nat)(hc:pre c m≠0):pre (normalizedC c m) m=1:=by
 unfold normalizedC
 have he:(fun i=>c i/pre c m)=(fun i=>(1/pre c m)*c i):=by funext i;grind
 rw[he,prefix_scale];grind
theorem table_eq_marginals (r c r' c':Nat→F)(t t':F)(m:Nat)
 (h:∀i j,i<m→j<m→table r c t i j=table r' c' t' i j):
 (∀i,i<m→rowSum r c t m i=rowSum r' c' t' m i)∧
 (∀j,j<m→colSum r c t m j=colSum r' c' t' m j)∧
 triangular r c t m=triangular r' c' t' m:=by
 refine ⟨?_,?_,?_⟩
 · intro i hi;unfold rowSum;apply sumOn_congr;intro j hj;exact h i j hi (List.mem_range.mp hj)
 · intro j hj;unfold colSum;apply sumOn_congr;intro i hi;exact h i j (List.mem_range.mp hi) hj
 · unfold triangular;apply sumOn_congr;intro i hi;apply sumOn_congr;intro j hj;rw[h i j (List.mem_range.mp hi) (List.mem_range.mp hj)]
theorem t_one_table_unique (r c:Nat→F)(m:Nat)(hc:pre c m=1)
 (hN:sumOn (List.range m) (rowSum r c 1 m)=1)(i j:Nat)(hi:i<m)(hj:j<m):
 table r c 1 i j=rowSum r c 1 m i*colSum r c 1 m j:=by
 have hr:pre r m=1:=by
   have h:=total_formula r c 1 m
   rw[hN,hc] at h;grind
 rw[row_formula r c 1 m i (by omega),column_formula r c 1 m j hj,hc,hr]
 unfold table
 split <;> grind
theorem normalized_symmetric_complete (r c:Nat→F)(t:F)(m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(h2:(2:F)≠0)
 (hc:pre c m=1)(ht:t≠0)
 (hR:∀i,i<m→rowSum r c t m i=1/(m:F))(hC:∀i,i<m→colSum r c t m i=1/(m:F))
 (hT:triangular r c t m=((m:F)-1)/(2*(m:F))):
 ∃z:F,symG m z=0∧geom m z≠0∧∀i j,i<m→j<m→table r c t i j=symTable m z i j:=by
 classical
 have ha:(1/(m:F))≠0:=by grind
 have hrows:∀i,i<m→rowSum r c t m i≠0:=by intro i hi;rw[hR i hi];exact ha
 have hcols:∀i,i<m→colSum r c t m i≠0:=by intro i hi;rw[hC i hi];exact ha
 have hN:sumOn (List.range m) (rowSum r c t m)=1:=by
   have he:sumOn (List.range m) (rowSum r c t m)=sumOn (List.range m) (fun _=>1/(m:F)):=by
     apply sumOn_congr;intro i hi;exact hR i (List.mem_range.mp hi)
   rw[he,sumOn_const,List.length_range];grind
 by_cases h1:t=1
 · subst t
   refine ⟨1,symG_one m,?_,?_⟩
   · rw[geom_at_one];exact hcast
   · intro i j hi hj
     rw[t_one_table_unique r c m hc hN i j hi hj,hR i hi,hC j hj]
     have htable:= (symmetric_one_table (F:=F) m hm hcast h2).2.2 i j hi hj
     unfold table at htable
     split at htable <;> grind
 · let R:=rowSum r c t m
   let C:=colSum r c t m
   let k:=kval r t m
   have hdelta:∀i,i≤m→delta R C i=0:=by
     intro i hi
     unfold delta
     have he:pre R i=pre C i:=prefix_congr R C i (fun j hj=> (hR j (by omega)).trans (hC j (by omega)).symm)
     grind
   have hd:=automatic_denominators r c t m hc h1 ht hrows hcols
   have hx:=automatic_X_nonzero r c t m hc ht hrows
   have hm0:0<m:=by omega
   have hk:k≠0:=by
     have h0:=(hd 0 hm0).1
     change k-delta R C 1≠0 at h0
     rw[hdelta 1 (by omega)] at h0
     grind
   have hkA:k-1/(m:F)≠0:=by
     have h0:=(hd 0 hm0).2
     change k-delta R C 0-R 0≠0 at h0
     rw[hdelta 0 (by omega)] at h0
     change k-0-rowSum r c t m 0≠0 at h0
     rw[hR 0 hm0] at h0
     grind
   let z:=k/(k-1/(m:F))
   have hz0:z≠0:=by unfold z;grind
   have hz1:z≠1:=by unfold z;intro h;have hh:=congrArg (fun x=>x*(k-1/(m:F))) h;grind
   have hkz:k=symParam m z:=by
     unfold symParam z
     have hprod:(m:F)*(k/(k-1/(m:F))-1)≠0:=by
       intro h
       have hh:=congrArg (fun x=>x*(m:F)⁻¹) h
       exact hz1 (by unfold z;grind)
     grind
   have hX:∀i,i≤m→Xval c t i=z^i:=by
     intro i hi
     induction i with
     | zero=>rw[X_zero,Semiring.pow_zero]
     | succ i ih=>
       have him:i<m:=by omega
       have hh:=forward_ratio_cross r c t m i him hc h1 (hx i (by omega)) (hx (i+1) hi)
       change (k-delta R C (i+1))*Xval c t i=(k-delta R C i-R i)*Xval c t (i+1) at hh
       rw[hdelta (i+1) hi,hdelta i (by omega)] at hh
       change (k-0)*Xval c t i=(k-0-rowSum r c t m i)*Xval c t (i+1) at hh
       rw[hR i him,ih (by omega)] at hh
       rw[Semiring.pow_succ]
       unfold z
       grind
   have htz:t=z^m:=(X_end c t m hc).symm.trans (hX m (by omega))
   have hf:geom m z≠0:=by
     intro h
     have he:=geom_zero_pow m hm0 z h
     exact h1 (htz.trans he)
   have hTval:=forward_T_formula r c t m hc h1 hN
   change triangular r c t m=t/(t-1)-k at hTval
   rw[hT,htz,hkz] at hTval
   have hg:= (symmetric_T_iff_g m hm0 hcast h2 z hz1 hf).mp hTval.symm
   refine ⟨z,hg,hf,?_⟩
   intro i j hi hj
   have hri:=forward_row_price r c t m i (by omega) hc (hx i (by omega))
   rw[hR i hi,hX i (by omega)] at hri
   have hci:Xval c t (j+1)-Xval c t j=(t-1)*c j:=by unfold Xval;rw[prefix_succ];grind
   rw[hX (j+1) (by omega),hX j (by omega),htz,Semiring.pow_succ] at hci
   have hr':r i=1/((m:F)*z^i):=by
     have hn:=field_pow_nonzero z hz0 i
     have hden:(m:F)*z^i≠0:=by intro he;have hh:=congrArg (fun x=>x*(m:F)⁻¹) he;grind
     grind
   have hc':c j=z^j/geom m z:=by
     have hge:=geom_telescopes m z
     have htz1:z^m-1≠0:=by rw[←htz];grind
     grind
   have hinvr:=inverseR_uniform m hcast z hz1 hz0 i
   have hinvc:=inverseC_uniform m hcast z hz1 hf j
   have hinvt:=inverseT_uniform m hcast z hz1
   rw[←actual_symmetric_table_formula m hcast z hz1 hz0 hf i j hi hj]
   unfold table
   rw[hr',hc',htz,hinvr,hinvc,hinvt]
theorem symmetric_complete_without_c_normalization (r c:Nat→F)(t:F)(m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(h2:(2:F)≠0)
 (ht:t≠0)
 (hR:∀i,i<m→rowSum r c t m i=1/(m:F))(hC:∀i,i<m→colSum r c t m i=1/(m:F))
 (hT:triangular r c t m=((m:F)-1)/(2*(m:F))):
 ∃z:F,symG m z=0∧geom m z≠0∧∀i j,i<m→j<m→table r c t i j=symTable m z i j:=by
 have h0:rowSum r c t m 0≠0:=by rw[hR 0 (by omega)];grind
 have hc:=normalize_c_possible r c t m (by omega) h0
 let rr:=normalizedR r c m
 let cc:=normalizedC c m
 have he:∀i j,table rr cc t i j=table r c t i j:=normalized_weights_same_table r c t m hc
 have hmar:=table_eq_marginals rr cc r c t t m (fun i j _ _=>he i j)
 have hr':∀i,i<m→rowSum rr cc t m i=1/(m:F):=fun i hi=>(hmar.1 i hi).trans (hR i hi)
 have hc':∀i,i<m→colSum rr cc t m i=1/(m:F):=fun i hi=>(hmar.2.1 i hi).trans (hC i hi)
 obtain ⟨z,hg,hf,h⟩:=normalized_symmetric_complete rr cc t m hm hcast h2 (normalized_c_sum c m hc) ht hr' hc' (hmar.2.2.trans hT)
 exact ⟨z,hg,hf,fun i j hi hj=>(he i j).symm.trans (h i j hi hj)⟩
abbrev FiniteTable (m:Nat)(F:Type):=Fin m→Fin m→F
def finiteSymTable (m:Nat)(z:F):FiniteTable m F:=fun i j=>symTable m z i.val j.val
def IsSymmetricTarget (m:Nat)(W:FiniteTable m F):Prop:=
 ∃r c:Nat→F,∃t:F,t≠0∧(∀i,i<m→rowSum r c t m i=1/(m:F)∧colSum r c t m i=1/(m:F))∧
 triangular r c t m=((m:F)-1)/(2*(m:F))∧∀i j:Fin m,W i j=table r c t i.val j.val
theorem symmetric_target_iff_root (m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(h2:(2:F)≠0)(W:FiniteTable m F):
 IsSymmetricTarget m W↔∃z:F,symG m z=0∧W=finiteSymTable m z:=by
 constructor
 · rintro ⟨r,c,t,ht,hRC,hT,hW⟩
   obtain ⟨z,hg,hf,h⟩:=symmetric_complete_without_c_normalization r c t m hm hcast h2 ht (fun i hi=>(hRC i hi).1) (fun i hi=>(hRC i hi).2) hT
   exact ⟨z,hg,by funext i j;rw[hW i j];exact h i.val j.val i.isLt j.isLt⟩
 · rintro ⟨z,hg,rfl⟩
   by_cases hz:z=1
   · subst z
     have h:=symmetric_one_table (F:=F) m hm hcast h2
     exact ⟨fun _=>1/(m:F),fun _=>1/(m:F),1,by grind,h.1,h.2.1,fun i j=>(h.2.2 i.val j.val i.isLt j.isLt).symm⟩
   · have h:=symmetric_inverse_target m hm hcast hcast1 h2 z hz hg
     exact ⟨_,_,_,h.2.1,fun i hi=>⟨(h.2.2.2.1 i hi).2.2.1,(h.2.2.2.1 i hi).2.2.2⟩,h.2.2.2.2.1,fun i j=>(h.2.2.2.2.2 i.val j.val i.isLt j.isLt).symm⟩
theorem finite_sym_injective (m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(z w:F)(hz:geom m z≠0)(hw:geom m w≠0)
 (h:finiteSymTable m z=finiteSymTable m w):z=w:=by
 let i0:Fin m:=⟨0,by omega⟩
 let i1:Fin m:=⟨1,by omega⟩
 have h00:=congrArg (fun W:FiniteTable m F=>W i0 i0) h
 have h01:=congrArg (fun W:FiniteTable m F=>W i0 i1) h
 change symTable m z 0 0=symTable m w 0 0 at h00
 change symTable m z 0 1=symTable m w 0 1 at h01
 have hz':=sym_table_ratio m hm hcast z hz
 have hw':=sym_table_ratio m hm hcast w hw
 rw[h00,h01,hw'] at hz'
 exact hz'.symm
section Real
open R45ConvexHull R118RootCount
variable {G:Type}[Field G]
local instance : NatCast G:=Semiring.natCast
def IsRealTable (j:G→F)(W:FiniteTable m F):Prop:=∀a b:Fin m,IsRealImage j (W a b)
theorem inclusion_geom (j:G→F)(hj:ScalarInclusion j)(m:Nat)(x:G):j (geom m x)=geom m (j x):=by
 unfold geom
 rw[inclusion_prefix j hj]
 have he:(fun i:Nat=>j (x^i))=(fun i:Nat=>(j x)^i):=by funext i;exact inclusion_pow j hj x i
 rw[he]
theorem inclusion_sym_table (j:G→F)(hj:ScalarInclusion j)(m:Nat)(x:G)(a b:Nat):j (symTable m x a b)=symTable m (j x) a b:=by
 unfold symTable
 rw[hj.div,inclusion_pow j hj,hj.mul,inclusion_nat j hj,inclusion_geom j hj]
theorem table_real_iff (j:G→F)(hj:ScalarInclusion j)(m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(z:F)(hf:geom m z≠0):
 IsRealTable j (finiteSymTable m z)↔IsRealImage j z:=by
 constructor
 · intro h
   let i0:Fin m:=⟨0,by omega⟩
   let i1:Fin m:=⟨1,by omega⟩
   obtain ⟨a,ha⟩:=h i0 i1
   obtain ⟨b,hb⟩:=h i0 i0
   change j a=symTable m z 0 1 at ha
   change j b=symTable m z 0 0 at hb
   exact ⟨a/b,by rw[hj.div,ha,hb,sym_table_ratio m hm hcast z hf]⟩
 · rintro ⟨x,hx⟩
   intro a b
   exact ⟨symTable m x a.val b.val,by rw[inclusion_sym_table j hj m x a.val b.val,hx];rfl⟩
variable [LE G][LT G][Std.IsLinearOrder G][Std.LawfulOrderLT G][OrderedRing G]
theorem exact_symmetric_target_tables (j:G→F)(hj:ScalarInclusion j)(m:Nat)(hm:2≤m)
 (hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(hcast2:(m:F)+1≠0)(h2:(2:F)≠0)(roots:List F)(hs:SplitSymG m roots):
 ∃tables:List (FiniteTable m F),tables.Nodup∧tables.length=m-1∧
 (∀W,W∈tables↔IsSymmetricTarget m W)∧
 (open Classical in (tables.filter (fun W=>decide (IsRealTable j W))).length=(if m%2=1 then 2 else 1))∧
 (open Classical in (tables.filter (fun W=>decide (¬IsRealTable j W))).length=(if m%2=1 then m-3 else m-2)):=by
 classical
 obtain ⟨hnd,hlen,hmem⟩:=split_root_bijection m hm hcast hcast1 hcast2 h2 roots hs
 obtain ⟨_,hr,hnr⟩:=split_exact_real_count j hj m hm hcast hcast1 hcast2 h2 roots hs
 let tables:=roots.map (finiteSymTable m)
 have hgeom:∀z,z∈roots→geom m z≠0:=fun z hz=>g_root_geom_nonzero m (by omega) hcast h2 z ((hmem z).mpr hz)
 refine ⟨tables,?_,?_,?_,?_,?_⟩
 · unfold tables
   apply R04Finite.nodup_map_of_injective _ _ hnd
   intro z w hz hw he;exact finite_sym_injective m hm hcast z w (hgeom z hz) (hgeom w hw) he
 · unfold tables;rw[List.length_map,hlen]
 · intro W
   rw[symmetric_target_iff_root m hm hcast hcast1 h2 W]
   unfold tables
   constructor
   · intro h;obtain ⟨z,hz,he⟩:=List.mem_map.mp h;exact ⟨z,(hmem z).mpr hz,he.symm⟩
   · rintro ⟨z,hz,rfl⟩;exact List.mem_map.mpr ⟨z,(hmem z).mp hz,rfl⟩
 · have hf:(tables.filter (fun W=>decide (IsRealTable j W)))=(roots.filter (fun z=>decide (IsRealImage j z))).map (finiteSymTable m):=by
     unfold tables
     rw[List.filter_map]
     apply congrArg (List.map (finiteSymTable m))
     apply List.filter_congr
     intro z hz
     change decide (IsRealTable j (finiteSymTable m z))=decide (IsRealImage j z)
     simp only[table_real_iff j hj m hm hcast z (hgeom z hz)]
   rw[hf,List.length_map,hr]
 · have hf:(tables.filter (fun W=>decide (¬IsRealTable j W)))=(roots.filter (fun z=>decide (¬IsRealImage j z))).map (finiteSymTable m):=by
     unfold tables
     rw[List.filter_map]
     apply congrArg (List.map (finiteSymTable m))
     apply List.filter_congr
     intro z hz
     change decide (¬IsRealTable j (finiteSymTable m z))=decide (¬IsRealImage j z)
     simp only[table_real_iff j hj m hm hcast z (hgeom z hz)]
   rw[hf,List.length_map,hnr]
end Real
#print axioms exact_symmetric_target_tables
#print axioms symmetric_target_iff_root
#print axioms symmetric_complete_without_c_normalization
#print axioms complete_normalized_elimination
#print axioms normalize_c_possible
#print axioms t_one_table_unique
end R118Complete

