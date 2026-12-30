import R118Simple
import R45ConvexHull
namespace R118RootCount
open Lean.Grind R04PauliOperator R118Elimination R118Degree R118RimGraph R118Symmetric R118SymmetricInverse R118Simple R45ConvexHull
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
def derivEval (p:PolyCoeff F)(d:Nat)(x:F):F:=pre (fun i=>((i:F)+1)*p (i+1)*x^i) d
theorem deriv_eval_mulRoot (a:F)(p:PolyCoeff F)(d:Nat)(x:F)(h:degreeBound p d):
 derivEval (mulRoot a p) (d+1) x=evalPoly p d x+(x-a)*derivEval p d x:=by
 unfold derivEval mulRoot evalPoly
 have he:(fun i:Nat=>((i:F)+1)*(shiftPoly p (i+1)-a*p (i+1))*x^i)=
  (fun i:Nat=>((p i*x^i)+((i:F)*p i*x^i))-a*(((i:F)+1)*p (i+1)*x^i)):=by
   funext i;rw[shiftPoly];grind
 rw[he,prefix_sub,prefix_linear,prefix_scale]
 have h1:∀m:Nat,pre (fun i:Nat=>(i:F)*p i*x^i) (m+1)=x*pre (fun i:Nat=>((i:F)+1)*p (i+1)*x^i) m:=by
   intro m;induction m with
   | zero=>change (0:F)+((0:Nat):F)*p 0*x^0=x*0;rw[Semiring.natCast_zero];grind
   | succ m ih=>rw[prefix_succ,ih,prefix_succ,Semiring.natCast_succ,Semiring.pow_succ];grind
 rw[h1]
 have h2:pre (fun i:Nat=>((i:F)+1)*p (i+1)*x^i) (d+1)=pre (fun i:Nat=>((i:F)+1)*p (i+1)*x^i) d:=by
   rw[prefix_succ,h (d+1) (by omega)];grind
 rw[h2];grind
theorem eval_root_mem_zero (roots:List F)(z:F)(hz:z∈roots):evalPoly (rootPoly roots) roots.length z=0:=by
 rw[eval_rootPoly]
 induction roots with
 | nil=>cases hz
 | cons a as ih=>
   change (z-a)*prodList (as.map (fun a=>z-a))=0
   rcases List.mem_cons.mp hz with he|he
   · rw[he];grind
   · rw[ih he];grind
theorem prodList_nonzero_of_all (l:List F)(h:∀a,a∈l→a≠0):prodList l≠0:=by
 induction l with
 | nil=>change (1:F)≠0;grind
 | cons a as ih=>
   have ha:=h a (by simp)
   have hb:=ih (fun b hb=>h b (List.mem_cons.mpr (Or.inr hb)))
   change a*prodList as≠0
   intro he;have hh:=congrArg (fun x=>x*a⁻¹) he;grind
theorem eval_root_zero_iff (roots:List F)(z:F):evalPoly (rootPoly roots) roots.length z=0↔z∈roots:=by
 constructor
 · intro h
   apply Classical.byContradiction
   intro hn
   rw[eval_rootPoly] at h
   apply prodList_nonzero_of_all _ _ h
   intro a ha
   obtain ⟨r,hr,he⟩:=List.mem_map.mp ha
   intro ha0
   have hh:z=r:=by grind
   exact hn (hh.symm ▸ hr)
 · exact eval_root_mem_zero roots z
theorem root_deriv_nonzero_implies_nodup (roots:List F)
 (h:∀z,z∈roots→derivEval (rootPoly roots) roots.length z≠0):roots.Nodup:=by
 induction roots with
 | nil=>simp
 | cons a as ih=>
   apply List.nodup_cons.mpr
   constructor
   · intro ha
     have hh:=h a (by simp)
     apply hh
     change derivEval (mulRoot a (rootPoly as)) (as.length+1) a=0
     rw[deriv_eval_mulRoot a _ _ a (root_poly_bound as),eval_root_mem_zero as a ha]
     grind
   · apply ih
     intro z hz
     have hh:=h z (by simp[hz])
     intro he
     apply hh
     change derivEval (mulRoot a (rootPoly as)) (as.length+1) z=0
     rw[deriv_eval_mulRoot a _ _ z (root_poly_bound as),eval_root_mem_zero as z hz,he]
     grind
theorem deriv_eval_scale (p:PolyCoeff F)(d:Nat)(a x:F):derivEval (fun i=>a*p i) d x=a*derivEval p d x:=by
 unfold derivEval
 have he:(fun i:Nat=>((i:F)+1)*(a*p (i+1))*x^i)=(fun i:Nat=>a*(((i:F)+1)*p (i+1)*x^i)):=by funext i;grind
 rw[he,prefix_scale]
theorem eval_scale (p:PolyCoeff F)(d:Nat)(a x:F):evalPoly (fun i=>a*p i) d x=a*evalPoly p d x:=by
 unfold evalPoly
 have he:(fun i:Nat=>(a*p i)*x^i)=(fun i:Nat=>a*(p i*x^i)):=by funext i;grind
 rw[he,prefix_scale]
theorem symGD_is_derivEval (m:Nat)(hm:2≤m)(z:F):symGD m z=derivEval (gPoly m) (m-1) z:=by
 unfold derivEval
 have hh:=eval_g_derivative m hm z
 unfold evalPoly derivCoeff at hh
 have he:m-2+1=m-1:=by omega
 rw[he] at hh
 exact hh.symm
def SplitSymG (m:Nat)(roots:List F):Prop:=roots.length=m-1∧∀i,gPoly (F:=F) m i=((m:F)-1)*rootPoly roots i
theorem split_root_bijection (m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(hcast2:(m:F)+1≠0)
 (h2:(2:F)≠0)(roots:List F)(hs:SplitSymG m roots):
 roots.Nodup∧roots.length=m-1∧∀z,symG m z=0↔z∈roots:=by
 have hp:gPoly (F:=F) m=(fun i=>((m:F)-1)*rootPoly roots i):=funext hs.2
 have hmem:∀z,symG m z=0↔z∈roots:=by
   intro z
   rw[←eval_g_poly m (by omega),hp,eval_scale,←hs.1]
   constructor
   · intro h
     have hh:=congrArg (fun x=>x*((m:F)-1)⁻¹) h
     have he:evalPoly (rootPoly roots) roots.length z=0:=by grind
     exact (eval_root_zero_iff roots z).mp he
   · intro h
     rw[eval_root_mem_zero roots z h];grind
 refine ⟨?_,hs.1,hmem⟩
 apply root_deriv_nonzero_implies_nodup
 intro z hz
 have h:=g_all_roots_simple m hm hcast hcast1 hcast2 h2 z ((hmem z).mpr hz)
 rw[symGD_is_derivEval m hm z,hp,deriv_eval_scale,←hs.1] at h
 intro he
 rw[he] at h
 exact h (by grind)
section Real
variable {G:Type}[Field G]
local instance : NatCast G:=Semiring.natCast
theorem inclusion_neg (j:G→F)(hj:ScalarInclusion j)(x:G):j (-x)= -(j x):=by
 have h:(-x)+x=0:=by grind
 have hh:=congrArg j h
 rw[hj.add,hj.zero] at hh
 grind
theorem inclusion_sub (j:G→F)(hj:ScalarInclusion j)(x y:G):j (x-y)=j x-j y:=by
 have he:x-y=x+(-y):=by grind
 rw[he,hj.add,inclusion_neg j hj];grind
theorem inclusion_injective (j:G→F)(hj:ScalarInclusion j)(a b:G)(h:j a=j b):a=b:=by
 apply Classical.byContradiction
 intro hn
 have he:a-b≠0:=by grind
 have hz:j (a-b)=0:=by rw[inclusion_sub j hj,h];grind
 have hh:(a-b)/(a-b)=1:=by grind
 have he':=congrArg j hh
 rw[hj.div,hj.one,hz] at he'
 grind
theorem inclusion_pow (j:G→F)(hj:ScalarInclusion j)(x:G)(m:Nat):j (x^m)=(j x)^m:=by
 induction m with
 | zero=>rw[Semiring.pow_zero,Semiring.pow_zero,hj.one]
 | succ m ih=>rw[Semiring.pow_succ,Semiring.pow_succ,hj.mul,ih]
theorem inclusion_prefix (j:G→F)(hj:ScalarInclusion j)(a:Nat→G)(m:Nat):j (pre a m)=pre (fun i=>j (a i)) m:=by
 induction m with
 | zero=>change j 0=0;exact hj.zero
 | succ m ih=>rw[prefix_succ,prefix_succ,hj.add,ih]
theorem inclusion_symG (j:G→F)(hj:ScalarInclusion j)(m:Nat)(x:G):j (symG m x)=symG m (j x):=by
 unfold symG
 rw[inclusion_prefix j hj]
 have he:(fun i:Nat=>j ((2*(i:G)-((m:G)-1))*x^i))=(fun i:Nat=>(2*(i:F)-((m:F)-1))*(j x)^i):=by
   funext i
   rw[hj.mul,inclusion_sub j hj,hj.mul,inclusion_nat j hj,inclusion_sub j hj,inclusion_nat j hj,hj.one,inclusion_pow j hj]
   have h2G:(2:G)=1+1:=by grind
   have h2F:(2:F)=1+1:=by grind
   rw[h2G,h2F,hj.add,hj.one]
 rw[he]
def IsRealImage (j:G→F)(z:F):Prop:=∃x:G,j x=z
theorem filter_partition_length {α:Type}(l:List α)(p:α→Bool):
 (l.filter p).length+(l.filter (fun a=> !(p a))).length=l.length:=by
 induction l with
 | nil=>rfl
 | cons a as ih=>
   simp only[List.filter_cons]
   cases hp:p a <;> simp <;> omega
variable [LE G][LT G][Std.IsLinearOrder G][Std.LawfulOrderLT G][OrderedRing G]
theorem real_image_root_iff (j:G→F)(hj:ScalarInclusion j)(m:Nat)(hm:2≤m)(z:F)(hg:symG m z=0):
 IsRealImage j z↔z=1∨(z= -1∧m%2=1):=by
 constructor
 · rintro ⟨x,hx⟩
   have h:=inclusion_symG j hj m x
   rw[hx,hg] at h
   have hz:symG m x=0:=inclusion_injective j hj _ _ (h.trans hj.zero.symm)
   rcases (all_real_roots_exact m hm x).mp hz with h|⟨h,hpar⟩
   · subst x;left;exact hx.symm.trans hj.one
   · rw[h,inclusion_neg j hj,hj.one] at hx;exact Or.inr ⟨hx.symm,hpar⟩
 · rintro (h|⟨h,hpar⟩)
   · rw[h];exact ⟨1,hj.one⟩
   · rw[h];exact ⟨-1,by rw[inclusion_neg j hj,hj.one]⟩
theorem split_exact_real_count (j:G→F)(hj:ScalarInclusion j)(m:Nat)(hm:2≤m)
 (hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(hcast2:(m:F)+1≠0)(h2:(2:F)≠0)
 (roots:List F)(hs:SplitSymG m roots):
 roots.Nodup∧
 (open Classical in (roots.filter (fun z=>decide (IsRealImage j z))).length=(if m%2=1 then 2 else 1))∧
 (open Classical in (roots.filter (fun z=>decide (¬IsRealImage j z))).length=(if m%2=1 then m-3 else m-2)):=by
 classical
 obtain ⟨hnd,hlen,hmem⟩:=split_root_bijection m hm hcast hcast1 hcast2 h2 roots hs
 let p:F→Bool:=fun z=>decide (IsRealImage j z)
 have hm1:(1:F)≠ -1:=by grind
 have hz1:(1:F)∈roots:=(hmem 1).mp (symG_one m)
 have hlenp:(roots.filter p).length=(if m%2=1 then 2 else 1):=by
   by_cases hpar:m%2=1
   · rw[if_pos hpar]
     have hz2:(-1:F)∈roots:=by
       have hgG:symG (F:=G) m (-1)=0:=(all_real_roots_exact m hm (-1)).mpr (Or.inr ⟨rfl,hpar⟩)
       have h:=inclusion_symG j hj m (-1:G)
       rw[inclusion_neg j hj,hj.one,hgG,hj.zero] at h
       exact (hmem (-1)).mp h.symm
     have hp:(roots.filter p).Perm [1,-1]:=by
       apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hnd) (by simp[hm1])).mpr
       intro z
       rw[List.mem_filter,List.mem_cons,List.mem_cons,List.mem_nil_iff,or_false]
       change z∈roots∧decide (IsRealImage j z)=true↔z=1∨z= -1
       rw[decide_eq_true_eq]
       constructor
       · rintro ⟨hz,hr⟩
         have hg:=(hmem z).mpr hz
         have hreal:=(real_image_root_iff j hj m hm z hg).mp hr
         exact hreal.elim Or.inl (fun h=>Or.inr h.1)
       · intro h
         rcases h with h|h
         · subst z;exact ⟨hz1,⟨1,hj.one⟩⟩
         · subst z;exact ⟨hz2,⟨-1,by rw[inclusion_neg j hj,hj.one]⟩⟩
     exact hp.length_eq
   · rw[if_neg hpar]
     have hp:(roots.filter p).Perm [1]:=by
       apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hnd) (by simp)).mpr
       intro z
       rw[List.mem_filter,List.mem_singleton]
       change z∈roots∧decide (IsRealImage j z)=true↔z=1
       rw[decide_eq_true_eq]
       constructor
       · rintro ⟨hz,hr⟩
         have hreal:=(real_image_root_iff j hj m hm z ((hmem z).mpr hz)).mp hr
         rcases hreal with h|h
         · exact h
         · exact False.elim (hpar h.2)
       · intro h;subst z;exact ⟨hz1,⟨1,hj.one⟩⟩
     exact hp.length_eq
 refine ⟨hnd,hlenp,?_⟩
 have hpart:=filter_partition_length roots p
 have hfilter:(fun z:F=>decide (¬IsRealImage j z))=(fun z=> !(p z)):=by
   funext z;unfold p;rw[decide_not]
 rw[hfilter]
 rw[hlenp,hlen] at hpart
 by_cases hpar:m%2=1
 · rw[if_pos hpar];rw[if_pos hpar] at hpart;omega
 · rw[if_neg hpar];rw[if_neg hpar] at hpart;omega
end Real
#print axioms split_exact_real_count
#print axioms split_root_bijection
end R118RootCount

