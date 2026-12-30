
import R04PackedCSS
namespace R04FlaggedEntropy
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R04Reindex R04Multiblock
set_option maxHeartbeats 1500000
theorem sum_const_nat {α:Type}(l:List α)(c:Nat):(l.map (fun _=>c)).sum=l.length*c:=by
 induction l with
 | nil=>simp
 | cons a xs ih=>rw[List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul];omega
theorem allChoices_length {n:Nat}(bs:List (Block n)):(allChoices bs).length=29^bs.length:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>
   rw[allChoices,List.length_flatMap]
   have hm:patterns29.map (fun S=>((allChoices bs).map (fun rs=>choosePair b S::rs)).length)=
      patterns29.map (fun _=>(allChoices bs).length):=by
     apply List.map_congr_left
     intro S _;rw[List.length_map]
   rw[hm,sum_const_nat,patterns29_length,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]
section Field
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
local instance : IntCast F:=Ring.intCast
def spectralEntropy (log2:F→F)(values:List F):F:=sumOn values (fun lam=> -(lam*log2 lam))
theorem sumOn_flatMap {α β:Type}(l:List α)(f:α→List β)(g:β→F):
 sumOn (l.flatMap f) g=sumOn l (fun a=>sumOn (f a) g):=by
 have ha:∀l m:List β,sumOn (l++m) g=sumOn l g+sumOn m g:=by
   intro l m
   induction l with
   | nil=>simp[sumOn];grind
   | cons a l ih=>rw[List.cons_append,sumOn,sumOn,ih];grind
 induction l with
 | nil=>rfl
 | cons a l ih=>rw[List.flatMap_cons,ha,ih,sumOn]
theorem sumOn_int_cast {α:Type}(l:List α)(f:α→Int):
 sumOn l (fun a=>(f a:F))=(((l.map f).sum:Int):F):=by
 induction l with
 | nil=>simp[sumOn];grind
 | cons a xs ih=>rw[sumOn,List.map_cons,List.sum_cons,Ring.intCast_add,ih]
theorem entropy_scaled (log2:F→F)(p:F)(_hp:p≠0)(values:List F)
 (hlog:∀x,x≠0→log2 (p*x)=log2 p+log2 x):
 spectralEntropy log2 (values.map (fun x=>p*x))=
 p*spectralEntropy log2 values-p*log2 p*sumOn values (fun x=>x):=by
 unfold spectralEntropy
 rw[sumOn_map]
 have hm:(fun x=> -((p*x)*log2 (p*x)))=
   (fun x=> p*(-(x*log2 x))+ (-(p*log2 p))*x):=by
   funext x
   by_cases h:x=0
   · rw[h];grind
   · rw[hlog x h];grind
 change sumOn values (fun x=> -((p*x)*log2 (p*x)))=_
 rw[hm,sumOn_add,sumOn_mul_left,sumOn_mul_left]
 grind
def weightedSpectrum (flags:List (F×List F)):List F:=flags.flatMap (fun p=>p.2.map (fun x=>p.1*x))
theorem flagged_spectral_entropy (log2:F→F)(flags:List (F×List F))
 (hProb:∀p,p∈flags→p.1≠0)
 (hNorm:∀p,p∈flags→sumOn p.2 (fun x=>x)=1)
 (hlog:∀p,p∈flags→∀x,x≠0→log2 (p.1*x)=log2 p.1+log2 x):
 spectralEntropy log2 (weightedSpectrum flags)=
 sumOn flags (fun p=>p.1*spectralEntropy log2 p.2)-sumOn flags (fun p=>p.1*log2 p.1):=by
 unfold weightedSpectrum spectralEntropy at *
 rw[sumOn_flatMap]
 have hm:sumOn flags (fun a=>sumOn (a.2.map (fun x=>a.1*x)) (fun lam=> -(lam*log2 lam)))=
   sumOn flags (fun p=>p.1*sumOn p.2 (fun lam=> -(lam*log2 lam))+ (-(p.1*log2 p.1))):=by
   apply sumOn_congr
   intro p hp
   have h:=entropy_scaled log2 p.1 (hProb p hp) p.2 (hlog p hp)
   unfold spectralEntropy at h
   rw[hNorm p hp] at h
   grind
 rw[hm,sumOn_add,sumOn_neg];grind
theorem flagged_same_weights_difference (log2:F→F)(flags:List (F×(List F×List F)))
 (hProb:∀p,p∈flags→p.1≠0)
 (hNormB:∀p,p∈flags→sumOn p.2.1 (fun x=>x)=1)
 (hNormE:∀p,p∈flags→sumOn p.2.2 (fun x=>x)=1)
 (hlog:∀p,p∈flags→∀x,x≠0→log2 (p.1*x)=log2 p.1+log2 x):
 spectralEntropy log2 (weightedSpectrum (flags.map (fun p=>(p.1,p.2.1))))-
 spectralEntropy log2 (weightedSpectrum (flags.map (fun p=>(p.1,p.2.2))))=
 sumOn flags (fun p=>p.1*(spectralEntropy log2 p.2.1-spectralEntropy log2 p.2.2)):=by
 have hB:=flagged_spectral_entropy log2 (flags.map (fun p=>(p.1,p.2.1)))
   (fun p hp=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp;exact hProb q hq)
   (fun p hp=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp;exact hNormB q hq)
   (fun p hp=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp;exact hlog q hq)
 have hE:=flagged_spectral_entropy log2 (flags.map (fun p=>(p.1,p.2.2)))
   (fun p hp=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp;exact hProb q hq)
   (fun p hp=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp;exact hNormE q hq)
   (fun p hp=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp;exact hlog q hq)
 rw[hB,hE]
 repeat' rw[sumOn_map]
 change (sumOn flags (fun p=>p.1*spectralEntropy log2 p.2.1)-sumOn flags (fun p=>p.1*log2 p.1))-
    (sumOn flags (fun p=>p.1*spectralEntropy log2 p.2.2)-sumOn flags (fun p=>p.1*log2 p.1))=_
 have hm:(fun p:F×(List F×List F)=>p.1*(spectralEntropy log2 p.2.1-spectralEntropy log2 p.2.2))=
  (fun p=>p.1*spectralEntropy log2 p.2.1+ -(p.1*spectralEntropy log2 p.2.2)):=by funext p;grind
 rw[hm,sumOn_add,sumOn_neg];grind
theorem spectral_entropy_mask_rank {n:Nat}(L:Label n→Prop)(hL:Subspace L)(hIso:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (h2:(2:F)≠0)(S:Mask n)(values:List F)(hEig:EigenList L S φ values)
 (log2:F→F)(hLog:log2 (1/(2:F)^entropyBits L S)= -(entropyBits L S:F)):
 spectralEntropy log2 values=(entropyRank L S:F):=by
 unfold spectralEntropy
 rw[spectral_entropy_rank L S hL hIso φ hφ h2 values hEig log2 hLog,entropy_rank_eq_bits L S hL hIso,Ring.intCast_natCast]
theorem physical_multiblock_spectral_numerator {n:Nat}(L:Label n→Prop)(hL:Subspace L)(hIso:Isotropic L)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(bs:List (Block n))(hD:BlocksDisjoint bs)
 (spec:Mask n→List F)(hSpec:∀S,EigenList L S φ (spec S))(log2:F→F)
 (hLog:∀S,log2 (1/(2:F)^entropyBits L S)= -(entropyBits L S:F)):
 ∃I:Int,I≤0∧
 sumOn (allChoices bs) (fun rs=>spectralEntropy log2 (spec (Bunion rs))-spectralEntropy log2 (spec (Eunion rs)))=(I:F):=by
 refine ⟨globalRankNumerator L bs,all_block_router_rank_nonpositive L hL hIso bs hD,?_⟩
 unfold globalRankNumerator
 rw[←sumOn_int_cast]
 apply sumOn_congr
 intro rs _
 rw[spectral_entropy_mask_rank L hL hIso φ hφ h2 _ _ (hSpec _) log2 (hLog _),
    spectral_entropy_mask_rank L hL hIso φ hφ h2 _ _ (hSpec _) log2 (hLog _)]
 grind
theorem physical_flagged_stabilizer_entropy_difference {n:Nat}(L:Label n→Prop)(hL:Subspace L)(hIso:Isotropic L)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(bs:List (Block n))(hD:BlocksDisjoint bs)
 (spec:Mask n→List F)(hSpec:∀S,EigenList L S φ (spec S))(log2:F→F)
 (hLog:∀S,log2 (1/(2:F)^entropyBits L S)= -(entropyBits L S:F))
 (p:F)(hp:p≠0)(hlog:∀x,x≠0→log2 (p*x)=log2 p+log2 x):
 let flags:=(allChoices bs).map (fun rs=>(p,(spec (Bunion rs),spec (Eunion rs))))
 ∃I:Int,I≤0∧spectralEntropy log2 (weightedSpectrum (flags.map (fun z=>(z.1,z.2.1))))-
  spectralEntropy log2 (weightedSpectrum (flags.map (fun z=>(z.1,z.2.2))))=p*(I:F):=by
 dsimp only
 let flags:=(allChoices bs).map (fun rs=>(p,(spec (Bunion rs),spec (Eunion rs))))
 have hNorm:∀S,sumOn (spec S) (fun x=>x)=1:=fun S=>(hSpec S).2.1.trans (density_trace_one L S hL φ hφ h2)
 have h:=flagged_same_weights_difference log2 flags
   (fun q hq=>by obtain ⟨rs,_,rfl⟩:=List.mem_map.mp hq;exact hp)
   (fun q hq=>by obtain ⟨rs,_,rfl⟩:=List.mem_map.mp hq;exact hNorm (Bunion rs))
   (fun q hq=>by obtain ⟨rs,_,rfl⟩:=List.mem_map.mp hq;exact hNorm (Eunion rs))
   (fun q hq=>by obtain ⟨rs,_,rfl⟩:=List.mem_map.mp hq;exact hlog)
 obtain ⟨I,hI,hEq⟩:=physical_multiblock_spectral_numerator L hL hIso φ hφ h2 bs hD spec hSpec log2 hLog
 refine ⟨I,hI,?_⟩
 change spectralEntropy log2 (weightedSpectrum (flags.map (fun z=>(z.1,z.2.1))))-
  spectralEntropy log2 (weightedSpectrum (flags.map (fun z=>(z.1,z.2.2))))=p*(I:F)
 rw[h]
 unfold flags
 rw[sumOn_map]
 change sumOn (allChoices bs) (fun rs=>p*(spectralEntropy log2 (spec (Bunion rs))-spectralEntropy log2 (spec (Eunion rs))))=p*(I:F)
 rw[sumOn_mul_left,hEq]
#print axioms flagged_same_weights_difference
#print axioms physical_flagged_stabilizer_entropy_difference

theorem pow_nat_nonzero (a:F)(ha:a≠0)(n:Nat):a^n≠0:=by
 induction n with
 | zero=>rw[Semiring.pow_zero];grind
 | succ n ih=>rw[Semiring.pow_succ];intro h;grind
theorem natCast_pow (a n:Nat):((a^n:Nat):F)=(a:F)^n:=by
 induction n with
 | zero=>rw[Nat.pow_zero,Semiring.pow_zero];grind
 | succ n ih=>rw[Nat.pow_succ,Semiring.pow_succ];grind
theorem normalized_flag_weights {n:Nat}(bs:List (Block n))(h29:(29:F)≠0):
 sumOn (allChoices bs) (fun _=>1/(29:F)^bs.length)=1:=by
 rw[sumOn_const,allChoices_length,natCast_pow]
 have hn:=pow_nat_nonzero (29:F) h29 bs.length
 grind
theorem physical_normalized_router_entropy {n:Nat}(L:Label n→Prop)(hL:Subspace L)(hIso:Isotropic L)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(h29:(29:F)≠0)(bs:List (Block n))(hD:BlocksDisjoint bs)
 (spec:Mask n→List F)(hSpec:∀S,EigenList L S φ (spec S))(log2:F→F)
 (hLog:∀S,log2 (1/(2:F)^entropyBits L S)= -(entropyBits L S:F))
 (hlog:∀x,x≠0→log2 ((1/(29:F)^bs.length)*x)=log2 (1/(29:F)^bs.length)+log2 x):
 let p:=1/(29:F)^bs.length
 let flags:=(allChoices bs).map (fun rs=>(p,(spec (Bunion rs),spec (Eunion rs))))
 ∃I:Int,I≤0∧spectralEntropy log2 (weightedSpectrum (flags.map (fun z=>(z.1,z.2.1))))-
  spectralEntropy log2 (weightedSpectrum (flags.map (fun z=>(z.1,z.2.2))))=(I:F)/(29:F)^bs.length:=by
 dsimp only
 have hp:(1/(29:F)^bs.length)≠0:=by have hh:=pow_nat_nonzero (29:F) h29 bs.length;grind
 obtain ⟨I,hI,hEq⟩:=physical_flagged_stabilizer_entropy_difference L hL hIso φ hφ h2 bs hD spec hSpec log2 hLog _ hp hlog
 refine ⟨I,hI,?_⟩
 rw[hEq]
 grind
#print axioms physical_normalized_router_entropy
end Field
end R04FlaggedEntropy

