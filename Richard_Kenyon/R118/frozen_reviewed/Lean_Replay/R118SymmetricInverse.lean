import R118Symmetric
namespace R118SymmetricInverse
open Lean.Grind R04PauliOperator R118Elimination R118Degree R118RimGraph R118Symmetric
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
def geomD (m:Nat)(z:F):F:=weightedGeom (m-1) z
theorem geomD_identity (m:Nat)(hm:0<m)(z:F):
 (z-1)*geomD m z=((m:F)-1)*z^(m-1)-geom (m-1) z:=by
 unfold geomD
 have h:=weighted_geom_identity (m-1) z
 have hc:((m-1:Nat):F)+1=(m:F):=by
   rw[←Semiring.natCast_succ]
   exact congrArg (fun x:Nat=>(x:F)) (by omega)
 grind
theorem geomD_standard (m:Nat)(hm:0<m)(z:F):
 (1-z)*geomD m z=geom m z-(m:F)*z^(m-1):=by
 have h:=geomD_identity m hm z
 have hm':m=(m-1)+1:=by omega
 have hgeom:geom m z=geom (m-1) z+z^(m-1):=by rw[←geom_succ];exact congrArg (fun i=>geom i z) hm'
 grind
theorem symG_derivative_relation (m:Nat)(hm:0<m)(z:F):
 symG m z=2*z*geomD m z-((m:F)-1)*geom m z:=by
 unfold symG geomD weightedGeom geom
 have hL:(fun i:Nat=>(2*(i:F)-((m:F)-1))*z^i)=(fun i:Nat=>2*((i:F)*z^i)-((m:F)-1)*z^i):=by funext i;grind
 rw[hL,prefix_sub,prefix_scale,prefix_scale]
 have h:∀k:Nat,pre (fun i=>(i:F)*z^i) (k+1)=z*pre (fun i=>((i:F)+1)*z^i) k:=by
   intro k;induction k with
   | zero=>change (0:F)+((0:Nat):F)*z^0=z*0;rw[Semiring.natCast_zero];grind
   | succ k ih=>rw[prefix_succ,ih,prefix_succ,Semiring.natCast_succ,Semiring.pow_succ];grind
 have he:=h (m-1)
 have hm':m-1+1=m:=by omega
 rw[hm'] at he
 rw[he];grind
theorem geom_at_one (m:Nat):geom (F:=F) m 1=(m:F):=by
 unfold geom
 induction m with
 | zero=>change (0:F)=((0:Nat):F);rw[Semiring.natCast_zero]
 | succ m ih=>
   rw[prefix_succ,ih,Semiring.natCast_succ]
   have h:∀k:Nat,(1:F)^k=1:=by intro k;induction k with
     | zero=>rw[Semiring.pow_zero]
     | succ k ih=>rw[Semiring.pow_succ,ih];grind
   rw[h]
theorem geom_zero_pow (m:Nat)(_hm:0<m)(z:F)(h:geom m z=0):z^m=1:=by
 have hh:=geom_telescopes m z
 rw[h] at hh;grind
theorem g_root_geom_nonzero (m:Nat)(hm:0<m)(hcast:(m:F)≠0)(h2:(2:F)≠0)(z:F)(hg:symG m z=0):
 geom m z≠0:=by
 intro hf
 have hpow:=geom_zero_pow m hm z hf
 have hz:z≠0:=by
   intro h;rw[h] at hpow
   cases m with
   | zero=>omega
   | succ m=>rw[Semiring.pow_succ] at hpow;grind
 have hd:=symG_derivative_relation m hm z
 rw[hg,hf] at hd
 have hd0:geomD m z=0:=by
   have hh:=congrArg (fun x=>x*z⁻¹*(2:F)⁻¹) hd;grind
 have he:=geomD_standard m hm z
 rw[hd0,hf] at he
 have hp:=field_pow_nonzero z hz (m-1)
 have hh:=congrArg (fun x=>x*(z^(m-1))⁻¹) he
 grind
theorem g_root_z_nonzero (m:Nat)(hm:2≤m)(hcast:(m:F)-1≠0)(z:F)(hg:symG m z=0):z≠0:=by
 intro hz;subst z
 have h:=symG_rational_identity m (0:F)
 have hp:∀k:Nat,0<k→(0:F)^k=0:=by
   intro k hk;cases k with
   | zero=>omega
   | succ k=>rw[Semiring.pow_succ];grind
 rw[hg,hp m (by omega),hp (m+1) (by omega)] at h
 grind
theorem geom_nonzero_gives_t_not_one (m:Nat)(z:F)(hz:z≠1)(hf:geom m z≠0):z^m≠1:=by
 intro h
 have he:=geom_telescopes m z;rw[h] at he
 have hh:=congrArg (fun x=>x*(geom m z)⁻¹) he
 grind
def symParam (m:Nat)(z:F):F:=z/((m:F)*(z-1))
theorem symParam_denom (m:Nat)(hcast:(m:F)≠0)(z:F)(hz:z≠1):
 symParam m z-1/(m:F)=1/((m:F)*(z-1)):=by
 unfold symParam
 have hd:z-1≠0:=by grind
 have hprod:(m:F)*(z-1)≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 grind
theorem symParam_ratio (m:Nat)(hcast:(m:F)≠0)(z:F)(hz:z≠1):
 symParam m z/(symParam m z-1/(m:F))=z:=by
 rw[symParam_denom m hcast z hz]
 unfold symParam
 have hd:z-1≠0:=by grind
 have hprod:(m:F)*(z-1)≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 have hn:(1/((m:F)*(z-1)))≠0:=by grind
 grind
theorem inverseX_uniform (m:Nat)(hcast:(m:F)≠0)(z:F)(hz:z≠1)(i:Nat):
 inverseX (fun _=>1/(m:F)) (fun _=>1/(m:F)) (symParam m z) i=z^i:=by
 induction i with
 | zero=>rw[Semiring.pow_zero];rfl
 | succ i ih=>
   change inverseX (fun _=>1/(m:F)) (fun _=>1/(m:F)) (symParam m z) i*
     (symParam m z-delta (fun _=>1/(m:F)) (fun _=>1/(m:F)) (i+1))/
     (symParam m z-delta (fun _=>1/(m:F)) (fun _=>1/(m:F)) i-1/(m:F))=z^(i+1)
   rw[ih,uniform_delta_zero,uniform_delta_zero]
   have hd:symParam m z-1/(m:F)≠0:=by
     rw[symParam_denom m hcast z hz]
     have hprod:(m:F)*(z-1)≠0:=by
       have hd:z-1≠0:=by grind
       intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
     grind
   have hratio:=symParam_ratio m hcast z hz
   rw[Semiring.pow_succ]
   grind
theorem inverseT_uniform (m:Nat)(hcast:(m:F)≠0)(z:F)(hz:z≠1):
 inverseT (fun _=>1/(m:F)) (fun _=>1/(m:F)) m (symParam m z)=z^m:=by
 have hQ:∀i,i<m→symParam m z-delta (fun _=>1/(m:F)) (fun _=>1/(m:F)) i-1/(m:F)≠0:=by
   intro i hi;rw[uniform_delta_zero]
   have he:symParam m z-0-1/(m:F)=symParam m z-1/(m:F):=by grind
   rw[he,symParam_denom m hcast z hz]
   have hprod:(m:F)*(z-1)≠0:=by
     have hd:z-1≠0:=by grind
     intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
   grind
 rw[←inverseX_product _ _ _ _ hQ,inverseX_uniform m hcast z hz]
theorem inverseR_uniform (m:Nat)(hcast:(m:F)≠0)(z:F)(hz:z≠1)(hz0:z≠0)(i:Nat):
 inverseR (fun _=>1/(m:F)) (fun _=>1/(m:F)) (symParam m z) i=1/((m:F)*z^i):=by
 unfold inverseR
 rw[inverseX_uniform m hcast z hz]
 have hn:=field_pow_nonzero z hz0 i
 have hp:(m:F)*z^i≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 grind
theorem inverseC_uniform (m:Nat)(hcast:(m:F)≠0)(z:F)(hz:z≠1)(hf:geom m z≠0)(i:Nat):
 inverseC (fun _=>1/(m:F)) (fun _=>1/(m:F)) m (symParam m z) i=z^i/geom m z:=by
 unfold inverseC
 rw[inverseX_uniform m hcast z hz,inverseX_uniform m hcast z hz,inverseT_uniform m hcast z hz,Semiring.pow_succ]
 have ht:=geom_nonzero_gives_t_not_one m z hz hf
 have hge:=geom_telescopes m z
 grind
theorem sym_T_expression (m:Nat)(hm:0<m)(hcast:(m:F)≠0)(z:F)(hz:z≠1)(hf:geom m z≠0):
 z^m/(z^m-1)-symParam m z=z*geomD m z/((m:F)*geom m z):=by
 unfold symParam
 have ht:=geom_nonzero_gives_t_not_one m z hz hf
 have h1:=geom_telescopes m z
 have h2:=geomD_standard m hm z
 have hd:z-1≠0:=by grind
 have he:z^m-1≠0:=by grind
 have hn:(m:F)*(z-1)≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 have hn2:(m:F)*geom m z≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 have hp:=Semiring.pow_succ z (m-1)
 have hm':m-1+1=m:=by omega
 rw[hm'] at hp
 grind
theorem symmetric_T_iff_g (m:Nat)(hm:0<m)(hcast:(m:F)≠0)(h2:(2:F)≠0)(z:F)(hz:z≠1)(hf:geom m z≠0):
 z^m/(z^m-1)-symParam m z=((m:F)-1)/(2*(m:F))↔symG m z=0:=by
 rw[sym_T_expression m hm hcast z hz hf,symG_derivative_relation m hm z]
 have hn2:(m:F)*geom m z≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 have hn3:(2:F)*(m:F)≠0:=by intro h;have hh:=congrArg (fun x=>x*(2:F)⁻¹) h;grind
 constructor <;> intro h <;> grind
theorem pow_add (z:F)(a b:Nat):z^(a+b)=z^a*z^b:=by
 induction b with
 | zero=>rw[Nat.add_zero,Semiring.pow_zero];grind
 | succ b ih=>rw[Nat.add_succ,Semiring.pow_succ,ih,Semiring.pow_succ];grind
def cyclicLen (m i j:Nat):Nat:=if i≤j then j-i else m+j-i
def symTable (m:Nat)(z:F)(i j:Nat):F:=z^cyclicLen m i j/((m:F)*geom m z)
theorem actual_symmetric_table_formula (m:Nat)(hcast:(m:F)≠0)(z:F)(hz:z≠1)(hz0:z≠0)(hf:geom m z≠0)
 (i j:Nat)(hi:i<m)(_hj:j<m):
 table (inverseR (fun _=>1/(m:F)) (fun _=>1/(m:F)) (symParam m z))
   (inverseC (fun _=>1/(m:F)) (fun _=>1/(m:F)) m (symParam m z))
   (inverseT (fun _=>1/(m:F)) (fun _=>1/(m:F)) m (symParam m z)) i j=symTable m z i j:=by
 unfold table symTable
 rw[inverseR_uniform m hcast z hz hz0,inverseC_uniform m hcast z hz hf,inverseT_uniform m hcast z hz]
 have hpi:=field_pow_nonzero z hz0 i
 have hden:(m:F)*z^i≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 have hden2:(m:F)*geom m z≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 unfold cyclicLen
 by_cases h:i≤j
 · rw[if_pos h,if_neg (by omega)]
   have he:z^j=z^i*z^(j-i):=by
     rw[←pow_add]
     exact congrArg (fun k=>z^k) (by omega)
   grind
 · rw[if_neg h,if_pos (by omega)]
   have he:z^j*z^m=z^i*z^(m+j-i):=by
     rw[←pow_add,←pow_add]
     exact congrArg (fun k=>z^k) (by omega)
   grind
theorem sym_param_nonzero (m:Nat)(hcast:(m:F)≠0)(z:F)(hz:z≠1)(hz0:z≠0):symParam m z≠0:=by
 unfold symParam
 have hprod:(m:F)*(z-1)≠0:=by
   have hd:z-1≠0:=by grind
   intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 grind
theorem symmetric_inverse_target (m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(h2:(2:F)≠0)
 (z:F)(hz:z≠1)(hg:symG m z=0):
 let R:Nat→F:=fun _=>1/(m:F)
 let k:=symParam m z
 let t:=inverseT R R m k
 let r:=inverseR R R k
 let c:=inverseC R R m k
 t=z^m∧t≠0∧t≠1∧
 (∀i,i<m→r i≠0∧c i≠0∧rowSum r c t m i=1/(m:F)∧colSum r c t m i=1/(m:F))∧
 triangular r c t m=((m:F)-1)/(2*(m:F))∧
 (∀i j,i<m→j<m→table r c t i j=symTable m z i j):=by
 dsimp only
 let R:Nat→F:=fun _=>1/(m:F)
 let k:=symParam m z
 let t:=inverseT R R m k
 let r:=inverseR R R k
 let c:=inverseC R R m k
 have hf:=g_root_geom_nonzero m (by omega) hcast h2 z hg
 have hz0:=g_root_z_nonzero m hm hcast1 z hg
 have hP:∀i,i<m→k-delta R R (i+1)≠0:=by
   intro i hi
   unfold R k
   rw[uniform_delta_zero]
   have h:=sym_param_nonzero m hcast z hz hz0;grind
 have hQ:∀i,i<m→k-delta R R i-R i≠0:=by
   intro i hi;unfold R k;rw[uniform_delta_zero]
   have he:k-0-1/(m:F)=k-1/(m:F):=by grind
   change k-0-1/(m:F)≠0
   rw[he]
   unfold k;rw[symParam_denom m hcast z hz]
   have hprod:(m:F)*(z-1)≠0:=by
     have hd:z-1≠0:=by grind
     intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
   grind
 have hT:t=z^m:=inverseT_uniform m hcast z hz
 have ht: t≠1:=by rw[hT];exact geom_nonzero_gives_t_not_one m z hz hf
 have hn:Qval R R m k≠0:=product_prefix_nonzero _ _ hQ
 have hd:Pval R R m k-Qval R R m k≠0:=by
   intro he;apply ht
   unfold t inverseT
   have hp:Pval R R m k=Qval R R m k:=by grind
   rw[hp];grind
 have hR:pre R m=1:=by unfold R;rw[uniform_pre];grind
 have hr:=rational_inverse_exact R R m k hP hQ hd hR hR
 refine ⟨hT,hr.1,hr.2.1,?_,?_,?_⟩
 · intro i hi
   have hpos:R i≠0:=by unfold R;grind
   have hweights:=inverse_nonzero_weights R R m i k hi hP hQ hd hpos hpos
   exact ⟨hweights.1,hweights.2,(hr.2.2.2.1 i hi).1,(hr.2.2.2.1 i hi).2⟩
 · have htot:=hr.2.2.2.2.1
   have hc:=hr.2.2.1
   have he:=forward_T_formula r c t m hc ht htot
   rw[hr.2.2.2.2.2.2,hT] at he
   change triangular r c t m=((m:F)-1)/(2*(m:F))
   rw[hT,he]
   exact (symmetric_T_iff_g m (by omega) hcast h2 z hz hf).mpr hg
 · intro i j hi hj
   exact actual_symmetric_table_formula m hcast z hz hz0 hf i j hi hj
theorem sym_table_ratio (m:Nat)(_hm:2≤m)(hcast:(m:F)≠0)(z:F)(hf:geom m z≠0):
 symTable m z 0 1/symTable m z 0 0=z:=by
 unfold symTable cyclicLen
 simp
 rw[Semiring.pow_zero,Semiring.pow_one]
 have hn:(m:F)*geom m z≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
 have hn2:(1/((m:F)*geom m z))≠0:=by grind
 grind
theorem arith_pre (m:Nat)(h2:(2:F)≠0):pre (fun i:Nat=>(i:F)) m=((m:F)*((m:F)-1))/2:=by
 induction m with
 | zero=>change (0:F)=((0:Nat):F)*(((0:Nat):F)-1)/2;rw[Semiring.natCast_zero];grind
 | succ m ih=>rw[prefix_succ,ih,Semiring.natCast_succ];grind
theorem symmetric_one_table (m:Nat)(_hm:2≤m)(hcast:(m:F)≠0)(h2:(2:F)≠0):
 let r:Nat→F:=fun _=>1/(m:F)
 let c:Nat→F:=fun _=>1/(m:F)
 (∀i,i<m→rowSum r c 1 m i=1/(m:F)∧colSum r c 1 m i=1/(m:F))∧
 triangular r c 1 m=((m:F)-1)/(2*(m:F))∧
 (∀i j,i<m→j<m→table r c 1 i j=symTable m 1 i j):=by
 dsimp only
 let r:Nat→F:=fun _=>1/(m:F)
 have hr:pre r m=1:=by unfold r;rw[uniform_pre];grind
 refine ⟨?_,?_,?_⟩
 · intro i hi
   change rowSum r r 1 m i=1/(m:F)∧colSum r r 1 m i=1/(m:F)
   rw[row_formula r r 1 m i (by omega),column_formula r r 1 m i hi,hr]
   unfold r;grind
 · change triangular r r 1 m=((m:F)-1)/(2*(m:F))
   rw[triangular_formula]
   unfold r
   have he:(fun i:Nat=>1/(m:F)*pre (fun _=>1/(m:F)) i)=(fun i:Nat=>(1/(m:F)*(1/(m:F)))*(i:F)):=by
     funext i;rw[uniform_pre];grind
   rw[he,sumOn_mul_left,←prefix_range,arith_pre m h2]
   have hn:(2:F)*(m:F)≠0:=by intro h;have hh:=congrArg (fun x=>x*(2:F)⁻¹) h;grind
   grind
 · intro i j hi hj
   unfold table symTable
   rw[geom_at_one]
   have hpow:∀k:Nat,(1:F)^k=1:=by intro k;induction k with
     | zero=>rw[Semiring.pow_zero]
     | succ k ih=>rw[Semiring.pow_succ,ih];grind
   rw[hpow]
   have hn:(m:F)*(m:F)≠0:=by intro h;have hh:=congrArg (fun x=>x*(m:F)⁻¹) h;grind
   split <;> grind
#print axioms symmetric_one_table
#print axioms symmetric_inverse_target
#print axioms sym_table_ratio
#print axioms symmetric_T_iff_g
#print axioms g_root_geom_nonzero
#print axioms inverseC_uniform
end R118SymmetricInverse

