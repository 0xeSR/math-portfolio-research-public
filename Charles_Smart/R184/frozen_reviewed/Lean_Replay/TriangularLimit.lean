import TriangularPeaks
namespace TriangularLimit
open TriangularPeaks Lean.Grind
def f (i:Int):Int:=2*(i/4)*(i/4)+(i/4)*(i%4-3)-(if 2≤i%4 then 1 else 0)
def h (i:Int):Int:=if i%4=1 then -1 else if i%4=3 then 1 else 0
def g (i:Int):Int:=f i+(3*i+h i)/2
def U (i j:Int):Int:=3*i*(j/2)+if j%2=0 then f i else g i
theorem f_shift (i p:Int):f (i+4*p)=f i+p*i+2*p*p-3*p:=by
 unfold f
 rw[Int.add_mul_ediv_left _ _ (by decide),Int.add_mul_emod_self_left]
 have hi:=Int.ediv_mul_add_emod i 4
 grind
theorem h_shift (i p:Int):h (i+4*p)=h i:=by unfold h;rw[Int.add_mul_emod_self_left]
theorem g_shift (i p:Int):g (i+4*p)=g i+p*i+2*p*p+3*p:=by
 unfold g
 rw[f_shift,h_shift]
 have he:3*(i+4*p)+h i=3*i+h i+(6*p)*2:=by grind
 rw[he,Int.add_mul_ediv_right _ _ (by decide)]
 omega
theorem U_shift (i j p q:Int):U (i+4*p) (j+2*q)=U i j+(p+3*q)*i+6*p*j+2*p*p-3*p+12*p*q:=by
 unfold U
 rw[Int.add_mul_ediv_left _ _ (by decide),Int.add_mul_emod_self_left,f_shift,g_shift]
 by_cases hj:j%2=0
 · simp only[if_pos hj]
   have hy:=Int.ediv_mul_add_emod j 2
   grind
 · simp only[if_neg hj]
   have hy:=Int.ediv_mul_add_emod j 2
   have hy':j%2=1:=by omega
   grind
theorem lap_period (i j p q:Int):lap U (i+4*p) (j+2*q)=lap U i j:=by
 unfold lap
 have a:(i+4*p+1)=(i+1)+4*p:=by omega
 have b:(i+4*p-1)=(i-1)+4*p:=by omega
 have c:(j+2*q+1)=(j+1)+2*q:=by omega
 have d:(j+2*q-1)=(j-1)+2*q:=by omega
 rw[a,b,c,d]
 rw[U_shift,U_shift,U_shift,U_shift,U_shift,U_shift,U_shift]
 grind
theorem global_stable (i j:Int):lap U i j≤5:=by
 let x:=i%4
 let y:=j%2
 have hx:0≤x:=Int.emod_nonneg _ (by decide)
 have hy:0≤y:=Int.emod_nonneg _ (by decide)
 have hx2:x<4:=Int.emod_lt_of_pos _ (by decide)
 have hy2:y<2:=Int.emod_lt_of_pos _ (by decide)
 have he:i=x+4*(i/4):=by dsimp[x];have h:=Int.emod_add_mul_ediv i 4;omega
 have hf:j=y+2*(j/2):=by dsimp[y];have h:=Int.emod_add_mul_ediv j 2;omega
 have hper:=lap_period x y (i/4) (j/2)
 rw[←he,←hf] at hper
 rw[hper]
 have hX:x=0∨x=1∨x=2∨x=3:=by omega
 have hY:y=0∨y=1:=by omega
 rcases hX with hX|hX|hX|hX <;> rcases hY with hY|hY <;> rw[hX,hY] <;> decide
end TriangularLimit
#print axioms TriangularLimit.U_shift
#print axioms TriangularLimit.global_stable

