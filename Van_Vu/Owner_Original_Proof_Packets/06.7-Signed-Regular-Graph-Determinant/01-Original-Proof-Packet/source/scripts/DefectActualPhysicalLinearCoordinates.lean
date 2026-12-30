import scripts.DefectActualFullDeletionLinearization
import scripts.DefectActualAcceptedLogJet
/-! The real switch variance and the half-drift can now use the *same*
physical deleted entries. At first order the four-edge difference has
coefficient 2/(1-h^2), while the old numerator has coefficient
1/(1-h^2); both identities are exact for arbitrary symmetric block
fluctuations at the true tree reference. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualFullDeletionLinearization
 Vu.DefectAlternateNumeratorJet
namespace Vu.DefectActualPhysicalLinearCoordinates
abbrev a:I 2:=(0,false)
abbrev b:I 2:=(0,true)
abbrev c:I 2:=(1,false)
abbrev e:I 2:=(1,true)
def coords (V:Block):X:=![V a a,V b b,V a b,V c c,V e e,V c e,V a c,V b e,V a e,V b c]
def mix (V:Block):ℂ:=V a e+V b c-V a b-V c e
theorem mul_T (V:Block) (h:ℂ) (i j:I 2):((V*T h):Block) i j=V i j+h*V i (swap j):=by
  rw [T,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,mul_J,smul_eq_mul]
theorem entries (V:Block) (h:ℂ) (i j:I 2):((T h*V*T h):Block) i j=
    V i j+h*V (swap i) j+h*V i (swap j)+h^2*V (swap i) (swap j):=by
  rw [mul_T,T_mul,T_mul];ring
theorem exact_linear (V:Block) (m h:ℂ) (hV:∀i j,V i j=V j i) (ht:h*(1+m*h)=m) (hn:1-h^2≠0):
   let p:= -(m*h);let M:Block:=T h*V*T h;let x:=coords V
   d1 m p x=(2/(1-h^2))*mix M ∧ l m p (x 0) (x 1) (x 2)=(1-h^2)⁻¹*M a b:=by
  intro p M x
  have hm:m=h/(1-h^2):=(eq_div_iff hn).mpr (by linear_combination -ht)
  have hb:swap b=a:=rfl;have ha:swap a=b:=rfl;have hc:swap c=e:=rfl;have he:swap e=c:=rfl
  have hba:=hV b a;have hec:=hV e c
  dsimp only [p,M,x,mix,d1,l,coords]
  simp only [entries,ha,hb,hc,he,hba,hec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons,Matrix.head_fin_const]
  rw [hm];constructor <;> field_simp [hn] <;> ring
#print axioms entries
#print axioms exact_linear
end Vu.DefectActualPhysicalLinearCoordinates
