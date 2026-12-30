import Vu95AllOrder
namespace Vu95Triangular
open Lean.Grind Vu95Generic
variable {K:Type} [Field K]
def actEven {m:Nat} (M:EvenIndex m→EvenIndex m→K) (v:EvenIndex m→K) (i:EvenIndex m) := sumEven (fun j=>M i j*v j)
def actOdd {m:Nat} (M:OddIndex m→OddIndex m→K) (v:OddIndex m→K) (i:OddIndex m) := sumOdd (fun j=>M i j*v j)
def PEven {m:Nat} (v:EvenIndex m→K) : EvenIndex m→K
  | .inl i => v (.inl i)
  | .inr i => v (.inl i)+v (.inr i)
def QEven {m:Nat} (v:EvenIndex m→K) : EvenIndex m→K
  | .inl i => v (.inl i)
  | .inr i => v (.inr i)-v (.inl i)
def POdd {m:Nat} (v:OddIndex m→K) : OddIndex m→K
  | .inl (.inl i) => v (.inl (.inl i))
  | .inl (.inr i) => v (.inl (.inl i))+v (.inl (.inr i))
  | .inr _ => v (.inr ())
def QOdd {m:Nat} (v:OddIndex m→K) : OddIndex m→K
  | .inl (.inl i) => v (.inl (.inl i))
  | .inl (.inr i) => v (.inl (.inr i))-v (.inl (.inl i))
  | .inr _ => v (.inr ())
theorem PEven_inv {m:Nat} (v:EvenIndex m→K) :
    PEven (QEven v)=v ∧ QEven (PEven v)=v := by
  constructor <;> funext i <;> cases i <;> simp [PEven,QEven] <;> grind
theorem POdd_inv {m:Nat} (v:OddIndex m→K) :
    POdd (QOdd v)=v ∧ QOdd (POdd v)=v := by
  constructor <;> funext i <;> rcases i with (i|i)|i <;> simp [POdd,QOdd] <;> grind
def triEven {m:Nat} (a b:Mask m) : EvenIndex m→EvenIndex m→K
  | .inl i,.inl j => U a b i j
  | .inl i,.inr j => B a b i j
  | .inr _,.inl _ => 0
  | .inr i,.inr j => L a b i j
def triOdd {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool): OddIndex m→OddIndex m→K
  | .inl i,.inl j => triEven a b i j
  | .inl (.inl i),.inr _ => sign (p i)
  | .inl (.inr _),.inr _ => 0
  | .inr _,.inl (.inl _) => 0
  | .inr _,.inl (.inr j) => -sign (q j)
  | .inr _,.inr _ => sign z
theorem conjEven {m:Nat} (a b:Mask m) (v:EvenIndex m→K) :
    actEven (evenMat a b) (PEven v)=PEven (actEven (triEven a b) v) := by
  funext i
  rcases i with i|i
  · exact (even_intertwining a b (fun j=>v (.inl j)) (fun j=>v (.inr j)) i).1
  · have h := (even_intertwining a b (fun j=>v (.inl j)) (fun j=>v (.inr j)) i).2
    change (mv (C a b) (fun j=>v (.inl j)) i + mv (D b) (fun j=>v (.inl j)+v (.inr j)) i)=
      mv (U a b) (fun j=>v (.inl j)) i+mv (B a b) (fun j=>v (.inr j)) i+
      (sumFin (fun j:Fin m=>(0:K)*v (.inl j))+mv (L a b) (fun j=>v (.inr j)) i)
    have hz:(fun j:Fin m=>(0:K)*v (.inl j))=(fun _=>0) := by funext j;grind
    rw [hz,sumFin_const]
    grind
theorem conjOdd {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool) (v:OddIndex m→K) :
    actOdd (oddMat a b p q z) (POdd v)=POdd (actOdd (triOdd a b p q z) v) := by
  funext i
  rcases i with (i|i)|i
  · have h := (even_intertwining a b (fun j=>v (.inl (.inl j))) (fun j=>v (.inl (.inr j))) i).1
    change _+sign (K:=K) (p i)*v (.inr ())=_+sign (K:=K) (p i)*v (.inr ())
    exact congrArg (fun x=>x+sign (K:=K) (p i)*v (.inr ())) h
  · have h := (even_intertwining a b (fun j=>v (.inl (.inl j))) (fun j=>v (.inl (.inr j))) i).2
    change (mv (C a b) (fun j=>v (.inl (.inl j))) i+mv (D b) (fun j=>v (.inl (.inl j))+v (.inl (.inr j))) i)+sign (K:=K) (p i)*v (.inr ())=
      (mv (U a b) (fun j=>v (.inl (.inl j))) i+mv (B a b) (fun j=>v (.inl (.inr j))) i+sign (K:=K) (p i)*v (.inr ()))+
      (sumFin (fun j:Fin m=>(0:K)*v (.inl (.inl j)))+mv (L a b) (fun j=>v (.inl (.inr j))) i+0*v (.inr ()))
    have hz:(fun j:Fin m=>(0:K)*v (.inl (.inl j)))=(fun _=>0) := by funext j;grind
    rw [hz,sumFin_const]
    grind
  · cases i
    change sumFin (fun j:Fin m=>sign (K:=K) (q j)*v (.inl (.inl j)))+
      sumFin (fun j:Fin m => -sign (K:=K) (q j)*(v (.inl (.inl j))+v (.inl (.inr j))))+
      sign (K:=K) z*v (.inr ()) =
      sumFin (fun j:Fin m=>(0:K)*v (.inl (.inl j)))+
      sumFin (fun j:Fin m=> -sign (K:=K) (q j)*v (.inl (.inr j)))+
      sign (K:=K) z*v (.inr ())
    have h₁:(fun j:Fin m => -sign (K:=K) (q j)*(v (.inl (.inl j))+v (.inl (.inr j)))) =
      (fun j=> (-1:K)*(sign (K:=K) (q j)*v (.inl (.inl j)))+ -sign (K:=K) (q j)*v (.inl (.inr j))) := by
      funext j;grind
    rw [h₁,sumFin_add,sumFin_scale]
    have hz:(fun j:Fin m=>(0:K)*v (.inl (.inl j)))=(fun _=>0) := by funext j;grind
    rw [hz,sumFin_const]
    grind

def rankEven {m:Nat} : EvenIndex m→Nat
  | .inl i => i.val
  | .inr i => m+i.rev.val
def rankOdd {m:Nat} : OddIndex m→Nat
  | .inl (.inl i) => i.val
  | .inl (.inr i) => m+1+i.rev.val
  | .inr _ => m
theorem rankEven_bound {m:Nat} (i:EvenIndex m) : rankEven i < m+m := by
  cases i with
  | inl i => have h:=i.isLt; simp [rankEven];omega
  | inr i => have h:=i.rev.isLt; simp [rankEven];omega
theorem rankOdd_bound {m:Nat} (i:OddIndex m) : rankOdd i < m+m+1 := by
  rcases i with (i|i)|i
  · have h:=i.isLt; simp [rankOdd];omega
  · have h:=i.rev.isLt; simp [rankOdd];omega
  · simp [rankOdd];omega
theorem rankEven_inj {m:Nat} (i j:EvenIndex m) (h:rankEven i=rankEven j) : i=j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Fin.ext h)
  · have h₁:=i.isLt
    simp only [rankEven] at h
    omega
  · have h₁:=j.isLt
    simp only [rankEven] at h
    omega
  · have he:i.rev=j.rev := by apply Fin.ext; simp only [rankEven] at h; omega
    have hh:=congrArg Fin.rev he
    simpa using hh
theorem rankOdd_inj {m:Nat} (i j:OddIndex m) (h:rankOdd i=rankOdd j) : i=j := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · exact congrArg (fun x=>Sum.inl (Sum.inl x)) (Fin.ext h)
  · have h₁:=i.isLt; simp only [rankOdd] at h;omega
  · have h₁:=i.isLt; simp only [rankOdd] at h;omega
  · have h₁:=j.isLt; simp only [rankOdd] at h;omega
  · have he:i.rev=j.rev := by apply Fin.ext; simp only [rankOdd] at h;omega
    have hh:=congrArg Fin.rev he
    simpa using hh
  · simp only [rankOdd] at h;omega
  · have h₁:=j.isLt; simp only [rankOdd] at h;omega
  · simp only [rankOdd] at h;omega
  · cases i;cases j;rfl
theorem rankEven_surj {m:Nat} (n:Nat) (hn:n<m+m) : ∃i:EvenIndex m,rankEven i=n := by
  by_cases h:n<m
  · exact ⟨.inl ⟨n,h⟩,rfl⟩
  · let j:Fin m:=⟨n-m,by omega⟩
    refine ⟨.inr j.rev,?_⟩
    simp [rankEven,j]
    omega
theorem rankOdd_surj {m:Nat} (n:Nat) (hn:n<m+m+1) : ∃i:OddIndex m,rankOdd i=n := by
  by_cases h:n<m
  · exact ⟨.inl (.inl ⟨n,h⟩),rfl⟩
  by_cases hh:n=m
  · exact ⟨.inr (),hh.symm⟩
  · let j:Fin m:=⟨n-(m+1),by omega⟩
    refine ⟨.inl (.inr j.rev),?_⟩
    simp [rankOdd,j]
    omega
theorem triEven_upper {m:Nat} (a b:Mask m) (i j:EvenIndex m)
    (h:rankEven j<rankEven i) : triEven (K:=K) a b i j=0 := by
  rcases i with i|i <;> rcases j with j|j
  · exact upper a b i j h
  · have h₁:=i.isLt
    simp only [rankEven] at h
    omega
  · rfl
  · have hi:i<j := by
      simp only [rankEven] at h
      have hh:i.rev.val>j.rev.val:=by omega
      exact Fin.rev_lt_rev.mp hh
    exact lower a b i j (by omega)
theorem triOdd_upper {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool) (i j:OddIndex m)
    (h:rankOdd j<rankOdd i) : triOdd (K:=K) a b p q z i j=0 := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · exact upper a b i j h
  · have h₁:=i.isLt; simp only [rankOdd] at h;omega
  · have h₁:=i.isLt; simp only [rankOdd] at h;omega
  · rfl
  · have hi:i<j := by
      simp only [rankOdd] at h
      have hh:i.rev.val>j.rev.val:=by omega
      exact Fin.rev_lt_rev.mp hh
    exact lower a b i j (by omega)
  · rfl
  · rfl
  · simp only [rankOdd] at h;omega
  · simp only [rankOdd] at h;omega
theorem triEven_diag_first {m:Nat} (a b:Mask m) (i:Fin m):
    triEven (K:=K) a b (.inl i) (.inl i)=sign (K:=K) (a i i)+sign (K:=K) (b i i) := by
  simp [triEven,U,A,B]
theorem triEven_diag_second {m:Nat} (a b:Mask m) (i:Fin m):
    triEven (K:=K) a b (.inr i) (.inr i)=0 := lower a b i i (by omega)
theorem triOdd_diag_first {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool) (i:Fin m):
    triOdd (K:=K) a b p q z (.inl (.inl i)) (.inl (.inl i))=sign (K:=K) (a i i)+sign (K:=K) (b i i) :=
  triEven_diag_first a b i
theorem triOdd_diag_second {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool) (i:Fin m):
    triOdd (K:=K) a b p q z (.inl (.inr i)) (.inl (.inr i))=0 := triEven_diag_second a b i
theorem triOdd_diag_last {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool):
    triOdd (K:=K) a b p q z (.inr ()) (.inr ())=sign (K:=K) z := rfl

def diagEven {m:Nat} (a b:Mask m) : EvenIndex m→K
  | .inl i => sign (a i i)+sign (b i i)
  | .inr _ => 0
def diagOdd {m:Nat} (a b:Mask m) (z:Bool) : OddIndex m→K
  | .inl (.inl i) => sign (a i i)+sign (b i i)
  | .inl (.inr _) => 0
  | .inr _ => sign z
theorem full_even_conjugation {m:Nat} (a b:Mask m) :
    ∃ (T:EvenIndex m→EvenIndex m→K) (P Q:(EvenIndex m→K)→(EvenIndex m→K)),
       (∀v,P (Q v)=v ∧ Q (P v)=v) ∧
       (∀v,actEven (evenMat a b) (P v)=P (actEven T v)) ∧
       (∀i j,rankEven j<rankEven i→T i j=0) ∧
       (∀i,T i i=diagEven a b i) := by
  refine ⟨triEven a b,PEven,QEven,PEven_inv,conjEven a b,triEven_upper a b,?_⟩
  intro i
  cases i with
  | inl i => exact triEven_diag_first a b i
  | inr i => exact triEven_diag_second a b i
theorem full_odd_conjugation {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool):
    ∃ (T:OddIndex m→OddIndex m→K) (P Q:(OddIndex m→K)→(OddIndex m→K)),
       (∀v,P (Q v)=v ∧ Q (P v)=v) ∧
       (∀v,actOdd (oddMat a b p q z) (P v)=P (actOdd T v)) ∧
       (∀i j,rankOdd j<rankOdd i→T i j=0) ∧
       (∀i,T i i=diagOdd a b z i) := by
  refine ⟨triOdd a b p q z,POdd,QOdd,POdd_inv,conjOdd a b p q z,triOdd_upper a b p q z,?_⟩
  intro i
  rcases i with (i|i)|i
  · exact triOdd_diag_first a b p q z i
  · exact triOdd_diag_second a b p q z i
  · cases i; exact triOdd_diag_last a b p q z

theorem PEven_linear {m:Nat} (u v:EvenIndex m→K) (a b:K) :
    PEven (fun i=>a*u i+b*v i)=(fun i=>a*PEven u i+b*PEven v i) := by
  funext i
  cases i <;> simp [PEven] <;> grind
theorem QEven_linear {m:Nat} (u v:EvenIndex m→K) (a b:K) :
    QEven (fun i=>a*u i+b*v i)=(fun i=>a*QEven u i+b*QEven v i) := by
  funext i
  cases i <;> simp [QEven] <;> grind
theorem POdd_linear {m:Nat} (u v:OddIndex m→K) (a b:K) :
    POdd (fun i=>a*u i+b*v i)=(fun i=>a*POdd u i+b*POdd v i) := by
  funext i
  rcases i with (i|i)|i <;> simp [POdd] <;> grind
theorem QOdd_linear {m:Nat} (u v:OddIndex m→K) (a b:K) :
    QOdd (fun i=>a*u i+b*v i)=(fun i=>a*QOdd u i+b*QOdd v i) := by
  funext i
  rcases i with (i|i)|i <;> simp [QOdd] <;> grind
end Vu95Triangular




#print axioms Vu95Triangular.PEven_inv
#print axioms Vu95Triangular.POdd_inv
#print axioms Vu95Triangular.conjEven
#print axioms Vu95Triangular.conjOdd
#print axioms Vu95Triangular.rankEven_bound
#print axioms Vu95Triangular.rankOdd_bound
#print axioms Vu95Triangular.rankEven_inj
#print axioms Vu95Triangular.rankOdd_inj
#print axioms Vu95Triangular.rankEven_surj
#print axioms Vu95Triangular.rankOdd_surj
#print axioms Vu95Triangular.triEven_upper
#print axioms Vu95Triangular.triOdd_upper
#print axioms Vu95Triangular.triEven_diag_first
#print axioms Vu95Triangular.triEven_diag_second
#print axioms Vu95Triangular.triOdd_diag_first
#print axioms Vu95Triangular.triOdd_diag_second
#print axioms Vu95Triangular.triOdd_diag_last
#print axioms Vu95Triangular.full_even_conjugation
#print axioms Vu95Triangular.full_odd_conjugation
#print axioms Vu95Triangular.PEven_linear
#print axioms Vu95Triangular.QEven_linear
#print axioms Vu95Triangular.POdd_linear
#print axioms Vu95Triangular.QOdd_linear
