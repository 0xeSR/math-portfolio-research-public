import Std
set_option warningAsError true
namespace R194ItoCovariance
/-- Exact finite sums with natural lattice labels. -/
def sum (f:Nat→Int):Nat→Int
  | 0=>0
  | n+1=>sum f n+f n

theorem sum_add (f g:Nat→Int)(n:Nat):sum (fun a=>f a+g a) n=sum f n+sum g n :=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp[sum,ih];omega

theorem sum_congr (f g:Nat→Int)(n:Nat)(h:∀a,a<n→f a=g a):sum f n=sum g n :=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw[sum,sum,ih (fun a ha=>h a (by omega)),h n (by omega)]

theorem sum_zero (n:Nat):sum (fun _=>0) n=0 :=by induction n with
  | zero=>rfl
  | succ n ih=>simp[sum,ih]

theorem sum_delta (f:Nat→Int)(n k:Nat):sum (fun a=>if a=k then f a else 0) n=(if k<n then f k else 0) :=by
  induction n with
  | zero=>simp[sum]
  | succ n ih=>
    rw[sum,ih]
    by_cases hk:k<n
    · have hne:n≠k:=by omega
      simp[hk,hne,show k<n+1 by omega]
    · by_cases he:k=n
      · subst k;simp[hk]
      · have hne:n≠k:=by omega
        simp[hk,hne,show ¬k<n+1 by omega]

/-- Real symmetric Gaussian upper-entry covariance has precisely these two
    pairings, with both counted on the diagonal. -/
def cov (S:Nat→Nat→Int)(i a b j:Nat):Int:=
  (if i=b∧a=j then S i a else 0)+(if i=j∧a=b then S i a else 0)

def direct (S D:Nat→Nat→Int)(i j a b:Nat):Int:=
  if i=b∧a=j then S i a*D a b else 0

def diag (S D:Nat→Nat→Int)(i j a b:Nat):Int:=
  if i=j∧a=b then S i a*D a b else 0

theorem direct_inner (S D:Nat→Nat→Int)(n i j a:Nat)(hi:i<n):
  sum (fun b=>direct S D i j a b) n=(if a=j then S i a*D a i else 0) :=by
  by_cases ha:a=j
  · subst a
    have h:=sum_delta (fun b=>S i j*D j b) n i
    have hc:=sum_congr (fun b=>direct S D i j j b) (fun b=>if b=i then S i j*D j b else 0) n (by
      intro b _
      by_cases he:b=i
      · subst b;simp[direct]
      · have hh:i≠b:=Ne.symm he
        simp[direct,he,hh])
    rw[hc,h];simp[hi]
  · simp only[if_neg ha]
    rw[sum_congr _ (fun _=>0) n (by intro b _;simp[direct,ha]),sum_zero]

theorem diag_inner (S D:Nat→Nat→Int)(n i j a:Nat)(ha:a<n):
  sum (fun b=>diag S D i j a b) n=(if i=j then S i a*D a a else 0) :=by
  by_cases he:i=j
  · subst j
    have h:=sum_delta (fun b=>S i a*D a b) n a
    have hc:=sum_congr (fun b=>diag S D i i a b) (fun b=>if b=a then S i a*D a b else 0) n (by
      intro b _
      by_cases hb:b=a
      · subst b;simp[diag]
      · have hh:a≠b:=Ne.symm hb
        simp[diag,hb,hh])
    rw[hc,h];simp[ha]
  · simp only[if_neg he]
    rw[sum_congr _ (fun _=>0) n (by intro b _;simp[diag,he]),sum_zero]

/-- Principal finite contraction: dB D dB has a transposed entrywise term
    plus the diagonal self-energy sum. Holds at arbitrary matrix dimension
    and includes the doubled real-Gaussian diagonal covariance. -/
theorem covariance_contraction (S D:Nat→Nat→Int)(n i j:Nat)(hi:i<n)(hj:j<n):
  sum (fun a=>sum (fun b=>cov S i a b j * D a b) n) n =
  S i j*D j i+(if i=j then sum (fun a=>S i a*D a a) n else 0) :=by
  have hh:=sum_congr (fun a=>sum (fun b=>cov S i a b j*D a b) n)
    (fun a=> (if a=j then S i a*D a i else 0)+(if i=j then S i a*D a a else 0)) n (by
      intro a ha
      have he:=sum_congr (fun b=>cov S i a b j*D a b) (fun b=>direct S D i j a b+diag S D i j a b) n (by
        intro b _
        by_cases h1:i=b∧a=j <;> by_cases h2:i=j∧a=b <;> simp[cov,direct,diag,h1,h2] <;> grind)
      rw[he,sum_add,direct_inner _ _ _ _ _ _ hi,diag_inner _ _ _ _ _ _ ha])
  rw[hh,sum_add,sum_delta]
  simp only[if_pos hj]
  by_cases h:i=j
  · simp[h]
  · simp only[if_neg h,Int.add_zero]
    rw[sum_zero];omega

#print axioms covariance_contraction
end R194ItoCovariance
