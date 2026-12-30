import Std
set_option warningAsError true
namespace R188ContinuumSupport
/-- Exact floor/ternary recursion error, expressed without division. -/
theorem scaled_size_error (ell e:Nat→Int)(h:∀j,ell j=3*ell (j+1)+2*e j)
  (he:∀j,0≤e j∧e j≤2)(j:Nat):
  0≤ell 0-3^j*ell j ∧ ell 0-3^j*ell j≤2*(3^j-1) := by
  induction j with
  | zero=>simp
  | succ j ih=>
    have hp:0≤(3:Int)^j:=Int.pow_nonneg (by omega)
    have h1:=Int.mul_nonneg hp (he j).1
    have h2:=Int.mul_le_mul_of_nonneg_left (he j).2 hp
    have hh:(3:Int)^j*ell j=(3:Int)^j*(3*ell (j+1)+2*e j):=by rw[h j]
    simp only[Int.pow_succ]
    grind
/-- Error of each actual finite support coefficient (ell_j-ell_{j+1})/2
    relative to the infinite ternary coefficient ell_0/3^(j+1),
    with both sides multiplied by 2*3^(j+1). -/
theorem support_coefficient_error (ell e:Nat→Int)(h:∀j,ell j=3*ell (j+1)+2*e j)
  (he:∀j,0≤e j∧e j≤2)(j:Nat):
  -2*(3:Int)^(j+1)≤(3:Int)^(j+1)*(ell j-ell (j+1))-2*ell 0 ∧
  (3:Int)^(j+1)*(ell j-ell (j+1))-2*ell 0≤2*(3:Int)^(j+1) := by
  have h0:=scaled_size_error ell e h he j
  have h1:=scaled_size_error ell e h he (j+1)
  simp only[Int.pow_succ] at h1 ⊢
  have hh:(3:Int)^j*3*(ell j-ell (j+1))-2*ell 0 =
      (ell 0-(3:Int)^j*3*ell (j+1))-3*(ell 0-(3:Int)^j*ell j):=by grind
  rw[hh]
  omega
/-- After termination ell_k=1, every subsequent infinite coefficient is at
    most one in the original units. -/
theorem terminal_tail_bound (ell e:Nat→Int)(h:∀j,ell j=3*ell (j+1)+2*e j)
    (he:∀j,0≤e j∧e j≤2)(k:Nat)(hk:ell k=1):ell 0≤(3:Int)^(k+1) := by
  have h0:=scaled_size_error ell e h he k
  rw[hk] at h0
  simp only[Int.mul_one,Int.pow_succ] at h0 ⊢
  omega

def step (a b:Int):Int×Int:=if a≤b then (a,b-a) else (a-b,b)
def minsum : Nat→Int→Int→Int
  | 0,_,_=>0
  | n+1,a,b=>min a b+minsum n (step a b).1 (step a b).2
/-- Nonnegative integer support weights, arbitrary Euclidean prefix. -/
theorem euclidean_min_budget (n:Nat)(a b:Int)(ha:0≤a)(hb:0≤b):0≤minsum n a b∧minsum n a b≤a+b := by
  induction n generalizing a b with
  | zero=>simp[minsum];omega
  | succ n ih=>
    by_cases hab:a≤b
    · simp [minsum,step,hab,Int.min_def]
      have hh:=ih a (b-a) ha (by omega)
      omega
    · simp [minsum,step,hab,Int.min_def]
      have hh:=ih (a-b) b (by omega) hb
      omega
/-- Weighted support coefficient errors at a common cleared denominator. -/
def weightsum : List (Int×Int)→Int
  | []=>0
  | (_,w)::l=>w+weightsum l
def errsum : List (Int×Int)→Int
  | []=>0
  | (d,w)::l=>d*w+errsum l

theorem weighted_error (D:Int)(_hD:0≤D)(l:List (Int×Int))
 (h:∀p∈l,-D≤p.1∧p.1≤D∧0≤p.2):
 -D*weightsum l≤errsum l∧errsum l≤D*weightsum l :=by
 induction l with
 | nil=>simp[weightsum,errsum]
 | cons p l ih=>
   have hp:=h p (by simp)
   have ht:=ih (fun q hq=>h q (by simp[hq]))
   have h1:=Int.mul_le_mul_of_nonneg_right hp.1 hp.2.2
   have h2:=Int.mul_le_mul_of_nonneg_right hp.2.1 hp.2.2
   simp [weightsum,errsum]
   grind

#print axioms scaled_size_error
#print axioms support_coefficient_error
#print axioms terminal_tail_bound
#print axioms euclidean_min_budget
#print axioms weighted_error
end R188ContinuumSupport
