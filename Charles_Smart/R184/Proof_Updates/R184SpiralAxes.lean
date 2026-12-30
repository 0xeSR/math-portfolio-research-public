import Std
namespace R184SpiralAxes

-- Gaussian integer vectors; coordinates are doubled tile centers.
abbrev V := Int × Int
def add (a b : V) : V := (a.1+b.1,a.2+b.2)
def neg (a : V) : V := (-a.1,-a.2)
def sub (a b : V) : V := add a (neg b)
def twice (a : V) : V := (2*a.1,2*a.2)
def I (a : V) : V := (-a.2,a.1)
def plusI (a : V) : V := add a (I a)
def minusI (a : V) : V := sub a (I a)
def t (ej ek : V) : V := sub ej (I ek)
def d (ei : V) : V := minusI ei

-- The LPS relation e_i+e_j+e_k=0 suffices for every center identity.
theorem rotatedT3 (ei ej ek : V) (h : add (add ei ej) ek = (0,0)) :
  let Pk := d ek
  let Pj := add (twice (I (t ej ek))) (d ej)
  let Pi := add (neg (twice (I (t ek ei)))) (d ei)
  sub Pj Pi = plusI ek ∧ sub Pk Pi = neg (plusI ej) := by
  rcases ei with ⟨a,b⟩; rcases ej with ⟨c,d'⟩; rcases ek with ⟨e,f⟩
  simp [add,neg,sub,twice,I,plusI,minusI,t,d] at *
  omega

theorem rotatedT4 (ei ej ek : V) (h : add (add ei ej) ek = (0,0)) :
  let Pj := neg (d ej)
  let Pk := sub (twice (I (t ej ek))) (d ek)
  let Pi := neg (minusI (t ej ek))
  sub Pj Pi = neg (plusI ek) ∧ sub Pk Pi = plusI ej := by
  rcases ei with ⟨a,b⟩; rcases ej with ⟨c,d'⟩; rcases ek with ⟨e,f⟩
  simp [add,neg,sub,twice,I,plusI,minusI,t,d] at *
  omega

theorem rotatedT5_firstLarge (ei ej ek : V) (h : add (add ei ej) ek = (0,0)) :
  let Fi := neg (minusI (t ej ek))
  let Fj := plusI (t ek ei)
  sub Fi (d ei) = twice ek ∧ sub Fj (d ei) = plusI ek := by
  rcases ei with ⟨a,b⟩; rcases ej with ⟨c,d'⟩; rcases ek with ⟨e,f⟩
  simp [add,neg,sub,twice,I,plusI,minusI,t,d] at *
  omega

theorem rotatedT5_secondLarge (ei ej ek : V) (h : add (add ei ej) ek = (0,0)) :
  let Fi := neg (minusI (t ej ek))
  let Fj := plusI (t ek ei)
  sub (neg (d ej)) Fj = neg (twice (I ek)) ∧ sub Fi Fj = minusI ek := by
  rcases ei with ⟨a,b⟩; rcases ej with ⟨c,d'⟩; rcases ek with ⟨e,f⟩
  simp [add,neg,sub,twice,I,plusI,minusI,t,d] at *
  omega

-- Interior seam endpoint orientations: Q2+ inside largest A, E=T3-,
-- S3- inside opposite largest A'. B=T2+ is origin after translation.
theorem interiorJunctionOffsets (e1 e2 e3 : V) (h : add (add e1 e2) e3=(0,0)) :
  let A := d e1
  let B := d e2
  let E := neg (d e3)
  let Q2 := add A (d (sub e2 (I e1)))
  let S3 := sub (neg A) (d (add e3 (I e1)))
  sub Q2 B = neg (twice (I e1)) ∧
  sub E B = minusI e1 ∧
  sub S3 B = neg (plusI e1) := by
  rcases e1 with ⟨a,b⟩; rcases e2 with ⟨c,d'⟩; rcases e3 with ⟨e,f⟩
  simp [add,neg,sub,twice,I,plusI,minusI,t,d] at *
  omega

#print axioms rotatedT3
#print axioms rotatedT4
#print axioms rotatedT5_firstLarge
#print axioms rotatedT5_secondLarge
#print axioms interiorJunctionOffsets
end R184SpiralAxes
