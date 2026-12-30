import Vu95NilpotentCount
namespace Vu95CharacteristicZero
open VuPolynomial Vu95CharPoly Vu95Multiplicity Vu95Generic Vu95Triangular Vu95CharDet VuDetWords Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
def natValue : Nat→K
 |0=>0
 |n+1=>natValue n+1
def CharZero (K:Type)[Field K]:Prop:=Function.Injective (natValue (K:=K))
theorem charZero_not_two (h:CharZero K):(1:K)≠ -1:=by
 intro he
 have h0:natValue (K:=K) 0=natValue 2:=by simp only[natValue];grind
 have hh:=h h0
 omega
theorem charZero_infinite (h:CharZero K):InfiniteScalars K:=by
 intro xs
 classical
 let L:List K:=(List.range (xs.length+1)).map natValue
 have hn:L.Nodup:=map_nodup_inj _ h _ List.nodup_range
 by_cases he:∃x:K,x∉xs
 · exact he
 · exfalso
   have hsub:L⊆xs:=by
     intro x _
     by_cases hx:x∈xs
     · exact hx
     · exact False.elim (he ⟨x,hx⟩)
   have hLen:=List.Nodup.length_le_of_subset hn hsub
   unfold L at hLen
   rw[List.length_map,List.length_range] at hLen
   omega
theorem even_char0_coefficients {m:Nat}(a b:Mask m)(hc:CharZero K):
 coeffEq (characteristic rankEven (colsEven m) (evenMat (K:=K) a b)) (rootPoly (evenRoots a b)):=
 even_coefficient_factorization a b (charZero_not_two hc) (charZero_infinite hc)
theorem odd_char0_coefficients {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(hc:CharZero K):
 coeffEq (characteristic rankOdd (colsOdd m) (oddMat (K:=K) a b p q z)) (rootPoly (oddRoots a b z)):=
 odd_coefficient_factorization a b p q z (charZero_not_two hc) (charZero_infinite hc)
variable [DecidableEq K]
theorem even_char0_multiplicity {m:Nat}(a b:Mask m)(hc:CharZero K)(x:K)(k:Nat):
 HasMultiplicity (characteristic rankEven (colsEven m) (evenMat (K:=K) a b)) x k↔k=rootCount x (evenRoots a b):=
 even_exact_multiplicity a b (charZero_not_two hc) (charZero_infinite hc) x k
theorem odd_char0_multiplicity {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(hc:CharZero K)(x:K)(k:Nat):
 HasMultiplicity (characteristic rankOdd (colsOdd m) (oddMat (K:=K) a b p q z)) x k↔k=rootCount x (oddRoots a b z):=
 odd_exact_multiplicity a b p q z (charZero_not_two hc) (charZero_infinite hc) x k
end Vu95CharacteristicZero
#print axioms Vu95CharacteristicZero.charZero_infinite
#print axioms Vu95CharacteristicZero.even_char0_multiplicity
#print axioms Vu95CharacteristicZero.odd_char0_multiplicity

