import Vu95Nilpotent
namespace Vu95NilpotentCount
open Vu95Generic Vu95Count Vu95Triangular Vu95CharDet Vu95Nilpotent Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
abbrev Off (m:Nat):=Fin m→Fin (m-1)→Bool
def skip {m:Nat}(i:Fin m)(k:Fin (m-1)):Fin m:=
 if h:k.val<i.val then ⟨k.val,by omega⟩ else ⟨k.val+1,by omega⟩
theorem skip_ne {m:Nat}(i:Fin m)(k:Fin (m-1)):skip i k≠i:=by
 intro he
 have hh:=congrArg Fin.val he
 unfold skip at hh
 split at hh
 · change k.val=i.val at hh
   omega
 · change k.val+1=i.val at hh
   omega
def drop {m:Nat}(i j:Fin m)(hne:j≠i):Fin (m-1):=
 if h:j.val<i.val then ⟨j.val,by omega⟩ else
   ⟨j.val-1,by have hn:j.val≠i.val:=fun he=>hne (Fin.ext he);omega⟩
theorem drop_skip {m:Nat}(i:Fin m)(k:Fin (m-1)):drop i (skip i k) (skip_ne i k)=k:=by
 apply Fin.ext
 unfold skip
 split
 · rename_i h
   unfold drop
   rw[dif_pos h]
 · rename_i h
   unfold drop
   have hh:¬k.val+1<i.val:=by omega
   rw[dif_neg hh]
   change k.val+1-1=k.val
   omega
def fillB {m:Nat}(a:Mask m)(off:Off m)(i j:Fin m):Bool:=
 if h:j=i then !(a i i) else off i (drop i j h)
theorem fillB_diag {m:Nat}(a:Mask m)(off:Off m)(i:Fin m):fillB a off i i= !(a i i):=by
 unfold fillB
 simp
theorem fillB_off {m:Nat}(a:Mask m)(off:Off m)(i:Fin m)(k:Fin (m-1)):
 fillB a off i (skip i k)=off i k:=by
 unfold fillB
 rw[dif_neg (skip_ne i k),drop_skip]
def offMasks (m:Nat):List (Off m):=enumVec (enumVec bits (m-1)) m
theorem offMasks_length (m:Nat):(offMasks m).length=2^((m-1)*m):=by
 simp[offMasks,enumVec_length,bits,Nat.pow_mul]
theorem offMasks_nodup (m:Nat):(offMasks m).Nodup:=enumVec_nodup _ _ (enumVec_nodup _ _ (by decide))
def nilFamily (m:Nat):List (EvenIndex m→EvenIndex m→K):=
 (pairList (masks m) (offMasks m)).map (fun p=>evenMat p.1 (fillB p.1 p.2))
theorem nilFamily_length (m:Nat):(nilFamily (K:=K) m).length=2^(2*m*m-m):=by
 simp only[nilFamily,List.length_map,pair_length,masks_length,offMasks_length,←Nat.pow_add]
 congr 1
 have h:(m-1)*m=m*m-m:=by rw[Nat.sub_mul,Nat.one_mul]
 have hm:m≤m*m:=by
   by_cases hz:m=0
   · simp[hz]
   · have hh:=Nat.mul_le_mul_right m (show 1≤m by omega)
     simpa only[Nat.one_mul] using hh
 rw[h]
 have h2:2*m*m=2*(m*m):=by rw[Nat.mul_assoc]
 omega
theorem nilFamily_nodup (m:Nat)(hchar:(1:K)≠ -1):(nilFamily (K:=K) m).Nodup:=by
 unfold nilFamily
 apply map_nodup _ _ _ (pair_nodup _ _ (masks_nodup m) (offMasks_nodup m))
 intro a b he
 obtain ⟨a,offA⟩:=a
 obtain ⟨b,offB⟩:=b
 have h:=evenMat_inj a (fillB a offA) b (fillB b offB) hchar he
 have ha:a=b:=congrArg Prod.fst h
 have hb:fillB a offA=fillB b offB:=congrArg Prod.snd h
 subst b
 have hoff:offA=offB:=by
   funext i k
   have H:=congrFun (congrFun hb i) (skip i k)
   rw[fillB_off,fillB_off] at H
   exact H
 subst offB
 rfl
theorem nilFamily_all (m:Nat)(M:EvenIndex m→EvenIndex m→K)(hM:M∈nilFamily m):
 (∀i j,M i j=1∨M i j= -1)∧matPower (colsEven m) M (m+m)=(fun _ _=>0):=by
 unfold nilFamily at hM
 obtain ⟨⟨a,off⟩,hp,rfl⟩:=List.mem_map.mp hM
 refine ⟨?_,even_nilpotent a (fillB a off) (fillB_diag a off)⟩
 intro i j
 have hA:a∈masks m:=by
   obtain ⟨x,hx,hp'⟩:=List.mem_flatMap.mp hp
   obtain ⟨y,_,he⟩:=List.mem_map.mp hp'
   rw[(Prod.mk.inj he).1] at hx
   exact hx
 have hB:fillB a off∈masks m:=enumVec_complete _ (fun w=>enumVec_complete _ (fun b=>by cases b <;> decide) m w) m _
 have hMem:evenMat (K:=K) a (fillB a off)∈evenFamily m:=List.mem_map.mpr ⟨(a,fillB a off),pair_mem _ _ _ _ hA hB,rfl⟩
 exact even_family_all_signs m _ hMem i j
theorem nilpotent_count_endpoint (m:Nat)(hchar:(1:K)≠ -1):
 ∃L:List (EvenIndex m→EvenIndex m→K),L.Nodup∧L.length=2^(2*m*m-m)∧
 ∀M∈L,(∀i j,M i j=1∨M i j= -1)∧matPower (colsEven m) M (m+m)=(fun _ _=>0):=by
 exact ⟨nilFamily m,nilFamily_nodup m hchar,nilFamily_length m,nilFamily_all m⟩
end Vu95NilpotentCount
#print axioms Vu95NilpotentCount.nilFamily_length
#print axioms Vu95NilpotentCount.nilFamily_nodup
#print axioms Vu95NilpotentCount.nilpotent_count_endpoint

