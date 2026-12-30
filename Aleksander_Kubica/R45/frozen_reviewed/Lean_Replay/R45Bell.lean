import R45MomentAssembly
namespace R45Bell
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm
def axisAdd (a b:Axis):Axis:=(a.1 != b.1,a.2 != b.2)
theorem location_add (u v:Label n)(i:Fin n):ai (add u v) i=axisAdd (ai u i) (ai v i):=rfl
def axisOf (i:Fin 4):Axis:=(i.val.testBit 0,i.val.testBit 1)
theorem axis_surj (a:Axis):∃i:Fin 4,axisOf i=a:=by rcases a with ⟨a,b⟩;cases a <;> cases b <;> decide
def checkBell (i j k l m n:Fin 4):Bool:=
 let a:=axisOf i;let b:=axisOf j;let c:=axisOf k;let d:=axisOf l;let e:=axisOf m;let f:=axisOf n
 decide (a≠idAxis→b≠idAxis→c≠idAxis→d≠idAxis→a≠c→b≠d→
 localAnti a e=localAnti b f→localAnti c e=localAnti d f→
 (e=idAxis∧f=idAxis)∨(e=a∧f=b)∨(e=c∧f=d)∨(e=axisAdd a c∧f=axisAdd b d))
theorem bell_check : (List.finRange 4).all (fun i=>(List.finRange 4).all (fun j=>(List.finRange 4).all (fun k=>(List.finRange 4).all (fun l=>(List.finRange 4).all (fun m=>(List.finRange 4).all (fun n=>checkBell i j k l m n))))))=true:=by decide
theorem local_bell_logic :
 ∀ a b c d e f:Axis,
 a≠idAxis→b≠idAxis→c≠idAxis→d≠idAxis→a≠c→b≠d→
 localAnti a e=localAnti b f→localAnti c e=localAnti d f→
 (e=idAxis∧f=idAxis)∨(e=a∧f=b)∨(e=c∧f=d)∨(e=axisAdd a c∧f=axisAdd b d):=by
 intro a b c d e f
 obtain ⟨i,rfl⟩:=axis_surj a;obtain ⟨j,rfl⟩:=axis_surj b;obtain ⟨k,rfl⟩:=axis_surj c;obtain ⟨l,rfl⟩:=axis_surj d;obtain ⟨m,rfl⟩:=axis_surj e;obtain ⟨n,rfl⟩:=axis_surj f
 have h1:=List.all_eq_true.mp bell_check i (List.mem_finRange i)
 have h2:=List.all_eq_true.mp h1 j (List.mem_finRange j)
 have h3:=List.all_eq_true.mp h2 k (List.mem_finRange k)
 have h4:=List.all_eq_true.mp h3 l (List.mem_finRange l)
 have h5:=List.all_eq_true.mp h4 m (List.mem_finRange m)
 have h6:=List.all_eq_true.mp h5 n (List.mem_finRange n)
 exact of_decide_eq_true h6
theorem pair_orthany (u w:Label n)(i j:Fin n)(hu:pairAt u i j):
 pairing u w=(localAnti (ai u i) (ai w i) != localAnti (ai u j) (ai w j)):=by
 unfold pairing pairingOn
 have hf:(fun k:Fin n=>((u.1 k&&w.2 k)!=(u.2 k&&w.1 k)))=
  (fun k=>if k=i then localAnti (ai u i) (ai w i) else if k=j then localAnti (ai u j) (ai w j) else false):=by
   funext k
   by_cases hi:k=i
   · subst k;simp[ai,localAnti]
   · rw[if_neg hi]
     by_cases hj:k=j
     · subst k;simp[ai,localAnti]
     · rw[if_neg hj]
       change localAnti (ai u k) (ai w k)=false
       rw[no_support_axis _ _ (hu.2.2.2 k hi hj),local_anti_zero_left]
 rw[hf,only_two_parity i j hu.1]
theorem supported_pair_ext (u w:Label n)(i j:Fin n)(hu:onlyPair u i j)(hw:onlyPair w i j)
 (h1:ai u i=ai w i)(h2:ai u j=ai w j):u=w:=by
 have h:∀k,ai u k=ai w k:=by
   intro k;by_cases hi:k=i
   · subst k;exact h1
   · by_cases hj:k=j
     · subst k;exact h2
     · rw[no_support_axis _ _ (hu k hi hj),no_support_axis _ _ (hw k hi hj)]
 exact label_ext (fun i=>congrArg Prod.fst (h i)) (fun i=>congrArg Prod.snd (h i))
theorem zero_only_pair (i j:Fin n):onlyPair (zero:Label n) i j:=by intro k hk hl h;exact h rfl
theorem add_only_pair (u v:Label n)(i j:Fin n)(hu:onlyPair u i j)(hv:onlyPair v i j):onlyPair (add u v) i j:=by
 intro k hk hl hh
 apply hh
 rw[location_add,no_support_axis _ _ (hu k hk hl),no_support_axis _ _ (hv k hk hl)]
 rfl
theorem bell_local_four (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(u v:Label n)(i j:Fin n)
 (hu:L u)(hv:L v)(hpu:pairAt u i j)(hpv:pairAt v i j)(hd:ai u i≠ai v i)(w:Label n):
 L w∧onlyPair w i j ↔ w=zero∨w=u∨w=v∨w=add u v:=by
 constructor
 · rintro ⟨hw,hpw⟩
   have hucomm:=hi u w hu hw
   have hvcomm:=hi v w hv hw
   rw[pair_orthany u w i j hpu] at hucomm
   rw[pair_orthany v w i j hpv] at hvcomm
   have he1:localAnti (ai u i) (ai w i)=localAnti (ai u j) (ai w j):=by cases h:localAnti (ai u i) (ai w i) <;> cases k:localAnti (ai u j) (ai w j) <;> simp_all
   have he2:localAnti (ai v i) (ai w i)=localAnti (ai v j) (ai w j):=by cases h:localAnti (ai v i) (ai w i) <;> cases k:localAnti (ai v j) (ai w j) <;> simp_all
   have hd2:=different_axes_force_two u v i j hpu hpv (hi u v hu hv) hd
   rcases local_bell_logic (ai u i) (ai u j) (ai v i) (ai v j) (ai w i) (ai w j) hpu.2.1 hpu.2.2.1 hpv.2.1 hpv.2.2.1 hd hd2 he1 he2 with h|h|h|h
   · exact Or.inl (supported_pair_ext w zero i j hpw (zero_only_pair i j) h.1 h.2)
   · exact Or.inr (Or.inl (supported_pair_ext w u i j hpw hpu.2.2.2 h.1 h.2))
   · exact Or.inr (Or.inr (Or.inl (supported_pair_ext w v i j hpw hpv.2.2.2 h.1 h.2)))
   · exact Or.inr (Or.inr (Or.inr (supported_pair_ext w (add u v) i j hpw (add_only_pair u v i j hpu.2.2.2 hpv.2.2.2) h.1 h.2)))
 · intro h
   rcases h with rfl|rfl|rfl|rfl
   · exact ⟨hL.1,zero_only_pair i j⟩
   · exact ⟨hu,hpu.2.2.2⟩
   · exact ⟨hv,hpv.2.2.2⟩
   · exact ⟨hL.2 u v hu hv,add_only_pair u v i j hpu.2.2.2 hpv.2.2.2⟩
#print axioms bell_local_four
end R45Bell

