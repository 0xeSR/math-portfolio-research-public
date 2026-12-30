import R04PauliOperator
namespace R45NormalForm
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator
abbrev Axis:=Bool×Bool
def ai (u:Label n)(i:Fin n):Axis:=(u.1 i,u.2 i)
def idAxis : Axis:=(false,false)
def localAnti (a b:Axis):Bool:=(a.1&&b.2)!=(a.2&&b.1)
def supportAt (u:Label n)(i:Fin n):Prop:=ai u i≠idAxis
def onlyPair (u:Label n)(i j:Fin n):Prop:=∀ k,k≠i→k≠j→¬supportAt u k
def onlySingle (u:Label n)(i:Fin n):Prop:=∀ k,k≠i→¬supportAt u k
def pairAt (u:Label n)(i j:Fin n):Prop:=i≠j∧supportAt u i∧supportAt u j∧onlyPair u i j
def singleAt (u:Label n)(i:Fin n):Prop:=supportAt u i∧onlySingle u i
theorem local_anti_nonzero (a b:Axis)(ha:a≠idAxis)(hb:b≠idAxis):localAnti a b=true↔a≠b:=by
 rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩
 cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [idAxis,localAnti]
theorem local_anti_zero_left (a:Axis):localAnti idAxis a=false:=by cases a; rfl
theorem local_anti_zero_right (a:Axis):localAnti a idAxis=false:=by rcases a with ⟨a,b⟩;cases a <;> cases b <;> rfl
theorem no_support_axis {n:Nat}(u:Label n)(i:Fin n)(h:¬supportAt u i):ai u i=idAxis:=by
 classical
 exact Classical.byContradiction h
theorem pair_at_swap (u:Label n)(i j:Fin n)(h:pairAt u i j):pairAt u j i:=
 ⟨h.1.symm,h.2.2.1,h.2.1,fun k hk1 hk2=>h.2.2.2 k hk2 hk1⟩
theorem pairing_only_one_overlap {n:Nat}(u v:Label n)(i:Fin n)
 (h:∀k,k≠i→¬supportAt u k∨¬supportAt v k):
 pairing u v=localAnti (ai u i) (ai v i):=by
 unfold pairing pairingOn
 have hf:(fun k:Fin n=>((u.1 k&&v.2 k)!=(u.2 k&&v.1 k)))=
   (fun k=>if k=i then localAnti (ai u i) (ai v i) else false):=by
   funext k
   by_cases hk:k=i
   · subst k;simp[ai,localAnti]
   · rw[if_neg hk]
     change localAnti (ai u k) (ai v k)=false
     rcases h k hk with hu|hv
     · rw[no_support_axis _ _ hu,local_anti_zero_left]
     · rw[no_support_axis _ _ hv,local_anti_zero_right]
 rw[hf,parity_single _ (List.nodup_finRange n) i]
 simp[List.mem_finRange]
theorem only_two_parity {n:Nat}(i j:Fin n)(hij:i≠j)(a b:Bool):
 parityOn (List.finRange n) (fun k=>if k=i then a else if k=j then b else false) = (a != b) :=by
 have h:(fun k:Fin n=>if k=i then a else if k=j then b else false)=
  (fun k=>(if k=i then a else false)!=(if k=j then b else false)):=by
   funext k
   by_cases hi:k=i
   · subst k;simp[hij]
   · simp[hi]
 rw[h,parity_xor,parity_single _ (List.nodup_finRange n) i,parity_single _ (List.nodup_finRange n) j]
 simp[List.mem_finRange]
theorem pairing_same_pair {n:Nat}(u v:Label n)(i j:Fin n)(hu:pairAt u i j)(_hv:pairAt v i j):
 pairing u v=(localAnti (ai u i) (ai v i)!=localAnti (ai u j) (ai v j)):=by
 unfold pairing pairingOn
 have hf:(fun k:Fin n=>((u.1 k&&v.2 k)!=(u.2 k&&v.1 k)))=
  (fun k=>if k=i then localAnti (ai u i) (ai v i) else if k=j then localAnti (ai u j) (ai v j) else false):=by
   funext k
   by_cases hi:k=i
   · subst k;simp[ai,localAnti]
   · rw[if_neg hi]
     by_cases hj:k=j
     · subst k;simp[ai,localAnti]
     · rw[if_neg hj]
       change localAnti (ai u k) (ai v k)=false
       rw[no_support_axis _ _ (hu.2.2.2 k hi hj),local_anti_zero_left]
 rw[hf,only_two_parity i j hu.1]
theorem different_axes_force_two {n:Nat}(u v:Label n)(i j:Fin n)(hu:pairAt u i j)(hv:pairAt v i j)
 (hc:pairing u v=false)(hd:ai u i≠ai v i):
 ai u j≠ai v j:=by
 have h1:localAnti (ai u i) (ai v i)=true:=(local_anti_nonzero _ _ hu.2.1 hv.2.1).mpr hd
 rw[pairing_same_pair u v i j hu hv,h1] at hc
 have h2:localAnti (ai u j) (ai v j)=true:=by cases h:localAnti (ai u j) (ai v j) <;> simp_all
 exact (local_anti_nonzero _ _ hu.2.2.1 hv.2.2.1).mp h2
theorem distinct_pair_agree {n:Nat}(u v:Label n)(i j k:Fin n)(hj:j≠k)
 (hu:pairAt u i j)(hv:pairAt v i k)(h:pairing u v=false):ai u i=ai v i:=by
 have hh:∀l,l≠i→¬supportAt u l∨¬supportAt v l:=by
   intro l hl;by_cases hlj:l=j
   · subst l;exact Or.inr (hv.2.2.2 j hl hj)
   · exact Or.inl (hu.2.2.2 l hl hlj)
 rw[pairing_only_one_overlap u v i hh] at h
 apply Classical.byContradiction
 intro hd
 have ht:localAnti (ai u i) (ai v i)=true:=(local_anti_nonzero _ _ hu.2.1 hv.2.1).mpr hd
 rw[ht] at h
 contradiction
theorem singleton_pair_agree {n:Nat}(u v:Label n)(i j:Fin n)(hu:singleAt u i)(hv:pairAt v i j)(hc:pairing u v=false):
 ai u i=ai v i:=by
 rw[pairing_only_one_overlap u v i (fun k hk=>Or.inl (hu.2 k hk))] at hc
 apply Classical.byContradiction
 intro hd
 have ht:localAnti (ai u i) (ai v i)=true:=(local_anti_nonzero _ _ hu.1 hv.2.1).mpr hd
 rw[ht] at hc;contradiction
theorem single_single_agree {n:Nat}(u v:Label n)(i:Fin n)(hu:singleAt u i)(hv:singleAt v i)(hc:pairing u v=false):
 ai u i=ai v i:=by
 rw[pairing_only_one_overlap u v i (fun k hk=>Or.inl (hu.2 k hk))] at hc
 apply Classical.byContradiction
 intro hd
 have ht:localAnti (ai u i) (ai v i)=true:=(local_anti_nonzero _ _ hu.1 hv.1).mpr hd
 rw[ht] at hc;contradiction
def BellPair (L:Label n→Prop)(i j:Fin n):Prop:=
 ∃u v,L u∧L v∧pairAt u i j∧pairAt v i j∧ai u i≠ai v i
theorem bell_swap {n:Nat}(L:Label n→Prop)(hL:Isotropic L)(i j:Fin n)(h:BellPair L i j):BellPair L j i:=by
 obtain ⟨u,v,hu,hv,hpu,hpv,hd⟩:=h
 exact ⟨u,v,hu,hv,pair_at_swap u i j hpu,pair_at_swap v i j hpv,different_axes_force_two u v i j hpu hpv (hL u v hu hv) hd⟩
theorem bell_no_external_pair {n:Nat}(L:Label n→Prop)(hL:Isotropic L)(i j k:Fin n)(h:BellPair L i j)(hj:j≠k)(w:Label n)(hw:L w)(hp:pairAt w i k):False:=by
 obtain ⟨u,v,hu,hv,hpu,hpv,hd⟩:=h
 have h1:=distinct_pair_agree u w i j k hj hpu hp (hL u w hu hw)
 have h2:=distinct_pair_agree v w i j k hj hpv hp (hL v w hv hw)
 exact hd (h1.trans h2.symm)
theorem bell_no_single {n:Nat}(L:Label n→Prop)(hL:Isotropic L)(i j:Fin n)(h:BellPair L i j)(w:Label n)(hw:L w)(hp:singleAt w i):False:=by
 obtain ⟨u,v,hu,hv,hpu,hpv,hd⟩:=h
 have h1:=singleton_pair_agree w u i j hp hpu (hL w u hw hu)
 have h2:=singleton_pair_agree w v i j hp hpv (hL w v hw hv)
 exact hd (h1.symm.trans h2)
theorem bell_mate_unique {n:Nat}(L:Label n→Prop)(hL:Isotropic L)(i j k:Fin n)(h1:BellPair L i j)(h2:BellPair L i k):j=k:=by
 apply Classical.byContradiction
 intro h
 obtain ⟨w,v,hw,hv,hpw,hpv,hd⟩:=h2
 exact bell_no_external_pair L hL i j k h1 h w hw hpw
def BellSite (L:Label n→Prop)(i:Fin n):Prop:=∃j,BellPair L i j
def localSeen (L:Label n→Prop)(i:Fin n)(a:Axis):Prop:=
 ∃u,L u∧(singleAt u i∨∃j,pairAt u i j)∧ai u i=a
theorem nonbell_unique_axis {n:Nat}(L:Label n→Prop)(hL:Isotropic L)(i:Fin n)(h:¬BellSite L i)
 (a b:Axis)(ha:localSeen L i a)(hb:localSeen L i b):a=b:=by
 obtain ⟨u,hu,hpu,hea⟩:=ha
 obtain ⟨v,hv,hpv,heb⟩:=hb
 rw[←hea,←heb]
 rcases hpu with hsu|⟨j,hju⟩
 · rcases hpv with hsv|⟨k,hkv⟩
   · exact single_single_agree u v i hsu hsv (hL u v hu hv)
   · exact singleton_pair_agree u v i k hsu hkv (hL u v hu hv)
 · rcases hpv with hsv|⟨k,hkv⟩
   · exact (singleton_pair_agree v u i j hsv hju (hL v u hv hu)).symm
   · by_cases hj:j=k
     · subst k
       apply Classical.byContradiction
       intro hd
       exact h ⟨j,u,v,hu,hv,hju,hkv,hd⟩
     · exact distinct_pair_agree u v i j k hj hju hkv (hL u v hu hv)
theorem seen_axis_nonzero {n:Nat}(L:Label n→Prop)(i:Fin n)(a:Axis)(h:localSeen L i a):a≠idAxis:=by
 obtain ⟨u,hu,hp,he⟩:=h
 rw[←he]
 rcases hp with hs|⟨j,hj⟩
 · exact hs.1
 · exact hj.2.1
noncomputable def chosenAxis (L:Label n→Prop)(i:Fin n):Axis:=open Classical in
 if h:∃a,localSeen L i a then Classical.choose h else (true,false)
theorem chosen_axis_nonzero {n:Nat}(L:Label n→Prop)(i:Fin n):chosenAxis L i≠idAxis:=by
 classical
 unfold chosenAxis
 by_cases h:∃a,localSeen L i a
 · rw[dif_pos h];exact seen_axis_nonzero L i _ (Classical.choose_spec h)
 · rw[dif_neg h];decide
theorem chosen_agrees {n:Nat}(L:Label n→Prop)(hL:Isotropic L)(i:Fin n)(h:¬BellSite L i)(a:Axis)(ha:localSeen L i a):
 chosenAxis L i=a:=by
 classical
 unfold chosenAxis
 have hex:∃b,localSeen L i b:=⟨a,ha⟩
 rw[dif_pos hex]
 exact nonbell_unique_axis L hL i h _ _ (Classical.choose_spec hex) ha
theorem all_pair_assembly {n:Nat}(L:Label n→Prop)(hL:Isotropic L):
 (∀i j,BellPair L i j→i≠j∧BellPair L j i)∧
 (∀i j k,BellPair L i j→BellPair L i k→j=k)∧
 (∀i j,BellPair L i j→∀k,k≠j→∀u,L u→¬pairAt u i k)∧
 (∀i j,BellPair L i j→∀u,L u→¬singleAt u i)∧
 (∀i,chosenAxis L i≠idAxis)∧
 (∀u,L u→∀i,¬BellSite L i→singleAt u i→ai u i=chosenAxis L i)∧
 (∀u,L u→∀i j,¬BellSite L i→¬BellSite L j→pairAt u i j→ai u i=chosenAxis L i∧ai u j=chosenAxis L j):=by
 refine ⟨?_,bell_mate_unique L hL,?_,?_,chosen_axis_nonzero L,?_,?_⟩
 · intro i j h;exact ⟨(by obtain ⟨u,v,hu,hv,hpu,hpv,hd⟩:=h;exact hpu.1),bell_swap L hL i j h⟩
 · intro i j h k hk u hu hp;exact bell_no_external_pair L hL i j k h (Ne.symm hk) u hu hp
 · intro i j h u hu hp;exact bell_no_single L hL i j h u hu hp
 · intro u hu i hi hp;exact (chosen_agrees L hL i hi _ ⟨u,hu,Or.inl hp,rfl⟩).symm
 · intro u hu i j hi hj hp
   exact ⟨(chosen_agrees L hL i hi _ ⟨u,hu,Or.inr ⟨j,hp⟩,rfl⟩).symm,
    (chosen_agrees L hL j hj _ ⟨u,hu,Or.inr ⟨i,pair_at_swap u i j hp⟩,rfl⟩).symm⟩
#print axioms all_pair_assembly
end R45NormalForm

