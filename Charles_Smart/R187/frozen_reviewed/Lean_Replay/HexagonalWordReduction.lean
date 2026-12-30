import SmartQ17Words
namespace HexagonalWords
open List
def Sol (α β γ:Int)(G H K:List Int):Prop:=
 Anti (G++[β]++H)∧Anti (H++[γ]++K)∧Anti (K++[α]++G)
theorem big_injective (α β:Int)(H K U V:List Int)(h:big α β H K U=big α β H K V):U=V:=by
 unfold big at h
 simp only [append_assoc] at h
 have h1:=append_cancel_left (append_cancel_left h)
 have h2:(nr U++([-α]++nr K))=(nr V++([-α]++nr K)):=by simpa only [append_assoc] using h1
 have h3:=append_cancel_right h2
 have h4:=congrArg nr h3
 simpa using h4

theorem reduce_unique (α β γ:Int)(G H K:List Int)(hlen:H.length+K.length+2≤G.length)
 (hSol:Sol α β γ G H K):
 ∃G',G=big α β H K G'∧Sol α β γ G' H K∧
   G'.length+H.length+K.length+2=G.length∧
   ∀W,G=big α β H K W→W=G':=by
 obtain ⟨U,hU⟩:=reduce_form α β G H K hlen hSol.1 hSol.2.2
 have hsmall:Sol α β γ U H K:=by
   rw[hU] at hSol
   exact (reduce_iff α β γ H K U).mp hSol
 have hh:=congrArg length hU
 simp [big] at hh
 refine ⟨U,hU,hsmall,by omega,?_⟩
 intro V hV
 exact big_injective α β H K V U (hV.symm.trans hU)

theorem grow_sol (α β γ:Int)(H K U:List Int)(h:Sol α β γ U H K):
 Sol α β γ (big α β H K U) H K∧
 (big α β H K U).length=U.length+H.length+K.length+2:=by
 refine ⟨(reduce_iff α β γ H K U).mpr h,?_⟩
 simp [big];omega

theorem zero_case_exact (α β γ:Int)(G H K:List Int)(hlen:G.length=H.length+K.length+1):
 Sol α β γ G H K ↔
 α=β∧G=bigZero β H K∧Anti H∧Anti (H++[γ]++K)∧Anti K:=by
 constructor
 · intro h
   obtain ⟨hab,hG⟩:=zero_reduce_form α β G H K hlen h.1 h.2.2
   subst α
   rw[hG] at h
   exact ⟨rfl,hG,(zero_reduce_iff β γ H K).mp h⟩
 · rintro ⟨rfl,rfl,h⟩
   exact (zero_reduce_iff _ γ H K).mpr h
end HexagonalWords
#print axioms HexagonalWords.reduce_unique
#print axioms HexagonalWords.grow_sol
#print axioms HexagonalWords.zero_case_exact

