import R198PrimitiveProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198BinProgram
open Lean.Grind R198Binary R198BitOps R198BinaryRefinement R198PrimitiveProgram GilbertQ3 GilbertDPSize
def validP (i:Bin):Program Bool:=do
 let v←boolCall .le i.lo i.hi
 pure (i.ray||v)
def crossP (i j:Bin):Program Bool:=do
 let a←boolCall .le j.lo i.hi
 let b←boolCall .le i.lo j.hi
 pure ((i.ray||a)&&(j.ray||b))
def unionP (i j:Bin):Program Bin:=do
 let a←call .min i.lo j.lo
 let b←call .max i.hi j.hi
 pure ⟨a,b,i.ray||j.ray⟩
def bothP (i j:Bin):Program Bin:=do
 let a←call .max i.lo j.lo
 let b←call .min i.hi j.hi
 pure ⟨a,if i.ray then j.hi else if j.ray then i.hi else b,i.ray&&j.ray⟩
def joinP (i j:Bin):Program Bin:=do
 let u←call .sub i.lo j.hi
 let v←call .sub j.lo i.hi
 let a←call .max (if j.ray then 0 else u) (if i.ray then 0 else v)
 let b←call .add i.hi j.hi
 pure ⟨a,b,i.ray||j.ray⟩
def leafP (io:Bool)(w c:Nat):Program Bin:=do
 let hw←boolCall .eq w 0
 let hc←boolCall .eq c 0
 pure (if hw then ⟨0,0,true⟩ else if hc then ⟨w,w,false⟩ else ⟨if io then w else 0,0,true⟩)
theorem valid_exact (i:Bin):result (validP i)=valid i:=by simp [validP,result_do,result_pure,boolCall_le,valid]
theorem cross_exact (i j:Bin):result (crossP i j)=cross i j:=by simp [crossP,result_do,result_pure,boolCall_le,cross]
theorem union_exact (i j:Bin):result (unionP i j)=unionBin i j:=by simp [unionP,result_do,result_pure,result_call,meaning,unionBin]
theorem both_exact (i j:Bin):result (bothP i j)=both i j:=by simp [bothP,result_do,result_pure,result_call,meaning,both]
theorem join_exact (i j:Bin):result (joinP i j)=joinBin i j:=by simp [joinP,result_do,result_pure,result_call,meaning,joinBin]
theorem leaf_exact (io:Bool)(w c:Nat):result (leafP io w c)=leafBin io w c:=by simp [leafP,result_do,result_pure,boolCall_eq,leafBin]
theorem valid_trace (i:Bin):trace (validP i)=[⟨.le,i.lo,i.hi⟩]:=by simp [validP,trace_do,trace_pure,boolCall_trace]
theorem cross_trace (i j:Bin):trace (crossP i j)=[⟨.le,j.lo,i.hi⟩,⟨.le,i.lo,j.hi⟩]:=by simp [crossP,trace_do,trace_pure,boolCall_trace]
theorem union_trace (i j:Bin):trace (unionP i j)=[⟨.min,i.lo,j.lo⟩,⟨.max,i.hi,j.hi⟩]:=by simp [unionP,trace_do,trace_pure,trace_call]
theorem both_trace (i j:Bin):trace (bothP i j)=[⟨.max,i.lo,j.lo⟩,⟨.min,i.hi,j.hi⟩]:=by simp [bothP,trace_do,trace_pure,trace_call]
theorem join_trace (i j:Bin):trace (joinP i j)=[⟨.sub,i.lo,j.hi⟩,⟨.sub,j.lo,i.hi⟩,⟨.max,(if j.ray then 0 else i.lo-j.hi),(if i.ray then 0 else j.lo-i.hi)⟩,⟨.add,i.hi,j.hi⟩]:=by simp [joinP,trace_do,trace_pure,trace_call,result_call,meaning]
theorem leaf_trace (io:Bool)(w c:Nat):trace (leafP io w c)=[⟨.eq,w,0⟩,⟨.eq,c,0⟩]:=by simp [leafP,trace_do,trace_pure,boolCall_trace]
theorem valid_safe (D:Nat)(i:Bin)(hi:BoundedBin D i):Safe D (validP i):=by
 intro z hz;rw[valid_trace] at hz
 have he:z=⟨.le,i.lo,i.hi⟩:=by simpa using hz
 subst z;exact hi
theorem cross_safe (D:Nat)(i j:Bin)(hi:BoundedBin D i)(hj:BoundedBin D j):Safe D (crossP i j):=by
 intro z hz;rw[cross_trace] at hz
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl
 · exact ⟨hj.1,hi.2⟩
 · exact ⟨hi.1,hj.2⟩
theorem union_safe (D:Nat)(i j:Bin)(hi:BoundedBin D i)(hj:BoundedBin D j):Safe D (unionP i j):=by
 intro z hz;rw[union_trace] at hz
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl
 · exact ⟨hi.1,hj.1⟩
 · exact ⟨hi.2,hj.2⟩
theorem both_safe (D:Nat)(i j:Bin)(hi:BoundedBin D i)(hj:BoundedBin D j):Safe D (bothP i j):=by
 intro z hz;rw[both_trace] at hz
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl
 · exact ⟨hi.1,hj.1⟩
 · exact ⟨hi.2,hj.2⟩
theorem join_safe (D:Nat)(i j:Bin)(hi:BoundedBin D i)(hj:BoundedBin D j):Safe D (joinP i j):=by
 intro z hz;rw[join_trace] at hz
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl|rfl|rfl
 · exact ⟨hi.1,hj.2⟩
 · exact ⟨hj.1,hi.2⟩
 · have h1:=hi.1
   have h2:=hj.1
   constructor <;> dsimp
   · split <;> omega
   · split <;> omega
 · exact ⟨hi.2,hj.2⟩
theorem leaf_safe (D:Nat)(io:Bool)(w c:Nat)(hw:w≤D)(hc:c≤D):Safe D (leafP io w c):=by
 intro z hz;rw[leaf_trace] at hz
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl
 · exact ⟨hw,Nat.zero_le _⟩
 · exact ⟨hc,Nat.zero_le _⟩
#print axioms valid_exact
#print axioms cross_exact
#print axioms union_exact
#print axioms both_exact
#print axioms join_exact
#print axioms leaf_exact
#print axioms valid_trace
#print axioms cross_trace
#print axioms union_trace
#print axioms both_trace
#print axioms join_trace
#print axioms leaf_trace
#print axioms valid_safe
#print axioms cross_safe
#print axioms union_safe
#print axioms both_safe
#print axioms join_safe
#print axioms leaf_safe
end R198BinProgram
