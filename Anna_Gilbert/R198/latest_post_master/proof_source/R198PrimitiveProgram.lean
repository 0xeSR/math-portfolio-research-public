import R198BinaryRefinement
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198PrimitiveProgram
open Lean.Grind R198Binary R198BitOps R198BinaryRefinement
inductive Program (α : Type) where
 | pure : α → Program α
 | step : Op → Nat → Nat → (Nat → Program α) → Program α
def bind {α β:Type} (f:α→Program β):Program α→Program β
 |.pure a=>f a
 |.step op a b next=>.step op a b (fun x=>bind f (next x))
instance : Monad Program where
 pure:=Program.pure
 bind:=fun p f=>bind f p
def call (op:Op)(a b:Nat):Program Nat:=.step op a b .pure
def boolCall (op:Op)(a b:Nat):Program Bool:=do
 let x←call op a b
 pure (x != 0)
def natural {α:Type}:Program α→α×List Invocation
 |.pure a=>(a,[])
 |.step op a b next=>
   let r:=natural (next (meaning op a b))
   (r.1,⟨op,a,b⟩::r.2)
def bitExec {α:Type}(k:Nat):Program α→α×Nat
 |.pure a=>(a,0)
 |.step op a b next=>
   let r:=run op (encode a k) (encode b k)
   let s:=bitExec k (next (value r.1))
   (s.1,r.2+s.2)
def trace {α:Type}(p:Program α):List Invocation:=(natural p).2
def result {α:Type}(p:Program α):α:=(natural p).1
def Safe {α:Type}(D:Nat)(p:Program α):Prop:=∀z∈trace p,z.a≤D∧z.b≤D
theorem natural_bind {α β:Type}(p:Program α)(f:α→Program β):
 natural (bind f p)=
   let a:=natural p
   let b:=natural (f a.1)
   (b.1,a.2++b.2):=by
 induction p with
 |pure a=>rfl
 |step op a b next ih=>
   simp only[bind,natural,ih,List.cons_append]
theorem result_bind {α β:Type}(p:Program α)(f:α→Program β):result (bind f p)=result (f (result p)):=by
 unfold result
 rw[natural_bind]
theorem trace_bind {α β:Type}(p:Program α)(f:α→Program β):
 trace (bind f p)=trace p++trace (f (result p)):=by
 unfold trace result
 rw[natural_bind]
theorem safe_bind {α β:Type}(D:Nat)(p:Program α)(f:α→Program β)(hp:Safe D p)(hf:Safe D (f (result p))):
 Safe D (bind f p):=by
 intro z hz
 rw[trace_bind] at hz
 rcases List.mem_append.mp hz with h|h
 · exact hp z h
 · exact hf z h
theorem length_bind {α β:Type}(p:Program α)(f:α→Program β):
 (trace (bind f p)).length=(trace p).length+(trace (f (result p))).length:=by rw[trace_bind,List.length_append]
theorem result_call (op:Op)(a b:Nat):result (call op a b)=meaning op a b:=rfl
theorem trace_call (op:Op)(a b:Nat):trace (call op a b)=[⟨op,a,b⟩]:=rfl
theorem safe_call (D:Nat)(op:Op)(a b:Nat)(ha:a≤D)(hb:b≤D):Safe D (call op a b):=by
 intro z hz
 rw[trace_call] at hz
 have he:z=⟨op,a,b⟩:=by simpa using hz
 subst z
 exact ⟨ha,hb⟩
theorem boolCall_result (op:Op)(a b:Nat):result (boolCall op a b)=(meaning op a b != 0):=rfl
theorem boolCall_trace (op:Op)(a b:Nat):trace (boolCall op a b)=[⟨op,a,b⟩]:=rfl
theorem boolCall_safe (D:Nat)(op:Op)(a b:Nat)(ha:a≤D)(hb:b≤D):Safe D (boolCall op a b):=safe_call D op a b ha hb
theorem boolCall_le (a b:Nat):result (boolCall .le a b)=decide (a≤b):=by
 rw[boolCall_result]
 unfold meaning
 cases h:decide (a≤b) <;> rfl
theorem boolCall_eq (a b:Nat):result (boolCall .eq a b)=decide (a=b):=by
 rw[boolCall_result]
 unfold meaning
 cases h:decide (a=b) <;> rfl
theorem program_refinement {α:Type}(k:Nat)(p:Program α)(h:∀z∈trace p,z.a<2^k∧z.b<2^k):
 bitExec k p=(result p,traceCost k (trace p)):=by
 induction p with
 |pure a=>rfl
 |step op a b next ih=>
   have hab:=h ⟨op,a,b⟩ (by simp[trace,natural])
   have hPrim:=encoded_primitive op a b k hab.1 hab.2
   have hSafe:∀z∈trace (next (meaning op a b)),z.a<2^k∧z.b<2^k:=by
     intro z hz
     apply h z
     exact List.mem_cons_of_mem _ hz
   have hh:=ih (meaning op a b) hSafe
   unfold bitExec
   dsimp only
   rw[hPrim.1,hh]
   rfl
theorem program_bit_bound {α:Type}(k:Nat)(p:Program α)(h:∀z∈trace p,z.a<2^k∧z.b<2^k):
 (bitExec k p).1=result p∧(bitExec k p).2≤(trace p).length*(16*k+6):=by
 rw[program_refinement k p h]
 exact ⟨rfl,trace_bit_bound k (trace p) h⟩
theorem safe_mono {α:Type}(D E:Nat)(p:Program α)(h:Safe D p)(hDE:D≤E):Safe E p:=by
 intro z hz
 exact ⟨Nat.le_trans (h z hz).1 hDE,Nat.le_trans (h z hz).2 hDE⟩
theorem safe_word {α:Type}(D k:Nat)(p:Program α)(h:Safe D p)(hD:D<2^k):
 ∀z∈trace p,z.a<2^k∧z.b<2^k:=fun z hz=>⟨Nat.lt_of_le_of_lt (h z hz).1 hD,Nat.lt_of_le_of_lt (h z hz).2 hD⟩
theorem result_do {α β:Type}(p:Program α)(f:α→Program β):result (p >>= f)=result (f (result p)):=result_bind p f
theorem trace_do {α β:Type}(p:Program α)(f:α→Program β):trace (p >>= f)=trace p++trace (f (result p)):=trace_bind p f
theorem result_pure {α:Type}(a:α):result (pure a:Program α)=a:=rfl
theorem trace_pure {α:Type}(a:α):trace (pure a:Program α)=[]:=rfl
theorem safe_pure {α:Type}(D:Nat)(a:α):Safe D (pure a:Program α):=by intro z hz;contradiction
theorem safe_do {α β:Type}(D:Nat)(p:Program α)(f:α→Program β)(hp:Safe D p)(hf:Safe D (f (result p))):Safe D (p >>= f):=safe_bind D p f hp hf
#print axioms natural_bind
#print axioms result_bind
#print axioms trace_bind
#print axioms safe_bind
#print axioms length_bind
#print axioms result_call
#print axioms trace_call
#print axioms safe_call
#print axioms boolCall_result
#print axioms boolCall_trace
#print axioms boolCall_safe
#print axioms boolCall_le
#print axioms boolCall_eq
#print axioms program_refinement
#print axioms program_bit_bound
#print axioms safe_mono
#print axioms safe_word
#print axioms result_do
#print axioms trace_do
#print axioms result_pure
#print axioms trace_pure
#print axioms safe_pure
#print axioms safe_do
end R198PrimitiveProgram
