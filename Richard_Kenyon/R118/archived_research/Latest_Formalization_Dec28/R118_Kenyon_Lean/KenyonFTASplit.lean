import KenyonFTADescent
namespace KenyonFTASplit
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability KenyonPolynomialBridge KenyonComplexCompact KenyonComplexCounting KenyonFTADescent R118Degree R118RootCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {F:Type} [Field F]
def tailHorner (p:PolyCoeff F)(a:F)(i:Nat):Nat→F
 |0=>0
 |n+1=>p i+a*tailHorner p a (i+1) n
termination_by n=>n
theorem tailHorner_eval (p:PolyCoeff F)(a:F)(i n:Nat):
 tailHorner p a i (n+1)=evalP n (fun j=>p (i+j.val)) a:=by
 induction n generalizing i with
 |zero=>rw[tailHorner,tailHorner];change p i+a*0=p (i+0);grind
 |succ n ih=>
   rw[tailHorner,ih]
   change p i+a*evalP n (fun j=>p (i+1+j.val)) a=
      p (i+0)+a*evalP n (fun j=>p (i+j.succ.val)) a
   have he:(fun j:Fin (n+1)=>p (i+1+j.val))=(fun j=>p (i+j.succ.val)):=by
     funext j
     change p (i+1+j.val)=p (i+(j.val+1))
     congr 1
     omega
   rw[he]
   have h0:p (i+0)=p i:=by congr 1
   rw[h0]
def quotient (p:PolyCoeff F)(a:F)(d:Nat):PolyCoeff F:=
 fun i=>tailHorner p a (i+1) (d+1-i)
theorem quotient_bound (p:PolyCoeff F)(a:F)(d:Nat):degreeBound (quotient p a d) d:=by
 intro i hi
 unfold quotient
 have he:d+1-i=0:=by omega
 rw[he,tailHorner]
theorem quotient_leading (p:PolyCoeff F)(a:F)(d:Nat):quotient p a d d=p (d+1):=by
 unfold quotient
 have he:d+1-d=1:=by omega
 rw[he,tailHorner,tailHorner]
 grind
theorem factor_at_root (p:PolyCoeff F)(a:F)(d:Nat)(hD:degreeBound p (d+1))(hR:evalPoly p (d+1) a=0):
 p=mulRoot a (quotient p a d):=by
 funext i
 cases i with
 |zero=>
   have h:=tailHorner_eval p a 0 (d+1)
   have he:(fun j:Fin (d+2)=>p (0+j.val))=sliceCoeff p (d+1):=by funext j;unfold sliceCoeff;rw[Nat.zero_add]
   rw[he,source_eval_horner,hR] at h
   rw[tailHorner] at h
   change p 0+a*tailHorner p a (0+1) (d+1)=0 at h
   unfold mulRoot shiftPoly quotient
   change p 0=0-a*tailHorner p a (0+1) (d+1-0)
   rw[Nat.sub_zero]
   grind
 |succ i=>
   change p (i+1)=quotient p a d i-a*quotient p a d (i+1)
   by_cases hi:i≤d
   · unfold quotient
     have he:d+1-i=(d+1-(i+1))+1:=by omega
     rw[he,tailHorner]
     change p (i+1)=p (i+1)+a*tailHorner p a (i+1+1) (d+1-(i+1))-a*tailHorner p a (i+1+1) (d+1-(i+1))
     grind
   · have h1:=hD (i+1) (by omega)
     have h2:=quotient_bound p a d i (by omega)
     have h3:=quotient_bound p a d (i+1) (by omega)
     rw[h1,h2,h3]
     grind
theorem mulRoot_scale (a b:F)(p:PolyCoeff F):
 mulRoot a (fun i=>b*p i)=(fun i=>b*mulRoot a p i):=by
 funext i
 cases i with
 |zero=>simp only[mulRoot,shiftPoly];grind
 |succ i=>simp only[mulRoot,shiftPoly];grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem split_all_from_complete (sup:SupExists (K:=K))(c:Coords K F):SplitAll F:=by
 intro p d hd
 induction d generalizing p with
 |zero=>
   refine ⟨[],rfl,?_⟩
   funext i
   cases i with
   |zero=>change p 0=p 0*onePoly 0;unfold onePoly;simp;grind
   |succ i=>change p (i+1)=p 0*onePoly (i+1)
            rw[hd.1 (i+1) (by omega)]
            unfold onePoly
            simp
            grind
 |succ d ih=>
   have hL:sliceCoeff p (d+1) (Fin.last (d+1))≠0:=hd.2
   obtain ⟨a,ha⟩:=polynomial_root_exists sup c (d+1) (by omega) (sliceCoeff p (d+1)) hL
   rw[source_eval_horner] at ha
   let q:=quotient p a d
   have hQ:exactDegree q d:=⟨quotient_bound p a d,by unfold q;rw[quotient_leading];exact hd.2⟩
   obtain ⟨rs,hRs,hFactor⟩:=ih q hQ
   refine ⟨a::rs,by simp[hRs],?_⟩
   have hP:=factor_at_root p a d hd.1 ha
   calc
     p=mulRoot a q:=hP
     _=(fun i=>p (d+1)*rootPoly (a::rs) i):=by
       change mulRoot a q=(fun i=>p (d+1)*mulRoot a (rootPoly rs) i)
       have hLead:q d=p (d+1):=quotient_leading p a d
       rw[hFactor,mulRoot_scale]
       rw[hLead]
end KenyonFTASplit
#print axioms KenyonFTASplit.factor_at_root
#print axioms KenyonFTASplit.split_all_from_complete

