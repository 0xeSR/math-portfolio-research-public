import scripts.DefectActualNativeOldBlockVariance
import Lean
/-! The finite star-variance argument is independent of its radius
*schedule*. Replay the affected proof terms with the schedule set to
the constant floor γ; the kernel must check every transformed type
and body. No new axiom, opaque import, or analytic estimate is added
by this transport. The printed endpoint remains conditional on its
displayed finite chart/error inequalities. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
open Lean Elab Command
namespace Vu.CompactRadiusTransform
noncomputable def fixed (_d:ℕ) (γ _η:ℝ):ℕ:=⌊γ⌋₊
private def rehome (n:Name):Name:=(`Vu.FixedCompactRadius).append n
private def rewriteExpr (m:Std.HashMap Name Name) (e:Expr):Expr:=
 e.replace fun x=>if x.isConst then
   match m[x.constName!]? with
   | some n=>if n != x.constName! then some (mkConst n x.constLevels!) else none
   | none=>none
 else none
private partial def copy (src:Environment) (n:Name):StateRefT (Std.HashMap Name Name) CoreM Name:=do
 if let some r:=(←get)[n]? then return r
 modify fun s=>s.insert n n
 let some i:=src.getModuleIdxFor? n | return n
 let owner:=src.header.moduleNames[i.toNat]!
 unless (`scripts).isPrefixOf owner || (`Vu).isPrefixOf owner do return n
 let some ci:=src.find? n | throwError "Missing original declaration {n}"
 let mut changed:=false
 for dep in ci.getUsedConstantsAsSet do
   let r←copy src dep
   if r != dep then changed:=true
 unless changed do return n
 let n':=rehome n
 let m←get
 let ty:=rewriteExpr m ci.type
 let dec←match ci with
 | .thmInfo v=>pure (.thmDecl {v with name:=n',type:=ty,value:=rewriteExpr m v.value,all:=[n']})
 | .defnInfo v=>pure (.defnDecl {v with name:=n',type:=ty,value:=rewriteExpr m v.value,all:=[n']})
 | .opaqueInfo v=>pure (.opaqueDecl {v with name:=n',type:=ty,value:=rewriteExpr m v.value,all:=[n']})
 | _=>throwError "Non-transformable affected source declaration {n}"
 try addDecl dec catch e=>throwError "Fixed-radius replay failed for {n}: {e.toMessageData}"
 modify fun s=>s.insert n n'
 return n'
run_cmd do
 let source←getEnv
 let (_,mapped)←liftCoreM <| (copy source `Vu.DefectActualNativeOldBlockVariance.actual).run
    (({}:Std.HashMap Name Name).insert `Vu.DefectActualLocalStarScale.radius `Vu.CompactRadiusTransform.fixed)
 let changed:=mapped.toList.filter fun p=>p.1 != p.2
 logInfo m!"Fixed-radius native checked declarations: {changed.length-1}"
end Vu.CompactRadiusTransform
#print axioms Vu.FixedCompactRadius.Vu.DefectActualNativeOldBlockVariance.actual
