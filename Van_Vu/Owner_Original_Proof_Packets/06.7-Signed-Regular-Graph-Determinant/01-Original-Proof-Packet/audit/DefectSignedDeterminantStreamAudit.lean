import Lean.Replay
/-! Source-independent principal replay: stream raw module declarations
into one freshly imported Mathlib kernel at trust 0. Unlike a run_cmd
which imports the complete source environment first, this never builds
a second overlapping project environment or traverses all of Mathlib
merely to recover declaration ownership. The runner's own unsafe I/O
is external audit code and never a mathematical theorem dependency. -/
open Lean
def say (s:String):IO Unit:=do
  let o←IO.getStdout;o.putStrLn s;o.flush
unsafe def main (args:List String):IO UInt32:=do
  let [plan]:=args | throw <| IO.userError "Usage: --run ExternalPrincipalStreamReplay.lean PLAN"
  initSearchPath (←findSysroot)
  let rows:=((←IO.FS.readFile plan).trim.splitOn "\n")
  let mut all :NameSet:={}
  for row in rows do all:=all.insert ((row.splitOn "\t").head!.toName)
  unless all.size==3289 && rows.length==3289 do throw <| IO.userError "wrong archive cardinality"
  say "Streaming fresh Mathlib base import at trust zero"
  let base←importModules #[{module:=`Mathlib},{module:=`Lean.Replay}] {} 0
  unless base.header.trustLevel==0 do throw <| IO.userError "nonzero import trust"
  let mut baseModules :NameSet:={}
  for mod in base.header.moduleNames do
    if all.contains mod then throw <| IO.userError s!"fresh base includes project {mod}"
    baseModules:=baseModules.insert mod
  say s!"Fresh base loaded: {baseModules.size} nonproject modules"
  let mut checked:=base
  let mut regions:Array CompactedRegion:=#[]
  let mut passed:NameSet:={}
  let mut count:=0
  let mut duplicateCount:=0
  let mut distinctDuplicateProofs:=0
  for row in rows do
    let [modString,path]:=row.splitOn "\t" | throw <| IO.userError "invalid plan line"
    let name:=modString.toName
    let (mod,region)←readModuleData path
    for dep in mod.imports do
      if !dep.runtimeOnly && !baseModules.contains dep.module && !passed.contains dep.module then
        throw <| IO.userError s!"unverified earlier dependency {dep.module} for {name}"
    unless mod.constNames.size==mod.constants.size do throw <| IO.userError s!"invalid constant table for {name}"
    let mut part:Std.HashMap Name ConstantInfo:={}
    let mut variants : Array TheoremVal := #[]
    for n in mod.constNames, ci in mod.constants do
      unless n==ci.name do throw <| IO.userError s!"name mismatch {n}"
      if base.contains n then throw <| IO.userError s!"fresh base collides {n}"
      if let some prev:=checked.toKernelEnv.find? n then
        let .thmInfo oldT:=ci | throw <| IO.userError s!"duplicate non-theorem {n}"
        let .thmInfo prevT:=prev | throw <| IO.userError s!"prior declaration not a theorem {n}"
        unless oldT.type==prevT.type && oldT.levelParams==prevT.levelParams && oldT.all==prevT.all do
          throw <| IO.userError s!"incompatible duplicate theorem {n}"
        duplicateCount:=duplicateCount+1
        if oldT.value != prevT.value then
          if ci.getUsedConstantsAsSet.contains n then throw <| IO.userError s!"self-referential variant {n}"
          variants:=variants.push oldT
      else part:=part.insert n ci
    try
      checked←Environment.replay part (Environment.ofKernelEnv checked.toKernelEnv)
    catch err=>throw <| IO.userError s!"module {name}, kernel replay: {err}"
    for (n,old) in part.toList do
      unless old.isUnsafe || old.isPartial do
        let some new:=checked.toKernelEnv.find? n | throw <| IO.userError s!"missing replayed {n}"
        unless new.type==old.type && new.value? true==old.value? true && new.levelParams==old.levelParams do
          throw <| IO.userError s!"replayed type/body/universe differs: {n}"
        count:=count+1
    for old in variants do
      let alias:=Name.str (Name.str old.name "_PrincipalReplayVariant") (toString duplicateCount)
      if checked.contains alias then throw <| IO.userError s!"audit alias collides {alias}"
      match checked.addDeclCore 0 (.thmDecl {old with name:=alias, all:=[alias]}) (cancelTk? := none) with
      | .error ex=>throw <| IO.userError s!"module {name}, variant {old.name}: {(← ex.toMessageData {} |>.toString)}"
      | .ok verified=>
        let some new:=verified.toKernelEnv.find? alias | throw <| IO.userError "variant missing"
        unless new.type==old.type && new.value? true==some old.value && new.levelParams==old.levelParams do
          throw <| IO.userError s!"variant replay mismatch {alias}"
        distinctDuplicateProofs:=distinctDuplicateProofs+1
    regions:=regions.push region
    passed:=passed.insert name
    if regions.size%25==0 then say s!"STREAM PASS {regions.size}/{rows.length}: {name}; safe declarations {count}"
  unless checked.header.trustLevel==0 do throw <| IO.userError "nonzero final trust"
  let endpoints:Array Name:=#[`Vu.DefectActualJointSignResidual.magnitude, `Vu.DefectActualSignedDeterminantLaw.cancelled, `Vu.DefectActualSignedDeterminantLaw.signed]
  let allowed:NameSet:=({}:NameSet).insert `propext |>.insert `Classical.choice |>.insert `Quot.sound
  let mut visited:NameSet:={}
  let mut todo:=endpoints
  for n in endpoints do visited:=visited.insert n
  let mut cursor:=0
  while cursor<todo.size do
    let n:=todo[cursor]!;cursor:=cursor+1
    let some info:=checked.toKernelEnv.find? n | throw <| IO.userError s!"missing endpoint dependency {n}"
    if info.isUnsafe || info.isPartial then throw <| IO.userError s!"unsafe/partial logical dependency {n}"
    match info with
    | .axiomInfo _ => unless allowed.contains n do throw <| IO.userError s!"nonstandard axiom {n}"
    | _ => pure ()
    for dep in info.getUsedConstantsAsSet do
      if !visited.contains dep then
        visited:=visited.insert dep
        todo:=todo.push dep
  say s!"STREAM SIGNED DETERMINANT PASS: {regions.size} source/hash paired modules; {count} safe declarations; {duplicateCount} duplicate theorem copies ({distinctDuplicateProofs} distinct proofs verified individually); {visited.size} logical dependencies; unconditional magnitude and signed endpoints; fresh trust zero; standard axioms only."
  return 0
