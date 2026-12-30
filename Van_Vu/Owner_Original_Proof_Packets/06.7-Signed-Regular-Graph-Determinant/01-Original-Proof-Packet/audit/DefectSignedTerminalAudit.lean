import Lean.Replay
/-! This independent checker imports the direct premises, but NOT the
terminal module. The two signed endpoint bodies must be fresh and are
then type checked at trust zero by the kernel. The full-project replay is
a separate check, not replaced by this terminal check. -/
open Lean
unsafe def main (args:List String):IO UInt32:=do
  let [path]:=args | throw <| IO.userError "Expected signed terminal .olean"
  initSearchPath (←findSysroot)
  let (m,region)←readModuleData path
  let base←importModules m.imports {} 0
  unless base.header.trustLevel==0 do throw <| IO.userError "wrong trust level"
  let targets:=#[`Vu.DefectActualSignedDeterminantLaw.cancelled,`Vu.DefectActualSignedDeterminantLaw.signed]
  for n in targets do
    if base.contains n then throw <| IO.userError s!"terminal target already imported: {n}"
  let mut part:Std.HashMap Name ConstantInfo:={}
  for cn in m.constNames, ci in m.constants do
    unless cn==ci.name do throw <| IO.userError "module constant name mismatch"
    if base.contains cn then throw <| IO.userError s!"unexpected terminal declaration conflict: {cn}"
    part:=part.insert cn ci
  let checked←Environment.replay part (Environment.ofKernelEnv base.toKernelEnv)
  unless checked.header.trustLevel==0 do throw <| IO.userError "wrong exit trust level"
  for n in targets do
    let some orig:=part.get? n | throw <| IO.userError s!"missing target body {n}"
    let some fin:=checked.toKernelEnv.find? n | throw <| IO.userError s!"missing checked target {n}"
    unless fin.type==orig.type && fin.value? true==orig.value? true && fin.levelParams==orig.levelParams && !fin.isUnsafe && !fin.isPartial do throw <| IO.userError "changed terminal proof"
  let _keepAlive:=#[region]
  IO.println "TERMINAL PASS: both original signed endpoint declarations replayed fresh at trust zero; neither imported initially."
  return 0
