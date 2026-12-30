import R141PoissonSeries
import Lean.LibrarySuggestions.SineQuaNon
open Lean Lean.Elab Command
run_cmd do
 let env ← getEnv
 for (name, _) in env.constants.toList do
   let ls ← liftCoreM (Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTheorems name)
   for (d,v) in ls do
     if d.toString.startsWith "R141PoissonSeries" then
       logInfo m!"{name}: {d} -> {v}"
