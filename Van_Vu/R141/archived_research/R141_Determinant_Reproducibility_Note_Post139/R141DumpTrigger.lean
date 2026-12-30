import R141Determinant
import Lean.LibrarySuggestions.SineQuaNon
open Lean Lean.Elab Command
run_cmd do
 let env ← getEnv
 for (name, _) in env.constants.toList do
   if name.toString.startsWith "R141Determinant" || name.toString.startsWith "R141Polar" || name.toString.startsWith "Fin" || name.toString.startsWith "Lean.Grind" || name.toString.startsWith "Nat" then
     let ls ← liftCoreM (Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTheorems name)
     for (d,v) in ls do
       if d.toString.startsWith "R141Determinant" then
         logInfo m!"{name}: {d} -> {v}"
