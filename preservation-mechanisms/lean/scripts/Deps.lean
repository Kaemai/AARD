import Aard
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
  let isAard (n : Name) : Bool :=
    match modOf n with
    | some m => m.getRoot == `Aard
    | none => false
  let mut thms : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if isAard n then
      match ci with
      | .thmInfo _ => if !n.isInternalDetail then thms := thms.push n
      | _ => pure ()
  let mut out : String := ""
  for t in thms.qsort (fun a b => a.toString < b.toString) do
    let mut visited : NameSet := {}
    let mut stack : List Name := [t]
    let mut deps : NameSet := {}
    let mut aardDeps : NameSet := {}
    while !stack.isEmpty do
      match stack with
      | [] => pure ()
      | c :: rest =>
        stack := rest
        if visited.contains c then continue
        visited := visited.insert c
        match env.find? c with
        | none => pure ()
        | some ci =>
          let used := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
          for u in used do
            if isAard u then
              if u != t then
                match env.find? u with
                | some (.thmInfo _) => if !u.isInternalDetail then aardDeps := aardDeps.insert u
                | _ => pure ()
              if !visited.contains u then stack := u :: stack
            else
              match env.find? u with
              | some (.thmInfo _) =>
                match modOf u with
                | some m => if m.getRoot == `Mathlib && !u.isInternalDetail then deps := deps.insert u
                | none => pure ()
              | _ => pure ()
    let m := (modOf t).getD .anonymous
    out := out ++ s!"{t}|{m}|{String.intercalate "," (aardDeps.toList.map toString)}|{String.intercalate "," (deps.toList.map (fun d => s!"{d}@{(modOf d).getD .anonymous}"))}\n"
  IO.FS.writeFile "deps.txt" out
  logInfo s!"{thms.size} theorems written"
