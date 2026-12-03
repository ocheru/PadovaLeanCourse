import Lean.Elab.ParseImportsFast

/-!
Keep the familiar `lake exe cache get` command small for the course.
Read the imports of PadovaLeanCourse.lean and its local lecture files automatically.
Only requests without explicit module arguments receive the course defaults.
The upstream Mathlib executable still handles all downloads and unpacking.
-/

private partial def collectDependencies (pending seen dependencies : List String) :
    IO (List String) := do
  match pending with
  | [] => return dependencies.reverse
  | name :: rest =>
    if seen.contains name then
      return ← collectDependencies rest seen dependencies
    let seen := name :: seen
    if ["Init", "Lean", "Std"].contains (name.splitOn ".").head! then
      return ← collectDependencies rest seen dependencies
    let source := (System.mkFilePath (name.splitOn ".")).withExtension "lean"
    if ← source.pathExists then
      let header ← Lean.parseImports' (← IO.FS.readFile source) source.toString
      let imports := header.imports.toList.map (·.module.toString)
      return ← collectDependencies (imports ++ rest) seen dependencies
    else
      return ← collectDependencies rest seen (name :: dependencies)

private def needsProjectDependencies (args : List String) : Bool :=
  match args.filter (fun arg => !arg.startsWith "--") with
  | [command] => ["get", "get!", "get-", "lookup"].contains command
  | _ => false

def main (args : List String) : IO UInt32 := do
  let scopedArgs ← if needsProjectDependencies args then do
      let dependencies ← collectDependencies ["PadovaLeanCourse"] [] []
      if dependencies.isEmpty then
        throw <| IO.userError "No dependency imports found in PadovaLeanCourse.lean or its lecture files."
      IO.println s!"PadovaLeanCourse cache: {dependencies.length} dependency imports from PadovaLeanCourse.lean and its lectures."
      for dependency in dependencies do
        IO.println s!"  {dependency}"
      pure (args ++ dependencies)
    else pure args
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "mathlib/cache"] ++ scopedArgs.toArray
  }
  child.wait
