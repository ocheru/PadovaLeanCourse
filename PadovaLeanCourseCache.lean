import Lean.Elab.ParseImportsFast
import Lean.Util.Path

/-!
Keep the familiar `lake exe cache get` command small for the course.
Read the imports of PadovaLeanCourse.lean and its local lecture files automatically.
Only requests without explicit module arguments receive the course defaults.
For plain `get`, Lake can check whether those dependencies are already built.
The upstream Mathlib executable handles downloads and unpacking when needed.
-/

private partial def collectDependencies (pending seen dependencies : List Lean.Name) :
    IO (List Lean.Name) := do
  match pending with
  | [] => return dependencies.reverse
  | name :: rest =>
    if seen.contains name then
      return ← collectDependencies rest seen dependencies
    let seen := name :: seen
    if [`Init, `Lean, `Std].contains name.getRoot then
      return ← collectDependencies rest seen dependencies
    let source := Lean.modToFilePath "." name "lean"
    if ← source.pathExists then
      let header ← Lean.parseImports' (← IO.FS.readFile source) source.toString
      let imports := header.imports.toList.map (·.module)
      return ← collectDependencies (imports ++ rest) seen dependencies
    else
      return ← collectDependencies rest seen (name :: dependencies)

private def needsProjectDependencies (args : List String) : Bool :=
  match args.filter (fun arg => !arg.startsWith "--") with
  | [command] => ["get", "get!", "get-", "lookup"].contains command
  | _ => false

private def hasDependencyArtifacts (dependencies : List Lean.Name) : IO Bool := do
  let searchPath := System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "")
  dependencies.allM fun name =>
    return (← Lean.SearchPath.findModuleWithExt searchPath "olean" name).isSome

def main (args : List String) : IO UInt32 := do
  let mut scopedArgs := args
  if needsProjectDependencies args then
    let dependencies ← collectDependencies [`PadovaLeanCourse] [] []
    if dependencies.isEmpty then
      throw <| IO.userError "No dependency imports found in PadovaLeanCourse.lean or its lecture files."
    if args == ["get"] && (← hasDependencyArtifacts dependencies) then
      let targets := dependencies.toArray.map fun name => s!"+{name}:leanArts"
      let result ← IO.Process.output {
        cmd := "lake"
        args := #["--no-build", "--no-cache", "build", "--log-level=error"] ++ targets
      }
      if result.exitCode == 0 then
        IO.println "PadovaLeanCourse cache: all course dependencies are already built."
        return 0
    IO.println s!"PadovaLeanCourse cache: {dependencies.length} dependency imports from PadovaLeanCourse.lean and its lectures."
    for dependency in dependencies do
      IO.println s!"  {dependency}"
    scopedArgs := args ++ dependencies.map toString
  let upstream : IO.Process.SpawnArgs := {
    cmd := "lake"
    args := #["exe", "mathlib/cache"] ++ scopedArgs.toArray
  }
  let exitCode ← (← IO.Process.spawn upstream).wait
  if exitCode != 0 && args == ["get"] then
    IO.eprintln "PadovaLeanCourse cache: retrying with the archives already downloaded."
    return ← (← IO.Process.spawn upstream).wait
  return exitCode
