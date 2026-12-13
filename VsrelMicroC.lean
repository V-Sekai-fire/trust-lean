/-
  vsrel_microc: MicroC to vsrel and back.

    vsrel_microc to-vsrel <in.c> <out-dir>      each function of a generated .c as <out-dir>/<name>.vsrel
    vsrel_microc to-c <in.vsrel> <out-base>     the function as <out-base>.h and <out-base>.c (vsrel_to_json first)
    vsrel_microc roundtrip <in.c>               every function: MicroC to vsrel to the graph to MicroC, same C text
    vsrel_microc crosscheck <in.c> <microc.vsrel>  every function: the vsrel relation, run forwards from the MicroC
                                                term and backwards from the vsrel term, answers Lean's terms

  `vsrel_to_json` is read from $VSREL_TO_JSON (default: on PATH); crosscheck runs $VSREL_BIN/{vsrel_to_json,vkrc,vkr_native}.
-/
import TrustLean.Vsrel.Print
import TrustLean.Vsrel.Read
import TrustLean.Vsrel.Term

open TrustLean TrustLean.Vsrel Lean

/-- The functions of a .c that `emitFile` wrote: each starts at a line naming a type and ends at a line `}`. -/
def functionsOf (src : String) : List String := Id.run do
  let mut out := []
  let mut cur : Option (List String) := none
  for l in src.splitOn "\n" do
    match cur with
    | none =>
      if (l.startsWith "uint32_t " || l.startsWith "int64_t " || l.startsWith "bool ") && (l.splitOn "(").length > 1
        && !l.endsWith ";" then cur := some [l]
    | some ls =>
      if l == "}" then out := out ++ [String.intercalate "\n" (ls ++ [l])]; cur := none
      else cur := some (ls ++ [l])
  out

def toJson (vsrelPath : String) : IO Json := do
  let tool := (← IO.getEnv "VSREL_TO_JSON").getD "vsrel_to_json"
  let out := vsrelPath ++ ".json"
  let r ← IO.Process.output { cmd := tool, args := #[vsrelPath, out] }
  if r.exitCode != 0 then throw (IO.userError s!"vsrel_to_json: {r.stderr}")
  match Json.parse (← IO.FS.readFile out) with
  | .ok j => pure j
  | .error e => throw (IO.userError e)

def headerOf (src : String) : Except String String :=
  ((src.splitOn "\n").find? (·.startsWith "// microc:")).elim (throw "no `// microc:` line") pure

def ok {α} (e : Except String α) : IO α := match e with
  | .ok a => pure a
  | .error s => throw (IO.userError s)

/-- Runs a vsrel program (the relation file, then `query`) through $VSREL_BIN's tools; its answers, one a line. -/
def runVsrel (lib query path : String) : IO (List String) := do
  let bin := (← IO.getEnv "VSREL_BIN").getD "."
  IO.FS.writeFile path (lib ++ "\n" ++ query)
  for (tool, args) in [("vsrel_to_json", #[path, path ++ ".json"]), ("vkrc", #[path ++ ".json", path ++ ".vkr"])] do
    let r ← IO.Process.output { cmd := bin ++ "/" ++ tool, args }
    if r.exitCode != 0 then throw (IO.userError s!"{tool}: {r.stderr}{r.stdout}")
  let r ← IO.Process.output { cmd := bin ++ "/vkr_native", args := #[path ++ ".vkr"] }
  if r.stdout.contains '!' then throw (IO.userError s!"vkr_native: {r.stdout}")
  pure ((r.stdout.splitOn "\n").filter (·.startsWith "("))

def main (args : List String) : IO UInt32 := do
  match args with
  | ["to-vsrel", inC, dir] =>
    IO.FS.createDirAll dir
    for fs in functionsOf (← IO.FS.readFile inC) do
      let some f := parseMicroCFunc fs | throw (IO.userError s!"not MicroC:\n{fs}")
      IO.FS.writeFile s!"{dir}/{f.name}.vsrel" (← ok (toVsrel f))
      IO.println s!"wrote {dir}/{f.name}.vsrel"
    pure 0
  | ["to-c", inV, base] =>
    let src ← IO.FS.readFile inV
    let f ← ok (toMicroC (← ok (headerOf src)) (← toJson inV))
    let name := (base.splitOn "/").getLast!
    let (h, c) := emitFile name "V-Sekai-fire/trust-lean vsrel-microc" [f]
    IO.FS.writeFile (base ++ ".h") h
    IO.FS.writeFile (base ++ ".c") c
    IO.println s!"wrote {base}.h and {base}.c"
    pure 0
  | ["roundtrip", inC] =>
    let mut bad := 0
    let tmp := "/tmp/vsrel_microc_rt"
    IO.FS.createDirAll tmp
    for fs in functionsOf (← IO.FS.readFile inC) do
      let some f := parseMicroCFunc fs | throw (IO.userError s!"not MicroC:\n{fs}")
      match toVsrel f with
      | .error e => IO.println s!"{f.name}: no vsrel form: {e}"; bad := bad + 1
      | .ok v =>
        let p := s!"{tmp}/{f.name}.vsrel"
        IO.FS.writeFile p v
        match toMicroC (← ok (headerOf v)) (← toJson p) with
        | .error e => IO.println s!"{f.name}: vsrel back to MicroC failed: {e}"; bad := bad + 1
        | .ok f' =>
          if microCFuncToString f' == microCFuncToString f then IO.println s!"{f.name}: same C"
          else
            IO.println s!"{f.name}: DIFFERENT C\n--- MicroC\n{microCFuncToString f}\n--- back\n{microCFuncToString f'}"
            bad := bad + 1
    pure (if bad == 0 then 0 else 1)
  | ["crosscheck", inC, lib] =>
    let rel ← IO.FS.readFile lib
    let mut bad := 0
    IO.FS.createDirAll "/tmp/vsrel_microc_cc"
    for fs in functionsOf (← IO.FS.readFile inC) do
      let some f := parseMicroCFunc fs | throw (IO.userError s!"not MicroC:\n{fs}")
      match fterm f with
      | .error e => IO.println s!"{f.name}: no term: {e}"; bad := bad + 1
      | .ok (m, v) =>
        let fwd ← runVsrel rel s!"run (q):\n  func({m.src}, q)\n" s!"/tmp/vsrel_microc_cc/{f.name}.fwd.vsrel"
        let back ← runVsrel rel s!"run (q):\n  func(q, {v.src})\n" s!"/tmp/vsrel_microc_cc/{f.name}.back.vsrel"
        let okF := fwd == [v.ans]
        let okB := back == [m.ans]
        IO.println s!"{f.name}: forwards {if okF then "agrees" else s!"DIFFERS ({fwd.length} answers)"}, backwards {if okB then "agrees" else s!"DIFFERS ({back.length} answers)"}"
        if !(okF && okB) then bad := bad + 1
    pure (if bad == 0 then 0 else 1)
  | _ => IO.eprintln "usage: vsrel_microc to-vsrel <in.c> <dir> | to-c <in.vsrel> <base> | roundtrip <in.c> | crosscheck <in.c> <microc.vsrel>"; pure 2
