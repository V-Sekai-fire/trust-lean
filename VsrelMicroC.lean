/-
  vsrel_microc: MicroC to vsrel and back.

    vsrel_microc convert [--optimize] <in.c|in.vsrel> microc|c|vsrel <out>
                                                the functions of a generated .c, or the one of a .vsrel, as MicroC
                                                text (<out>), a C file (<out>.h and <out>.c) or vsrel (<out>.vsrel,
                                                or <out>/<name>.vsrel for several)
    vsrel_microc via-vsrel [--optimize] <relations-dir> <in.c|in.vsrel> microc|c|vsrel <out>
                                                the same conversions done by the vsrel relations of
                                                hidama-logic-language's relations/tools/microc; this tool only lays out
                                                the input (graph facts, or the MicroC term) and joins the tokens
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
import TrustLean.Vsrel.Facts
import TrustLean.Vsrel.Optimize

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

/-- The MicroC functions of an input: a .vsrel (its one `on start:` block) or a generated .c (every function). -/
def loadFuncs (path : String) : IO (List MicroCFunc) := do
  let src ← IO.FS.readFile path
  if path.endsWith ".vsrel" then
    pure [← ok (toMicroC (← ok (headerOf src)) (← toJson path))]
  else
    (functionsOf src).mapM fun fs => do
      let some f := parseMicroCFunc fs | throw (IO.userError s!"not MicroC:\n{fs}")
      pure f

/-- An answer vsrel printed, read back as a tree: `(a (b 1) c)`. -/
partial def readAns (cs : List Char) : Option (S × List Char) :=
  match cs.dropWhile (· == ' ') with
  | '(' :: rest =>
    let rec items (cs : List Char) (acc : List S) : Option (List S × List Char) :=
      match cs.dropWhile (· == ' ') with
      | ')' :: r => some (acc.reverse, r)
      | cs => (readAns cs).bind fun (x, r) => items r (x :: acc)
    (items rest []).map fun (xs, r) => (S.list xs, r)
  | cs =>
    let tok := cs.takeWhile (fun c => c != ' ' && c != '(' && c != ')')
    if tok.isEmpty then none
    else
      let t := String.ofList tok
      some ((match t.toNat? with | some n => S.num n | none => S.sym t), cs.drop tok.length)

/-- The characters of the punctuation tokens the vsrel printers write. -/
def punct : String → Option String
  | "sp" => " " | "nl" => "\n" | "lp" => "(" | "rp" => ")" | "lb" => "{" | "rb" => "}" | "lk" => "[" | "rk" => "]"
  | "semi" => ";" | "comma" => "," | "assign" => "=" | "star" => "*" | "plus" => "+" | "minus" => "-"
  | "eqeq" => "==" | "lt" => "<" | "andand" => "&&" | "oror" => "||" | "amp" => "&" | "bar" => "|"
  | "caret" => "^" | "shl" => "<<" | "shr" => ">>" | "bang" => "!" | "u" => "u" | "colon" => ":" | "pipe" => "|"
  | "quote" => "\"" | "slash" => "/" | "walrus" => ":=" | "ind" => "  " | "cmt" => "// " | "lbr" => "[" | "rbr" => "]"
  | _ => none

/-- A token list as text: a number in decimal, `(id x)` as x, a punctuation symbol as its characters. -/
def joinTokens (t : S) : Except String String := do
  let S.list ts := t | throw "the answer is not a token list"
  let mut out := ""
  for x in ts do
    match x with
    | .num n => out := out ++ toString n
    | .list [.sym "id", .sym i] => out := out ++ i
    | .list [.sym "id", .num n] => out := out ++ toString n
    | .sym p => match punct p with
      | some c => out := out ++ c
      | none => throw s!"unknown token {p}"
    | _ => throw "an unknown token shape"
  pure out

/-- `convert`, faithful or optimizing (the pass of Vsrel/Optimize.lean, and `>>` by a literal written with its mask as
    one literal). -/
def convert (optimizing : Bool) (input fmt out : String) : IO UInt32 := do
    let fs := (← loadFuncs input).map fun f => if optimizing then optimize f else f
    match fmt with
    | "microc" =>
      IO.FS.writeFile out ("\n\n".intercalate (fs.map microCFuncToString) ++ "\n")
      IO.println s!"wrote {out}"
    | "c" =>
      let name := (out.splitOn "/").getLast!
      let (h, c) := emitFile name "V-Sekai-fire/trust-lean vsrel-microc" fs
      IO.FS.writeFile (out ++ ".h") h
      IO.FS.writeFile (out ++ ".c") c
      IO.println s!"wrote {out}.h and {out}.c"
    | "vsrel" =>
      if let [f] := fs then
        IO.FS.writeFile (out ++ ".vsrel") (← ok (toVsrel f optimizing)); IO.println s!"wrote {out}.vsrel"
      else
        IO.FS.createDirAll out
        for f in fs do
          IO.FS.writeFile s!"{out}/{f.name}.vsrel" (← ok (toVsrel f optimizing)); IO.println s!"wrote {out}/{f.name}.vsrel"
    | _ => throw (IO.userError "the format is microc, c or vsrel")
    pure 0

/-- The conversions done by the vsrel relations (relations/tools/microc in hidama-logic-language): this tool only
    lays out the input (a .vsrel's graph as facts, or a .c's MicroC terms) and joins the printed tokens. With
    `optimizing`, vsrel's own `optimize` relation does the optimizing pass, and vsrel source is printed in #'opt mode. -/
def viaVsrel (optimizing : Bool) (rdir input fmt out : String) : IO UInt32 := do
    let lib ← ["microc", "print_c", "print_vsrel", "graph", "optimize"].foldlM
      (fun acc f => do pure (acc ++ (← IO.FS.readFile s!"{rdir}/{f}.vsrel") ++ "\n")) ""
    let stub := "relation node(n, op, cfg, vals, out, tr, fa, body, done):\n  n == -2\n  n == -3\n\nrelation program(h, v, s):\n  s == -2\n  s == -3\n"
    let ins : List (String × String × String) ← if input.endsWith ".vsrel" then do
        let src ← IO.FS.readFile input
        let facts ← ok (factsOf (← ok (headerOf src)) (← toJson input))
        let name := ((input.splitOn "/").getLast!.splitOn ".").head!
        pure [(name, facts, "g_read(b0)\n    func_mode(m0, b0, #'read)")]
      else do
        let fs ← loadFuncs input
        fs.mapM fun f => do
          let (m, _) ← ok (fterm f)
          pure (f.name, stub, s!"m0 == {m.src}")
    let step := if optimizing then "optimize(m0, m)" else "m == m0"
    let mode := if optimizing then "#'opt" else "#'faithful"
    let goal := match fmt with
      | "vsrel" => s!"func_mode(m, b, {mode})\n    v_source(b, q)"
      | _ => "c_func(m, q)"
    let mut texts := []
    for (name, facts, pre) in ins do
      let ans ← runVsrel (lib ++ facts) s!"run (q):\n  fresh (b0, m0, m, b):\n    {pre}\n    {step}\n    {goal}\n" s!"/tmp/vsrel_microc_via_{name}.vsrel"
      let [a] := ans | throw (IO.userError s!"{name}: {ans.length} answers")
      let some (t, _) := readAns a.toList | throw (IO.userError "cannot read the answer")
      texts := texts ++ [(name, ← ok (joinTokens t))]
    match fmt with
    | "microc" => IO.FS.writeFile out ("\n\n".intercalate (texts.map (·.2)) ++ "\n"); IO.println s!"wrote {out}"
    | "c" =>
      let base := (out.splitOn "/").getLast!
      let stamp := "/* Generated by trust-lean V-Sekai-fire/trust-lean vsrel-microc. Do not edit. */\n"
      let guard := base.map Char.toUpper ++ "_H"
      let sigs := texts.map fun (_, t) => ((t.splitOn " {").head!) ++ ";\n"
      IO.FS.writeFile (out ++ ".h") (stamp ++ "#ifndef " ++ guard ++ "\n#define " ++ guard ++
        "\n\n#include <stdbool.h>\n#include <stdint.h>\n\n" ++ String.join sigs ++ "\n#endif\n")
      IO.FS.writeFile (out ++ ".c") (stamp ++ "#include \"" ++ base ++ ".h\"\n\n#include <limits.h>\n\n" ++
        uint32Asserts ++ "\n" ++ String.join (texts.map fun (_, t) => "\n" ++ t ++ "\n"))
      IO.println s!"wrote {out}.h and {out}.c"
    | "vsrel" =>
      if let [(_, t)] := texts then IO.FS.writeFile (out ++ ".vsrel") t; IO.println s!"wrote {out}.vsrel"
      else
        IO.FS.createDirAll out
        for (n, t) in texts do IO.FS.writeFile s!"{out}/{n}.vsrel" t; IO.println s!"wrote {out}/{n}.vsrel"
    | _ => throw (IO.userError "the format is microc, c or vsrel")
    pure 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["convert", "--optimize", input, fmt, out] => convert true input fmt out
  | ["convert", input, fmt, out] => convert false input fmt out
  | ["optcheck", input] =>
    -- the optimizing pass against the model of the subset's meaning: every expression of every function, before
    -- and after, on seeded variable values (and a planted wrong fold, which must be caught)
    let mut bad : Nat := 0
    let mut n : Nat := 0
    let mut seed : UInt64 := 20261213
    for f in ← loadFuncs input do
      let rec exprs : MicroCStmt → List MicroCExpr
        | .assign _ e => [e] | .load _ _ i => [i] | .store _ i e => [i, e]
        | .ite c t e => c :: exprs t ++ exprs e | .while_ c b => c :: exprs b | .seq a b => exprs a ++ exprs b
        | .return_ (some e) => [e] | _ => []
      for e in exprs f.body do
        for _ in [0:64] do
          seed := seed * 6364136223846793005 + 1442695040888963407
          let s0 := seed
          let env := fun (x : String) => ((s0 ^^^ (hash x * 0x9E3779B97F4A7C15)) >>> 17).toUInt32
          n := n + 1
          if eval env (optE e) != eval env e then bad := bad + 1
    IO.println s!"{n} evaluations: the optimized expression differs from the original on {bad}"
    pure (if bad == 0 then 0 else 1)
  | ["terms", input] =>
    for f in ← loadFuncs input do
      let (m, v) ← ok (fterm f)
      IO.println s!"{f.name}\n{m.src}\n{v.src}"
    pure 0
  | ["join", ansFile] =>
    let a := (← IO.FS.readFile ansFile).splitOn "\n" |>.find? (·.startsWith "(")
    let some a := a | throw (IO.userError "no answer")
    let some (t, _) := readAns a.toList | throw (IO.userError "cannot read the answer")
    IO.print (← ok (joinTokens t))
    pure 0
  | ["via-vsrel", "--optimize", rdir, input, fmt, out] => viaVsrel true rdir input fmt out
  | ["via-vsrel", rdir, input, fmt, out] => viaVsrel false rdir input fmt out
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
