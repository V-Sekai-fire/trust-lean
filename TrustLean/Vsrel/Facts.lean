/-
  Trust-Lean — a KHR graph as vsrel facts
  Vsrel/Facts.lean: the graph vsrel_to_json writes, laid out as the facts graph.vsrel reads (hidama-logic-language,
  relations/tools/microc): `node(n, op, cfg, vals, out, tr, fa, body, done)`, one branch a node, and
  `program(header, vars, start)`. The layout only: each operation's input sockets in its specification's order,
  flows as node numbers (-1 for none), a variable named `__ix…` marked as a temporary. What the graph means (the
  statements, where branches meet, which reads are pointer reads, the temporaries folded away) is graph.vsrel's.
-/
import TrustLean.Vsrel.Read
import TrustLean.Vsrel.Term

set_option autoImplicit false

namespace TrustLean.Vsrel

open TrustLean Lean

/-- A source socket as a term: `[#'node, m]`, `[#'lit, n]` or `[#'bool, b]`. -/
def srcS (g : Graph) (j : Json) : Except String S := do
  match (j.getObjValAs? Nat "node").toOption with
  | some m => pure (l [y "node", .num m])
  | none =>
    let v ← (← (← j.getObjVal? "value").getArr?)[0]?.elim (throw "empty literal") pure
    let t := (j.getObjValAs? Nat "type").toOption.bind (g.types[·]?)
    match t, v with
    | some "bool", .bool b => pure (l [y "bool", boolS b])
    | _, v => pure (l [y "lit", .num (← v.getNat?)])

def varS (x : String) : S := l [y (if x.startsWith "__ix" then "temp" else "var"), y x]

/-- One node's fact. -/
def nodeFact (g : Graph) (n : Nat) : Except String String := do
  let op ← g.op n
  let [cat, name] := op.splitOn "/" | throw s!"node {n}: op {op}"
  let sock := fun k => do srcS g (← g.value n k)
  let (cfg, vals) ← match op with
    | "variable/get" => pure (varS (← g.varName (← g.cfgNat n "variable")), [])
    | "variable/set" => do
      let i ← g.cfgNat n "variables"
      pure (varS (← g.varName i), [← sock (toString i)])
    | "pointer/get" => do
      let (b, some iv) ← path (← g.cfgStr n "pointer") | throw s!"node {n}: a read needs an index"
      pure (l [y "path", y b], [← sock iv])
    | "pointer/set" => do
      match ← path (← g.cfgStr n "pointer") with
      | ("return", none) => pure (l [y "return"], [← sock "value"])
      | (b, some iv) => pure (l [y "path", y b], [← sock iv, ← sock "value"])
      | (b, none) => throw s!"pointer /{b}: no index"
    | "flow/while" | "flow/branch" => pure (l [], [← sock "condition"])
    | "event/onStart" | "debug/log" => pure (l [], [])
    | _ =>
      if cat == "math" then
        match (← g.node n).getObjVal? "values" |>.toOption |>.bind (fun v => (v.getObjVal? "b").toOption) with
        | some _ => pure (l [], [← sock "a", ← sock "b"])
        | none => pure (l [], [← sock "a"])
      else throw s!"node {n}: {op} has no fact here"
  let fl := fun k => match g.flow n k with | some m => toString m | none => "-1"
  pure s!"  | n == {n}\n    op == {(l [y cat, y name]).src}\n    cfg == {cfg.src}\n    vals == {(l vals).src}\n    out == {fl "out"}\n    tr == {fl "true"}\n    fa == {fl "false"}\n    body == {fl "loopBody"}\n    done == {fl "completed"}"

/-- The facts of a .vsrel: its graph, and its signature from the `// microc:` line. -/
def factsOf (header : String) (j : Json) : Except String String := do
  let sig := (header.dropWhile (· != ':') |>.drop 1 |>.trimLeft).toString
  let some f0 := parseMicroCFunc (sig ++ " {\n" ++ printTyped [] .skip ++ "\n}") | throw s!"cannot read the signature `{sig}`"
  let g ← readGraph j
  let some s := g.ops.findIdx? (· == "event/onStart") | throw "no `on start:`"
  let some start := (List.range g.nodes.size).find? fun n => (g.node n).toOption.bind
      (fun nd => (nd.getObjValAs? Nat "declaration").toOption) == some s
    | throw "no onStart node"
  let nodes ← (List.range g.nodes.size).mapM (nodeFact g)
  let some gs := jget j ["extensions", "KHR_interactivity", "graphs"] | throw "no graphs"
  let some g0 := (← gs.getArr?)[0]? | throw "no graph"
  let vs ← (g0.getObjValD "variables").getArr?
  let gvars ← vs.toList.mapM fun v => do
    let x ← v.getObjValAs? String "name"
    let t ← v.getObjValAs? Nat "type"
    pure (x, g.types[t]?.getD "int")
  let vars := gvars.filter (!·.1.startsWith "__ix") |>.map fun (x, t) => l [y x, y (if t == "bool" then "bool" else "int")]
  let decl := fun (p : String × CType) => l [y p.1, y (tyName p.2)]
  let header := l [y f0.name, y (tyName f0.ret), l (f0.params.map decl)]
  pure ("relation node(n, op, cfg, vals, out, tr, fa, body, done):\n  conde\n" ++ "\n".intercalate nodes ++
    s!"\n\nrelation program(h, v, s):\n  h == {header.src}\n  v == {(l vars).src}\n  s == {start}\n")

end TrustLean.Vsrel
