/-
  Trust-Lean — vsrel to MicroC
  Vsrel/Read.lean: the KHR_interactivity graph vsrel_to_json writes for an `on start:` block, read back into a
  MicroC function (the inverse of Vsrel/Print.lean). The signature comes from the source's `// microc:` line, which
  the graph does not keep. Flows are continuations: a chain runs until a node has no `out` (a loop body then returns
  to its `while`); a branch's two arms meet at the first node they share, where the code after the branch begins.
  `debug/log` has no MicroC form and is skipped. `__ixN` variables are folded back into the index they name.
-/
import TrustLean.MicroC.Func
import Lean.Data.Json

set_option autoImplicit false

namespace TrustLean.Vsrel

open TrustLean Lean

structure Graph where
  ops : Array String
  nodes : Array Json
  vars : Array String
  types : Array String

def jget (j : Json) (ks : List String) : Option Json :=
  ks.foldlM (fun j k => (j.getObjVal? k).toOption) j

def readGraph (j : Json) : Except String Graph := do
  let some g := jget j ["extensions", "KHR_interactivity", "graphs"] | throw "no KHR_interactivity graphs"
  let g ← (← g.getArr?)[0]?.elim (throw "no graph") pure
  let ops ← ((← (g.getObjValD "declarations").getArr?).mapM fun d => d.getObjValAs? String "op")
  let nodes ← (g.getObjValD "nodes").getArr?
  let vars ← ((← (g.getObjValD "variables").getArr?).mapM fun v => v.getObjValAs? String "name")
  let types ← ((← (g.getObjValD "types").getArr?).mapM fun t => t.getObjValAs? String "signature")
  pure { ops, nodes, vars, types }

namespace Graph
def node (g : Graph) (n : Nat) : Except String Json := g.nodes[n]?.elim (throw s!"no node {n}") pure
def op (g : Graph) (n : Nat) : Except String String := do
  g.ops[(← (← g.node n).getObjValAs? Nat "declaration")]?.elim (throw s!"node {n}: no declaration") pure
def flow (g : Graph) (n : Nat) (k : String) : Option Nat :=
  (g.node n).toOption.bind fun j => (jget j ["flows", k, "node"]).bind fun x => (x.getNat?).toOption
def cfgNat (g : Graph) (n : Nat) (k : String) : Except String Nat := do
  match jget (← g.node n) ["configuration", k, "value"] with
  | some v => (← (← v.getArr?)[0]?.elim (throw s!"node {n}: empty {k}") pure).getNat?
  | none => throw s!"node {n}: no configuration {k}"
def cfgStr (g : Graph) (n : Nat) (k : String) : Except String String := do
  match jget (← g.node n) ["configuration", k, "value"] with
  | some v => (← (← v.getArr?)[0]?.elim (throw s!"node {n}: empty {k}") pure).getStr?
  | none => throw s!"node {n}: no configuration {k}"
def value (g : Graph) (n : Nat) (k : String) : Except String Json := do
  (jget (← g.node n) ["values", k]).elim (throw s!"node {n}: no value {k}") pure
def varName (g : Graph) (i : Nat) : Except String String := g.vars[i]?.elim (throw s!"no variable {i}") pure
end Graph

def isBool : MicroCExpr → Bool
  | .litBool _ => true
  | .binOp .eqOp _ _ | .binOp .ltOp _ _ | .binOp .land _ _ | .binOp .lor _ _ => true
  | .unaryOp .lnot _ => true
  | _ => false

/-- The node a socket reads, or its literal. -/
def sockNode (g : Graph) (n : Nat) (k : String) : Option Nat :=
  (g.value n k).toOption.bind fun j => (j.getObjValAs? Nat "node").toOption
def sockLit (g : Graph) (n : Nat) (k : String) : Option Nat :=
  (g.value n k).toOption.bind fun j => (j.getObjVal? "value").toOption.bind fun v =>
    (v.getArr?).toOption.bind fun xs => xs[0]?.bind fun x => (x.getNat?).toOption
def opIs (g : Graph) (n : Nat) (o : String) : Bool := (g.op n).toOption == some o

mutual
/-- A value socket: a literal, or the expression of the node it reads. -/
partial def src (g : Graph) (j : Json) : Except String MicroCExpr := do
  match (j.getObjValAs? Nat "node").toOption with
  | some n => rexpr g n
  | none =>
    let v ← (← (← j.getObjVal? "value").getArr?)[0]?.elim (throw "empty literal") pure
    let t := (j.getObjValAs? Nat "type").toOption.bind (g.types[·]?)
    match t, v with
    | some "bool", .bool b => pure (.litBool b)
    | _, v =>
      let n ← v.getNat?
      if n < 4294967296 then pure (.litU32 (UInt32.ofNat n)) else throw s!"{n} is not a uint32_t"

partial def rexpr (g : Graph) (n : Nat) : Except String MicroCExpr := do
    let a := fun k => do src g (← g.value n k)
    match ← g.op n with
    | "variable/get" => pure (.varRef (← g.varName (← g.cfgNat n "variable")))
    | "math/add" => pure (.binOp .add (← a "a") (← a "b"))
    | "math/sub" => pure (.binOp .sub (← a "a") (← a "b"))
    | "math/mul" => pure (.binOp .mul (← a "a") (← a "b"))
    | "math/eq" => pure (.binOp .eqOp (← a "a") (← a "b"))
    | "math/lt" => pure (.binOp .ltOp (← a "a") (← a "b"))
    | "math/gt" => pure (.binOp .ltOp (← a "b") (← a "a"))
    | "math/le" => pure (.unaryOp .lnot (.binOp .ltOp (← a "b") (← a "a")))
    | "math/ge" => pure (.unaryOp .lnot (.binOp .ltOp (← a "a") (← a "b")))
    | "math/xor" => pure (.binOp .bxor (← a "a") (← a "b"))
    | "math/lsl" => pure (.binOp .bshl (← a "a") (← a "b"))
    | "math/not" => pure (.unaryOp .lnot (← a "a"))
    | "math/neg" => pure (.unaryOp .neg (← a "a"))
    | "math/and" => do
      match ← shr g n with
      | some e => pure e
      | none =>
        let x ← a "a"; let y ← a "b"
        pure (.binOp (if isBool x && isBool y then .land else .band) x y)
    | "math/or" => do
      let x ← a "a"; let y ← a "b"
      pure (.binOp (if isBool x && isBool y then .lor else .bor) x y)
    | o => throw s!"node {n}: {o} has no MicroC form here"

/-- `x >> s` as the printer writes it (KHR has no logical shift right): `and(asr(x, s), xor(lsl(asr(2147483648, s),
    1), 4294967295))`, or, from the optimizing mode, `and(asr(x, k), 2^(32-k) - 1)` for a literal k from 1 to 31. -/
partial def shr (g : Graph) (n : Nat) : Except String (Option MicroCExpr) := do
  let some an := sockNode g n "a" | return none
  if !opIs g an "math/asr" then return none
  let x ← src g (← g.value an "a")
  let s ← src g (← g.value an "b")
  match sockNode g n "b", sockLit g n "b" with
  | some xn, _ =>
    if !opIs g xn "math/xor" || sockLit g xn "b" != some 4294967295 then return none
    let some ln := sockNode g xn "a" | return none
    if !opIs g ln "math/lsl" || sockLit g ln "b" != some 1 then return none
    let some sn := sockNode g ln "a" | return none
    if !opIs g sn "math/asr" || sockLit g sn "a" != some 2147483648 then return none
    let s2 ← src g (← g.value sn "b")
    pure (if s2 == s then some (.binOp .bshr x s) else none)
  | none, some m =>
    match s with
    | .litU32 k => pure (if 1 ≤ k.toNat && k.toNat ≤ 31 && m == 2 ^ (32 - k.toNat) - 1 then some (.binOp .bshr x s) else none)
    | _ => pure none
  | none, none => pure none
end

/-- `"/buf/{i}"` as `(buf, some i)`, `"/return"` as `("return", none)`. -/
def path (p : String) : Except String (String × Option String) :=
  match (p.splitOn "/").filter (· != "") with
  | [b] => pure (b, none)
  | [b, t] =>
    if t.startsWith "{" && t.endsWith "}" then pure (b, some ((t.drop 1).dropRight 1).toString)
    else throw s!"pointer {p}: the index must be a template variable"
  | _ => throw s!"pointer {p}: not /buffer/{"{index}"} or /return"

/-- The node after `n` in its chain: `out`, a while's `completed`, or a branch's join. -/
partial def succ (g : Graph) (n : Nat) (fuel : Nat) : Option Nat :=
  if fuel = 0 then none else
  match (g.op n).toOption with
  | some "flow/while" => g.flow n "completed"
  | some "flow/branch" => join g n fuel
  | _ => g.flow n "out"
where
  walk (g : Graph) (s : Option Nat) (fuel : Nat) : List Nat :=
    match fuel, s with
    | 0, _ | _, none => []
    | f + 1, some n => n :: walk g (succ g n f) f
  join (g : Graph) (n : Nat) (fuel : Nat) : Option Nat :=
    let ts := walk g (g.flow n "true") fuel
    (walk g (g.flow n "false") fuel).find? (ts.contains ·)

def seqs : List MicroCStmt → MicroCStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqs rest)

/-- Folds `__ixN := e` into the load or store right after it that indexes by `__ixN`. -/
def fold : List MicroCStmt → List MicroCStmt
  | .assign x e :: .load y b (.varRef x') :: rest =>
    if x.startsWith "__ix" && x == x' then .load y b e :: fold rest
    else .assign x e :: fold (.load y b (.varRef x') :: rest)
  | .assign x e :: .store b (.varRef x') v :: rest =>
    if x.startsWith "__ix" && x == x' then .store b e v :: fold rest
    else .assign x e :: fold (.store b (.varRef x') v :: rest)
  | s :: rest => s :: fold rest
  | [] => []

partial def chain (g : Graph) (start : Option Nat) (stop : Option Nat) (fuel : Nat) : Except String (List MicroCStmt) := do
  match fuel, start with
  | 0, _ => throw "the graph is deeper than the fuel"
  | _, none => pure []
  | f + 1, some n =>
    if some n == stop then return []
    let next := fun (s : List MicroCStmt) (k : Option Nat) => do pure (s ++ (← chain g k stop f))
    match ← g.op n with
    | "event/onStart" | "debug/log" => next [] (g.flow n "out")
    | "variable/set" => do
      let i ← g.cfgNat n "variables"
      let x ← g.varName i
      let vj ← g.value n (toString i)
      let st ← match (vj.getObjValAs? Nat "node").toOption with
        | some m => do
          if (← g.op m) == "pointer/get" then
            let (b, some iv) ← path (← g.cfgStr m "pointer") | throw s!"node {m}: a read needs an index"
            pure (MicroCStmt.load x (.varRef b) (← src g (← g.value m iv)))
          else pure (.assign x (← src g vj))
        | none => pure (.assign x (← src g vj))
      next [st] (g.flow n "out")
    | "pointer/set" => do
      let (b, iv) ← path (← g.cfgStr n "pointer")
      let v ← src g (← g.value n "value")
      match iv with
      | none => if b == "return" then next [.return_ (some v)] (g.flow n "out") else throw s!"pointer /{b}: no index"
      | some iv => next [.store (.varRef b) (← src g (← g.value n iv)) v] (g.flow n "out")
    | "flow/while" => do
      let body ← chain g (g.flow n "loopBody") none f
      next [.while_ (← src g (← g.value n "condition")) (seqs (fold body))] (g.flow n "completed")
    | "flow/branch" => do
      let j := succ.join g n f
      let t ← chain g (g.flow n "true") j f
      let e ← chain g (g.flow n "false") j f
      next [.ite (← src g (← g.value n "condition")) (seqs (fold t)) (seqs (fold e))] j
    | o => throw s!"node {n}: {o} has no MicroC form here"

/-- The MicroC function of a vsrel source's `// microc:` line and its graph. -/
def toMicroC (header : String) (j : Json) : Except String MicroCFunc := do
  let sig ← (header.dropWhile (· != ':') |>.drop 1 |>.trimLeft).toString |> pure
  let some f0 := parseMicroCFunc (sig ++ " {\n" ++ printTyped [] .skip ++ "\n}") | throw s!"cannot read the signature `{sig}`"
  let g ← readGraph j
  let some s := g.ops.findIdx? (· == "event/onStart") | throw "no `on start:`"
  let some start := (List.range g.nodes.size).find? fun n => (g.node n).toOption.bind
      (fun nd => (nd.getObjValAs? Nat "declaration").toOption) == some s
    | throw "no onStart node"
  let body ← chain g (some start) none 100000
  let pnames := f0.params.map (·.1)
  let locals := g.vars.toList.filter (fun x => !pnames.contains x && !x.startsWith "__ix") |>.map (·, CType.u32)
  pure { f0 with locals, body := seqs (fold body) }

end TrustLean.Vsrel
