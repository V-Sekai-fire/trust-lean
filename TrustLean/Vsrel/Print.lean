/-
  Trust-Lean — MicroC to vsrel
  Vsrel/Print.lean: a MicroC function as vsrel source (the KHR_interactivity side of vsrel, `on start:`).

  The mapping (Vsrel/Read.lean is its inverse on everything this prints):
  - the signature: a first line `// microc: <signature as microCFuncSig prints it>`
  - scalar parameters, then locals: `var x = 0` (`uint32_t`) or `var x = false` (`bool`), in order
  - `x = e`: `x := e`;  `x = buf[i]`: `x := pointer int "/buf/{i}"`;  `buf[i] = e`: `pointer int "/buf/{i}" := e`
    (a path template takes a variable, so an index that is not a variable goes through `__ixN := e` first)
  - `if (c) { t } else { e }`: `branch c` with arms `| t` and `| e` (one arm when `e` is empty)
  - `while (c) { s }`: `while c:` and the block;  `return e` (the last statement): `pointer int "/return" := e`
  - expressions: `math/add sub mul eq lt and or xor lsl not neg` (written with the category: `eq` alone is ambiguous); `&&`/`&` both print `and`, and the
    reader tells them apart by whether the operands are booleans. Not printed (an error): `>>` (vsrel has `asr`, not
    `lsr`), `int64_t`, calls, `break`/`continue`, a `return` before the end, an `if` whose then-branch is empty.
-/
import TrustLean.MicroC.Func

set_option autoImplicit false

namespace TrustLean.Vsrel

open TrustLean

abbrev PM := StateT Nat (Except String)

def opName : MicroCBinOp → Except String String
  | .add => pure "add" | .sub => pure "sub" | .mul => pure "mul"
  | .eqOp => pure "eq" | .ltOp => pure "lt"
  | .land => pure "and" | .band => pure "and"
  | .lor => pure "or" | .bor => pure "or"
  | .bxor => pure "xor" | .bshl => pure "lsl"
  | .bshr => throw "`>>` is printed by `expr` (KHR has no logical shift right)"

/-- `opt`: the optimizing mode's printing choice (Vsrel/Optimize.lean is its pass over the function). -/
def expr (opt : Bool) : MicroCExpr → Except String String
  | .litU32 n => pure (toString n.toNat)
  | .litBool b => pure (if b then "true" else "false")
  | .varRef x => pure x
  -- `x >> s`: KHR has no logical shift right; asr, then the top s bits cleared. The optimizing mode writes the mask
  -- as one literal when s is one (1 to 31); the faithful mode always writes the whole expression.
  | .binOp .bshr a (.litU32 s) =>
    if opt && 1 ≤ s.toNat && s.toNat ≤ 31 then do
      pure s!"math/and(math/asr({← expr opt a}, {s.toNat}), {2 ^ (32 - s.toNat) - 1})"
    else do
      let x ← expr opt a
      pure s!"math/and(math/asr({x}, {s.toNat}), math/xor(math/lsl(math/asr(2147483648, {s.toNat}), 1), 4294967295))"
  | .binOp .bshr a b => do
    let x ← expr opt a
    let y ← expr opt b
    pure s!"math/and(math/asr({x}, {y}), math/xor(math/lsl(math/asr(2147483648, {y}), 1), 4294967295))"
  | .binOp op a b => do pure s!"math/{← opName op}({← expr opt a}, {← expr opt b})"
  | .unaryOp .lnot a => do pure s!"math/not({← expr opt a})"
  | .unaryOp .neg a => do pure s!"math/neg({← expr opt a})"
  | e => throw s!"no vsrel form for the expression {repr e}"

/-- The statements of a `seq` chain, `skip`s dropped. -/
def flat : MicroCStmt → List MicroCStmt
  | .seq a b => flat a ++ flat b
  | .skip => []
  | s => [s]

/-- A variable naming the index: the index itself, or a fresh `__ixN` assigned just before. -/
def indexVar (opt : Bool) (ind : String) (i : MicroCExpr) : PM (List String × String) := do
  match i with
  | .varRef x => pure ([], x)
  | e =>
    let n ← get
    set (n + 1)
    let x := s!"__ix{n}"
    pure ([s!"{ind}{x} := {← (expr opt e : Except String String)}"], x)

def bufName : MicroCExpr → Except String String
  | .varRef b => pure b
  | e => throw s!"a buffer must be a parameter, not {repr e}"

/-- The lines of an arm: the block at `ind ++ "  "`, its first line opened by `| `. -/
def arm (ind : String) (ls : List String) : List String :=
  match ls with
  | [] => []
  | l :: rest => (ind ++ "| " ++ (l.drop (ind.length + 2)).toString) :: rest

mutual
partial def stmt (opt : Bool) (ind : String) (last : Bool) : MicroCStmt → PM (List String)
  | .assign x e => do pure [s!"{ind}{x} := {← (expr opt e : Except String String)}"]
  | .load x b i => do
    let (pre, iv) ← indexVar opt ind i
    pure (pre ++ [s!"{ind}{x} := pointer int \"/{← (bufName b : Except String String)}/\{{iv}}\""])
  | .store b i e => do
    let (pre, iv) ← indexVar opt ind i
    pure (pre ++ [s!"{ind}pointer int \"/{← (bufName b : Except String String)}/\{{iv}}\" := {← (expr opt e : Except String String)}"])
  | .ite c t e => do
    let ts ← block opt (ind ++ "  ") (flat t)
    let es ← block opt (ind ++ "  ") (flat e)
    if ts.isEmpty then throw "an if whose then-branch is empty has no vsrel form here"
    pure ([s!"{ind}branch {← (expr opt c : Except String String)}"] ++ arm ind ts ++ arm ind es)
  | .while_ c body => do
    let bs ← block opt (ind ++ "  ") (flat body)
    if bs.isEmpty then throw "a while with an empty body has no vsrel form here"
    pure ([s!"{ind}while {← (expr opt c : Except String String)}:"] ++ bs)
  | .return_ (some e) => do
    if !last then throw "a return before the end has no vsrel form here"
    pure [s!"{ind}pointer int \"/return\" := {← (expr opt e : Except String String)}"]
  | s => throw s!"no vsrel form for the statement {repr s}"
partial def block (opt : Bool) (ind : String) (ss : List MicroCStmt) : PM (List String) := do
  let mut out := []
  let n := ss.length
  for (s, k) in ss.zip (List.range n) do
    out := out ++ (← stmt opt ind (ind == "  " && k + 1 == n) s)
  pure out
end

def varLine (x : String) (t : CType) : Except String String :=
  match t with
  | .u32 => pure s!"  var {x} = 0"
  | .bool => pure s!"  var {x} = false"
  | _ => throw s!"{x}: only uint32_t and bool variables have a vsrel form here"

/-- The vsrel source of a MicroC function. -/
def toVsrel (f : MicroCFunc) (opt : Bool := false) : Except String String := do
  let mut vars := []
  for (x, t) in f.params ++ f.locals do
    if t != .ptrU32 then vars := vars ++ [← varLine x t]
  let (body, n) ← (block opt "  " (flat f.body)).run 1
  let temps := (List.range (n - 1)).map fun k => s!"  var __ix{k + 1} = 0"
  pure (String.intercalate "\n" ([s!"// microc: {microCFuncSig f}", "on start:"] ++ vars ++ temps ++ body) ++ "\n")

end TrustLean.Vsrel
