/-
  Trust-Lean — MicroC and vsrel as terms
  Vsrel/Term.lean: the term forms the vsrel relation relations/tools/microc/microc.vsrel (hidama-logic-language,
  branch microc-relation) relates, built here in Lean, so the two implementations can be checked against each other:
  the relation run forwards from the MicroC term must answer the vsrel term, and backwards the MicroC term.
-/
import TrustLean.MicroC.Func

set_option autoImplicit false

namespace TrustLean.Vsrel

open TrustLean

inductive S where
  | sym : String → S
  | num : Nat → S
  | list : List S → S

/-- vsrel source syntax: `[#'lit, 5]`. -/
partial def S.src : S → String
  | .sym s => "#'" ++ s
  | .num n => toString n
  | .list l => "[" ++ ", ".intercalate (l.map S.src) ++ "]"

/-- vsrel answer syntax: `(lit 5)`. -/
partial def S.ans : S → String
  | .sym s => s
  | .num n => toString n
  | .list l => "(" ++ " ".intercalate (l.map S.ans) ++ ")"

def l (xs : List S) : S := .list xs
def y (s : String) : S := .sym s

def mbin : MicroCBinOp → Except String String
  | .add => pure "add" | .sub => pure "sub" | .mul => pure "mul" | .eqOp => pure "eq" | .ltOp => pure "lt"
  | .land => pure "land" | .lor => pure "lor" | .band => pure "band" | .bor => pure "bor" | .bxor => pure "bxor"
  | .bshl => pure "shl" | .bshr => pure "shr"

def vbin : MicroCBinOp → Except String String
  | .add => pure "add" | .sub => pure "sub" | .mul => pure "mul" | .eqOp => pure "eq" | .ltOp => pure "lt"
  | .land | .band => pure "and" | .lor | .bor => pure "or" | .bxor => pure "xor"
  | .bshl => pure "lsl" | .bshr => throw "`>>` has no vsrel operation"

def boolS (b : Bool) : S := y (if b then "true" else "false")

/-- An expression's MicroC term and vsrel term. -/
def eterm : MicroCExpr → Except String (S × S)
  | .litU32 n => pure (l [y "lit", .num n.toNat], l [y "lit", .num n.toNat])
  | .litBool b => pure (l [y "bool", boolS b], l [y "bool", boolS b])
  | .varRef x => pure (l [y "var", y x], l [y "var", y x])
  | .binOp .bshr a b => do
    let (ma, va) ← eterm a
    let (mb, vb) ← eterm b
    let call := fun (n : String) (xs : List S) => l [y "call", y n, l xs]
    let lit := fun (n : Nat) => l [y "lit", .num n]
    pure (l [y "bin", y "shr", ma, mb], call "and" [call "asr" [va, vb],
      call "xor" [call "lsl" [call "asr" [lit 2147483648, vb], lit 1], lit 4294967295]])
  | .binOp op a b => do
    let (ma, va) ← eterm a
    let (mb, vb) ← eterm b
    pure (l [y "bin", y (← mbin op), ma, mb], l [y "call", y (← vbin op), l [va, vb]])
  | .unaryOp .lnot a => do
    let (ma, va) ← eterm a
    pure (l [y "un", y "lnot", ma], l [y "call", y "not", l [va]])
  | .unaryOp .neg a => do
    let (ma, va) ← eterm a
    pure (l [y "un", y "neg", ma], l [y "call", y "neg", l [va]])
  | e => throw s!"no term for {repr e}"

def flatS : MicroCStmt → List MicroCStmt
  | .seq a b => flatS a ++ flatS b
  | .skip => []
  | s => [s]

def bufS : MicroCExpr → Except String S
  | .varRef b => pure (y b)
  | e => throw s!"a buffer must be a parameter, not {repr e}"

mutual
partial def sterm : MicroCStmt → Except String (S × S)
  | .assign x e => do
    let (m, v) ← eterm e
    pure (l [y "assign", y x, m], l [y "set", y x, v])
  | .load x b i => do
    let (mi, vi) ← eterm i
    pure (l [y "load", y x, ← bufS b, mi], l [y "pget", y x, ← bufS b, vi])
  | .store b i e => do
    let (mi, vi) ← eterm i
    let (me, ve) ← eterm e
    pure (l [y "store", ← bufS b, mi, me], l [y "pset", ← bufS b, vi, ve])
  | .ite c t e => do
    let (mc, vc) ← eterm c
    let (mt, vt) ← sblock (flatS t)
    let (me, ve) ← sblock (flatS e)
    pure (l [y "ite", mc, mt, me], l [y "branch", vc, vt, ve])
  | .while_ c body => do
    let (mc, vc) ← eterm c
    let (mb, vb) ← sblock (flatS body)
    pure (l [y "while", mc, mb], l [y "while", vc, vb])
  | .return_ (some e) => do
    let (m, v) ← eterm e
    pure (l [y "ret", m], l [y "return", v])
  | s => throw s!"no term for {repr s}"
partial def sblock (ss : List MicroCStmt) : Except String (S × S) := do
  let ps ← ss.mapM sterm
  pure (l (ps.map (·.1)), l (ps.map (·.2)))
end

def tyName : CType → String
  | .u32 => "u32" | .ptrU32 => "ptr_u32" | .bool => "bool" | .i64 => "i64"

/-- A function's MicroC term and vsrel term (the `on_start` block). -/
def fterm (f : MicroCFunc) : Except String (S × S) := do
  let decl := fun (p : String × CType) => l [y p.1, y (tyName p.2)]
  let vdecl := fun (p : String × CType) => l [y p.1, y (if p.2 == .bool then "bool" else "int")]
  let (mb, vb) ← sblock (flatS f.body)
  let params := l (f.params.map decl)
  pure (l [y "func", y f.name, y (tyName f.ret), params, l (f.locals.map decl), mb],
    l [y "on_start", l [y f.name, y (tyName f.ret), params],
      l ((f.params ++ f.locals).filter (·.2 != .ptrU32) |>.map vdecl), vb])

end TrustLean.Vsrel
