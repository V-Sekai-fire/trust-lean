/-
  Trust-Lean — the optimizing mode of the MicroC/vsrel converter
  Vsrel/Optimize.lean: a pass over a MicroC function before it is written (as MicroC, C or vsrel): operations on two
  literals folded, and identities removed. A fold applies only when both literals and the result are below 2^31, so
  vsrel's relations (int32) fold exactly the same ones (relations/tools/microc/optimize.vsrel). Comparisons and
  `&&`/`||` are not folded (their type is bool). `eval` is an independent model of the subset's uint32_t meaning,
  for the differential check in VsrelMicroC.lean.
-/
import TrustLean.MicroC.Func

set_option autoImplicit false

namespace TrustLean.Vsrel

open TrustLean

def small (n : UInt32) : Bool := n.toNat < 2147483648

/-- An operation on two literals, when this mode folds it. -/
def foldOp (op : MicroCBinOp) (a b : UInt32) : Option UInt32 :=
  let r : Option UInt32 := match op with
    | .add => some (a + b) | .sub => if b ≤ a then some (a - b) else none | .mul => some (a * b)
    | .band => some (a &&& b) | .bor => some (a ||| b) | .bxor => some (a ^^^ b)
    | .bshl => if b < 32 then some (a <<< b) else none
    | .bshr => if b < 32 then some (a >>> b) else none
    | _ => none
  r.bind fun x => if small a && small b && small x then some x else none

partial def optE : MicroCExpr → MicroCExpr
  | .binOp op a b =>
    let a := optE a
    let b := optE b
    match op, a, b with
    | op, .litU32 x, .litU32 y => match foldOp op x y with
      | some r => .litU32 r
      | none => .binOp op a b
    | .add, e, .litU32 0 | .add, .litU32 0, e | .sub, e, .litU32 0 => e
    | .mul, e, .litU32 1 | .mul, .litU32 1, e => e
    | .bor, e, .litU32 0 | .bxor, e, .litU32 0 | .bshl, e, .litU32 0 | .bshr, e, .litU32 0 => e
    | .band, e, .litU32 4294967295 => e
    | op, a, b => .binOp op a b
  | .unaryOp op a => .unaryOp op (optE a)
  | e => e

partial def optS : MicroCStmt → MicroCStmt
  | .assign x e => .assign x (optE e)
  | .load x b i => .load x b (optE i)
  | .store b i e => .store b (optE i) (optE e)
  | .ite c t e => .ite (optE c) (optS t) (optS e)
  | .while_ c s => .while_ (optE c) (optS s)
  | .seq a b => .seq (optS a) (optS b)
  | .return_ (some e) => .return_ (some (optE e))
  | s => s

def optimize (f : MicroCFunc) : MicroCFunc := { f with body := optS f.body }

/-- The subset's meaning on uint32_t (a model independent of the printers): variables from `env`. -/
partial def eval (env : String → UInt32) : MicroCExpr → UInt32
  | .litU32 n => n
  | .litBool b => if b then 1 else 0
  | .varRef x => env x
  | .binOp op a b =>
    let x := eval env a
    let y := eval env b
    match op with
    | .add => x + y | .sub => x - y | .mul => x * y
    | .eqOp => if x == y then 1 else 0 | .ltOp => if x < y then 1 else 0
    | .land => if x != 0 && y != 0 then 1 else 0 | .lor => if x != 0 || y != 0 then 1 else 0
    | .band => x &&& y | .bor => x ||| y | .bxor => x ^^^ y
    | .bshl => x <<< (y % 32) | .bshr => x >>> (y % 32)
  | .unaryOp .lnot a => if eval env a == 0 then 1 else 0
  | .unaryOp .neg a => 0 - eval env a
  | _ => 0

end TrustLean.Vsrel
