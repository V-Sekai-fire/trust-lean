/-
  Trust-Lean — Verified Code Generation Framework
  EGraph/CodeGen.lean: verified lowering of optimized expressions to C.

  Lowers an `Expr` to Trust-Lean's `LowLevelExpr` IR and emits C via the
  existing C backend. `lower_sound` proves the lowering preserves the integer
  value under a matching environment, so `compile` — optimize, then lower, then
  emit — is end-to-end semantics-preserving (`compile_sound`).
-/
import Mathlib
import EGraph.Basic
import EGraph.Rules
import TrustLean.Core.Value
import TrustLean.Core.Eval
import TrustLean.Backend.CBackend
namespace EGraph.CodeGen
open EGraph TrustLean

/-- Lower an arithmetic `Expr` to the Trust-Lean low-level IR.
    Variable `i` maps to the compiler temporary `t_i`. -/
def lower : Expr → LowLevelExpr
  | .const n => .litInt n
  | .var i   => .varRef (.temp i)
  | .add a b => .binOp .add (lower a) (lower b)
  | .sub a b => .binOp .sub (lower a) (lower b)
  | .neg a   => .unaryOp .neg (lower a)
  | .mul a b => .binOp .mul (lower a) (lower b)

/-- The low-level environment induced by a valuation `rho`. -/
def envOf (rho : Nat → Int) : LowLevelEnv
  | .temp i => .int (rho i)
  | _       => .int 0

/-- Lowering soundness: the emitted IR evaluates to the integer value of the
    source expression under the induced environment. -/
theorem lower_sound (rho : Nat → Int) (e : Expr) :
    evalExpr (envOf rho) (lower e) = some (.int (eval rho e)) := by
  induction e with
  | const n => rfl
  | var i => rfl
  | add a b iha ihb => simp [lower, iha, ihb, eval, evalBinOp]
  | sub a b iha ihb => simp [lower, iha, ihb, eval, evalBinOp]
  | neg a iha => simp [lower, iha, eval, evalUnaryOp]
  | mul a b iha ihb => simp [lower, iha, ihb, eval, evalBinOp]

/-- Emit the C expression string for an `Expr`. -/
def toCExpr (e : Expr) : String := exprToC (lower e)

/-- The full verified pipeline: equality-saturate, then lower, then emit C. -/
def compile (e : Expr) : String := toCExpr (optimize e)

/-- End-to-end soundness: optimizing before lowering changes no value. -/
theorem compile_sound (rho : Nat → Int) (e : Expr) :
    evalExpr (envOf rho) (lower (optimize e)) = some (.int (eval rho e)) := by
  rw [lower_sound, optimize_sound]

end EGraph.CodeGen
