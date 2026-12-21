/-
  Trust-Lean — Verified Code Generation Framework
  EGraph/Basic.lean: arithmetic expression IR and its evaluation semantics.

  A minimal, mathlib-free port of the slice of AmoLean (truth_research_zk) that
  contract-spatial-oracle uses: an integer arithmetic expression, equality
  saturation over sound rewrite rules, verified ILP extraction, and C emission.
-/
namespace EGraph

/-- Integer arithmetic expressions (the AmoLean `Expr Int` surface). -/
inductive Expr where
  | const : Int → Expr
  | var   : Nat → Expr
  | add   : Expr → Expr → Expr
  | sub   : Expr → Expr → Expr
  | neg   : Expr → Expr
  | mul   : Expr → Expr → Expr
deriving Repr, DecidableEq, Inhabited

/-- Denotational semantics under an environment. The soundness anchor. -/
def eval (rho : Nat → Int) : Expr → Int
  | .const n => n
  | .var i   => rho i
  | .add a b => eval rho a + eval rho b
  | .sub a b => eval rho a - eval rho b
  | .neg a   => - eval rho a
  | .mul a b => eval rho a * eval rho b

/-- A simple syntactic size, used as the default extraction cost. -/
def Expr.size : Expr → Nat
  | .const _ => 1
  | .var _   => 1
  | .add a b => 1 + a.size + b.size
  | .sub a b => 1 + a.size + b.size
  | .neg a   => 1 + a.size
  | .mul a b => 1 + a.size + b.size

end EGraph
