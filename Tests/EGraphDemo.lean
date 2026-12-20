/-
  Trust-Lean — Verified Code Generation Framework
  Tests/EGraphDemo.lean: worked examples for the verified E-graph library.

  Every `example` below is checked by the kernel at build time; the `#eval`s
  show the emitted C and the extracted expression.
-/
import EGraph
namespace Tests.EGraphDemo
open EGraph

/-- `(x + 0) * 1` saturates to `x`. -/
example : optimize (.mul (.add (.var 0) (.const 0)) (.const 1)) = .var 0 := by decide

/-- `x - x` saturates to `0`. -/
example : optimizeBasic (.sub (.var 3) (.var 3)) = .const 0 := by decide

/-- The optimizer never changes a value (instance of `optimize_sound`). -/
example (rho : Nat → Int) (e : Expr) : eval rho (optimize e) = eval rho e :=
  optimize_sound rho e

/-! A tiny e-graph for `x + 0`, with a hand-written ILP certificate. -/

def demoGraph : ILP.EGraphData where
  root := 0
  classes :=
    [ { id := 0, nodes := [{ op := .add, children := [1, 2] }] },
      { id := 1, nodes := [{ op := .var 0, children := [] }] },
      { id := 2, nodes := [{ op := .const 0, children := [] }] } ]

def demoSol : ILP.ILPSolution where
  choice := fun _ => 0
  isActive := fun c => c == 0 || c == 1 || c == 2

/-- The hand-written certificate passes the verified feasibility checker. -/
example : ILP.isFeasible demoGraph demoSol = true := by decide

/-- Extraction follows the certificate: it decodes to `x + 0`. -/
example : ILP.extractILP demoGraph demoSol 10 = some (.add (.var 0) (.const 0)) := by decide

-- Emitted C for the optimized expression `(x + 0)` (prints `t_0`):
#eval CodeGen.compile (.add (.var 0) (.const 0))
-- Extracted expression from the ILP certificate:
#eval ILP.extractILP demoGraph demoSol 10

end Tests.EGraphDemo
