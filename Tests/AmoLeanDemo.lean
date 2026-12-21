/-
  Trust-Lean — Verified Code Generation Framework
  Tests/AmoLeanDemo.lean: worked examples for the AmoLean-compatible layer.

  SPDX-License-Identifier: MIT

  Every `example` is kernel-checked at build time; the `#eval`s show the
  emitted C and the saturated GF(2) witness.
-/
import AmoLean
namespace Tests.AmoLeanDemo
open AmoLean AmoLean.EGraph

/-! ### pow is in the IR and its denotation -/
example (env : VarId → Int) : denote env (.pow (.var 0) 3) = (env 0) ^ 3 := rfl

/-! ### the verified optimizer preserves denotation across a pow rule -/
example (env : VarId → Int) :
    denote env (optimizeN [powOne] 5 (.pow (.var 0) 1)) = denote env (.pow (.var 0) 1) :=
  optimizeN_sound (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact powOne_sound)
    env 5 _

/-! ### 3-argument `optimize` with the basic rules simplifies x + 0 → x -/
example : (optimize (.add (.var 0) (.const 0)) RewriteRule.basicRules {}).1 = some (.var 0) := by
  decide

/-! ### a custom (user-supplied) GF(2) rule set — cso "Block A": (x ⊕ a) ⊕ a → x -/
def gf2Rules : List RewriteRule :=
  RewriteRule.basicRules ++
  [RewriteRule.addAssocRight,
   RewriteRule.make "gf2_add_self" (.add (.patVar 0) (.patVar 0)) (.const 0)]
def gf2Config : SaturationConfig := { maxIterations := 10, maxNodes := 200, maxClasses := 100 }

/-! ### build-and-extract round trip (with a pow subterm) -/
example :
    (EGraph.empty.addExpr (.mul (.var 0) (.pow (.var 1) 2))).2.extract
      (EGraph.empty.addExpr (.mul (.var 0) (.pow (.var 1) 2))).1
    = some (.mul (.var 0) (.pow (.var 1) 2)) :=
  EGraph.extract_addExpr EGraph.empty _

/-! ### generateCFn snapshot: the R128 (`r128.h`) template printer.
    (Shown via `#eval`; `lowerExpr` is well-founded-recursive so the kernel
    cannot reduce it for an `rfl`/`decide` equality, and `native_decide` is
    forbidden by the axiom gate. Value preservation is proved via `lower1_sound`.) -/
#eval generateCFn "f" ["x"] (toLowLevel (fun _ => "x") (.add (.var 0) (.const 0)))
-- expected: "template <typename T>\nstatic inline T f(T x) {\n    T t0 = (x + T(0));\n    return t0;\n}"

/-! ### GF(2): XOR is self-inverse -/
example (a : AmoLean.Field.GF2.GF2Field) :
    AmoLean.Field.GF2.GF2Field.add (AmoLean.Field.GF2.GF2Field.add a a) a = a := by
  cases a; simp [AmoLean.Field.GF2.GF2Field.add]

-- Block A at runtime (equality saturation over the custom GF(2) rule set):
#eval (optimize (.add (.add (.var 0) (.var 1)) (.var 1)) gf2Rules gf2Config).1
-- Emitted C for ghost_bound(v, a_half, k) = v*k + a_half*k^2 :
#eval generateCFn "ghost_bound" ["v", "a_half", "k"]
  (toLowLevel (fun i => (["v", "a_half", "k"]).getD i s!"arg{i}")
    (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.pow (.var 2) 2))))

end Tests.AmoLeanDemo
