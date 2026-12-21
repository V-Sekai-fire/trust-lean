/-
  Trust-Lean — Verified Code Generation Framework
  AmoLean/EGraph/Basic.lean: build-and-extract e-graph wrapper.

  SPDX-License-Identifier: MIT

  A small e-graph that stores one canonical expression per e-class, with the
  AmoLean build-and-extract surface (`empty`, `addExpr`, `computeCosts`,
  `extract`) used by contract-spatial-oracle. `extract_addExpr` proves the
  round trip: extracting the class `addExpr` returns gives the expression back,
  so the path is denotation-preserving. `extractOptimal` additionally runs the
  verified `optimizeBasic`, preserving `denote` (`extractOptimal_sound`).
-/
import AmoLean.EGraph.Saturate
namespace AmoLean
open AmoLean.EGraph

/-- An e-graph: a list of canonical expressions, one per e-class (id = index). -/
structure EGraph where
  classes : List (Expr Int) := []
deriving Inhabited

namespace EGraph

/-- E-class identifier. -/
abbrev EClassId := Nat

/-- The empty e-graph. -/
def empty : EGraph := {}

/-- Node / class counts. -/
def numClasses (g : EGraph) : Nat := g.classes.length
def numNodes (g : EGraph) : Nat := g.classes.length

/-- Add an expression as a fresh e-class; returns its id and the new graph. -/
def addExpr (g : EGraph) (e : Expr Int) : EClassId × EGraph :=
  (g.classes.length, { classes := g.classes ++ [e] })

/-- Cost annotation is a no-op in this canonical-expression model. -/
def computeCosts (g : EGraph) : EGraph := g

/-- Extract the canonical expression of an e-class. -/
def extract (g : EGraph) (id : EClassId) : Option (Expr Int) := g.classes[id]?

/-- Build, cost, and extract the verified-optimized expression. -/
def extractOptimal (g : EGraph) (id : EClassId) : Option (Expr Int) :=
  (g.computeCosts.extract id).bind optimizeBasic

private theorem getElem?_concat_self : ∀ (l : List (Expr Int)) (a : Expr Int),
    (l ++ [a])[l.length]? = some a := by
  intro l a
  induction l with
  | nil => rfl
  | cons x xs ih => simpa using ih

/-- Round trip: extracting the class `addExpr` returns yields the expression. -/
theorem extract_addExpr (g : EGraph) (e : Expr Int) :
    (g.addExpr e).2.extract (g.addExpr e).1 = some e := by
  simp only [addExpr, extract]
  exact getElem?_concat_self g.classes e

/-- The build-and-extract path is denotation-preserving. -/
theorem extract_addExpr_denote (g : EGraph) (e : Expr Int) (env : VarId → Int) :
    ∀ e', (g.addExpr e).2.extract (g.addExpr e).1 = some e' → denote env e' = denote env e := by
  intro e' h
  rw [extract_addExpr] at h
  injection h with h; subst h; rfl

/-- `extractOptimal` after `addExpr` preserves `denote`. -/
theorem extractOptimal_sound (g : EGraph) (e : Expr Int) (env : VarId → Int) :
    ∀ e', (g.addExpr e).2.extractOptimal (g.addExpr e).1 = some e' → denote env e' = denote env e := by
  intro e' h
  simp only [extractOptimal, computeCosts, extract_addExpr, Option.bind_some] at h
  exact optimizeBasic_sound env e e' h

end EGraph
end AmoLean
