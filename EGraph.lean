/-
  Trust-Lean — Verified Code Generation Framework
  EGraph.lean: root of the verified E-graph optimizer library.

  A mathlib-backed port of the slice of AmoLean (truth_research_zk) that
  contract-spatial-oracle uses: integer arithmetic expressions, a set of sound
  rewrite rules with a verified fixpoint optimizer, verified ILP-based optimal
  extraction, and lowering to C through Trust-Lean's own backend.
-/
import EGraph.Basic
import EGraph.Rules
import EGraph.ILP
import EGraph.CodeGen
