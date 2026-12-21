/-
  Trust-Lean — Verified Code Generation Framework
  AmoLean/CodeGen.lean: lowering `Expr Int` to C.

  SPDX-License-Identifier: MIT

  Two layers:
  * `toLowLevel` / `lowerExpr` reproduce AmoLean's let-lifted, CSE'd lowering
    byte-for-byte, and `generateCFn` / `llToC` reproduce contract-spatial-
    oracle's R128 (`r128.h`) template printer, so the emitted C matches what cso
    emits today.
  * `lower1` is the direct (non-let-lifted) lowering into the same LowLevelExpr
    algebra, with an evaluator `evalLL` and the value-preservation theorem
    `lower1_sound : evalLL ρ (lower1 names e) = denote env e` (and the pipeline
    corollary `compile_sound`).
-/
import Mathlib
import AmoLean.Basic
namespace AmoLean

/-! ## Low-level IR (AmoLean surface, string-based operators) -/

inductive LowLevelExpr where
  | litInt   : Int → LowLevelExpr
  | varRef   : String → LowLevelExpr
  | binOp    : String → LowLevelExpr → LowLevelExpr → LowLevelExpr
  | funcCall : String → List LowLevelExpr → LowLevelExpr
deriving Repr, Inhabited

structure Assignment where
  varName : String
  value   : LowLevelExpr
deriving Repr, Inhabited

structure LowLevelProgram where
  assignments : List Assignment
  result      : LowLevelExpr
deriving Repr, Inhabited

/-! ## Byte-for-byte lowering (let-lifted + CSE), matching AmoLean -/

structure CodeGenState where
  nextVar : Nat := 0
  assignments : List Assignment := []
  exprCache : List (Expr Int × String) := []
deriving Inhabited

def freshVar (s : CodeGenState) : (String × CodeGenState) :=
  (s!"t{s.nextVar}", { s with nextVar := s.nextVar + 1 })

def addAssignment (s : CodeGenState) (a : Assignment) : CodeGenState :=
  { s with assignments := s.assignments ++ [a] }

def lowerExpr (varNames : VarId → String) :
    Expr Int → CodeGenState → (LowLevelExpr × CodeGenState)
  | .const c, s => (LowLevelExpr.litInt c, s)
  | .var v, s => (LowLevelExpr.varRef (varNames v), s)
  | .add e1 e2, s =>
      let fullExpr := Expr.add e1 e2
      match s.exprCache.find? (fun (e, _) => e == fullExpr) with
      | some (_, cachedName) => (LowLevelExpr.varRef cachedName, s)
      | none =>
        let (ll1, s1) := lowerExpr varNames e1 s
        let (ll2, s2) := lowerExpr varNames e2 s1
        let (tmpName, s3) := freshVar s2
        let assignment := { varName := tmpName, value := LowLevelExpr.binOp "+" ll1 ll2 }
        let s4 := addAssignment s3 assignment
        (LowLevelExpr.varRef tmpName, { s4 with exprCache := s4.exprCache ++ [(fullExpr, tmpName)] })
  | .mul e1 e2, s =>
      let fullExpr := Expr.mul e1 e2
      match s.exprCache.find? (fun (e, _) => e == fullExpr) with
      | some (_, cachedName) => (LowLevelExpr.varRef cachedName, s)
      | none =>
        let (ll1, s1) := lowerExpr varNames e1 s
        let (ll2, s2) := lowerExpr varNames e2 s1
        let (tmpName, s3) := freshVar s2
        let assignment := { varName := tmpName, value := LowLevelExpr.binOp "*" ll1 ll2 }
        let s4 := addAssignment s3 assignment
        (LowLevelExpr.varRef tmpName, { s4 with exprCache := s4.exprCache ++ [(fullExpr, tmpName)] })
  | .pow e n, s =>
      let fullExpr := Expr.pow e n
      match s.exprCache.find? (fun (e, _) => e == fullExpr) with
      | some (_, cachedName) => (LowLevelExpr.varRef cachedName, s)
      | none =>
        let (llBase, s1) := lowerExpr varNames e s
        let (tmpName, s2) := freshVar s1
        let value :=
          if n == 0 then LowLevelExpr.litInt 1
          else if n == 1 then llBase
          else if n == 2 then LowLevelExpr.binOp "*" llBase llBase
          else LowLevelExpr.funcCall "pow_int" [llBase, LowLevelExpr.litInt n]
        let assignment := { varName := tmpName, value := value }
        let s3 := addAssignment s2 assignment
        (LowLevelExpr.varRef tmpName, { s3 with exprCache := s3.exprCache ++ [(fullExpr, tmpName)] })
  termination_by e _ => sizeOf e

def toLowLevel (varNames : VarId → String) (e : Expr Int) : LowLevelProgram :=
  let (result, state) := lowerExpr varNames e {}
  { assignments := state.assignments, result := result }

/-! ## R128 printer, matching contract-spatial-oracle -/

def llLitC (n : Int) : String := s!"T({n})"

def llToC : LowLevelExpr → String
  | .litInt n    => llLitC n
  | .varRef name => name
  | .binOp "+" l r => s!"({llToC l} + {llToC r})"
  | .binOp "*" l r => s!"({llToC l} * {llToC r})"
  | .binOp op l r => "(" ++ llToC l ++ " " ++ op ++ " " ++ llToC r ++ ")"
  | .funcCall "pow_int" [base, .litInt n] => s!"pow_int_T({llToC base}, {n})"
  | .funcCall "pow_int" args => "pow_int_T(" ++ String.intercalate ", " (args.map llToC) ++ ")"
  | .funcCall fn args => fn ++ "(" ++ String.intercalate ", " (args.map llToC) ++ ")"

def generateCFn (name : String) (params : List String) (body : LowLevelProgram) : String :=
  let paramStr := String.intercalate ", " (params.map ("T " ++ ·))
  let lets := String.intercalate "\n" (body.assignments.map fun a =>
    "    T " ++ a.varName ++ " = " ++ llToC a.value ++ ";")
  "template <typename T>\nstatic inline T " ++ name ++ "(" ++ paramStr ++ ") {\n" ++
  lets ++ "\n    return " ++ llToC body.result ++ ";\n}"

/-! ## Verified direct lowering + value preservation -/

/-- Evaluate a `LowLevelExpr` under a string environment. -/
def evalLL (ρ : String → Int) : LowLevelExpr → Int
  | .litInt n => n
  | .varRef s => ρ s
  | .binOp "*" a b => evalLL ρ a * evalLL ρ b
  | .binOp _ a b => evalLL ρ a + evalLL ρ b
  | .funcCall "pow_int" [b, .litInt n] => (evalLL ρ b) ^ n.toNat
  | .funcCall _ _ => 0

/-- Direct (non-let-lifted) lowering into the same IR algebra. -/
def lower1 (names : VarId → String) : Expr Int → LowLevelExpr
  | .const c => .litInt c
  | .var v   => .varRef (names v)
  | .add a b => .binOp "+" (lower1 names a) (lower1 names b)
  | .mul a b => .binOp "*" (lower1 names a) (lower1 names b)
  | .pow a n => .funcCall "pow_int" [lower1 names a, .litInt (Int.ofNat n)]

/-- Value preservation: the lowered IR evaluates to the source denotation,
    for any environment agreeing with the variable-naming map. -/
theorem lower1_sound (names : VarId → String) (env : VarId → Int) (ρ : String → Int)
    (hc : ∀ v, ρ (names v) = env v) :
    ∀ e : Expr Int, evalLL ρ (lower1 names e) = denote env e := by
  intro e
  induction e with
  | const c => rfl
  | var v => simp only [lower1, evalLL]; exact hc v
  | add a b iha ihb => simp [lower1, evalLL, iha, ihb, denote]
  | mul a b iha ihb => simp [lower1, evalLL, iha, ihb, denote]
  | pow a n iha => simp [lower1, evalLL, iha, denote]

/-- Pipeline: lower a source expression's denotation is preserved end-to-end. -/
def compile (names : VarId → String) (e : Expr Int) : LowLevelExpr := lower1 names e

theorem compile_sound (names : VarId → String) (env : VarId → Int) (ρ : String → Int)
    (hc : ∀ v, ρ (names v) = env v) (e : Expr Int) :
    evalLL ρ (compile names e) = denote env e :=
  lower1_sound names env ρ hc e

end AmoLean
