/-
  Trust-Lean — Verified Code Generation Framework
  AmoLean/Basic.lean: the parametric arithmetic expression IR.

  SPDX-License-Identifier: MIT

  An AmoLean-compatible `Expr α` (const / var / add / mul / pow) with the `Int`
  denotation used by contract-spatial-oracle. Arithmetic (`Add`/`Mul`/`Sub`)
  instances are intentionally *not* provided here — callers supply their own, as
  upstream AmoLean does — but `OfNat` is, so numeric literals elaborate.
-/
namespace AmoLean

/-- Variable identifier. -/
abbrev VarId := Nat

/-- Parametric arithmetic expression (AmoLean surface). -/
inductive Expr (α : Type) where
  | const : α → Expr α
  | var   : VarId → Expr α
  | add   : Expr α → Expr α → Expr α
  | mul   : Expr α → Expr α → Expr α
  | pow   : Expr α → Nat → Expr α
deriving Repr, DecidableEq, Inhabited

/-- Numeric literals elaborate to `const`. -/
instance [OfNat α n] : OfNat (Expr α) n where
  ofNat := .const (OfNat.ofNat n)

/-- Integer denotation: the semantics all soundness theorems are stated against. -/
def denote (env : VarId → Int) : Expr Int → Int
  | .const c => c
  | .var v   => env v
  | .add a b => denote env a + denote env b
  | .mul a b => denote env a * denote env b
  | .pow a n => (denote env a) ^ n

@[simp] theorem denote_const (env : VarId → Int) (c : Int) :
    denote env (.const c) = c := rfl
@[simp] theorem denote_var (env : VarId → Int) (v : VarId) :
    denote env (.var v) = env v := rfl
@[simp] theorem denote_add (env : VarId → Int) (a b : Expr Int) :
    denote env (.add a b) = denote env a + denote env b := rfl
@[simp] theorem denote_mul (env : VarId → Int) (a b : Expr Int) :
    denote env (.mul a b) = denote env a * denote env b := rfl
@[simp] theorem denote_pow (env : VarId → Int) (a : Expr Int) (n : Nat) :
    denote env (.pow a n) = (denote env a) ^ n := rfl

/-- Syntactic size, the default extraction cost. -/
def exprSize {α : Type} : Expr α → Nat
  | .const _ => 1
  | .var _   => 1
  | .add a b => 1 + exprSize a + exprSize b
  | .mul a b => 1 + exprSize a + exprSize b
  | .pow a _ => 1 + exprSize a

end AmoLean
