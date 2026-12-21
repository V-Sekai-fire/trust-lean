/-
  Trust-Lean — Verified Code Generation Framework
  EGraph/Rules.lean: sound rewrite rules and a verified fixpoint optimizer.

  Each rule is `Expr -> Option Expr`; `Sound` means it preserves `eval`. The
  optimizer `optimizeN` applies the rules bottom-up for a fuel bound and is
  proved to preserve `eval` (`optimizeN_sound`): equality saturation whose
  every step is semantics-preserving.
-/
import Mathlib
import EGraph.Basic
namespace EGraph

/-- A rewrite rule (AmoLean `RewriteRule := Expr -> Option Expr`). -/
abbrev RewriteRule := Expr → Option Expr

/-- A rule is sound when it preserves evaluation. -/
def RewriteRule.Sound (r : RewriteRule) : Prop :=
  ∀ (rho : Nat → Int) (e e' : Expr), r e = some e' → eval rho e = eval rho e'

/-! ## The basic arithmetic rules (AmoLean `basicRules` + `addAssocRight`). -/

def rAddZero  : RewriteRule | .add a (.const 0) => some a | _ => none
def rMulOne   : RewriteRule | .mul a (.const 1) => some a | _ => none
def rMulZero  : RewriteRule | .mul _ (.const 0) => some (.const 0) | _ => none
def rNegNeg   : RewriteRule | .neg (.neg a) => some a | _ => none
def rAddAssoc : RewriteRule | .add (.add a b) c => some (.add a (.add b c)) | _ => none
def rSubSelf  : RewriteRule | .sub a b => if a = b then some (.const 0) else none | _ => none
def rAddNeg   : RewriteRule | .add a (.neg b) => if a = b then some (.const 0) else none | _ => none

/-- Uniform soundness closer: split the rule's match (and any `if`); discharge
    the none-arms by `reduceCtorEq`; on the firing arm, read `some rhs = some e'`
    as `rhs = e'`, substitute, reduce `eval`, and finish with `omega`. -/
macro "rsound" r:ident : tactic =>
  `(tactic|
    (intro rho e e'' h; unfold $r at h;
     split at h <;> (try split_ifs at h) <;>
       simp_all only [reduceCtorEq, Option.some.injEq] <;>
       subst_vars <;> simp [eval] <;> (try omega)))

theorem rAddZero_sound  : RewriteRule.Sound rAddZero  := by rsound rAddZero
theorem rMulOne_sound   : RewriteRule.Sound rMulOne   := by rsound rMulOne
theorem rMulZero_sound  : RewriteRule.Sound rMulZero  := by rsound rMulZero
theorem rNegNeg_sound   : RewriteRule.Sound rNegNeg   := by rsound rNegNeg
theorem rAddAssoc_sound : RewriteRule.Sound rAddAssoc := by rsound rAddAssoc
theorem rSubSelf_sound  : RewriteRule.Sound rSubSelf  := by rsound rSubSelf
theorem rAddNeg_sound   : RewriteRule.Sound rAddNeg   := by rsound rAddNeg

/-- The rule set contract-spatial-oracle uses (AmoLean `basicRules`). -/
def basicRules : List RewriteRule := [rAddZero, rMulOne, rMulZero, rSubSelf, rAddNeg, rNegNeg]

/-- `basicRules` with `addAssocRight` (AmoLean `basicRules ++ [addAssocRight]`). -/
def allRules : List RewriteRule := basicRules ++ [rAddAssoc]

theorem basicRules_sound : ∀ r ∈ basicRules, RewriteRule.Sound r := by
  intro r hr
  fin_cases hr
  exacts [rAddZero_sound, rMulOne_sound, rMulZero_sound, rSubSelf_sound, rAddNeg_sound, rNegNeg_sound]

theorem allRules_sound : ∀ r ∈ allRules, RewriteRule.Sound r := by
  intro r hr
  fin_cases hr
  exacts [rAddZero_sound, rMulOne_sound, rMulZero_sound, rSubSelf_sound, rAddNeg_sound,
    rNegNeg_sound, rAddAssoc_sound]

/-! ## A verified fixpoint optimizer -/

/-- Apply the first matching rule at the top of `e`. -/
def applyFirst (rules : List RewriteRule) (e : Expr) : Expr :=
  match rules with
  | [] => e
  | r :: rs => match r e with
    | some e' => e'
    | none => applyFirst rs e

theorem applyFirst_sound {rules : List RewriteRule}
    (hs : ∀ r ∈ rules, RewriteRule.Sound r) (rho : Nat → Int) (e : Expr) :
    eval rho (applyFirst rules e) = eval rho e := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    simp only [applyFirst]
    cases hr : r e with
    | none => exact ih (fun r' hr' => hs r' (by simp [hr']))
    | some e' => exact (hs r (by simp) rho e e' hr).symm

/-- One bottom-up rewriting pass: rewrite children, then the node. -/
def stepE (rules : List RewriteRule) : Expr → Expr
  | .const n => applyFirst rules (.const n)
  | .var i   => applyFirst rules (.var i)
  | .add a b => applyFirst rules (.add (stepE rules a) (stepE rules b))
  | .sub a b => applyFirst rules (.sub (stepE rules a) (stepE rules b))
  | .neg a   => applyFirst rules (.neg (stepE rules a))
  | .mul a b => applyFirst rules (.mul (stepE rules a) (stepE rules b))

theorem stepE_sound {rules : List RewriteRule}
    (hs : ∀ r ∈ rules, RewriteRule.Sound r) (rho : Nat → Int) (e : Expr) :
    eval rho (stepE rules e) = eval rho e := by
  induction e with
  | const n => simp only [stepE, applyFirst_sound hs]
  | var i   => simp only [stepE, applyFirst_sound hs]
  | add a b iha ihb => simp only [stepE, applyFirst_sound hs, eval, iha, ihb]
  | sub a b iha ihb => simp only [stepE, applyFirst_sound hs, eval, iha, ihb]
  | neg a iha        => simp only [stepE, applyFirst_sound hs, eval, iha]
  | mul a b iha ihb => simp only [stepE, applyFirst_sound hs, eval, iha, ihb]

/-- Iterate `stepE` a fuel bound: the equality-saturation driver. -/
def optimizeN (rules : List RewriteRule) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => optimizeN rules n (stepE rules e)

theorem optimizeN_sound {rules : List RewriteRule}
    (hs : ∀ r ∈ rules, RewriteRule.Sound r) (rho : Nat → Int) :
    ∀ (n : Nat) (e : Expr), eval rho (optimizeN rules n e) = eval rho e := by
  intro n
  induction n with
  | zero => intro e; rfl
  | succ k ih => intro e; simp only [optimizeN]; rw [ih (stepE rules e), stepE_sound hs]

/-- The default optimizer (AmoLean `optimizeBasic`), proved semantics-preserving. -/
def optimizeBasic (e : Expr) : Expr := optimizeN basicRules 16 e
def optimize (e : Expr) : Expr := optimizeN allRules 16 e

theorem optimizeBasic_sound (rho : Nat → Int) (e : Expr) :
    eval rho (optimizeBasic e) = eval rho e :=
  optimizeN_sound basicRules_sound rho 16 e

theorem optimize_sound (rho : Nat → Int) (e : Expr) :
    eval rho (optimize e) = eval rho e :=
  optimizeN_sound allRules_sound rho 16 e

end EGraph
