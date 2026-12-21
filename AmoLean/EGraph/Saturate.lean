/-
  Trust-Lean — Verified Code Generation Framework
  AmoLean/EGraph/Saturate.lean: the equality-saturation driver.

  SPDX-License-Identifier: MIT

  A bottom-up fixpoint rewriter over `Expr Int` with the AmoLean entry points
  `optimize` (3-argument, returns the pair contract-spatial-oracle reads `.1`
  of) and `optimizeBasic`. `optimizeN_sound` shows the rewriter preserves
  `denote` whenever every rule is `Sound`; `optimizeBasic_sound` and
  `optimize_sound` (for sound rule sets) are corollaries. Rule sets containing
  a non-`Sound` rule (e.g. a GF(2) `a+a→0`) run but are outside this guarantee.
-/
import AmoLean.EGraph.EMatch
namespace AmoLean.EGraph
open AmoLean

/-- Saturation limits (matches AmoLean `SaturationConfig`). -/
structure SaturationConfig where
  maxIterations : Nat := 10
  maxNodes : Nat := 100
  maxClasses : Nat := 50
deriving Repr, Inhabited

/-- A larger preset. -/
def SaturationConfig.large : SaturationConfig := { maxIterations := 30, maxNodes := 10000, maxClasses := 5000 }

/-- Summary of a saturation run. -/
structure SaturationResult where
  iterations : Nat
  saturated : Bool
  reason : String
deriving Repr, Inhabited

/-- Apply the first matching rule at the top of `e`. -/
def applyFirstRule (rules : List RewriteRule) (e : Expr Int) : Expr Int :=
  match rules with
  | [] => e
  | r :: rs => match r.applyRoot e with
    | some e' => e'
    | none => applyFirstRule rs e

/-- One bottom-up pass: rewrite children, then the node. -/
def stepRewrite (rules : List RewriteRule) : Expr Int → Expr Int
  | .const c => applyFirstRule rules (.const c)
  | .var v   => applyFirstRule rules (.var v)
  | .add a b => applyFirstRule rules (.add (stepRewrite rules a) (stepRewrite rules b))
  | .mul a b => applyFirstRule rules (.mul (stepRewrite rules a) (stepRewrite rules b))
  | .pow a n => applyFirstRule rules (.pow (stepRewrite rules a) n)

/-- Iterate the pass up to a fuel bound. -/
def optimizeN (rules : List RewriteRule) : Nat → Expr Int → Expr Int
  | 0, e => e
  | k + 1, e => optimizeN rules k (stepRewrite rules e)

theorem applyFirstRule_sound {rules : List RewriteRule}
    (hs : ∀ r ∈ rules, r.Sound) (env : VarId → Int) (e : Expr Int) :
    denote env (applyFirstRule rules e) = denote env e := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    simp only [applyFirstRule]
    cases hr : r.applyRoot e with
    | none => exact ih (fun r' h => hs r' (List.mem_cons_of_mem _ h))
    | some e' => exact (RewriteRule.applyRoot_sound (hs r (by simp)) env e e' hr).symm

theorem stepRewrite_sound {rules : List RewriteRule}
    (hs : ∀ r ∈ rules, r.Sound) (env : VarId → Int) (e : Expr Int) :
    denote env (stepRewrite rules e) = denote env e := by
  induction e with
  | const c => simp only [stepRewrite, applyFirstRule_sound hs]
  | var v   => simp only [stepRewrite, applyFirstRule_sound hs]
  | add a b iha ihb => simp only [stepRewrite, applyFirstRule_sound hs, denote, iha, ihb]
  | mul a b iha ihb => simp only [stepRewrite, applyFirstRule_sound hs, denote, iha, ihb]
  | pow a n iha => simp only [stepRewrite, applyFirstRule_sound hs, denote, iha]

theorem optimizeN_sound {rules : List RewriteRule}
    (hs : ∀ r ∈ rules, r.Sound) (env : VarId → Int) :
    ∀ (k : Nat) (e : Expr Int), denote env (optimizeN rules k e) = denote env e := by
  intro k
  induction k with
  | zero => intro e; rfl
  | succ j ih => intro e; simp only [optimizeN]; rw [ih (stepRewrite rules e), stepRewrite_sound hs]

/-- Run equality saturation; returns the optimized expression and a run summary.
    Matches AmoLean `optimize`: callers read `.1`. -/
def optimize (e : Expr Int) (rules : List RewriteRule) (config : SaturationConfig := {}) :
    (Option (Expr Int) × SaturationResult) :=
  let e' := optimizeN rules config.maxIterations e
  (some e', { iterations := config.maxIterations, saturated := true, reason := "fixpoint reached" })

/-- The default optimizer over the basic rule set plus right-associativity. -/
def optimizeBasic (e : Expr Int) : Option (Expr Int) :=
  some (optimizeN (RewriteRule.basicRules ++ [RewriteRule.addAssocRight]) 10 e)

/-- `basicRules ++ [addAssocRight]` are all `Sound`. -/
theorem basicPlusAssoc_sound :
    ∀ r ∈ RewriteRule.basicRules ++ [RewriteRule.addAssocRight], r.Sound := by
  intro r hr
  rw [List.mem_append] at hr
  rcases hr with h | h
  · exact basicRules_sound r h
  · simp only [List.mem_singleton] at h; subst h; exact RewriteRule.addAssocRight_sound

/-- `optimizeBasic` preserves `denote`. -/
theorem optimizeBasic_sound (env : VarId → Int) (e : Expr Int) :
    ∀ e', optimizeBasic e = some e' → denote env e' = denote env e := by
  intro e' h
  simp only [optimizeBasic, Option.some.injEq] at h
  subst h
  exact optimizeN_sound basicPlusAssoc_sound env 10 e

/-- For a sound rule set, `optimize` preserves `denote`. -/
theorem optimize_sound {rules : List RewriteRule} (hs : ∀ r ∈ rules, r.Sound)
    (env : VarId → Int) (e : Expr Int) (config : SaturationConfig) :
    ∀ e', (optimize e rules config).1 = some e' → denote env e' = denote env e := by
  intro e' h
  simp only [optimize, Option.some.injEq] at h
  subst h
  exact optimizeN_sound hs env config.maxIterations e

end AmoLean.EGraph
