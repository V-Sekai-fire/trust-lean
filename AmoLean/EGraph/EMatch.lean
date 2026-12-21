/-
  Trust-Lean — Verified Code Generation Framework
  AmoLean/EGraph/EMatch.lean: pattern rewrite rules with verified soundness.

  SPDX-License-Identifier: MIT

  Patterns with pattern variables, a matcher/instantiator, and `RewriteRule`
  built by `make`. A rule is `Sound` when its two patterns denote equally under
  every substitution; `applyRoot_sound` then shows firing it preserves `denote`.
  The shipped `basicRules`, `addAssocRight`, and the pow rules are all proved
  `Sound`. Custom `make` rules (e.g. a GF(2) `a+a→0`) carry their own soundness
  obligation and are not claimed `Sound` over `Int`.
-/
import Mathlib
import AmoLean.Basic
namespace AmoLean.EGraph
open AmoLean

/-- Pattern-variable identifier. -/
abbrev PatVarId := Nat

/-- A rewrite pattern over `Expr Int`. -/
inductive Pattern where
  | patVar : PatVarId → Pattern
  | const  : Int → Pattern
  | add    : Pattern → Pattern → Pattern
  | mul    : Pattern → Pattern → Pattern
  | pow    : Pattern → Nat → Pattern
deriving Repr, DecidableEq, Inhabited

/-- Alias for a pattern variable. -/
def pvar (n : Nat) : Pattern := .patVar n

/-- A substitution from pattern variables to expressions. -/
def Subst := PatVarId → Option (Expr Int)

def emptySubst : Subst := fun _ => none
def Subst.extend (σ : Subst) (n : PatVarId) (e : Expr Int) : Subst :=
  fun k => if k = n then some e else σ k

/-- Match a pattern against an expression, threading a substitution. -/
def matchPat : Pattern → Expr Int → Subst → Option Subst
  | .patVar n, e, σ =>
      match σ n with
      | none    => some (σ.extend n e)
      | some e' => if e = e' then some σ else none
  | .const c, .const d, σ => if c = d then some σ else none
  | .add p1 p2, .add e1 e2, σ => (matchPat p1 e1 σ).bind (fun σ1 => matchPat p2 e2 σ1)
  | .mul p1 p2, .mul e1 e2, σ => (matchPat p1 e1 σ).bind (fun σ1 => matchPat p2 e2 σ1)
  | .pow p n, .pow e m, σ => if n = m then matchPat p e σ else none
  | _, _, _ => none

/-- Instantiate a pattern under a substitution. -/
def instP : Pattern → Subst → Option (Expr Int)
  | .patVar n, σ => σ n
  | .const c, _ => some (.const c)
  | .add p1 p2, σ => match instP p1 σ, instP p2 σ with
      | some a, some b => some (.add a b) | _, _ => none
  | .mul p1 p2, σ => match instP p1 σ, instP p2 σ with
      | some a, some b => some (.mul a b) | _, _ => none
  | .pow p n, σ => match instP p σ with | some a => some (.pow a n) | none => none

/-- `σ'` extends `σ`: it keeps every binding `σ` already has. -/
def Extends (σ σ' : Subst) : Prop := ∀ n v, σ n = some v → σ' n = some v

theorem Extends.refl (σ : Subst) : Extends σ σ := fun _ _ h => h
theorem Extends.trans {a b c : Subst} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  fun n v h => h2 n v (h1 n v h)

/-- Matching only ever adds bindings. -/
theorem matchPat_extends : ∀ (p : Pattern) (e : Expr Int) (σ σ' : Subst),
    matchPat p e σ = some σ' → Extends σ σ' := by
  intro p
  induction p with
  | patVar n =>
    intro e σ σ' h
    simp only [matchPat] at h
    cases hn : σ n with
    | none =>
      rw [hn] at h; injection h with h; subst h
      intro k v hk; simp only [Subst.extend]
      split
      · rename_i hkn; rw [hkn, hn] at hk; simp only [reduceCtorEq] at hk
      · exact hk
    | some e' =>
      simp only [hn] at h
      split at h <;>
        first
        | simp only [reduceCtorEq] at h
        | (injection h with h; subst h; intro k v hv; exact hv)
  | const c =>
    intro e σ σ' h
    cases e with
    | const d =>
      simp only [matchPat] at h
      split at h <;>
        first
        | simp only [reduceCtorEq] at h
        | (injection h with h; subst h; intro k v hv; exact hv)
    | var v => simp [matchPat] at h
    | add a b => simp [matchPat] at h
    | mul a b => simp [matchPat] at h
    | pow a n => simp [matchPat] at h
  | add p1 p2 ih1 ih2 =>
    intro e σ σ' h
    cases e with
    | add e1 e2 =>
      simp only [matchPat] at h
      cases hm : matchPat p1 e1 σ with
      | none => rw [hm] at h; simp at h
      | some σ1 => rw [hm] at h; simp only [Option.bind] at h
                   exact Extends.trans (ih1 e1 σ σ1 hm) (ih2 e2 σ1 σ' h)
    | const d => simp [matchPat] at h
    | var v => simp [matchPat] at h
    | mul a b => simp [matchPat] at h
    | pow a n => simp [matchPat] at h
  | mul p1 p2 ih1 ih2 =>
    intro e σ σ' h
    cases e with
    | mul e1 e2 =>
      simp only [matchPat] at h
      cases hm : matchPat p1 e1 σ with
      | none => rw [hm] at h; simp at h
      | some σ1 => rw [hm] at h; simp only [Option.bind] at h
                   exact Extends.trans (ih1 e1 σ σ1 hm) (ih2 e2 σ1 σ' h)
    | const d => simp [matchPat] at h
    | var v => simp [matchPat] at h
    | add a b => simp [matchPat] at h
    | pow a n => simp [matchPat] at h
  | pow p n ih =>
    intro e σ σ' h
    cases e with
    | pow e m =>
      simp only [matchPat] at h
      split at h <;>
        first
        | simp only [reduceCtorEq] at h
        | exact ih e σ σ' h
    | const d => simp [matchPat] at h
    | var v => simp [matchPat] at h
    | add a b => simp [matchPat] at h
    | mul a b => simp [matchPat] at h

/-- Instantiation is stable under extension of the substitution. -/
theorem instP_mono : ∀ (p : Pattern) (σ σ' : Subst) (e : Expr Int),
    Extends σ σ' → instP p σ = some e → instP p σ' = some e := by
  intro p
  induction p with
  | patVar n => intro σ σ' e hx h; exact hx n e h
  | const c => intro σ σ' e _ h; simpa [instP] using h
  | add p1 p2 ih1 ih2 =>
    intro σ σ' e hx h
    simp only [instP] at h ⊢
    cases ha : instP p1 σ with
    | none => rw [ha] at h; simp at h
    | some a => cases hb : instP p2 σ with
      | none => rw [ha, hb] at h; simp at h
      | some b => rw [ha, hb] at h; simp only [Option.some.injEq] at h
                  subst h; simp only [ih1 σ σ' a hx ha, ih2 σ σ' b hx hb]
  | mul p1 p2 ih1 ih2 =>
    intro σ σ' e hx h
    simp only [instP] at h ⊢
    cases ha : instP p1 σ with
    | none => rw [ha] at h; simp at h
    | some a => cases hb : instP p2 σ with
      | none => rw [ha, hb] at h; simp at h
      | some b => rw [ha, hb] at h; simp only [Option.some.injEq] at h
                  subst h; simp only [ih1 σ σ' a hx ha, ih2 σ σ' b hx hb]
  | pow p n ih =>
    intro σ σ' e hx h
    simp only [instP] at h ⊢
    cases ha : instP p σ with
    | none => rw [ha] at h; simp at h
    | some a => rw [ha] at h; simp only [Option.some.injEq] at h
                subst h; simp only [ih σ σ' a hx ha]

/-- Reconstruction: a successful match instantiates the pattern back to `e`. -/
theorem matchPat_sound : ∀ (p : Pattern) (e : Expr Int) (σ σ' : Subst),
    matchPat p e σ = some σ' → instP p σ' = some e := by
  intro p
  induction p with
  | patVar n =>
    intro e σ σ' h
    simp only [matchPat] at h
    cases hn : σ n with
    | none => rw [hn] at h; injection h with h; subst h
              simp [instP, Subst.extend]
    | some e' =>
      simp only [hn] at h
      split at h <;>
        first
        | simp only [reduceCtorEq] at h
        | (rename_i he; injection h with h; subst h; simp only [instP, hn, he])
  | const c =>
    intro e σ σ' h
    cases e with
    | const d =>
      simp only [matchPat] at h
      split at h <;>
        first
        | simp only [reduceCtorEq] at h
        | (rename_i hcd; injection h with h; subst h; simp only [instP, hcd])
    | var v => simp [matchPat] at h
    | add a b => simp [matchPat] at h
    | mul a b => simp [matchPat] at h
    | pow a n => simp [matchPat] at h
  | add p1 p2 ih1 ih2 =>
    intro e σ σ' h
    cases e with
    | add e1 e2 =>
      simp only [matchPat] at h
      cases hm : matchPat p1 e1 σ with
      | none => rw [hm] at h; simp at h
      | some σ1 =>
        rw [hm] at h; simp only [Option.bind] at h
        have h1 := ih1 e1 σ σ1 hm
        have h2 := ih2 e2 σ1 σ' h
        have hx : Extends σ1 σ' := matchPat_extends p2 e2 σ1 σ' h
        simp only [instP, instP_mono p1 σ1 σ' e1 hx h1, h2]
    | const d => simp [matchPat] at h
    | var v => simp [matchPat] at h
    | mul a b => simp [matchPat] at h
    | pow a n => simp [matchPat] at h
  | mul p1 p2 ih1 ih2 =>
    intro e σ σ' h
    cases e with
    | mul e1 e2 =>
      simp only [matchPat] at h
      cases hm : matchPat p1 e1 σ with
      | none => rw [hm] at h; simp at h
      | some σ1 =>
        rw [hm] at h; simp only [Option.bind] at h
        have h1 := ih1 e1 σ σ1 hm
        have h2 := ih2 e2 σ1 σ' h
        have hx : Extends σ1 σ' := matchPat_extends p2 e2 σ1 σ' h
        simp only [instP, instP_mono p1 σ1 σ' e1 hx h1, h2]
    | const d => simp [matchPat] at h
    | var v => simp [matchPat] at h
    | add a b => simp [matchPat] at h
    | pow a n => simp [matchPat] at h
  | pow p n ih =>
    intro e σ σ' h
    cases e with
    | pow e m =>
      simp only [matchPat] at h
      split at h <;>
        first
        | simp only [reduceCtorEq] at h
        | (rename_i hnm; subst hnm; simp only [instP, ih e σ σ' h])
    | const d => simp [matchPat] at h
    | var v => simp [matchPat] at h
    | add a b => simp [matchPat] at h
    | mul a b => simp [matchPat] at h

/-- A rewrite rule: a named pair of patterns. -/
structure RewriteRule where
  name : String
  lhs  : Pattern
  rhs  : Pattern
deriving Repr, Inhabited

/-- Build a rule from a name and two patterns. -/
def RewriteRule.make (name : String) (lhs rhs : Pattern) : RewriteRule := ⟨name, lhs, rhs⟩

/-- Apply a rule at the root of `e`. -/
def RewriteRule.applyRoot (r : RewriteRule) (e : Expr Int) : Option (Expr Int) :=
  (matchPat r.lhs e emptySubst).bind (instP r.rhs)

/-- A rule is sound when its patterns denote equally under every substitution. -/
def RewriteRule.Sound (r : RewriteRule) : Prop :=
  ∀ (env : VarId → Int) (σ : Subst) (el er : Expr Int),
    instP r.lhs σ = some el → instP r.rhs σ = some er → denote env el = denote env er

/-- Firing a sound rule preserves `denote`. -/
theorem RewriteRule.applyRoot_sound {r : RewriteRule} (hr : r.Sound)
    (env : VarId → Int) (e e' : Expr Int) :
    r.applyRoot e = some e' → denote env e = denote env e' := by
  intro h
  simp only [RewriteRule.applyRoot] at h
  cases hm : matchPat r.lhs e emptySubst with
  | none => rw [hm] at h; simp at h
  | some σ =>
    rw [hm] at h; simp only [Option.bind] at h
    have hlhs : instP r.lhs σ = some e := matchPat_sound r.lhs e emptySubst σ hm
    exact hr env σ e e' hlhs h

/-! ## The shipped rule set (all `Sound`) -/

def addZeroRight : RewriteRule := .make "add_zero_right" (.add (.patVar 0) (.const 0)) (.patVar 0)
def addZeroLeft  : RewriteRule := .make "add_zero_left" (.add (.const 0) (.patVar 0)) (.patVar 0)
def mulOneRight  : RewriteRule := .make "mul_one_right" (.mul (.patVar 0) (.const 1)) (.patVar 0)
def mulOneLeft   : RewriteRule := .make "mul_one_left" (.mul (.const 1) (.patVar 0)) (.patVar 0)
def mulZeroRight : RewriteRule := .make "mul_zero_right" (.mul (.patVar 0) (.const 0)) (.const 0)
def mulZeroLeft  : RewriteRule := .make "mul_zero_left" (.mul (.const 0) (.patVar 0)) (.const 0)
def powZero      : RewriteRule := .make "pow_zero" (.pow (.patVar 0) 0) (.const 1)
def powOne       : RewriteRule := .make "pow_one" (.pow (.patVar 0) 1) (.patVar 0)
def RewriteRule.addAssocRight : RewriteRule :=
  .make "add_assoc_right" (.add (.add (.patVar 0) (.patVar 1)) (.patVar 2))
    (.add (.patVar 0) (.add (.patVar 1) (.patVar 2)))

/-- The basic simplification rule set (matches AmoLean `basicRules`). -/
def RewriteRule.basicRules : List RewriteRule :=
  [addZeroRight, addZeroLeft, mulOneRight, mulOneLeft, mulZeroRight, mulZeroLeft]

/-- Single-pattern-variable rule soundness closer. -/
macro "rsound1" r:ident : tactic =>
  `(tactic|
    (intro env σ el er hl hr
     simp only [$r:ident, RewriteRule.make, instP] at hl hr
     cases hσ : σ 0 <;>
       simp_all only [reduceCtorEq, Option.some.injEq] <;>
       (try subst_vars) <;> simp [denote] <;> (try ring)))

theorem addZeroRight_sound : addZeroRight.Sound := by rsound1 addZeroRight
theorem addZeroLeft_sound  : addZeroLeft.Sound := by rsound1 addZeroLeft
theorem mulOneRight_sound  : mulOneRight.Sound := by rsound1 mulOneRight
theorem mulOneLeft_sound   : mulOneLeft.Sound := by rsound1 mulOneLeft
theorem mulZeroRight_sound : mulZeroRight.Sound := by rsound1 mulZeroRight
theorem mulZeroLeft_sound  : mulZeroLeft.Sound := by rsound1 mulZeroLeft
theorem powZero_sound      : powZero.Sound := by rsound1 powZero
theorem powOne_sound       : powOne.Sound := by rsound1 powOne

theorem RewriteRule.addAssocRight_sound : RewriteRule.addAssocRight.Sound := by
  intro env σ el er hl hr
  simp only [RewriteRule.addAssocRight, RewriteRule.make, instP] at hl hr
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
    simp_all only [reduceCtorEq, Option.some.injEq] <;>
    (try subst_vars) <;> simp [denote] <;> (try ring)

theorem basicRules_sound : ∀ r ∈ RewriteRule.basicRules, r.Sound := by
  intro r hr
  simp only [RewriteRule.basicRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h|h|h|h|h|h <;> subst h
  exacts [addZeroRight_sound, addZeroLeft_sound, mulOneRight_sound, mulOneLeft_sound,
    mulZeroRight_sound, mulZeroLeft_sound]

end AmoLean.EGraph
