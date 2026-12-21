/-
  Trust-Lean — Verified Code Generation Framework
  AmoLean/Field/GF2.lean: the two-element field GF(2).

  SPDX-License-Identifier: MIT

  A one-bit field with addition = XOR and multiplication = AND, with the ring
  lemmas contract-spatial-oracle's STAGING state machine relies on.
-/
namespace AmoLean.Field.GF2

/-- An element of GF(2), a single bit. -/
structure GF2Field where
  value : Bool
deriving Repr, DecidableEq, BEq, Inhabited

namespace GF2Field

def zero : GF2Field := ⟨false⟩
def one  : GF2Field := ⟨true⟩

/-- Addition is XOR. -/
def add (a b : GF2Field) : GF2Field := ⟨xor a.value b.value⟩
/-- Multiplication is AND. -/
def mul (a b : GF2Field) : GF2Field := ⟨a.value && b.value⟩
/-- Negation is identity (characteristic 2). -/
def neg (a : GF2Field) : GF2Field := a
/-- Subtraction equals addition (characteristic 2). -/
def sub (a b : GF2Field) : GF2Field := add a b

theorem ext {a b : GF2Field} (h : a.value = b.value) : a = b := by
  cases a; cases b; simp_all

private theorem bool2 (P : GF2Field → Prop) (h0 : P ⟨false⟩) (h1 : P ⟨true⟩) :
    ∀ a, P a := fun a => by cases a with | mk v => cases v <;> assumption

theorem add_comm : ∀ a b : GF2Field, add a b = add b a := by
  intro a b; cases a; cases b; simp [add, Bool.xor_comm]
theorem add_assoc : ∀ a b c : GF2Field, add (add a b) c = add a (add b c) := by
  intro a b c; cases a; cases b; cases c; simp [add, Bool.xor_assoc]
theorem add_zero : ∀ a : GF2Field, add a zero = a := bool2 _ rfl rfl
theorem zero_add : ∀ a : GF2Field, add zero a = a := bool2 _ rfl rfl
theorem add_neg : ∀ a : GF2Field, add a (neg a) = zero := bool2 _ rfl rfl
theorem add_self : ∀ a : GF2Field, add a a = zero := bool2 _ rfl rfl
theorem mul_comm : ∀ a b : GF2Field, mul a b = mul b a := by
  intro a b; cases a; cases b; simp [mul, Bool.and_comm]
theorem mul_one : ∀ a : GF2Field, mul a one = a := bool2 _ rfl rfl
theorem one_mul : ∀ a : GF2Field, mul one a = a := bool2 _ rfl rfl
theorem mul_zero : ∀ a : GF2Field, mul a zero = zero := bool2 _ rfl rfl
theorem zero_mul : ∀ a : GF2Field, mul zero a = zero := bool2 _ rfl rfl
theorem mul_self : ∀ a : GF2Field, mul a a = a := bool2 _ rfl rfl

instance : Zero GF2Field := ⟨zero⟩
instance : One GF2Field := ⟨one⟩
instance : Add GF2Field := ⟨add⟩
instance : Mul GF2Field := ⟨mul⟩
instance : Neg GF2Field := ⟨neg⟩
instance : Sub GF2Field := ⟨sub⟩

end GF2Field
end AmoLean.Field.GF2
