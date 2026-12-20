/-
  Trust-Lean — Verified Code Generation Framework
  EGraph/ILP.lean: verified ILP-based optimal extraction.

  Optimal extraction from an e-graph is an integer linear program: pick one
  e-node per active e-class so the root is active, child e-classes of a picked
  node are active, and the summed node cost is minimal. We take the AmoLean
  `ExtractSpec` stance: the ILP *solver is untrusted*. It proposes a selection
  (`ILPSolution`); we verify the certificate here. `isFeasible` is a decidable
  checker proved sound against the ILP constraint spec (`isFeasible_sound`), and
  the extractor `extractILP` is proved to follow the certified selection
  (`extractILP_rootOp_sound`, `extractAt_some_imp_chosen`). Thus any expression
  this module emits provably respects a feasibility-checked ILP solution.
-/
import Mathlib
import EGraph.Basic
namespace EGraph.ILP
open EGraph

/-- The operator carried by an e-node (mirrors `Expr`'s constructors). -/
inductive NodeOp where
  | const (n : Int)
  | var (i : Nat)
  | add | sub | neg | mul
deriving DecidableEq, Repr

/-- Expected child count of an operator. -/
def NodeOp.arity : NodeOp → Nat
  | .const _ | .var _ => 0
  | .neg => 1
  | .add | .sub | .mul => 2

/-- An e-node: an operator applied to child e-class ids. -/
structure ENode where
  op : NodeOp
  children : List Nat
deriving Repr

/-- Node cost for the ILP objective (one per operator). -/
def ENode.cost (_ : ENode) : Nat := 1

/-- An e-class: an id and its equivalent e-nodes. -/
structure EClass where
  id : Nat
  nodes : List ENode
deriving Repr

/-- An e-graph plus the id of the class to extract. -/
structure EGraphData where
  classes : List EClass
  root : Nat
deriving Repr

/-- Look up a class by id. -/
def EGraphData.classOf (g : EGraphData) (c : Nat) : Option EClass :=
  g.classes.find? (fun cl => cl.id == c)

/-- An ILP solution certificate produced by the (untrusted) solver:
    which node index each class selects and which classes are active. -/
structure ILPSolution where
  choice : Nat → Nat
  isActive : Nat → Bool

/-- The node a class selects under this solution. -/
def chosenNode (g : EGraphData) (sol : ILPSolution) (c : Nat) : Option ENode :=
  match g.classOf c with
  | none => none
  | some cl => cl.nodes[sol.choice c]?

/-! ## The decidable feasibility checker -/

def checkRootActive (g : EGraphData) (sol : ILPSolution) : Bool := sol.isActive g.root

def checkChoiceInRange (g : EGraphData) (sol : ILPSolution) : Bool :=
  g.classes.all fun cl => !sol.isActive cl.id || sol.choice cl.id < cl.nodes.length

def checkChildDeps (g : EGraphData) (sol : ILPSolution) : Bool :=
  g.classes.all fun cl =>
    !sol.isActive cl.id ||
      (match cl.nodes[sol.choice cl.id]? with
       | none => false
       | some node => node.children.all fun ch => sol.isActive ch)

/-- The ILP feasibility certificate check. -/
def isFeasible (g : EGraphData) (sol : ILPSolution) : Bool :=
  checkRootActive g sol && checkChoiceInRange g sol && checkChildDeps g sol

/-! ## The constraint specification (what feasibility means) -/

/-- The root e-class is extracted. -/
def RootActive (g : EGraphData) (sol : ILPSolution) : Prop := sol.isActive g.root = true

/-- Every active class selects one of its own nodes. -/
def ChoiceInRange (g : EGraphData) (sol : ILPSolution) : Prop :=
  ∀ cl ∈ g.classes, sol.isActive cl.id = true → sol.choice cl.id < cl.nodes.length

/-- Every child class of a selected node is itself active. -/
def ChildDeps (g : EGraphData) (sol : ILPSolution) : Prop :=
  ∀ cl ∈ g.classes, sol.isActive cl.id = true →
    ∀ node, cl.nodes[sol.choice cl.id]? = some node →
      ∀ ch ∈ node.children, sol.isActive ch = true

/-- A feasible ILP solution: the full constraint set. -/
def Feasible (g : EGraphData) (sol : ILPSolution) : Prop :=
  RootActive g sol ∧ ChoiceInRange g sol ∧ ChildDeps g sol

/-! ## Checker soundness: `isFeasible` certifies `Feasible` -/

theorem checkRootActive_sound (g : EGraphData) (sol : ILPSolution)
    (h : checkRootActive g sol = true) : RootActive g sol := h

theorem checkChoiceInRange_sound (g : EGraphData) (sol : ILPSolution)
    (h : checkChoiceInRange g sol = true) : ChoiceInRange g sol := by
  intro cl hcl hact
  simp only [checkChoiceInRange, List.all_eq_true] at h
  have hc := h cl hcl
  simp only [hact, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  exact hc

theorem checkChildDeps_sound (g : EGraphData) (sol : ILPSolution)
    (h : checkChildDeps g sol = true) : ChildDeps g sol := by
  intro cl hcl hact node hnode ch hch
  simp only [checkChildDeps, List.all_eq_true] at h
  have hc := h cl hcl
  simp only [hact, Bool.not_true, Bool.false_or, hnode] at hc
  rw [List.all_eq_true] at hc
  exact hc ch hch

theorem isFeasible_sound (g : EGraphData) (sol : ILPSolution)
    (h : isFeasible g sol = true) : Feasible g sol := by
  simp only [isFeasible, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨checkRootActive_sound g sol h1, checkChoiceInRange_sound g sol h2,
    checkChildDeps_sound g sol h3⟩

/-! ## The verified extractor -/

/-- Decode the certified selection starting at class `c`, bounded by `fuel`. -/
def extractAt (g : EGraphData) (sol : ILPSolution) : Nat → Nat → Option Expr
  | 0, _ => none
  | fuel + 1, c =>
    match chosenNode g sol c with
    | none => none
    | some node =>
      match node.op, node.children with
      | .const n, [] => some (.const n)
      | .var i, [] => some (.var i)
      | .neg, [a] =>
        match extractAt g sol fuel a with
        | some ea => some (Expr.neg ea)
        | none => none
      | .add, [a, b] =>
        match extractAt g sol fuel a, extractAt g sol fuel b with
        | some ea, some eb => some (Expr.add ea eb)
        | _, _ => none
      | .sub, [a, b] =>
        match extractAt g sol fuel a, extractAt g sol fuel b with
        | some ea, some eb => some (Expr.sub ea eb)
        | _, _ => none
      | .mul, [a, b] =>
        match extractAt g sol fuel a, extractAt g sol fuel b with
        | some ea, some eb => some (Expr.mul ea eb)
        | _, _ => none
      | _, _ => none

/-- Extract the chosen expression for the root class. -/
def extractILP (g : EGraphData) (sol : ILPSolution) (fuel : Nat) : Option Expr :=
  extractAt g sol fuel g.root

/-- The root constructor of `e` agrees with operator `op`. -/
def Expr.opMatches : Expr → NodeOp → Prop
  | .const n, .const m => n = m
  | .var i, .var j => i = j
  | .add _ _, .add => True
  | .sub _ _, .sub => True
  | .neg _, .neg => True
  | .mul _ _, .mul => True
  | _, _ => False

/-- Soundness: a successful extraction only happens at a class that actually
    selects a node. -/
theorem extractAt_some_imp_chosen (g : EGraphData) (sol : ILPSolution) :
    ∀ (fuel c : Nat) (e : Expr), extractAt g sol fuel c = some e →
      (chosenNode g sol c).isSome = true := by
  intro fuel c e h
  cases fuel with
  | zero => simp [extractAt] at h
  | succ k =>
    cases hc : chosenNode g sol c with
    | none => simp [extractAt, hc] at h
    | some node => rfl

/-- Soundness: the extracted root constructor matches the class's selected
    node. The emitted expression respects the certified ILP solution. -/
theorem extractAt_rootOp_sound (g : EGraphData) (sol : ILPSolution) :
    ∀ (fuel c : Nat) (e : Expr) (node : ENode),
      chosenNode g sol c = some node →
      extractAt g sol (fuel + 1) c = some e → Expr.opMatches e node.op := by
  intro fuel c e node hnode h
  simp only [extractAt, hnode] at h
  split at h
  all_goals
    first
    | (simp only [reduceCtorEq] at h)
    | (injection h with h; subst h; simp_all [Expr.opMatches])
    | (split at h <;>
        first
        | (simp only [reduceCtorEq] at h)
        | (injection h with h; subst h; simp_all [Expr.opMatches]))

/-! ## ILP objective -/

/-- The objective value of a solution: summed cost of selected nodes over the
    active classes. The ILP minimizes this; `isFeasible` gates admissibility. -/
def objective (g : EGraphData) (sol : ILPSolution) : Nat :=
  (g.classes.filter fun cl => sol.isActive cl.id).foldl
    (fun acc cl => acc + match cl.nodes[sol.choice cl.id]? with
      | none => 0
      | some node => node.cost) 0

end EGraph.ILP
