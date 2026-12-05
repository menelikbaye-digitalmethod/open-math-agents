import Mathlib

open Filter Function
open scoped Topology

namespace OMA.S_mo_496514

/-- A finite rooted tree represented by a parent map which fixes its root. -/
structure RootedTree where
  size : ℕ
  root : Fin size
  parent : Fin size → Fin size
  root_parent : parent root = root
  reaches_root : ∀ v, ∃ k : ℕ, (parent^[k]) v = root

def children (T : RootedTree) (v : Fin T.size) : Set (Fin T.size) :=
  {w | w ≠ T.root ∧ T.parent w = v}

def HasLeaves (T : RootedTree) (n : ℕ) : Prop :=
  (∀ v, (children T v).ncard ≠ 1) ∧ {v | (children T v).ncard = 0}.ncard = n

def SameShape (S T : RootedTree) : Prop :=
  ∃ e : Fin S.size ≃ Fin T.size, e S.root = T.root ∧
    ∀ w, e (S.parent w) = T.parent (e w)

/-- The descendants of `v`, including `v` itself. -/
def descendants (T : RootedTree) (v : Fin T.size) : Set (Fin T.size) :=
  {w | ∃ k : ℕ, (T.parent^[k]) w = v}

/-- A copy of `K` rooted at `v` and containing all of its descendants. -/
def HasFringe (T K : RootedTree) : Prop :=
  ∃ v : Fin T.size, ∃ e : Fin K.size ≃ ↥(descendants T v),
    (e K.root).val = v ∧ ∀ w, w ≠ K.root → (e (K.parent w)).val = T.parent (e w).val

/-- Tree shapes disregard labels and have no order on the children. -/
abbrev Shape := Quot SameShape

def allShapes (n : ℕ) : Set Shape :=
  {s | ∃ T : RootedTree, HasLeaves T n ∧ Quot.mk SameShape T = s}

def shapesContaining (n : ℕ) (K : RootedTree) : Set Shape :=
  {s | ∃ T : RootedTree, HasLeaves T n ∧ Quot.mk SameShape T = s ∧ HasFringe T K}

/-- A fixed permitted fringe tree appears in almost all permitted shapes. -/
theorem main : ∀ (K : RootedTree) (m : ℕ), 2 ≤ m → HasLeaves K m →
    Tendsto (fun n : ℕ => ((shapesContaining n K).ncard : ℝ) / (allShapes n).ncard)
      atTop (𝓝 1) := by
  sorry

end OMA.S_mo_496514
