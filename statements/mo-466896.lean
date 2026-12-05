import Mathlib

/-!
# AT-free comparability graphs and two-dimensional posets

Source: https://mathoverflow.net/questions/466896
Credit: @marcusbuffett

Question (MathOverflow 466896, 2024). If the comparability graph of a finite poset contains an
asteroidal triple, the poset has dimension at least 3. The asker asks whether the converse
holds: if the comparability graph of a finite poset contains no asteroidal triple, is the poset
2-dimensional?

`main` states the affirmative answer.

Conventions:
* A finite poset is a finite type `α` with a relation `r` satisfying `IsPartialOrder α r`
  (reflexive, transitive, antisymmetric).
* Its comparability graph joins two distinct elements when they are comparable under `r`.
* Three vertices `a, b, c` of a graph form an asteroidal triple when they are pairwise
  distinct and pairwise non-adjacent, and every two of them are joined by a walk avoiding the
  third vertex and all of its neighbours.
* A poset is 2-dimensional (has dimension at most 2) when `r` is the intersection of two
  linear orders on `α`.
-/

namespace OMA.S_mo_466896

/-- The comparability graph of a relation `r`: distinct `x, y` are adjacent when `r x y` or
`r y x`. -/
def comparabilityGraph {α : Type} (r : α → α → Prop) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (r x y ∨ r y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `a, b, c` form an asteroidal triple of `G`: they are pairwise distinct and pairwise
non-adjacent, and each two of them are joined by a walk whose vertices avoid the third vertex
and its neighbourhood. -/
def IsAsteroidalTriple {α : Type} (G : SimpleGraph α) (a b c : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
    (∃ p : G.Walk a b, ∀ v ∈ p.support, v ≠ c ∧ ¬ G.Adj v c) ∧
    (∃ p : G.Walk a c, ∀ v ∈ p.support, v ≠ b ∧ ¬ G.Adj v b) ∧
    (∃ p : G.Walk b c, ∀ v ∈ p.support, v ≠ a ∧ ¬ G.Adj v a)

/-- The partial order `r` has dimension at most 2: it is the intersection of two linear
orders. -/
def DimAtMostTwo {α : Type} (r : α → α → Prop) : Prop :=
  ∃ l₁ l₂ : α → α → Prop, IsLinearOrder α l₁ ∧ IsLinearOrder α l₂ ∧
    ∀ x y, r x y ↔ l₁ x y ∧ l₂ x y

/-- A finite poset whose comparability graph has no asteroidal triple is 2-dimensional. -/
theorem main : ∀ (α : Type) [Fintype α] (r : α → α → Prop), IsPartialOrder α r →
    (∀ a b c : α, ¬ IsAsteroidalTriple (comparabilityGraph r) a b c) → DimAtMostTwo r := by
  sorry

end OMA.S_mo_466896
