import Mathlib

/-! Ioannis Souldatos, [When does Aut(M) preserve a linear order?](https://mathoverflow.net/q/79644), asks for necessary and/or sufficient conditions for the automorphism group of a countable ultrahomogeneous structure to preserve an order on ℕ. We give a finite restriction criterion for the given permutation action; hence no ultrahomogeneity hypothesis is needed. The finite orders need not agree with one another. Source comments note a necessary periodic-point obstruction. For context, Kechris–Pestov–Todorcevic, arXiv:math/0305241, §4 (Prop. 4.3), discuss the compact space of orders and extreme amenability, a sufficient condition. No first-order definability of the order or computational complexity is asserted. -/
namespace OMA.S_mo_79644

/-- Irreflexivity, transitivity and comparability of distinct elements. -/
def StrictOrder {α : Type} (r : α → α → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ (∀ x y, x ≠ y → r x y ∨ r y x)

/-- Within the finite window, pairs in the same G-orbit must have the same comparison. -/
def Window (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : Prop :=
  ∃ r : Fin n → Fin n → Prop, StrictOrder r ∧ ∀ (g : G) (a b c d : Fin n),
    (g.val a = c) → (g.val b = d) → (r a b ↔ r c d)

/-- Necessary and sufficient local condition for a countable permutation action to preserve a strict total order. -/
theorem main : ∀ G : Subgroup (Equiv.Perm ℕ),
    (∃ r : ℕ → ℕ → Prop, StrictOrder r ∧
      ∀ (g : G) x y, r x y ↔ r (g.val x) (g.val y)) ↔ ∀ n, Window G n := by sorry

end OMA.S_mo_79644
