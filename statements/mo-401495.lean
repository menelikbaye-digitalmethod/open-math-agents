import Mathlib

/-!
# Dimension of the cartesian product of a poset and a chain

Source: https://mathoverflow.net/questions/401495
Credit: Sudharsan Rajendiran

Question (MathOverflow 401495): let P be a finite poset and write n for the n-element chain.
If 1 < m < n, is the dimension of P × m equal to the dimension of P × n?
The only answer observes that both dimensions lie in {dim P, dim P + 1} and conjectures that
they are always equal; we state the affirmative direction suggested there.

Formalization conventions:
* The n-element chain is `Fin n` with its usual order; `P × Fin m` carries the componentwise
  (product) order, which is the default order on `Prod` in Mathlib.
* The (Dushnik-Miller) order dimension is expressed through the Ore characterisation: the least
  k such that the poset order-embeds into a product of k chains, here `Fin k → ℕ` with the
  pointwise order. For posets with two comparable distinct elements (as P × Fin m with m ≥ 2 and
  P nonempty) this agrees with the least size of a realizer; for empty P both sides are 0.
-/

namespace OMA.S_mo_401495

/-- Order dimension: the least `k` such that `α` order-embeds into `Fin k → ℕ` (pointwise order). -/
noncomputable def orderDim (α : Type) [PartialOrder α] : ℕ :=
  sInf {k : ℕ | Nonempty (α ↪o (Fin k → ℕ))}

theorem main :
    ∀ (P : Type) [PartialOrder P] [Fintype P] (m n : ℕ), 1 < m → m < n →
      orderDim (P × Fin m) = orderDim (P × Fin n) := by
  sorry

end OMA.S_mo_401495
