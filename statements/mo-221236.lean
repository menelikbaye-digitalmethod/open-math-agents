import Mathlib

/-!
# The cofinality of $(\mathbb{N}^\kappa,\le)$ for uncountable $\kappa$?

Source: https://mathoverflow.net/questions/221236
Credit: @bry789123-star

For an infinite cardinal kappa the post puts f(kappa) := cof(N^kappa, <=), the least
cardinality of a cofinal family in the set of all functions kappa -> N with the pointwise
order, and lists as a basic fact that kappa < f(kappa) (by diagonalisation).
That basic fact is what is stated here; `Order.cof` is Mathlib's cofinality of a preorder
(least cardinality of a cofinal subset) and `kappa -> Nat` carries the pointwise order.
The post's own question, for which kappa the value f(kappa) can be evaluated in ZFC, is
not stated here.
-/

namespace OMA.S_mo_221236

theorem main : ∀ (κ : Type*) [Infinite κ], Cardinal.mk κ < Order.cof (κ → ℕ) := by
  sorry

end OMA.S_mo_221236
