import Mathlib

namespace OMA.S_mo_497381

def valuationDist {L : Type} [SemilatticeInf L] (μ : L → ℝ) (x y : L) : ℝ :=
  μ x + μ y - 2 * μ (x ⊓ y)

/-- A monotone valuation on a meet semilattice induces a metric exactly when
it is strictly monotone and satisfies the indicated inequality on every pair
with a common upper bound. For a lattice valuation, the inequality follows
from modularity and monotonicity. -/
theorem main :
    ∀ (L : Type) [SemilatticeInf L] (μ : L → ℝ),
      (∀ x, 0 ≤ μ x) → Monotone μ → (
      ((∀ x y, 0 ≤ valuationDist μ x y) ∧
       (∀ x y, valuationDist μ x y = valuationDist μ y x) ∧
       (∀ x y, valuationDist μ x y = 0 ↔ x = y) ∧
       (∀ x y z, valuationDist μ x z ≤ valuationDist μ x y + valuationDist μ y z)) ↔
      StrictMono μ ∧
        (∀ a b c, a ≤ c → b ≤ c → μ a + μ b ≤ μ c + μ (a ⊓ b))) := by
  sorry

end OMA.S_mo_497381
