import Mathlib

namespace OMA.S_oeis_a202057

/-- A202057 consists of nonsquares whose prime factors are 1 or 2 mod 4. -/
def listed (k : ℕ) : Prop :=
  (¬ ∃ t : ℕ, t ^ 2 = k) ∧
  ∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 1 ∨ p % 4 = 2

/-- A point on an integral Mordell curve genuinely uses the quadratic
extension if one of its coordinates has a nonzero square-root coefficient. -/
def mordellExtension (k : ℕ) : Prop :=
  ∃ d : ℤ, d ≠ 0 ∧
  ∃ x y : QuadraticAlgebra ℚ (k : ℚ) 0,
    x ^ 3 - y ^ 2 = (d : QuadraticAlgebra ℚ (k : ℚ) 0) ∧
    (x.im ≠ 0 ∨ y.im ≠ 0)

/-- The conjectured characterization of quadratic extensions. -/
theorem main : ∀ k : ℕ, 0 < k → (¬ ∃ t : ℕ, t ^ 2 = k) →
    (mordellExtension k ↔ listed k) := by
  sorry

end OMA.S_oeis_a202057
