import Mathlib

/-!
# Approximation gain for cubic roots
Müller and Taktikos, arXiv:2601.11376, Definition 2.6 and Theorems 2.7–2.8.
For a resulting equation the upper ABC entry is the larger of the two cubes
with their coefficients. Taking the absolute difference makes the gain
independent of the sign convention for the remainder.
-/

namespace OMA.S_arxiv_2601_11376

noncomputable def gain (k p q : ℕ) : ℝ :=
  Real.log (max (p ^ 3) (k * q ^ 3) : ℕ) /
    Real.log (Nat.dist (p ^ 3) (k * q ^ 3) * q * k * p : ℕ)

theorem main : ∀ k p q n : ℕ, 2 ≤ k → 0 < p → 0 < q → Nat.Coprime p q →
    (GenContFract.of ((k : ℝ) ^ (1 / 3 : ℝ))).convs n = (p : ℝ) / q →
    p ^ 3 ≠ k * q ^ 3 → gain k p q < 3 / 2 := by sorry

end OMA.S_arxiv_2601_11376
