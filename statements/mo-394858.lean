import Mathlib

/-! Source: https://mathoverflow.net/questions/394858 -/

namespace OMA.S_mo_394858

/-- Is there a finite set of simultaneous rational approximants at the stated exponent for every rationally independent tuple of real algebraic numbers, with the independence hypothesis as written in the question? -/
theorem main : ∀ (n : ℕ), 0 < n →
  ∀ (a : Fin n → ℝ) (ε : ℝ), LinearIndependent ℚ a →
  (∀ i, IsAlgebraic ℚ (a i)) → 0 < ε →
  {r : Fin n → ℚ | ∃ (q : ℕ) (z : Fin n → ℤ), 0 < q ∧
    ∀ i, (r i : ℝ) = (z i : ℝ) / (q : ℝ) ∧
      |a i - (r i : ℝ)| ≤ 1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)}.Finite := by sorry

end OMA.S_mo_394858
