import Mathlib

/-!
MathOverflow 449447, Lower bound for coercive polynomials, II.
https://mathoverflow.net/questions/449447
Credit: @marcusbuffett

Coercivity is expressed using the maximum absolute coordinate. For a positive
slope and a nonempty finite coordinate set, the minimum-coordinate lower bound
is equivalent to the existence of a coordinate satisfying the strict bound.
-/

namespace OMA.S_mo_449447

theorem main : ∀ (n : ℕ), 0 < n → ∀ P : MvPolynomial (Fin n) ℝ,
    (∀ b : ℝ, ∃ R : ℝ, ∀ x : Fin n → ℝ,
      (∃ i, R ≤ |x i|) → b ≤ MvPolynomial.eval x P) →
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℝ, ∀ x : Fin n → ℝ,
      ∃ i, c * |x i| - b < MvPolynomial.eval x P := by sorry

end OMA.S_mo_449447
