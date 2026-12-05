import Mathlib

namespace OMA.S_oeis_a320410

/-- Complete quotients of the simple continued fraction of x. -/
noncomputable def complete (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => (complete x n - (⌊complete x n⌋ : ℤ))⁻¹

noncomputable def quotientAt (x : ℝ) (n : ℕ) : ℤ := ⌊complete x n⌋

/-- The proposed formula for the quotientAt quotients of a constant whose
continued fraction has all its quotientAt quotients multiplied by six
when the constant itself is multiplied by four. -/
theorem main : ∃ t : ℝ,
    (∀ n, quotientAt (4 * t) n = 6 * quotientAt t n) ∧
    (∀ k n : ℕ, 0 < k → n % 2 ^ (k + 3) = 2 ^ (k + 2) →
      quotientAt t n = 5 * 24 ^ k) ∧
    (∀ n : ℕ, (¬ ∃ k : ℕ, 0 < k ∧ n % 2 ^ (k + 3) = 2 ^ (k + 2)) →
      quotientAt t n = 1) := by
  sorry

end OMA.S_oeis_a320410
