import Mathlib

/-!
# A136612: a prime-gap sum

Source: https://oeis.org/A136612

With `p n = Nat.nth Nat.Prime n`, the sequence is
`a n = p (n+3) + p (n+1) - p (n+2) - p n`.
The OEIS entry conjectures the asymptotic bound `a(n) << log(n)^2`.
The statement below expands the Vinogradov notation into an eventual
linear bound in `log(n)^2`.
-/

namespace OMA.S_oeis_a136612

/-- The sum of two consecutive prime gaps in the OEIS indexing. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 3) + Nat.nth Nat.Prime (n + 1) -
    Nat.nth Nat.Prime (n + 2) - Nat.nth Nat.Prime n

/-- The conjectured `a(n) << log(n)^2` asymptotic. -/
theorem main : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    (a n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 := by
  sorry

end OMA.S_oeis_a136612
