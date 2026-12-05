import Mathlib

/-!
# Certain type of egyptian fraction that is never an integer

Source: https://mathoverflow.net/questions/152288
Credit: @JeremyDevs

Question (MathOverflow 152288, 2013). The harmonic numbers `H_n` (`n ≥ 2`) and the sums
`∑_{k=1}^n 1/(2k-1)` (`n > 1`) are never integers. Problem: show that
`∑_{j=1}^{n} 1/(k + m j)` is never an integer for positive integers `n, m, k`. (According to
the asker this was proved by Erdős in the 1930s; the question asks how.)

`main` states the problem.

Conventions:
* The sum is a rational number; `is never an integer` means that it is not the cast of any
  integer.
-/

namespace OMA.S_mo_152288

/-- `∑_{j=1}^n 1/(k + m j)` is never an integer for positive integers `n, m, k`. -/
theorem main : ∀ n m k : ℕ, 0 < n → 0 < m → 0 < k →
    ¬ ∃ z : ℤ, ∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) + (m : ℚ) * (j : ℚ)) = (z : ℚ) := by
  sorry

end OMA.S_mo_152288
