import Mathlib

/-!
# OEIS A306036

`a(n)` is the period of the decimal expansion of `1 / (100^n - 10^n - 1)` (for `n >= 1`).

Conjecture (OEIS A306036):
'It appears that when Fibonacci numbers are written in base 10 diagonally (from top left to
bottom right) such that each lower number is n digits farther to the right than its neighbor
above, and the columns of digits are summed, the resulting total digit string recurs after
a(n) digits.'

Equivalently, the real number `fibDiagSum n = Sum_{k >= 1} F_k * 10^(-n * k)` has a purely
periodic decimal expansion whose minimal period equals `a(n)`.
-/

namespace OMA.S_oeis_a306036

/-- The `(j + 1)`-st decimal digit after the decimal point of a nonnegative real number `x`. -/
noncomputable def decDigit (x : ℝ) (j : ℕ) : ℕ :=
  ⌊(10 : ℝ) ^ (j + 1) * x⌋₊ % 10

/-- The minimal positive period of the decimal digit sequence `j ↦ decDigit x j`. -/
noncomputable def decPeriod (x : ℝ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∀ j : ℕ, decDigit x (j + p) = decDigit x j}

/-- OEIS A306036: the period of the decimal expansion of `1 / (100^n - 10^n - 1)`. -/
noncomputable def a306036 (n : ℕ) : ℕ :=
  decPeriod ((1 : ℝ) / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ))

/-- The real number obtained by writing the Fibonacci numbers `F_1, F_2, ...` diagonally in
base 10, shifting each successive Fibonacci number `n` decimal digits to the right, and
summing the columns: `Sum_{k >= 0} F_{k + 1} / 10^(n * (k + 1))`. -/
noncomputable def fibDiagSum (n : ℕ) : ℝ :=
  ∑' k : ℕ, (Nat.fib (k + 1) : ℝ) / ((10 : ℝ) ^ (n * (k + 1)))

/-- OEIS A306036 conjecture: For every `n >= 1`, the decimal digit string of `fibDiagSum n`
recurs with minimal period `a306036 n > 0`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      0 < a306036 n ∧
      decPeriod (fibDiagSum n) = a306036 n ∧
      (∀ j : ℕ, decDigit (fibDiagSum n) (j + a306036 n) = decDigit (fibDiagSum n) j) := by
  sorry

end OMA.S_oeis_a306036
