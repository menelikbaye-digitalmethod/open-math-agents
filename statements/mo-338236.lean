import Mathlib

namespace OMA.S_mo_338236

open Filter

private noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- MathOverflow 338236 (https://mathoverflow.net/questions/338236/).
Both conjectures about the sequence of primes, with the finite product
starting at index 1 and the alternating series starting at index 2. -/
theorem main :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (∏ j ∈ Finset.range N,
        (1 + (primeAt (j + 2) : ℝ) ^ (j + 1) /
          (primeAt (j + 1) : ℝ) ^ (j + 2))) ≤ C * (N : ℝ) * Real.log (N : ℝ)) ∧
    Summable (fun j : ℕ =>
      let n := j + 2
      (-1 : ℝ) ^ n * (n : ℝ) *
        ((primeAt (n - 1) : ℝ) ^ (-(n : ℝ) / ((n - 1 : ℕ) : ℝ)))) := by
  sorry

end OMA.S_mo_338236
