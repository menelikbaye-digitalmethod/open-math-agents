import Mathlib

/-!
# OEIS A211200: indices of records in A207709 are noncomposite

Source: https://oeis.org/A211200
Credit: @max-otc

Claim: every index k that is a (strict) record position of A207709 is noncomposite, i.e. k = 1 or k is prime.
Conventions: offset 1; A207709(n) = floor((H(n) + exp(H(n)) * log(H(n))) / sigma(n)) with real arithmetic.
Record index: k ≥ 1 with A207709(j) < A207709(k) for all 1 ≤ j < k (so k = 1 is a record).
-/

namespace OMA.S_oeis_a211200

/-- Harmonic number H(n) = sum_{i=1..n} 1/i as a real number. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ)

/-- A207709(n) = floor((H(n) + exp(H(n)) * log(H(n))) / sigma(n)). -/
noncomputable def f (n : ℕ) : ℕ :=
  ⌊(H n + Real.exp (H n) * Real.log (H n)) / ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ)⌋₊

/-- Indices of (strict) records of A207709, i.e. the terms of A211200. -/
def IsRecordIndex (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → f j < f k

theorem main : ∀ k : ℕ, IsRecordIndex k → k = 1 ∨ k.Prime := by
  sorry

end OMA.S_oeis_a211200
