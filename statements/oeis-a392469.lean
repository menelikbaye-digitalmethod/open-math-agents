import Mathlib

/-!
# OEIS A392469: a logarithmic bound at Erdős–Straus records

[Source](https://oeis.org/A392469)

For a prime `p`, consider the least positive multiplier `k` such that
one denominator in an Erdős–Straus decomposition of `4 / p` equals `k * p`.
The conjecture asserts that `k / log p` stays bounded at the primes
that set strict records for this least multiplier.
-/

namespace OMA.S_oeis_a392469

/-- A decomposition whose middle denominator is `k * p`. -/
def HasDecomposition (p k : ℕ) : Prop :=
  0 < k ∧ ∃ x z : ℕ, 0 < x ∧ 0 < z ∧
    (4 : ℚ) / p = 1 / x + 1 / ((k : ℚ) * p) + 1 / z

/-- The multiplier is least for this prime, and a smaller multiplier has
already sufficed at each smaller prime. The initial value 1 is omitted. -/
def IsRecord (p k : ℕ) : Prop :=
  p.Prime ∧ 2 ≤ k ∧ HasDecomposition p k ∧
    (∀ j < k, ¬ HasDecomposition p j) ∧
    ∀ q < p, q.Prime → ∃ j < k, HasDecomposition q j

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ p k : ℕ, IsRecord p k → (k : ℝ) ≤ C * Real.log p := by
  sorry

end OMA.S_oeis_a392469
