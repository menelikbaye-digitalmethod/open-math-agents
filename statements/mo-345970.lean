import Mathlib

open scoped BigOperators

namespace OMA.S_mo_345970

/-- The binomial mass function with parameters `n` and `p`, as a real-valued function on `ℕ`. -/
def binomPMF (n : ℕ) (p : ℝ) : ℕ → ℝ :=
  fun k => if k ≤ n then (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0

/-- The Bernoulli(1/2) mass function on `ℕ`, supported on `{0,1}`. -/
noncomputable def bernoulliHalf : ℕ → ℝ :=
  fun k => if k = 0 then 1 / 2 else if k = 1 then 1 / 2 else 0

/-- The Bernoulli(1/2) pair gives a nontrivial example: the sum has law Binomial(2,1/2)
and the product has law Binomial(1,1/4). -/
theorem main :
    (∀ k : ℕ,
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
        if i + j = k then bernoulliHalf i * bernoulliHalf j else 0)
        = binomPMF 2 (1 / 2) k) ∧
    (∀ k : ℕ,
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
        if i * j = k then bernoulliHalf i * bernoulliHalf j else 0)
        = binomPMF 1 (1 / 4) k) ∧
    (∑' k : ℕ, bernoulliHalf k = 1) ∧
    (∀ k : ℕ, 0 ≤ bernoulliHalf k) ∧
    (bernoulliHalf 0 = 1 / 2 ∧ bernoulliHalf 1 = 1 / 2) ∧
    (binomPMF 1 (1 / 2) = bernoulliHalf) := by
  sorry

end OMA.S_mo_345970
