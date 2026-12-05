import Mathlib

/-!
# Proving a particular "Abel type" identity

Source: https://mathoverflow.net/questions/275365
Credit: @yhay81

The asker states the following identity, for `n, ℓ ≥ 0`, and reports checking it by computer
for small values:
`(n - 2ℓ + 1)^(n-1) * C(n, ℓ-1) = (1/2) * ∑_{n₁+n₂=n-1} [ (n₁+1)^(n₁-1) (n₂-2ℓ+1)^n₂ C(n₂, ℓ-1)
  + ℓ * ∑_{ℓ₁+ℓ₂=ℓ, ℓ₁,ℓ₂ ≥ 1} (n₁-2ℓ₁+1)^n₁ C(n₁, ℓ₁-1) (1/ℓ₁) (n₂-2ℓ₂+1)^n₂ C(n₂, ℓ₂-1) (1/ℓ₂)
  + (n₂+1)^(n₂-1) (n₁-2ℓ+1)^n₁ C(n₁, ℓ-1) ]`,
where `n₁, n₂` are nonnegative and `ℓ₁, ℓ₂` positive integers.

Stated here: this identity, exactly as written in the question, for all `n ≥ 1` and `ℓ ≥ 1`
(over `ℚ`, with `0^0 = 1`; the negative exponent `n₁ - 1 = -1` only occurs with base `1`).
The cases `n = 0` or `ℓ = 0`, where the exponent `n - 1` or the binomial index `ℓ - 1` is
negative, are left out; this only weakens the claim.

A comment on the answer tabulates LHS - RHS and finds it nonzero, and the asker replies that a
factor `C(n-1, n₁)` was omitted after the first summation. The corrected identity is not stated.
-/

namespace OMA.S_mo_275365

/-- The identity as written in the question, for `n ≥ 1` and `ℓ ≥ 1`. The outer sum runs over
`n₁ + n₂ = n - 1` with `n₁ = k`, `n₂ = n - 1 - k`, and the inner sum over `ℓ₁ + ℓ₂ = ℓ` with
`ℓ₁ = a`, `ℓ₂ = ℓ - a` and `ℓ₁, ℓ₂ ≥ 1`. -/
theorem main : ∀ n ℓ : ℕ, 1 ≤ n → 1 ≤ ℓ →
    ((n : ℚ) - 2 * ℓ + 1) ^ (n - 1) * (n.choose (ℓ - 1) : ℚ) =
      (1 / 2) * ∑ k ∈ Finset.range n,
        (((k : ℚ) + 1) ^ ((k : ℤ) - 1) * (((n - 1 - k : ℕ) : ℚ) - 2 * ℓ + 1) ^ (n - 1 - k) *
            ((n - 1 - k).choose (ℓ - 1) : ℚ) +
          (ℓ : ℚ) * ∑ a ∈ Finset.Icc 1 (ℓ - 1),
            ((k : ℚ) - 2 * a + 1) ^ k * (k.choose (a - 1) : ℚ) * (1 / (a : ℚ)) *
              ((((n - 1 - k : ℕ) : ℚ) - 2 * ((ℓ - a : ℕ) : ℚ) + 1) ^ (n - 1 - k) *
                ((n - 1 - k).choose (ℓ - a - 1) : ℚ) * (1 / ((ℓ - a : ℕ) : ℚ))) +
          ((((n - 1 - k : ℕ) : ℚ) + 1) ^ (((n - 1 - k : ℕ) : ℤ) - 1) *
            ((k : ℚ) - 2 * ℓ + 1) ^ k * (k.choose (ℓ - 1) : ℚ))) := by
  sorry

end OMA.S_mo_275365
