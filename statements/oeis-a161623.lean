import Mathlib

/-!
# A161623: Greatest k for which the Andrica-like conjectural inequalities, prime(k+1)-prime(k)-(1/n)*sqrt(prime(k)) < 0, appear to fail, base

Source: https://oeis.org/A161623
Credit: @stoyanov-x

The OEIS indices start at `prime(1) = 2`, so `prime k` below is
`Nat.nth Nat.Prime (k - 1)`. The source conjectures that for every positive
`n`, the strict inequality

`prime(k+1) - prime(k) < sqrt(prime(k)) / n`

holds for all sufficiently large `k`. The listed sequence gives the greatest
empirically observed failures, but its exact values are data; the conjectural
assertion is the existence of a threshold for each `n`.
-/

namespace OMA.S_oeis_a161623

/-- The `k`th prime, with the OEIS indexing `prime(1) = 2`. -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ K : ℕ, ∀ k : ℕ, K < k →
        (prime (k + 1) : ℝ) - prime k < Real.sqrt (prime k) / n := by
  sorry

end OMA.S_oeis_a161623
