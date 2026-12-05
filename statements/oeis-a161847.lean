import Mathlib

/-!
# A161847: Denominator of the ratio (prime((n+1)^2) - prime(n^2))/prime(n)

Source: https://oeis.org/A161847
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The first few fractions `(prime((n+1)^2) - prime(n^2))/prime(n)`, `n ≥ 1`, are
5/2, 16/3, 6/1, 44/7, 54/11, ... (numerators A161846, denominators A161847).

Conjecture (OEIS comment): the sequence `(prime((n+1)^2) - prime(n^2))/prime(n)` converges to 4.

Formalization note: `prime(k)` is the `k`-th prime with `prime(1) = 2`, i.e.
`Nat.nth Nat.Prime (k - 1)`; the ratio is taken in the reals.
-/

namespace OMA.S_oeis_a161847

/-- The `k`-th prime, `prime(1) = 2`. -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- `(prime((n+1)^2) - prime(n^2))/prime(n) → 4`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => ((prime ((n + 1) ^ 2) : ℝ) - (prime (n ^ 2) : ℝ)) / (prime n : ℝ))
      Filter.atTop (nhds 4) := by
  sorry

end OMA.S_oeis_a161847
