import Mathlib

/-!
# OEIS A161846: `(prime((n+1)²) - prime(n²)) / prime(n)`

Source: https://oeis.org/A161846
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the numerator of the ratio `(prime((n+1)²) - prime(n²)) / prime(n)` (offset 1; the
first fractions are `5/2, 16/3, 6/1, 44/7, 54/11, …`, with denominators A161847). The entry
states the conjecture: the sequence of fractions `(prime((n+1)²) - prime(n²)) / prime(n)`
converges to `4` (there are several heuristic demonstrations but no proofs).

Conventions:
* `prime(m)` is the `m`-th prime, `Nat.nth Nat.Prime (m - 1)`, so `prime(1) = 2`; the index `n`
  runs over `n ≥ 1` and the limit is over `n → ∞`, taken of the real quotient.
-/

namespace OMA.S_oeis_a161846

open Filter Topology

/-- The `m`-th prime, with `prime 1 = 2`. -/
noncomputable def prime (m : ℕ) : ℕ :=
  Nat.nth Nat.Prime (m - 1)

/-- The fraction `(prime((n+1)²) - prime(n²)) / prime(n)`, as a real number. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  ((prime ((n + 1) ^ 2) : ℝ) - prime (n ^ 2)) / prime n

/-- The conjecture stated in the entry: the fractions converge to `4`. -/
theorem main : Tendsto ratio atTop (𝓝 4) := by
  sorry

end OMA.S_oeis_a161846
