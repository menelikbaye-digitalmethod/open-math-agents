import Mathlib

/-!
# OEIS A118076

Numbers `n` such that `n` divides `sigma_(2^k)(n)`, the sum of the `2^k`-th powers of the
divisors of `n`, for all `k > 0`.

Offset: `1, 2`
DATA: `1, 84, 435708, 986076, 1441188, 6066396, 18735444, 78863148`

Conjecture (OEIS A118076 comment):
Although these numbers have been tested up to `k = 20`, it is conjectured that `n` divides
`sigma_(2^k)(n)` for all `k > 0`.
-/

namespace OMA.S_oeis_a118076

/-- Sum of `m`-th powers of positive divisors of `n`, i.e. `σ_m(n)`. -/
def sigmaPow (m n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d ^ m

/-- The eight listed terms of OEIS A118076. -/
def a118076Terms : List ℕ :=
  [1, 84, 435708, 986076, 1441188, 6066396, 18735444, 78863148]

theorem main :
    ∀ n ∈ a118076Terms, ∀ k : ℕ, 1 ≤ k → n ∣ sigmaPow (2 ^ k) n := by
  sorry

end OMA.S_oeis_a118076
