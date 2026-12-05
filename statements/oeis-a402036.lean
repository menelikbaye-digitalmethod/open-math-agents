import Mathlib

/-!
# OEIS A402036: preperiod under Chowla's function

Source: https://oeis.org/A402036
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the preperiod of `n` under Chowla's function (A048050), or `-1` if `n` is not eventually
periodic (offset 1: `1, 1, 1, 2, 1, 2, 1, 3, 2, 2, …`). Chowla's function `c(n)` is the sum of
the divisors of `n` other than `1` and `n`; `0` is treated as a fixed point, so reaching `0` ends
the orbit (e.g. `4 → 2 → 0`, `a(4) = 2`; `92 → 75 → 48 → 75`, `a(92) = 1`). The entry states the
conjecture: `a(n) ≥ 0` for all `n ≥ 1` (verified through `10^8`).

Conventions:
* `c(n) = Σ_{d ∣ n, 1 < d < n} d`, so `c(1) = c(p) = 0` for primes `p`; with Mathlib's
  conventions also `c(0) = 0`, making `0` the fixed point of the entry.
* `a(n) ≥ 0` means that the orbit of `n` is eventually periodic: `c^[i+p] n = c^[i] n` for some
  `i` and some period `p ≥ 1`.
-/

namespace OMA.S_oeis_a402036

/-- Chowla's function A048050: the sum of the divisors of `n` other than `1` and `n`. -/
def chowla (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors.filter (1 < ·), d

/-- The conjecture stated in the entry: every orbit of Chowla's function, from `n ≥ 1`, is
eventually periodic. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n := by
  sorry

end OMA.S_oeis_a402036
