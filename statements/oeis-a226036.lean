import Mathlib

/-!
# OEIS A226036

Let `abc...` be the decimal expansion of `n`, and let `f(n) = a^a + b^b + c^c + ...`
(with `0^0 = 1`, OEIS A045503). `a(n)` is the number of iterations of `n -> f(n)`
needed to reach the last number of the cycle.

OEIS conjecture:
> We take 0^0 = 1.
> It is conjectured that the trajectory for every number converges to a single number.
-/

namespace OMA.S_oeis_a226036

/-- Sum of `d^d` over the base-10 digits `d` of `n` (taking `0^0 = 1`, OEIS A045503).
For `n = 0`, its single base-10 digit is `0`, so `digitSelfPowSum 0 = 0^0 = 1`. -/
def digitSelfPowSum (n : ℕ) : ℕ :=
  if n = 0 then 1
  else ((Nat.digits 10 n).map fun d => d ^ d).sum

/-- OEIS A226036 conjecture: for every `n : ℕ`, the iterated trajectory `k ↦ digitSelfPowSum^[k] n`
eventually converges to a single number (i.e., is eventually constant). -/
theorem main :
    ∀ n : ℕ, ∃ c N : ℕ, ∀ k ≥ N, digitSelfPowSum^[k] n = c := by
  sorry

end OMA.S_oeis_a226036
