import Mathlib

/-!
# OEIS A302174: smallest x with x^n + y^(n+1) = z^(n+2)

Source: https://oeis.org/A302174

Credit: @max-otc

Claim: for n > 4, a(n) equals the upper limit 2^((n+1)^2/2) when n is odd, and 2^(n(n+1)/2) * 3^(n+2) when n is even.
Conventions: offset 0, and x, y, z are positive integers. a(n) is the infimum of the set of valid x, which is nonempty.
The claim is the site's conjecture ('We may conjecture that, for n > 4, a(n) is given by these upper limits').
-/

namespace OMA.S_oeis_a302174

/-- `a n` is the smallest positive `x` such that `x^n + y^(n+1) = z^(n+2)` has a solution with `y, z ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ n + y ^ (n + 1) = z ^ (n + 2)}

theorem main : ∀ n : ℕ, 4 < n →
    a n = if n % 2 = 1 then 2 ^ ((n + 1) ^ 2 / 2)
          else 2 ^ (n * (n + 1) / 2) * 3 ^ (n + 2) := by
  sorry

end OMA.S_oeis_a302174
