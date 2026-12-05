import Mathlib

/-!
# A330777: numbers k such that k and Lucas(k) have the same number of divisors

Source: https://oeis.org/A330777
Credit: @jarrettbranch

A330777 lists the numbers `k` such that `k` and the Lucas number `Lucas(k)` have the same number of
divisors: `1, 2, 5, 7, 10, 11, 13, 14, 17, 19, 24, ...`. The entry records:
*Conjecture: all terms are of the form 2^k*p for k >= 0 and p prime.*

Conventions:
* The Lucas numbers are `L(0) = 2`, `L(1) = 1`, `L(n+2) = L(n+1) + L(n)` (A000032). The number of
  divisors is `(Nat.divisors n).card`.
* The first term `1` (`d(1) = d(L(1)) = 1`) is not of the form `2^j * p`. The conjecture is about
  the terms after it, so `main` states it for terms `k ≥ 2`. All the other listed terms fit, e.g.
  `24 = 2^3 * 3` and `40 = 2^3 * 5`.
-/

namespace OMA.S_oeis_a330777

/-- The Lucas numbers: `L(0) = 2`, `L(1) = 1`, `L(n+2) = L(n+1) + L(n)`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- The terms of A330777: `k ≥ 1` with as many divisors as `Lucas(k)`. -/
def terms : Set ℕ := {k | 1 ≤ k ∧ (Nat.divisors k).card = (Nat.divisors (lucas k)).card}

/-- OEIS A330777 conjecture: every term `k ≥ 2` is of the form `2^j * p` with `p` prime. -/
theorem main : ∀ k ∈ terms, 2 ≤ k → ∃ j p : ℕ, p.Prime ∧ k = 2 ^ j * p := by
  sorry

end OMA.S_oeis_a330777
