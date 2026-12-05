import Mathlib

/-!
# OEIS A351494: least prime p with n*(p+1)+1 the square of a prime

Source: https://oeis.org/A351494
Credit: @max-otc

Claim: every n with a(n) = 0 has n+1 a perfect square. When n+1 = r^2, any valid q satisfies q <= r+n, so a(n) = 0 follows from a finite check. 'Arises in this way' is therefore read as 'n+1 is a square'.
Conventions: offset 1, so n ≥ 1. a(n) is the least prime p such that n*(p+1)+1 = q^2 for some prime q, and 0 if there is none (sInf of the empty set in ℕ is 0).
-/

namespace OMA.S_oeis_a351494

/-- A351494: least prime p such that n*(p+1)+1 is the square of a prime, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ n * (p + 1) + 1 = q ^ 2}

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → IsSquare (n + 1) := by
  sorry

end OMA.S_oeis_a351494
