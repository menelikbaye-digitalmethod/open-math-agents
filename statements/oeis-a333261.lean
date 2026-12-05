import Mathlib

/-!
# OEIS A333261: equal alternating divisor sums at consecutive integers

Source: https://oeis.org/A333261
Credit: Sudharsan Rajendiran

A333261 lists the numbers `k` such that `A071324(k) = A071324(k+1)`, where A071324(n) is the
alternating sum of all divisors of `n`, the divisors taken in nonincreasing order starting with
`n` (so `n` enters with sign `+`, the next largest divisor with sign `-`, and so on).
Shreyansh Jaiswal conjectured (Conjecture 15 in his paper, Jun 14 2025) that there are infinitely
many terms of this sequence; `main` states this.

Conventions: the divisor `d` of `n` gets the sign `(-1)^j`, where `j` is the number of divisors of
`n` larger than `d`; values are in `ℤ`. Terms are positive integers `k ≥ 1`.
-/

namespace OMA.S_oeis_a333261

/-- A071324(n): alternating sum of the divisors of `n`, in nonincreasing order starting with `n`. -/
def A071324 (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (-1) ^ ((n.divisors.filter (fun e => d < e)).card) * (d : ℤ)

/-- There are infinitely many `k` with `A071324(k) = A071324(k+1)`. -/
theorem main : Set.Infinite {k : ℕ | 1 ≤ k ∧ A071324 k = A071324 (k + 1)} := by
  sorry

end OMA.S_oeis_a333261
