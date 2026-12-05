import Mathlib

/-!
# A358359: number of occurrences of n in the array A128440

Source: https://oeis.org/A358359
Credit: @faddat

OEIS name: a(n) = number of occurrences of n in A128440; i.e., as a number [k*r^m],
where r = golden ratio = (1+sqrt(5))/2, k and m are positive integers, and [ ] = floor.

OEIS comment: Conjecture: every positive integers occurs infinitely many times.

So a(n) is the number of pairs (m, k) of positive integers with floor(k * r^m) = n.
This number is finite for every n: r^m <= k * r^m < n + 1 bounds m, and then k <= n.
The conjecture says that every positive integer c is the value a(n) for infinitely
many n.
-/

namespace OMA.S_oeis_a358359

/-- The golden ratio `(1 + sqrt 5) / 2`. -/
noncomputable def r : ℝ := (1 + Real.sqrt 5) / 2

/-- A358359: the number of pairs `(m, k)` of positive integers with `⌊k * r ^ m⌋ = n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ ⌊(p.2 : ℝ) * r ^ p.1⌋₊ = n}

/-- Conjecture: every positive integer occurs infinitely many times in A358359. -/
theorem main : ∀ c : ℕ, 0 < c → {n : ℕ | 0 < n ∧ a n = c}.Infinite := by
  sorry

end OMA.S_oeis_a358359
