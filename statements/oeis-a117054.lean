import Mathlib

/-!
# A117054: Number of ordered ways of writing n = i + j, where i is a prime and j is of the form k*(k+1), k > 0.

Source: https://oeis.org/A117054
Credit: @jsnider3

Formalizes the conjecture recorded in A117054: based on a posting by Zhi-Wei Sun to the Number
Theory Mailing List, Mar 23 2008, where he conjectures that a(2n+1) > 0 for n >= 2. (Sun has
offered a monetary reward for settling it; the entry reports no counterexample below 10^10.)

Conventions:
* `a n` counts the ordered pairs (i, j) of natural numbers with i + j = n, i prime, and j = k*(k+1)
  for some positive integer k, exactly as in the name of the sequence. Such a pair is determined by
  i in 0, ..., n (with j = n - i), so the count runs over i.
* The entry gives offset 0, but its data 0, 0, 0, 1, 1, 0, 1, 1, 2, ... are the values of this count
  at n = 1, 2, 3, ... (e.g. 4 = 2 + 1*2 is the first representable number, and 9 = 7 + 1*2 = 3 + 2*3
  gives the first 2). The conjecture concerns the count itself, a(2n+1) for n >= 2, i.e. every odd
  number at least 5, so the statement does not depend on this indexing.
-/

namespace OMA.S_oeis_a117054

/-- The number of ordered ways of writing n = i + j with i prime and j = k*(k+1), k > 0. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter
    (fun i => i.Prime ∧ ∃ k ∈ Finset.Icc 1 (n - i), n - i = k * (k + 1))).card

/-- Sun's conjecture recorded in A117054: a(2n+1) > 0 for n >= 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a (2 * n + 1) := by
  sorry

end OMA.S_oeis_a117054
