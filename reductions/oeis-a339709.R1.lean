import OMAStatements.S_oeis_a339709

-- Reduction oeis-a339709.R1 of A339709: a(12) = 0, but a(n) > 0 for every other n

/-!
# Reduction of the A339709 conjecture into its verified ranges and its two open tails

`dec N` counts the decompositions of the even number `N` as an odd prime plus a semiprime.
A339709 is the least even number with exactly `n` such decompositions, and the conjecture
(https://oeis.org/A339709) is the conjunction of two independent claims:

* no even number has exactly twelve decompositions, and
* every other count is attained by some even number.

Both claims come with a finite verified range in the OEIS entry:

* the Maple program of Robert Israel computes the number of decompositions of every even
  number up to `10000` and finds no even number with exactly twelve of them, that is, the
  claim "no twelve decompositions" is verified for `k <= 5000` in `dec (2 * k)`;
* the table linked there, `a(n)` for `n = 0 .. 800`, gives an even number with exactly `n`
  decompositions for every `n <= 800`, `n != 12`.

This reduction separates those two finite verified ranges from the parts that remain open,
with no overlap and no loss: `H1` and `H2` cover all `k > 0` for the first claim, `H3` and
`H4` cover every `n != 12` for the second, and `main` performs the two case distinctions.
Nothing of the target is assumed beyond its own two claims cut at the verified bounds.
-/

namespace OMA.R_oeis_a339709_R1

open OMA.S_oeis_a339709

/-- Verified range of the first claim: no even number up to `10000` has exactly twelve
decompositions. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → k ≤ 5000 → dec (2 * k) ≠ 12

/-- Open tail of the first claim: no even number above `10000` has exactly twelve
decompositions. -/
def H2 : Prop := ∀ k : ℕ, 5000 < k → dec (2 * k) ≠ 12

/-- Verified range of the second claim: every count up to `800` other than twelve is attained,
as tabulated by the OEIS entry. -/
def H3 : Prop := ∀ n : ℕ, n ≤ 800 → n ≠ 12 → ∃ k : ℕ, 0 < k ∧ dec (2 * k) = n

/-- Open tail of the second claim: every count above `800` is attained. -/
def H4 : Prop := ∀ n : ℕ, 800 < n → ∃ k : ℕ, 0 < k ∧ dec (2 * k) = n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a339709.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro k hk
    by_cases h : k ≤ 5000
    · exact h1 k hk h
    · exact h2 k (by omega)
  · intro n hn
    by_cases h : n ≤ 800
    · exact h3 n h hn
    · exact h4 n (by omega)

end OMA.R_oeis_a339709_R1
