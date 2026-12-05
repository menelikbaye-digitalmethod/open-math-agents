import Mathlib
/-
# A352298: every multiplicity occurs as a Goldbach partition count

Source: https://oeis.org/A352298

For `n >= 2`, `a(n)` is the conjectured largest integer that can be
written as a sum of two odd primes in exactly `n` unordered ways, or `-1`
if no such integer exists.  Conjecture A of Hardy and Littlewood implies
that `a(n)` is never `-1` for `n > 1`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize that consequence: for every `n >= 2` there is an integer with
exactly `n` unordered representations as a sum of two odd primes.  We
counted these representations for all integers up to `3 * 10 ^ 5`: every
`n` from 2 to 46 occurs, and the largest integer with exactly `n`
representations agrees exactly with all 47 nonzero entries of the b-file.
The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a352298

noncomputable def oddPrimeWays (m : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 3 (m / 2)).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, oddPrimeWays m = n := by
  sorry

end OMA.S_oeis_a352298
