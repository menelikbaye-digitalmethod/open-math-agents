import Mathlib
/-
# A159802: a prime in every half-interval between consecutive squares

Source: https://oeis.org/A159802

`a(m)` counts the primes `q` with `(2m)^2 + 1 <= q < (2m+1)^2 - 2m`.
The OEIS entry records the conjecture `a(m) >= 1`, an improved form of
Oppermann`s conjecture (which asks for a prime between `n^2` and
`(n+1)^2`).  No `a(m)` with `m > 1` is known to equal `1`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state the conjecture directly: every interval
`[4*m^2 + 1, (2*m+1)^2 - 2*m)` contains a prime.  The first 84
published terms were reproduced exactly by an independent sieve, and
the interval was found nonempty for every `m <= 10000`.  The body
remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a159802

theorem main :
    ∀ m : ℕ, 1 ≤ m →
      ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  sorry

end OMA.S_oeis_a159802
