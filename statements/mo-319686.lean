import Mathlib

/-!
# Reverse Mathematics of Euclid's theorem

Source: https://mathoverflow.net/questions/319686
Credit: @yhay81

The question asks which fragment of arithmetic is needed for Euclid's proof that there are
infinitely many primes. A comment points out what Euclid actually showed: for every finite set
`S` of primes, the prime factors of `1 + ∏ S` are not in `S` (Euclid did not start by assuming
that `S` contains all primes).

Stated here: that statement of Euclid's, over the natural numbers.

Not stated here: the question about the strength of fragments of arithmetic (bounded arithmetic,
the existence of `x^{log x}`, open induction) needed to prove Euclid's theorem.
-/

namespace OMA.S_mo_319686

/-- For every finite set `S` of primes, no prime factor of `1 + ∏ S` lies in `S`. -/
theorem main :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∀ q : ℕ, q.Prime → q ∣ 1 + ∏ p ∈ S, p → q ∉ S := by
  sorry

end OMA.S_mo_319686
