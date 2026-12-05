import Mathlib

/-!
# A095280: Lower Wythoff primes, i.e., primes in A000201.

Source: https://oeis.org/A095280
Credit: @journeyseeker29-dotcom

A095280 lists the primes of the form `floor(n * phi)` (the lower Wythoff sequence A000201,
`phi` the golden ratio). For generalizations and conjectures the entry points to A184774
(primes of the form `floor(k * sqrt 2)`), which records:

  The conjecture generalized: if `r` is a positive irrational number and `h` is a real number,
  then each of the sets `{floor(n*r+h)}`, `{round(n*r+h)}`, and `{ceiling(n*r+h)}` contains
  infinitely many primes. (Clark Kimberling, Jan 03 2011; the special case `h = 0`,
  `1 < r < 2` for the floor is credited there to Vinogradov.)

That generalized conjecture, which contains the lower Wythoff primes as the case
`r = phi, h = 0`, is the statement formalized here.

## Formalization notes

* `n` ranges over the positive integers, as for A000201 (offset 1).
* `round` is Mathlib's `round` (ties rounded up), the usual convention for `round(x)`; at a tie
  `n * r + h` would be a half-integer, so the choice affects at most countably many `h` and is
  documented here for completeness.
* Each set is read as a set of integers; it contains infinitely many primes when infinitely
  many naturals `p` are prime and equal to a value of the sequence.
-/

namespace OMA.S_oeis_a095280

/-- The primes taken by the sequence `f n`, `n ≥ 1`. -/
def primesOf (f : ℕ → ℤ) : Set ℕ :=
  {p | p.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ f n = (p : ℤ)}

/-- The generalized conjecture recorded in A184774 (linked from A095280): for positive
irrational `r` and real `h`, the floor, round and ceiling sequences of `n * r + h` each contain
infinitely many primes. -/
theorem main :
    ∀ r : ℝ, Irrational r → 0 < r → ∀ h : ℝ,
      (primesOf (fun n => ⌊(n : ℝ) * r + h⌋)).Infinite ∧
      (primesOf (fun n => round ((n : ℝ) * r + h))).Infinite ∧
      (primesOf (fun n => ⌈(n : ℝ) * r + h⌉)).Infinite := by
  sorry

end OMA.S_oeis_a095280
