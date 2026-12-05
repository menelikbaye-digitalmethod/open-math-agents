import Mathlib

/-!
# A227286: first primes of arithmetic progressions of 13 primes with common difference 30030

Source: https://oeis.org/A227286
Credit: @synrize

A227286 is defined as: first primes of arithmetic progressions of 13 primes each with the common
difference 30030.  Its comment states the conjecture that this entry is attached to:

  The minimal possible difference in an arithmetic progression of k primes is conjectured to be
  k# = A034386(k) for all k > 7.  13# = 30030.

(A034386, and Mathlib's `primorial`, is the product of the primes at most `k`; 13# = 30030.)

Faithful content: for every `k > 7`, the primorial `k#` is the least possible common difference of
an arithmetic progression of `k` primes.

Reading of the source (conventions made explicit):
* An arithmetic progression of `k` primes is a list `p, p + d, ..., p + (k-1)d` of `k` natural
  numbers that are all prime; its common difference is `d`.  As usual for a progression the
  difference is required to be positive (so the `k` terms are distinct).
* "The minimal possible difference is `k#`" is stated as: `k#` is a possible difference and it is
  at most every possible difference, i.e. `k#` is the least element of the set of possible
  differences (`IsLeast`).
* The range is `k > 7`, exactly as in the source; `k#` is the product of the primes not exceeding
  `k`, which is Mathlib's `primorial`.
-/

namespace OMA.S_oeis_a227286

/-- The set of possible common differences of an arithmetic progression of `k` primes: `d > 0` is
admissible when some prime `p` has `p, p + d, ..., p + (k - 1) * d` all prime. -/
def diffs (k : ℕ) : Set ℕ :=
  { d : ℕ | 0 < d ∧ ∃ p : ℕ, p.Prime ∧ ∀ i : ℕ, i < k → (p + i * d).Prime }

/-- A227286 (comment): for every `k > 7` the minimal possible common difference of an arithmetic
progression of `k` primes is the primorial `k# = A034386(k)`. -/
theorem main :
    ∀ k : ℕ, 7 < k → IsLeast (diffs k) (primorial k) := by
  sorry

end OMA.S_oeis_a227286
