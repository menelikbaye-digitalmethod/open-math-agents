import Mathlib

/-!
# A368341: Fixed points of A368207.

Source: https://oeis.org/A368341
Credit: @kristianstoyl

The conjecture stated here, from the COMMENTS section of the entry:

  Numbers k such that A368207(k)=k.
  Conjecture: 2^(2k+1) for k>=0 (A004171) are terms.

Conventions.
* `a` is A368207 (Bacher numbers): a(n) is the number of nonnegative representations
  n = w*x + y*z with max(w, x) < min(y, z). A representation is a quadruple (w, x, y, z) of
  naturals. Since max(w, x) < min(y, z) forces y, z >= 1, every coordinate of a representation of
  n is at most n, so counting quadruples in `{0, ..., n}^4` counts all of them. This is the same
  definition as in the merged statement of A368207 in this repository.
* A number m is a term of A368341 exactly when a(m) = m. The conjecture says that every number
  2^(2k+1) with k >= 0 (the sequence A004171: 2, 8, 32, 128, ...) is a term, i.e.
  a(2^(2k+1)) = 2^(2k+1) for all k >= 0.
* Data check: the numbers m in 0..40 with `a m = m` were computed with this definition; they are
  0, 1, 2, 8, 9, 32, which are exactly the terms of the OEIS DATA of A368341 that are at most 40
  (DATA: 0, 1, 2, 8, 9, 32, 128, 238, ...).
-/

namespace OMA.S_oeis_a368341

/-- A368207: the number of `(w, x, y, z)` with `w * x + y * z = n` and `max w x < min y z`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1)).filter
    (fun q => q.1 * q.2.1 + q.2.2.1 * q.2.2.2 = n ∧ max q.1 q.2.1 < min q.2.2.1 q.2.2.2)).card

/-- Every `2^(2k+1)` with `k ≥ 0` is a fixed point of A368207, i.e. a term of A368341. -/
theorem main : ∀ k : ℕ, a (2 ^ (2 * k + 1)) = 2 ^ (2 * k + 1) := by
  sorry

end OMA.S_oeis_a368341
