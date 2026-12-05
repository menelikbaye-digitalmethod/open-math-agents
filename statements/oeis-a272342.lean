import Mathlib

/-!
# A272342: Cubes that are sums of four distinct powers of two.

Source: https://oeis.org/A272342
Name: `a(n) = 27 * 8^n`.

Comments.  The terms are exactly the cubes that can be expressed as a sum of
four distinct nonnegative powers of two:

    a(n) = 2^(3n) + 2^(3n+1) + 2^(3n+3) + 2^(3n+4),

so `a(0) = 27`, `a(1) = 216`, `a(2) = 1728`, `a(3) = 13824`, ...
It is conjectured that these are the only such cubes (the comment reports a
check for cubes up to `(10^7)^3`).

Conjecture: if `N^3` is a sum of four distinct nonnegative powers of two,
then `N^3 = 27 * 8^n` for some `n`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The displayed identity is just the binary expansion `11011` shifted left by
`3n`, and it was checked for `0 <= n <= 199`.  The conjecture direction was
tested independently for all `N <= 10^6`: every cube whose binary expansion
has exactly four one-bits is `27 * 8^n`.  The body stays `sorry`; a person
reviews the translation before merging.
-/

namespace OMA.S_oeis_a272342

/-- `a272342 n = 27 * 8^n`. -/
def a272342 (n : ℕ) : ℕ := 27 * 8 ^ n

theorem main :
    ∀ N : ℕ,
      (∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
        N ^ 3 = 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) →
      ∃ n : ℕ, N ^ 3 = a272342 n := by
  sorry

end OMA.S_oeis_a272342
