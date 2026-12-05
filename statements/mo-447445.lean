import Mathlib

/-!
# Is the computer-found second recurrence for v(n) = (-9)^n binom(-2/3, n) valid?

Source: https://mathoverflow.net/questions/447445
Credit: @xor2k

The question (title: Finding similar Zudilin-Cohen recurrence relations and cfracs for
zeta(4)/13) lists the recurrence

  (n+1)^5 v_{n+1} = (2n + 1)(9n^2 + 9n + 3)(n^2 + n + 2)v_n - 9n^3(9n^2-1)v_{n-1}

with v(0) = 1 and v(n) = 1, 6, 45, 360, 2970, ... (OEIS A004988), and says: 'I found the
second by computer search so is conjectural (though verified up to my computer's limit of
256 terms).' The first question of part III, which is the one stated here, reads:

  'The second sequence v(n) = (-9)^n binom(-2/3, n) = 1, 6, 45, 360, 2970... has a much simpler
  recurrence given in the OEIS link. But it is known a sequence can have many recurrence
  relations. So is the alternative one for v(n) valid as well?'

Reading choices:
* v is defined by the formula of the post, v(n) = (-9)^n * binom(-2/3, n), with the
  generalized binomial coefficient binom(r, n) = r(r-1)...(r-n+1)/n! taken as Mathlib's
  Ring.choose over the rationals. Computed from this definition (exact rational arithmetic,
  python): 1, 6, 45, 360, 2970, 24948, 212058, 1817640, identical to the values listed in the
  post.
* The recurrence involves v_{n-1}, so it is stated for every natural number n >= 1, with
  exactly the coefficients of the post.
* Not stated here: the other two questions of part III (the closed form or 30 digits of the
  continued fraction B, and whether a larger search radius gives more solutions); they are
  not precise claims about explicit objects.

Disclosure: the source is a Stack Exchange dump that ends in April 2024; it contains no answer
to this question, and later answers were not available.
-/

namespace OMA.S_mo_447445

/-- The sequence of the post: v(n) = (-9)^n * binom(-2/3, n). -/
noncomputable def v (n : ℕ) : ℚ := (-9 : ℚ) ^ n * Ring.choose (-2 / 3 : ℚ) n

/-- The computer-found recurrence holds for every n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((n : ℚ) + 1) ^ 5 * v (n + 1) =
      (2 * (n : ℚ) + 1) * (9 * (n : ℚ) ^ 2 + 9 * n + 3) * ((n : ℚ) ^ 2 + n + 2) * v n
        - 9 * (n : ℚ) ^ 3 * (9 * (n : ℚ) ^ 2 - 1) * v (n - 1) := by
  sorry

end OMA.S_mo_447445
