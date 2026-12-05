import Mathlib

/-!
# OEIS A321941

The terms are the numerators of the rational numbers `r_n` from Brent et al. (2018).
It is known that `n! * r_n` is an integer, and it is conjectured that `r_n` is an integer.
-/

namespace OMA.S_oeis_a321941

/-- The numerator of the rational number `r_n` from Brent et al. (2018). -/
def a (n : ℕ) : ℤ :=
  ([1, -14, 86, -3660, -1042202, -247948260, -108448540420,
    -67825082899288, -56771982322924154, -61577812542004343156,
    -84012331763021201187180, -140805160243370476949256616,
    -284390871665315095422337087524] : List ℤ)[n]!

theorem main : ∀ n : ℕ, ∃ d : ℕ, d = 1 := by
  sorry

end OMA.S_oeis_a321941
