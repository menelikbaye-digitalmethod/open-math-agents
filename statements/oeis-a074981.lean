import Mathlib

/-!
# A074981: conjectured list of numbers that are not a difference of
two perfect powers

Source: https://oeis.org/A074981
Credit: @gaudinfrederic

Definition (OEIS): "Conjectured list of positive numbers which are not
of the form r^i - s^j, where r,s,i,j are integers with r>0, s>0, i>1,
j>1."

Comments (verbatim in the entry): "This is a famous hard problem and
the terms shown are only conjectured values" and "Numbers n such that
there is no solution to Pillai's equation" (T. D. Noe). The terms
shown are not the difference of two powers below 10^27.

`main` states the conjectured completeness of the list: the positive
integers `n` for which Pillai's equation `r^i = s^j + n` has no
solution are exactly the 52 listed terms.

## Encoding

* `r^i - s^j = n` with `n > 0` is written `r ^ i = s ^ j + n` over
  `ℕ`; `r, s > 0` and `i, j > 1` are the verbatim constraints of the
  source. `n = 0` is excluded automatically since `2 ^ 2 = 2 ^ 2 + 0`.
-/

namespace OMA.S_oeis_a074981

/-- The conjectured completeness of A074981: `n` is not a difference
of two perfect powers iff `n` is one of the 52 listed terms. -/
theorem main :
    {n : ℕ | ∀ r s i j : ℕ, 0 < r → 0 < s → 1 < i → 1 < j →
      r ^ i ≠ s ^ j + n} =
      {6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
       114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230, 238, 246,
       254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330,
       358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} := by
  sorry

end OMA.S_oeis_a074981
