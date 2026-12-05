import Mathlib

/-!
# A075791: values of `j` in the smallest representation `n = r^i - s^j`

Source: https://oeis.org/A075791
Credit: @Cameron-Lyons

Definition (OEIS, verbatim): "If n can be written in the form r^i-s^j (see A074981), where r,s,i,j are integers with r>0, s>0, i>1, j>1 choose the representation with smallest r^i (in case of ties, minimize i and j); or if n is not of this form set r=s=i=j=0; sequence gives values of j." Offset 1.

Comment (verbatim in the entry): "The zeros are only conjectures (cf. A074981)."

The listed data `a(1), ..., a(105)` has `a(n) = 0` exactly at `n = 6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102`.
Every other listed term is nonzero because an explicit representation is known, so those
entries are not conjectural. Since `j > 1` in every representation, `a(n) = 0`
holds exactly when `n` is not of the form `r^i - s^j` with `r, s > 0` and `i, j > 1`, so the
conjecture of the comment is that none of these numbers is such a difference.

## Encoding

* `r^i - s^j = n` with `n > 0` is written `r ^ i = s ^ j + n` over `ℕ` (the same encoding as
  `statements/oeis-a074981.lean`); `r, s > 0` and `i, j > 1` are the verbatim constraints.
-/

namespace OMA.S_oeis_a075791

/-- The conjectured zeros of A075791 among the listed terms: none of the indices `n ≤ 105` with
`a(n) = 0` in the data is a difference `r^i - s^j` of perfect powers with `r, s > 0` and
`i, j > 1`. -/
theorem main :
    ∀ n ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102} : Finset ℕ),
      ∀ r s i j : ℕ, 0 < r → 0 < s → 1 < i → 1 < j → r ^ i ≠ s ^ j + n := by
  sorry

end OMA.S_oeis_a075791
