import Mathlib

/-!
# A198445: Values y for record minima of the positive distance d between y^2 and x^5

Source: https://oeis.org/A198445 (Artur Jasinski, Oct 25 2011; the y values), with the companion entries
A198444 (the x values) and
A198443 (the record distances d = y^2 - x^5, x not a square or y not a fifth power).

Conjecture (stated in both entries): for any positive number x >= A198444(n), the distance d
between the square of an integer y and the fifth power of x (excluding x = k^2, y = k^5)
cannot be less than A198443(n).

Formalization. The distance is d = y^2 - x^5 > 0 as in the name of A198443 (the excluded case
x = k^2, y = k^5 is exactly d = 0, so it is excluded by d > 0). The conjecture is stated for
every index n for which both terms are known: A198443 has 31 terms (b-file), A198444 has 37;
the lists below are the first 31 terms of each, at offset 1 (index i = n - 1). We checked that
y^2 - x^5 with y = floor(sqrt(x^5)) + 1 at x = A198444(n) equals A198443(n) for n <= 31.
-/

namespace OMA.S_oeis_a198445

/-- A198444(1..31). -/
def xs : List ℕ :=
  [1, 2, 5, 23, 27, 73, 96, 104, 396, 404, 432, 686, 723, 735, 1130, 1159, 2019, 2031, 3861,
    5310, 18219, 18231, 25592, 25608, 44367, 200141, 213842, 308228, 390615, 390635, 549976]

/-- A198443(1..31). -/
def ds : List ℕ :=
  [3, 4, 11, 26, 37, 368, 1828, 2180, 7825, 8177, 8217, 71393, 72481, 75154, 118409, 175485,
    203697, 206370, 1049148, 1058224, 1843945, 1846618, 8186369, 8197633, 9600802, 96020524,
    169503449, 294638801, 305158594, 305192969, 657099024]

theorem main :
    ∀ i : ℕ, i < 31 → ∀ x : ℕ, xs.getD i 0 ≤ x → ∀ y : ℤ, (x : ℤ) ^ 5 < y ^ 2 →
      (ds.getD i 0 : ℤ) ≤ y ^ 2 - (x : ℤ) ^ 5 := by
  sorry

end OMA.S_oeis_a198445
