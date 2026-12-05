import Mathlib

/-!
# OEIS A198443: Conjectured record minima of the positive distance y^2 - x^5

Source: https://oeis.org/A198443
Credit: Sudharsan Rajendiran

A198443 lists the conjectured record minima d = y^2 - x^5 > 0 (y an integer, x a positive integer,
excluding the trivial solutions x = k^2, y = k^5 where d = 0); the corresponding x values are
A198444 and the y values A198445. The entry conjectures: for any positive x ≥ A198444(n), the
positive distance d = y^2 - x^5 can't be less than A198443(n).

We state this for every n = 1..31 for which A198443(n) is listed, pairing A198443(n) with
A198444(n) (both offset 1).

Conventions: the excluded trivial pairs are exactly those with d = 0, so the condition is just
0 < y^2 - x^5 (as in the entry's data, e.g. x = 1, y = 2, d = 3 is allowed). The lists `xs` and `ds`
are the terms A198444(1..31) and A198443(1..31); index i (0-based) corresponds to n = i + 1.
-/

namespace OMA.S_oeis_a198443

/-- A198444(1..31): the x values of the records. -/
def xs : List ℕ :=
  [1, 2, 5, 23, 27, 73, 96, 104, 396, 404, 432, 686, 723, 735, 1130, 1159, 2019, 2031, 3861, 5310,
    18219, 18231, 25592, 25608, 44367, 200141, 213842, 308228, 390615, 390635, 549976]

/-- A198443(1..31): the record minima d. -/
def ds : List ℕ :=
  [3, 4, 11, 26, 37, 368, 1828, 2180, 7825, 8177, 8217, 71393, 72481, 75154, 118409, 175485,
    203697, 206370, 1049148, 1058224, 1843945, 1846618, 8186369, 8197633, 9600802, 96020524,
    169503449, 294638801, 305158594, 305192969, 657099024]

theorem main : ∀ i : ℕ, i < 31 → ∀ x : ℕ, ∀ y : ℤ, xs.getD i 0 ≤ x → 0 < y ^ 2 - (x : ℤ) ^ 5 →
    (ds.getD i 0 : ℤ) ≤ y ^ 2 - (x : ℤ) ^ 5 := by
  sorry

end OMA.S_oeis_a198443
