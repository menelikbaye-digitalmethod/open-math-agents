import Mathlib

/-!
# On strongly walk regular graphs, triple sum sets and their codes

Source: https://arxiv.org/abs/2012.06160
Credit: @faddat

For a positive integer `d` let `C_d` be the plane projective curve given by the vanishing of
the sum of all monomials of degree `d` in three variables (equation (12) of the paper, with
`d = s - 2`):

  `∑_{h + i + j = d} x^h y^i z^j = 0`.

Conjecture 4.4 of the paper: if `d ≥ 3` is odd, then
`C_d(ℚ) = {(1 : -1 : 0), (-1 : 0 : 1), (0 : 1 : -1)}`.

(In the abstract this is phrased as: for `s = 5` and `s = 7` there are only the obvious
solutions, and this is conjectured to remain true for all odd `s ≥ 9`. Conjecture 4.4 is stated
in the paper for all odd `d ≥ 3`, the cases `d = 3, 5` being theorems there; we follow the
statement of Conjecture 4.4.)

Formalisation choices.

* A rational point of the projective curve is a triple `(x, y, z)` of rational numbers, not all
  zero, satisfying the homogeneous equation, taken up to scaling. The projective point
  `(1 : -1 : 0)` is the set of non-zero triples with `z = 0` and `x + y = 0`; similarly
  `(-1 : 0 : 1)` is `y = 0`, `x + z = 0` and `(0 : 1 : -1)` is `x = 0`, `y + z = 0`.
* The three listed points do lie on `C_d` for odd `d` (an alternating sum with an even number
  of terms), so the set equality in the conjecture amounts to the inclusion stated below:
  every non-zero rational solution is proportional to one of the three listed points.
* The sum over `h + i + j = d` is written as a double sum over `i ≤ d`, `j ≤ d - i` with the
  third exponent `d - i - j`; the natural subtractions never truncate on this range.

Sanity check (done outside Lean): for `d = 3, 5, 7, 9` there is no integer solution with
all coordinates of absolute value at most 12 other than the listed ones, while for `d = 1`
there are many (so the hypothesis `3 ≤ d` matters).
-/

namespace OMA.S_arxiv_2012_06160

/-- The sum of all monomials of degree `d` in `x, y, z`. -/
def monomialSum (d : ℕ) (x y z : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i), x ^ i * y ^ j * z ^ (d - i - j)

/-- Conjecture 4.4: for odd `d ≥ 3` the only rational points on `C_d` are the three obvious ones. -/
theorem main :
    ∀ d : ℕ, 3 ≤ d → Odd d → ∀ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      monomialSum d x y z = 0 →
      (z = 0 ∧ x + y = 0) ∨ (y = 0 ∧ x + z = 0) ∨ (x = 0 ∧ y + z = 0) := by
  sorry

end OMA.S_arxiv_2012_06160
