import Mathlib

/-!
# OEIS A262857: Ways to write n as w^3 + 2x^3 + y^2 + 2z^2

Source: https://oeis.org/A262857
Credit: Sudharsan Rajendiran

A262857(n) is the number of ordered ways to write `n` as `w^3 + 2 x^3 + y^2 + 2 z^2` with
`w, x, y, z` nonnegative integers. Zhi-Wei Sun conjectured (entry of Oct 03 2015) that
`{a w^3 + b x^3 + c y^2 + d z^2 : w, x, y, z = 0, 1, 2, ...} = {0, 1, 2, ...}` whenever `(a, b, c, d)`
is among the 63 quadruples listed in the entry (one of them is `(1, 2, 1, 2)`, which says that
A262857(n) > 0 for all n). Mauro Fiorentini verified the conjecture up to 10^11 for all quadruples
(Jul 18 2023).

Conventions: `quads` is the list of the 63 quadruples, copied in the order of the entry. Since every
value of the form is a nonnegative integer, the set equality is stated as: every `n : ℕ` is
represented with `w, x, y, z : ℕ`.
-/

namespace OMA.S_oeis_a262857

/-- The 63 quadruples `(a, b, c, d)` of the conjecture in A262857. -/
def quads : List (ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 1, 1, 2), (1, 1, 2, 4), (1, 2, 1, 1), (1, 2, 1, 2), (1, 2, 1, 3), (1, 2, 1, 4),
    (1, 2, 1, 6), (1, 2, 1, 13), (1, 2, 2, 3), (1, 2, 2, 4), (1, 2, 2, 5), (1, 3, 1, 1),
    (1, 3, 1, 2), (1, 3, 1, 3), (1, 3, 1, 5), (1, 3, 1, 6), (1, 3, 2, 3), (1, 3, 2, 4),
    (1, 3, 2, 5), (1, 4, 1, 1), (1, 4, 1, 2), (1, 4, 1, 3), (1, 4, 2, 2), (1, 4, 2, 3),
    (1, 4, 2, 5), (1, 5, 1, 1), (1, 5, 1, 2), (1, 6, 1, 1), (1, 6, 1, 3), (1, 7, 1, 2),
    (1, 8, 1, 2), (1, 9, 1, 2), (1, 9, 2, 4), (1, 10, 1, 2), (1, 11, 1, 2), (1, 11, 2, 4),
    (1, 12, 1, 2), (1, 14, 1, 2), (1, 15, 1, 2), (2, 3, 1, 1), (2, 3, 1, 2), (2, 3, 1, 3),
    (2, 3, 1, 4), (2, 4, 1, 1), (2, 4, 1, 2), (2, 4, 1, 6), (2, 4, 1, 8), (2, 4, 1, 10),
    (2, 5, 1, 3), (2, 6, 1, 1), (2, 7, 1, 3), (2, 8, 1, 1), (2, 8, 1, 4), (2, 10, 1, 1),
    (2, 13, 1, 1), (3, 4, 1, 2), (3, 5, 1, 2), (3, 7, 1, 2), (3, 9, 1, 2), (4, 5, 1, 2),
    (4, 6, 1, 2), (4, 8, 1, 2), (4, 11, 1, 2)
  ]

theorem main : ∀ q ∈ quads, ∀ n : ℕ, ∃ w x y z : ℕ,
    n = q.1 * w ^ 3 + q.2.1 * x ^ 3 + q.2.2.1 * y ^ 2 + q.2.2.2 * z ^ 2 := by
  sorry

end OMA.S_oeis_a262857
