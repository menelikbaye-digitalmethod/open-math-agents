import Mathlib

/-!
# OEIS A271381: writing n as u^2 + v^2 + x^3 + y^3 with 2 | u*v

Source: https://oeis.org/A271381
Credit: Sudharsan Rajendiran

A271381(n) is the number of ordered ways to write `n` as `u^2 + v^2 + x^3 + y^3`, where `u, v, x, y`
are nonnegative integers with `2 | u*v`, `u ≤ v` and `x ≤ y` (offset 0). Zhi-Wei Sun conjectured
(Apr 06 2016):

(i) `a(n) > 0` except for `n = 23`, and `a(n) = 1` only for
`n = 0, 3, 4, 7, 11, 12, 15, 19, 23, 30, 78, 203, 219`;

(ii) any natural number can be written as the sum of two squares and three fourth powers.

We state (i) and (ii) as a conjunction. The phrase `a(n) = 1 only for n in L` is stated as the
implication `a n = 1 → n ∈ L`, with the list `L` exactly as given in the entry (it includes 23,
although `a(23) = 0`).

Conventions: `a n` counts quadruples `(u, v, x, y)` of natural numbers; each coordinate is
automatically at most `n`, so the count is over `[0, n]^4`. In (ii) the squares and fourth powers
are of nonnegative integers (zero allowed).
-/

namespace OMA.S_oeis_a271381

/-- A271381(n): the number of `(u, v, x, y)` with `u^2 + v^2 + x^3 + y^3 = n`, `2 | u*v`, `u ≤ v`,
`x ≤ y`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1)).filter
    (fun q => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 3 + q.2.2.2 ^ 3 = n ∧ 2 ∣ q.1 * q.2.1 ∧
      q.1 ≤ q.2.1 ∧ q.2.2.1 ≤ q.2.2.2)).card

/-- Sun's conjecture, parts (i) and (ii). -/
theorem main :
    (∀ n : ℕ, n ≠ 23 → 0 < a n) ∧
    (∀ n : ℕ, a n = 1 →
      n ∈ ({0, 3, 4, 7, 11, 12, 15, 19, 23, 30, 78, 203, 219} : Finset ℕ)) ∧
    (∀ n : ℕ, ∃ u v x y z : ℕ, n = u ^ 2 + v ^ 2 + x ^ 4 + y ^ 4 + z ^ 4) := by
  sorry

end OMA.S_oeis_a271381
