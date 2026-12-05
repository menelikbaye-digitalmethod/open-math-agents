import Mathlib

/-!
# OEIS A264904: Primes x^2 + y^2 (0 < x < y) with all (x-a)^2 + (y+a)^2, a = 1..x, composite

Source: https://oeis.org/A264904
Credit: Sudharsan Rajendiran

A264904 lists the primes of the form `x^2 + y^2` with `0 < x < y` such that all the numbers
`(x - a)^2 + (y + a)^2` for `a = 1, ..., x` are composite. The entry states two conjectures:
(1) for any prime `p > 5` of the form `x^2 + y^2` (`0 < x < y`) there is a prime `q ≠ p` of the
form `u^2 + v^2` (`0 < u < v`) with `u + v = x + y`;
(2) (Thomas Ordowski, Jan 16 2017) each odd number `m > 1` is a unique sum `m = x + y` with
`0 < x < y` where `x^2 + y^2` is in the sequence.
We state both as a conjunction.

Conventions: `Good x y` says `0 < x < y`, `x^2 + y^2` is prime and `(x - a)^2 + (y + a)^2` is not
prime for `1 <= a <= x` (these numbers are at least `(y + 1)^2 >= 9`, so not prime means composite;
the subtraction `x - a` is in `ℕ` with `a <= x`). A prime has at most one representation
`x^2 + y^2` with `0 < x < y`, so `x^2 + y^2` is in the sequence exactly when `Good x y`; in (2)
uniqueness is therefore stated for the pair `(x, y)`. The definition reproduces the listed data
(checked numerically), and both conjectures hold for `p < 39000` and odd `m < 300` respectively.
-/

namespace OMA.S_oeis_a264904

/-- `x^2 + y^2` (with `0 < x < y`) is a term of A264904. -/
def Good (x y : ℕ) : Prop :=
  0 < x ∧ x < y ∧ (x ^ 2 + y ^ 2).Prime ∧
    ∀ a : ℕ, 1 ≤ a → a ≤ x → ¬ ((x - a) ^ 2 + (y + a) ^ 2).Prime

theorem main :
    (∀ x y : ℕ, 0 < x → x < y → (x ^ 2 + y ^ 2).Prime → 5 < x ^ 2 + y ^ 2 →
      ∃ u v : ℕ, 0 < u ∧ u < v ∧ u + v = x + y ∧ (u ^ 2 + v ^ 2).Prime ∧
        u ^ 2 + v ^ 2 ≠ x ^ 2 + y ^ 2) ∧
    (∀ m : ℕ, Odd m → 1 < m → ∃! q : ℕ × ℕ, q.1 + q.2 = m ∧ Good q.1 q.2) := by
  sorry

end OMA.S_oeis_a264904
