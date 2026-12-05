import Mathlib

/-!
# OEIS A331729: Ulam numbers between m and 2m

Source: https://oeis.org/A331729
Credit: Sudharsan Rajendiran

A331729(n) is the number of Ulam numbers `u` (A002858) with `2^n < u <= 2^(n+1)`. The entry
(Frank M Jackson, Jan 2020) states two conjectures, which we state as a conjunction:
1. For all `m > 1` there is always at least one Ulam number `u(j)` such that `m < u(j) < 2m`.
2. For all `m > 4` there are always at least two Ulam numbers `u(j), u(j+1)` such that
   `m < u(j) < u(j+1) < 2m`.

Conventions: the Ulam numbers (A002858) are `u(1) = 1`, `u(2) = 2`, and for `n > 2`, `u(n)` is the
least number greater than `u(n-1)` which is a unique sum of two distinct earlier terms.
`terms k = [u(k+2), ..., u(1)]` (newest first); `next l` is the least `m` greater than the head of
`l` such that exactly one pair `x < y` of entries of `l` has `x + y = m` (an `sInf`; such `m`
exists, as is classical). `u n` (`n ≥ 1`) is read off the reversed list; `u 0` is a junk value.
-/

namespace OMA.S_oeis_a331729

/-- The next Ulam number after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | l.headD 0 < m ∧
    ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1}

/-- `terms k = [u(k+2), ..., u(2), u(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- The `n`-th Ulam number A002858(n), `n ≥ 1`. -/
noncomputable def u (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    (∀ m : ℕ, 1 < m → ∃ j : ℕ, 1 ≤ j ∧ m < u j ∧ u j < 2 * m) ∧
    (∀ m : ℕ, 4 < m → ∃ j : ℕ, 1 ≤ j ∧ m < u j ∧ u j < u (j + 1) ∧ u (j + 1) < 2 * m) := by
  sorry

end OMA.S_oeis_a331729
