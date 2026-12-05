import Mathlib

/-!
# OEIS A383580: largest t with all of 0..t represented by 4 weights and total coefficient size n

Source: https://oeis.org/A383580
Credit: Sudharsan Rajendiran

A383580(n) is the largest number `t` such that there exist numbers `i, j, k, l` such that, for
all `m ≤ t`, there exist integers `x, y, z, w` with `x*i + y*j + z*k + w*l = m` and
`|x| + |y| + |z| + |w| ≤ n`. It is conjectured in the entry that for `n > 3`,
`a(n) = max_{m=0..n-1} (2n^2 m^2 - 4n m^3 + 2m^4 + 4n^2 m - 6n m^2 + 2m^3 + 2n^2 - 2n m + m^2 + n)`.
(The further conjectures there on the optimal `i, j, k, l` refer to an unspecified optimal
quadruple and are not stated here.)

Conventions: `i, j, k, l` range over all integers (the entry notes that allowing zero or negative
values does not change the sequence), and `m` ranges over the natural numbers `0..t`. The set of
such `t` contains `0` and is bounded (at most `(2n+1)^4` values are representable), so `sSup` is
its largest element. The maximum on the right is taken over `m ∈ Finset.range n` of the
polynomial in `ℤ`, truncated to `ℕ` with `Int.toNat` termwise; for `n > 3` the term at `m = 0`
equals `2n^2 + n > 0`, so this equals the true maximum.
-/

namespace OMA.S_oeis_a383580

/-- The set of `t` such that some integers `i, j, k, l` represent every `m ≤ t` as
`x*i + y*j + z*k + w*l` with `|x| + |y| + |z| + |w| ≤ n`. -/
def S (n : ℕ) : Set ℕ :=
  {t | ∃ i j k l : ℤ, ∀ m : ℕ, m ≤ t →
    ∃ x y z w : ℤ, x * i + y * j + z * k + w * l = m ∧ |x| + |y| + |z| + |w| ≤ n}

/-- A383580(n): the largest element of `S n`. -/
noncomputable def a (n : ℕ) : ℕ := sSup (S n)

/-- The conjectured polynomial
`2n^2 m^2 - 4n m^3 + 2m^4 + 4n^2 m - 6n m^2 + 2m^3 + 2n^2 - 2n m + m^2 + n`. -/
def P (n m : ℤ) : ℤ :=
  2 * n ^ 2 * m ^ 2 - 4 * n * m ^ 3 + 2 * m ^ 4 + 4 * n ^ 2 * m - 6 * n * m ^ 2 + 2 * m ^ 3 +
    2 * n ^ 2 - 2 * n * m + m ^ 2 + n

theorem main : ∀ n : ℕ, 3 < n →
    a n = (Finset.range n).sup fun m => (P n m).toNat := by
  sorry

end OMA.S_oeis_a383580
